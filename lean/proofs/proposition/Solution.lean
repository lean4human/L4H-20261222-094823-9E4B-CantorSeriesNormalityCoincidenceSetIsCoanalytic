import Target
import Mathlib

open MeasureTheory Filter Topology Finset Set

abbrev CantorProof.Pair := (ℕ → ℕ) × (ℕ → ℕ)

theorem CantorProof.measurable_q (n : ℕ) : Measurable (fun p : CantorProof.Pair => p.1 n) :=
  (measurable_pi_apply n).comp measurable_fst

theorem CantorProof.measurable_x (n : ℕ) : Measurable (fun p : CantorProof.Pair => p.2 n) :=
  (measurable_pi_apply n).comp measurable_snd

theorem CantorProof.measurable_digits :
    MeasurableSet {p : CantorProof.Pair | IsCantorDigitSequence p.1 p.2} := by
  have h₁ : MeasurableSet {p : CantorProof.Pair | ∀ n, p.2 n < p.1 n} := by
    rw [show {p : CantorProof.Pair | ∀ n, p.2 n < p.1 n} =
      ⋂ n, {p | p.2 n < p.1 n} by ext p; simp]
    exact MeasurableSet.iInter (fun n => measurableSet_lt (CantorProof.measurable_x n)
      (CantorProof.measurable_q n))
  have h₂ : MeasurableSet {p : CantorProof.Pair | ∀ N, ∃ n, N ≤ n ∧ p.2 n+1 ≠ p.1 n} := by
    rw [show {p : CantorProof.Pair | ∀ N, ∃ n, N ≤ n ∧ p.2 n+1 ≠ p.1 n} =
      ⋂ N, ⋃ n, {p | N ≤ n ∧ p.2 n+1 ≠ p.1 n} by ext p; simp]
    apply MeasurableSet.iInter
    intro N
    apply MeasurableSet.iUnion
    intro n
    by_cases h : N ≤ n
    · simp only [h,true_and]
      exact (measurableSet_eq_fun ((CantorProof.measurable_x n).add measurable_const)
        (CantorProof.measurable_q n)).compl
    · simp [h]
  exact h₁.inter h₂

theorem CantorProof.measurable_prefix (n : ℕ) :
    Measurable (fun p : CantorProof.Pair => cantorPrefixProduct p.1 n) := by
  unfold cantorPrefixProduct
  apply Finset.measurable_prod
  intro i _
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (CantorProof.measurable_q i)

theorem CantorProof.measurable_value :
    Measurable (fun p : CantorProof.Pair => cantorSeriesValue p.1 p.2) := by
  unfold cantorSeriesValue
  apply Measurable.tsum
  intro n
  exact ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (CantorProof.measurable_x n)).div (CantorProof.measurable_prefix (n+1))

theorem CantorProof.measurable_expectation (D : List ℕ) (n : ℕ) :
    Measurable (fun p : CantorProof.Pair => cantorBlockExpectation p.1 D n) := by
  unfold cantorBlockExpectation
  apply Finset.measurable_sum
  intro j _
  have h : MeasurableSet {p : CantorProof.Pair | ∀ i : Fin D.length, D.get i < p.1 (j+i)} := by
    rw [show {p : CantorProof.Pair | ∀ i : Fin D.length, D.get i < p.1 (j+i)} =
      ⋂ i : Fin D.length, {p | D.get i < p.1 (j+i)} by ext p; simp]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const
      (CantorProof.measurable_q (j+i)))
  refine Measurable.ite h (measurable_const.div ?_) measurable_const
  apply Finset.measurable_prod
  intro i _
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (CantorProof.measurable_q (j+i))

theorem CantorProof.card_filter_as_sum {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ((s.filter P).card : ℝ) = ∑ i ∈ s, if P i then (1 : ℝ) else 0 := by
  simp

theorem CantorProof.measurable_count (D : List ℕ) (n : ℕ) :
    Measurable (fun p : CantorProof.Pair => (cantorBlockCount p.2 D n : ℝ)) := by
  classical
  unfold cantorBlockCount
  simp_rw [CantorProof.card_filter_as_sum]
  apply Finset.measurable_sum
  intro j _
  apply Measurable.ite
  · rw [show {p : CantorProof.Pair | ∀ i : Fin D.length, p.2 (j+i) = D.get i} =
      ⋂ i : Fin D.length, {p | p.2 (j+i) = D.get i} by ext p; simp]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (CantorProof.measurable_x (j+i))
      measurable_const)
  · fun_prop
  · fun_prop

theorem CantorProof.measurable_normal :
    MeasurableSet {p : CantorProof.Pair | IsCantorNormal p.1 p.2} := by
  unfold IsCantorNormal
  rw [show {p : CantorProof.Pair | ∀ D : List ℕ, D ≠ [] →
        Tendsto (cantorBlockExpectation p.1 D) atTop atTop →
        Tendsto (fun n => (cantorBlockCount p.2 D n : ℝ) / cantorBlockExpectation p.1 D n) atTop (𝓝 1)} =
      ⋂ D : List ℕ, {p | D ≠ [] →
        Tendsto (cantorBlockExpectation p.1 D) atTop atTop →
        Tendsto (fun n => (cantorBlockCount p.2 D n : ℝ) / cantorBlockExpectation p.1 D n) atTop (𝓝 1)} by
    ext p
    simp]
  apply MeasurableSet.iInter
  intro D
  by_cases hD : D = []
  · simp [hD]
  · have he : {p : CantorProof.Pair | D ≠ [] →
        Tendsto (cantorBlockExpectation p.1 D) atTop atTop →
        Tendsto (fun n => (cantorBlockCount p.2 D n : ℝ) / cantorBlockExpectation p.1 D n) atTop (𝓝 1)} =
        {p : CantorProof.Pair | Tendsto (cantorBlockExpectation p.1 D) atTop atTop}ᶜ ∪
        {p : CantorProof.Pair | Tendsto (fun n => (cantorBlockCount p.2 D n : ℝ) /
          cantorBlockExpectation p.1 D n) atTop (𝓝 1)} := by ext p; simp [hD,imp_iff_not_or]
    rw [he]
    have h₁ : MeasurableSet {p : CantorProof.Pair | Tendsto (cantorBlockExpectation p.1 D) atTop atTop} :=
      measurableSet_tendsto atTop (CantorProof.measurable_expectation D)
    have h₂ : MeasurableSet {p : CantorProof.Pair |
      Tendsto (fun n => (cantorBlockCount p.2 D n : ℝ) / cantorBlockExpectation p.1 D n) atTop (𝓝 1)} :=
      measurableSet_tendsto (𝓝 1) (fun n => (CantorProof.measurable_count D n).div
        (CantorProof.measurable_expectation D n))
    exact h₁.compl.union h₂

noncomputable def CantorProof.frequency (y : ℕ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  (((range n).filter (fun i => a ≤ Int.fract (y i) ∧ Int.fract (y i) < b)).card : ℝ) / n

theorem CantorProof.frequency_mono {y : ℕ → ℝ} {a b c d : ℝ} (hac : c ≤ a) (hbd : b ≤ d) (n : ℕ) :
    CantorProof.frequency y a b n ≤ CantorProof.frequency y c d n := by
  unfold CantorProof.frequency
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card (show ((range n).filter (fun i => a ≤ Int.fract (y i) ∧ Int.fract (y i) < b)) ⊆
      ((range n).filter (fun i => c ≤ Int.fract (y i) ∧ Int.fract (y i) < d)) from by
    intro i hi
    obtain ⟨hn,hlo,hhi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hn,hac.trans hlo,hhi.trans_le hbd⟩)

theorem CantorProof.rational_interval_iff (y : ℕ → ℝ) :
    IsUniformlyDistributedModOne y ↔
      ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 →
        Tendsto (CantorProof.frequency y a b) atTop (𝓝 ((b : ℝ) - a)) := by
  constructor
  · intro h a b ha hab hb
    exact h a b (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hb)
  · intro h a b ha hab hb
    change Tendsto (CantorProof.frequency y a b) atTop (𝓝 (b-a))
    apply Metric.tendsto_atTop.mpr
    intro ε he
    let δ := min (ε/4) ((b-a)/4)
    have hd : 0 < δ := lt_min (by linarith) (by linarith)
    have hde : δ ≤ ε/4 := min_le_left _ _
    have hdd : δ ≤ (b-a)/4 := min_le_right _ _
    obtain ⟨ra,ha₁,ha₂⟩ : ∃ r : ℚ, a ≤ (r : ℝ) ∧ (r : ℝ) < a+δ := by
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show a < a+δ by linarith)
      exact ⟨r,hr.le,hr'⟩
    obtain ⟨rb,hb₁,hb₂⟩ : ∃ r : ℚ, b-δ < (r : ℝ) ∧ (r : ℝ) ≤ b := by
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show b-δ < b by linarith)
      exact ⟨r,hr,hr'.le⟩
    obtain ⟨sa,hs₁,hs₂,hs₃⟩ : ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ a ∧ a-δ < (r : ℝ) := by
      by_cases hzero : a=0
      · exact ⟨0,by simp,by simp [hzero],by simp [hzero,hd]⟩
      · have hmax : max 0 (a-δ) < a := max_lt (lt_of_le_of_ne ha (Ne.symm hzero)) (by linarith)
        obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hmax
        exact ⟨r,(le_max_left _ _).trans hr.le,hr'.le,(le_max_right _ _).trans_lt hr⟩
    obtain ⟨sb,ht₁,ht₂,ht₃⟩ : ∃ r : ℚ, b ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧ (r : ℝ) < b+δ := by
      by_cases hone : b=1
      · exact ⟨1,by simp [hone],by simp,by simp [hone,hd]⟩
      · have hmin : b < min 1 (b+δ) := lt_min (lt_of_le_of_ne hb hone) (by linarith)
        obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hmin
        exact ⟨r,hr.le,hr'.le.trans (min_le_left _ _),hr'.trans_le (min_le_right _ _)⟩
    have hinner : (ra : ℝ) < rb := by linarith
    have houter : (sa : ℝ) < sb := by linarith
    have hlo := h ra rb (by exact_mod_cast (ha.trans ha₁)) (by exact_mod_cast hinner)
      (by exact_mod_cast (hb₂.trans hb))
    have hhi := h sa sb (by exact_mod_cast hs₁) (by exact_mod_cast houter) (by exact_mod_cast ht₂)
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlo (ε/4) (by linarith)
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hhi (ε/4) (by linarith)
    refine ⟨max N M,fun n hn => ?_⟩
    have hN' := hN n ((le_max_left _ _).trans hn)
    have hM' := hM n ((le_max_right _ _).trans hn)
    have h₁ := CantorProof.frequency_mono (y := y) ha₁ hb₂ n
    have h₂ := CantorProof.frequency_mono (y := y) hs₂ ht₁ n
    rw [Real.dist_eq,abs_lt] at hN' hM' ⊢
    constructor <;> linarith

theorem CantorProof.measurable_orbit (n : ℕ) :
    Measurable (fun p : CantorProof.Pair => cantorPrefixProduct p.1 (n+1) *
      cantorSeriesValue p.1 p.2) := (CantorProof.measurable_prefix (n+1)).mul CantorProof.measurable_value

theorem CantorProof.measurable_frequency (a b : ℝ) (n : ℕ) :
    Measurable (fun p : CantorProof.Pair =>
      CantorProof.frequency (fun i => cantorPrefixProduct p.1 (i+1)*cantorSeriesValue p.1 p.2) a b n) := by
  unfold CantorProof.frequency
  simp_rw [CantorProof.card_filter_as_sum]
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  have hm := (CantorProof.measurable_orbit i).fract
  apply Measurable.ite ((measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const))
  · exact measurable_const
  · exact measurable_const

theorem CantorProof.measurable_distribution :
    MeasurableSet {p : CantorProof.Pair | IsCantorDistributionNormal p.1 p.2} := by
  unfold IsCantorDistributionNormal
  simp_rw [CantorProof.rational_interval_iff]
  rw [show {p : CantorProof.Pair | ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 →
        Tendsto (CantorProof.frequency (fun i => cantorPrefixProduct p.1 (i+1)*cantorSeriesValue p.1 p.2)
          a b) atTop (𝓝 ((b:ℝ)-a))} =
    ⋂ a : ℚ, ⋂ b : ℚ, {p | 0 ≤ a → a < b → b ≤ 1 →
        Tendsto (CantorProof.frequency (fun i => cantorPrefixProduct p.1 (i+1)*cantorSeriesValue p.1 p.2)
          a b) atTop (𝓝 ((b:ℝ)-a))} by ext p; simp]
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro b
  by_cases h : 0 ≤ a ∧ a < b ∧ b ≤ 1
  · have he : {p : CantorProof.Pair | 0 ≤ a → a < b → b ≤ 1 →
        Tendsto (CantorProof.frequency (fun i => cantorPrefixProduct p.1 (i+1)*cantorSeriesValue p.1 p.2)
         a b) atTop (𝓝 ((b:ℝ)-a))} =
        {p : CantorProof.Pair | Tendsto (CantorProof.frequency
          (fun i => cantorPrefixProduct p.1 (i+1)*cantorSeriesValue p.1 p.2) a b)
          atTop (𝓝 ((b:ℝ)-a))} := by ext p; simp [h.1,h.2.1,h.2.2]
    rw [he]
    exact measurableSet_tendsto (l := atTop) (𝓝 ((b : ℝ) - a)) (CantorProof.measurable_frequency a b)
  · have he : {p : CantorProof.Pair | 0 ≤ a → a < b → b ≤ 1 →
        Tendsto (CantorProof.frequency (fun i => cantorPrefixProduct p.1 (i+1)*cantorSeriesValue p.1 p.2)
          a b) atTop (𝓝 ((b:ℝ)-a))} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
      intro ha hab hb
      exact False.elim (h ⟨ha,hab,hb⟩)
    rw [he]
    exact MeasurableSet.univ

theorem wishpool_solution : wishpool_target_prop := by
  classical
  let bad : Set CantorProof.Pair :=
    {p | IsCantorDigitSequence p.1 p.2 ∧ ¬ (IsCantorNormal p.1 p.2 ↔ IsCantorDistributionNormal p.1 p.2)}
  have hb : MeasurableSet bad := by
    have he : bad = {p : CantorProof.Pair | IsCantorDigitSequence p.1 p.2} ∩
        (({p | IsCantorNormal p.1 p.2} ∩ {p | IsCantorDistributionNormal p.1 p.2}ᶜ) ∪
         ({p | IsCantorNormal p.1 p.2}ᶜ ∩ {p | IsCantorDistributionNormal p.1 p.2})) := by
      ext p
      simp only [bad,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_union,Set.mem_compl_iff]
      tauto
    rw [he]
    exact CantorProof.measurable_digits.inter
      ((CantorProof.measurable_normal.inter CantorProof.measurable_distribution.compl).union
        (CantorProof.measurable_normal.compl.inter CantorProof.measurable_distribution))
  have hbase : MeasurableSet {q : ℕ → ℕ | ¬∀ n, 2 ≤ q n} := by
    apply MeasurableSet.compl
    change MeasurableSet {q : ℕ → ℕ | ∀ n, 2 ≤ q n}
    rw [show {q : ℕ → ℕ | ∀ n, 2 ≤ q n} = ⋂ n, {q | 2 ≤ q n} by ext q; simp]
    exact MeasurableSet.iInter (fun n => measurableSet_le measurable_const (measurable_pi_apply n))
  have hcomplement : normalityCoincidenceSetᶜ = {q | ¬∀ n, 2 ≤ q n} ∪ Prod.fst '' bad := by
    ext q
    simp only [normalityCoincidenceSet,Set.mem_compl_iff,Set.mem_ofPred_eq,Set.mem_union,Set.mem_image,bad]
    constructor
    · intro h
      by_cases hq : ∀ n, 2 ≤ q n
      · right
        have hbad : ¬∀ x : ℕ → ℕ, IsCantorDigitSequence q x →
            (IsCantorNormal q x ↔ IsCantorDistributionNormal q x) := fun hh => h ⟨hq,hh⟩
        obtain ⟨x,hx⟩ := not_forall.mp hbad
        have hh : IsCantorDigitSequence q x ∧ ¬(IsCantorNormal q x ↔ IsCantorDistributionNormal q x) := by tauto
        exact ⟨(q,x),hh,rfl⟩
      · exact Or.inl hq
    · rintro (h | ⟨⟨p,x⟩,⟨hx,hh⟩,rfl⟩)
      · exact fun h' => h h'.1
      · exact fun h' => hh (h'.2 x hx)
  change AnalyticSet normalityCoincidenceSetᶜ
  rw [hcomplement]
  have he : {q | ¬∀ n, 2 ≤ q n} ∪ Prod.fst '' bad =
      ⋃ b : Bool, if b then {q | ¬∀ n, 2 ≤ q n} else Prod.fst '' bad := by ext q; simp [Bool.exists_bool]; tauto
  rw [he]
  apply AnalyticSet.iUnion
  intro b
  cases b
  · exact hb.analyticSet.image_of_continuous continuous_fst
  · exact hbase.analyticSet
