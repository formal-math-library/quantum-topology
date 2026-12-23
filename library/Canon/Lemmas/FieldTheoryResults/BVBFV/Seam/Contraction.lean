/-
The contraction along a seam exists and is formal in the outer variables.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamPairingUnique
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Restriction
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.SeamTerm

/-!
# The contraction along a seam

Two functionals that can be contracted along the seam have a contraction on all outer variables,
formal in those of either piece, and so a pairing along the seam.

## Main results

* `FieldTheoryResults.BVBFV.exists_isCompositeSeamPairing_of_contractible`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- The coefficient of a monomial in `ħ`. -/
theorem coeff_hbarMonomial (z : ℂ) (e e' : ℤ) :
    (hbarMonomial z e).coeff e' = if e' = e then z else 0 := by
  rw [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  simp [eq_comm]

/-- The coefficient of a real multiple. -/
theorem coeff_smul_stateRing (K : ℕ) (e : ℤ) (r : ℝ) (x : StateRing) :
    (PowerSeries.coeff K (r • x)).coeff e = (r : ℂ) * (PowerSeries.coeff K x).coeff e := by
  simp [Complex.real_smul]

/-- A Koszul sign is a real multiple. -/
theorem koszulSign_mul_eq_smul (a b : ℤ) (x : StateRing) :
    koszulSign StateRing a b * x = ((((a * b).negOnePow : ℤˣ) : ℤ) : ℝ) • x := by
  rw [Algebra.smul_def, map_intCast]
  rfl

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} [Fintype ι] {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
  {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}

variable (G f₁ f₂) in
/-- The coefficient of `λ ^ K ħ ^ e` of the contraction with at most `m` seam fields. -/
def contractionCoeff (a : List (c₁.gaugeData.variables ι).Point)
    (c : List (c₂.gaugeData.variables ι).Point) (K : ℕ) (e : ℤ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), (Complex.I * (-1) ^ (n + 1)) ^ k / (k.factorial : ℂ) *
    ∑ i : Fin k → ι, ∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ,
      seamTerm G f₁ f₂ a c i K' (K - K') e₁ (e - e₁ - k)

variable (G f₁) in
/-- The functional vanishes on more than `m` seam fields before `a` up to order `K`. -/
def VanishesBeyond (a : List (c₁.gaugeData.variables ι).Point) (K m : ℕ) : Prop :=
  ∀ k, m < k → ∀ K' ≤ K, ∀ (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ)),
    PowerSeries.coeff K' (f₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a)) = 0

omit [Fintype ι] in
/-- A larger bound is a bound. -/
theorem VanishesBeyond.mono {a : List (c₁.gaugeData.variables ι).Point} {K m m' : ℕ}
    (h : VanishesBeyond G f₁ a K m) (hm : m ≤ m') : VanishesBeyond G f₁ a K m' :=
  fun k hk => h k (lt_of_le_of_lt hm hk)

variable (h : SeamContractible G f₁ f₂)
include h

omit [Fintype ι] in
/-- Only finitely many powers give a term. -/
theorem finite_support_seamTerm (a : List (c₁.gaugeData.variables ι).Point)
    (c : List (c₂.gaugeData.variables ι).Point) {k : ℕ} (i : Fin k → ι) (K₁ K₂ : ℕ)
    (g : ℤ → ℤ) :
    (Function.support fun e₁ => seamTerm G f₁ f₂ a c i K₁ K₂ e₁ (g e₁)).Finite := by
  obtain ⟨S, hS⟩ := h.finiteB a i K₁
  refine S.finite_toSet.subset fun e₁ he => ?_
  by_contra hn
  exact he (seamTerm_eq_zero_left h fun q β => hS e₁ hn q β)

/-- The bound does not matter. -/
theorem contractionCoeff_eq_of_vanishesBeyond {a : List (c₁.gaugeData.variables ι).Point}
    {c : List (c₂.gaugeData.variables ι).Point} {K m m' : ℕ} (hm : VanishesBeyond G f₁ a K m)
    (hm' : VanishesBeyond G f₁ a K m') (e : ℤ) :
    contractionCoeff G f₁ f₂ a c K e m = contractionCoeff G f₁ f₂ a c K e m' := by
  have key : ∀ {m m'}, VanishesBeyond G f₁ a K m → m ≤ m' →
      contractionCoeff G f₁ f₂ a c K e m = contractionCoeff G f₁ f₂ a c K e m' := by
    intro m m' hm hle
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun K' hK' => finsum_eq_zero_of_forall_eq_zero fun e₁ => ?_)
    refine seamTerm_eq_zero_left h fun q β => ?_
    rw [hm k (by omega) K' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')) i q β]
    rfl
  rcases le_total m m' with hle | hle
  · exact key hm hle
  · exact (key hm' hle).symm

/-- The coefficients are those of any contraction. -/
theorem coeff_eq_contractionCoeff {a : List (c₁.gaugeData.variables ι).Point}
    {c : List (c₂.gaugeData.variables ι).Point} {w : StateRing}
    (hw : IsCompositeSeamContraction G f₁ f₂ a c w) {K m : ℕ} (hm : VanishesBeyond G f₁ a K m)
    (e : ℤ) : (PowerSeries.coeff K w).coeff e = contractionCoeff G f₁ f₂ a c K e m := by
  obtain ⟨m', κ₁, κ₂, hv, hκ, -, he⟩ := hw K
  rw [contractionCoeff_eq_of_vanishesBeyond h hm (m' := m') hv, he e]
  refine Finset.sum_congr rfl fun k hk => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun K' hK' => finsum_congr fun e₁ => ?_)
  rw [Finset.mem_range] at hk hK'
  exact (seamTerm_eq (fun q => (hκ k (by omega) i q K' (by omega) e₁).1)
    fun q => (hκ k (by omega) i q (K - K') (Nat.sub_le _ _) _).2).symm

/-- **The contraction exists.** -/
theorem exists_isCompositeSeamContraction (a : List (c₁.gaugeData.variables ι).Point)
    (c : List (c₂.gaugeData.variables ι).Point) :
    ∃ w, IsCompositeSeamContraction G f₁ f₂ a c w := by
  classical
  choose m hm using h.vanish a
  choose κ hκ using fun (k : ℕ) (i : Fin k → ι) q K e => h.kernelB a i q K e
  choose μ hμ using fun (k : ℕ) (i : Fin k → ι) q K e => h.kernelA c i q K e
  choose S₁ hS₁ using fun (k : ℕ) (i : Fin k → ι) K => h.finiteB a i K
  choose S₂ hS₂ using fun (k : ℕ) (i : Fin k → ι) K => h.finiteA c i K
  let E : ℕ → Finset ℤ := fun K => (Finset.range (m K + 1)).biUnion fun k =>
    Finset.univ.biUnion fun i : Fin k → ι => (Finset.range (K + 1)).biUnion fun K' =>
      ((S₁ k i K') ×ˢ (S₂ k i (K - K'))).image fun p => p.1 + p.2 + k
  refine ⟨PowerSeries.mk fun K => ∑ e ∈ E K,
    hbarMonomial (contractionCoeff G f₁ f₂ a c K e (m K)) e, fun K => ⟨m K, κ, μ, hm K,
      fun k _ i q K' _ e => ⟨hκ k i q K' e, hμ k i q K' e⟩, fun k _ i K' _ e e' =>
        h.integrable a c i K' (K - K') e e' _ _ (fun q => hκ k i q K' e)
          fun q => hμ k i q (K - K') e', fun e => ?_⟩⟩
  have hzero : e ∉ E K → contractionCoeff G f₁ f₂ a c K e (m K) = 0 := by
    intro he
    refine Finset.sum_eq_zero fun k hk => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun K' hK' => finsum_eq_zero_of_forall_eq_zero fun e₁ => ?_)
    by_cases h₁ : e₁ ∈ S₁ k i K'
    · refine seamTerm_eq_zero_right h fun q α => hS₂ k i (K - K') _ (fun h₂ => he ?_) q α
      simp only [E, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
      exact ⟨k, hk, i, Finset.mem_univ _, K', hK', (e₁, e - e₁ - k), ⟨h₁, h₂⟩, by ring⟩
    · exact seamTerm_eq_zero_left h fun q β => hS₁ k i K' e₁ h₁ q β
  rw [PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_hbarMonomial, Finset.sum_ite_eq]
  refine Eq.trans (b := contractionCoeff G f₁ f₂ a c K e (m K)) ?_ ?_
  · split_ifs with he
    exacts [rfl, (hzero he).symm]
  · exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun K' _ => finsum_congr fun e₁ =>
        seamTerm_eq (fun q => hκ k i q K' e₁) fun q => hμ k i q (K - K') _)

/-- The contraction follows a real combination in the outer variables of the first piece. -/
theorem contraction_combination_left {a a' as : List (c₁.gaugeData.variables ι).Point}
    {c : List (c₂.gaugeData.variables ι).Point} {w w' ws : StateRing}
    (hw : IsCompositeSeamContraction G f₁ f₂ a c w)
    (hw' : IsCompositeSeamContraction G f₁ f₂ a' c w')
    (hws : IsCompositeSeamContraction G f₁ f₂ as c ws) {r r' : ℝ}
    (hd : (c₁.gaugeData.variables ι).listDegree a = (c₁.gaugeData.variables ι).listDegree as)
    (hd' : (c₁.gaugeData.variables ι).listDegree a' = (c₁.gaugeData.variables ι).listDegree as)
    (hf : ∀ l, f₁ (l ++ as) = r • f₁ (l ++ a) + r' • f₁ (l ++ a')) :
    ws = r • w + r' • w' := by
  refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  obtain ⟨m, hm⟩ := h.vanish a K
  obtain ⟨m', hm'⟩ := h.vanish a' K
  have hms : VanishesBeyond G f₁ as K (max m m') := fun k hk K' hK' i q β => by
    rw [hf, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      hm k (lt_of_le_of_lt (le_max_left _ _) hk) K' hK' i q β,
      hm' k (lt_of_le_of_lt (le_max_right _ _) hk) K' hK' i q β, smul_zero, smul_zero, add_zero]
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul_stateRing,
    coeff_smul_stateRing, coeff_eq_contractionCoeff h hws hms,
    coeff_eq_contractionCoeff h hw (VanishesBeyond.mono hm (le_max_left _ m')),
    coeff_eq_contractionCoeff h hw' (VanishesBeyond.mono hm' (le_max_right m _))]
  simp only [contractionCoeff, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun K' _ => ?_
  rw [finsum_congr fun e₁ => seamTerm_combination_left h hd hd' (r := r) (r' := r') fun q β => by
      dsimp only
      rw [hf, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul_stateRing,
        coeff_smul_stateRing],
    finsum_add_distrib
      ((finite_support_seamTerm h a c i K' (K - K') fun e₁ => e - e₁ - k).subset
        fun _ hx => right_ne_zero_of_mul hx)
      ((finite_support_seamTerm h a' c i K' (K - K') fun e₁ => e - e₁ - k).subset
        fun _ hx => right_ne_zero_of_mul hx), ← mul_finsum, ← mul_finsum]
  ring

/-- The contraction follows a real combination in the outer variables of the second piece. -/
theorem contraction_combination_right {a : List (c₁.gaugeData.variables ι).Point}
    {c c' cs : List (c₂.gaugeData.variables ι).Point} {w w' ws : StateRing}
    (hw : IsCompositeSeamContraction G f₁ f₂ a c w)
    (hw' : IsCompositeSeamContraction G f₁ f₂ a c' w')
    (hws : IsCompositeSeamContraction G f₁ f₂ a cs ws) {r r' : ℝ}
    (hf : ∀ l, f₂ (l ++ cs) = r • f₂ (l ++ c) + r' • f₂ (l ++ c')) :
    ws = r • w + r' • w' := by
  refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  obtain ⟨m, hm⟩ := h.vanish a K
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul_stateRing,
    coeff_smul_stateRing, coeff_eq_contractionCoeff h hws hm, coeff_eq_contractionCoeff h hw hm,
    coeff_eq_contractionCoeff h hw' hm]
  simp only [contractionCoeff, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun K' _ => ?_
  rw [finsum_congr fun e₁ => seamTerm_combination_right h (c := c) (c' := c') (r := r) (r' := r') fun q α => by
      dsimp only
      rw [hf, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul_stateRing,
        coeff_smul_stateRing],
    finsum_add_distrib
      ((finite_support_seamTerm h a c i K' (K - K') fun e₁ => e - e₁ - k).subset
        fun _ hx => right_ne_zero_of_mul hx)
      ((finite_support_seamTerm h a c' i K' (K - K') fun e₁ => e - e₁ - k).subset
        fun _ hx => right_ne_zero_of_mul hx), ← mul_finsum, ← mul_finsum]
  ring

variable (hf₁ : f₁ ∈ formalFunctionals (c₁.gaugeData.variables ι) StateRing)
  (hf₂ : f₂ ∈ formalFunctionals (c₂.gaugeData.variables ι) StateRing)
include hf₁ hf₂

/-- **The pairing along the seam exists.** -/
theorem exists_isCompositeSeamPairing_of_contractible :
    ∃ F, IsCompositeSeamPairing G f₁ f₂ F := by
  choose w hw using exists_isCompositeSeamContraction h
  refine exists_isCompositeSeamPairing_of_contraction G w
    ⟨fun c => ⟨?_, ?_, ?_⟩, fun a => ⟨?_, ?_, ?_⟩⟩ hw
  · intro pre post j v v'
    have h' := contraction_combination_left h (hw (pre ++ ⟨j, v⟩ :: post) c)
      (hw (pre ++ ⟨j, v'⟩ :: post) c) (hw (pre ++ ⟨j, v + v'⟩ :: post) c) (r := 1) (r' := 1)
      (by simp [GradedSpace.listDegree]) (by simp [GradedSpace.listDegree])
      fun l => by
        rw [one_smul, one_smul, ← List.append_assoc, hf₁.1, List.append_assoc, List.append_assoc]
    simpa using h'
  · intro pre post j r v
    have h' := contraction_combination_left h (hw (pre ++ ⟨j, v⟩ :: post) c)
      (hw (pre ++ ⟨j, v⟩ :: post) c) (hw (pre ++ ⟨j, r • v⟩ :: post) c) (r := r) (r' := 0)
      (by simp [GradedSpace.listDegree]) (by simp [GradedSpace.listDegree])
      fun l => by rw [← List.append_assoc, hf₁.2.1, List.append_assoc, zero_smul, add_zero]
    simpa using h'
  · intro pre post x y
    have h' := contraction_combination_left h (hw (pre ++ y :: x :: post) c)
      (hw (pre ++ y :: x :: post) c) (hw (pre ++ x :: y :: post) c)
      (r := (((((c₁.gaugeData.variables ι).degree x.1) *
        (c₁.gaugeData.variables ι).degree y.1).negOnePow : ℤˣ) : ℤ)) (r' := 0)
      (by simp [GradedSpace.listDegree]; ring) (by simp [GradedSpace.listDegree]; ring)
      fun l => by
        rw [← List.append_assoc, hf₁.2.2, List.append_assoc, koszulSign_mul_eq_smul, zero_smul,
          add_zero]
    rw [koszulSign_mul_eq_smul]
    simpa using h'
  · intro pre post j v v'
    have h' := contraction_combination_right h (hw a (pre ++ ⟨j, v⟩ :: post))
      (hw a (pre ++ ⟨j, v'⟩ :: post)) (hw a (pre ++ ⟨j, v + v'⟩ :: post)) (r := 1) (r' := 1)
      fun l => by
        rw [one_smul, one_smul, ← List.append_assoc, hf₂.1, List.append_assoc, List.append_assoc]
    simpa using h'
  · intro pre post j r v
    have h' := contraction_combination_right h (hw a (pre ++ ⟨j, v⟩ :: post))
      (hw a (pre ++ ⟨j, v⟩ :: post)) (hw a (pre ++ ⟨j, r • v⟩ :: post)) (r := r) (r' := 0)
      fun l => by rw [← List.append_assoc, hf₂.2.1, List.append_assoc, zero_smul, add_zero]
    simpa using h'
  · intro pre post x y
    have h' := contraction_combination_right h (hw a (pre ++ y :: x :: post))
      (hw a (pre ++ y :: x :: post)) (hw a (pre ++ x :: y :: post))
      (r := (((((c₂.gaugeData.variables ι).degree x.1) *
        (c₂.gaugeData.variables ι).degree y.1).negOnePow : ℤˣ) : ℤ)) (r' := 0)
      fun l => by
        rw [← List.append_assoc, hf₂.2.2, List.append_assoc, koszulSign_mul_eq_smul, zero_smul,
          add_zero]
    rw [koszulSign_mul_eq_smul]
    simpa using h'

end FieldTheoryResults.BVBFV
