import Canon.Braid.Arnold
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for Arnold's algebra and classes

The relations hold, the generators of different pairs stay independent and some products of two
do not vanish; the classes are symmetric and take the values `1`, `-1` and `0` on loops in which
a point runs once around another one counterclockwise, clockwise, or around neither.
-/

namespace Braid.ArnoldSanity

open AlgebraicTopology

/-! ### The algebra -/

/-- `e_ij = e_ji`. -/
theorem gen_comm {n : ℕ} (i j : Fin n) : ArnoldAlgebra.gen i j = ArnoldAlgebra.gen j i := by
  by_cases h : i = j
  · rw [h]
  · simp [ArnoldAlgebra.gen, arnoldExterior, h, Ne.symm h, Sym2.eq_swap (a := i) (b := j)]

/-- There is no generator on the diagonal. -/
theorem gen_self {n : ℕ} (i : Fin n) : ArnoldAlgebra.gen i i = 0 := by
  simp [ArnoldAlgebra.gen, arnoldExterior]

/-- The square of a generator vanishes. -/
theorem gen_mul_self {n : ℕ} (i j : Fin n) :
    ArnoldAlgebra.gen i j * ArnoldAlgebra.gen i j = 0 := by
  rw [ArnoldAlgebra.gen, ← map_mul, arnoldExterior]
  split_ifs <;> simp

/-- Generators anticommute. -/
theorem gen_mul_add_mul {n : ℕ} (i j a b : Fin n) :
    ArnoldAlgebra.gen i j * ArnoldAlgebra.gen a b +
      ArnoldAlgebra.gen a b * ArnoldAlgebra.gen i j = 0 := by
  simp only [ArnoldAlgebra.gen, ← map_mul, ← map_add, arnoldExterior]
  split_ifs <;> simp [ExteriorAlgebra.ι_add_mul_swap]

/-- The three-term relation. -/
theorem gen_three_term {n : ℕ} {i j k : Fin n} (h : i ≠ j) (h' : j ≠ k) (h'' : k ≠ i) :
    ArnoldAlgebra.gen i j * ArnoldAlgebra.gen j k + ArnoldAlgebra.gen j k * ArnoldAlgebra.gen k i +
      ArnoldAlgebra.gen k i * ArnoldAlgebra.gen i j = 0 := by
  simp only [ArnoldAlgebra.gen, ← map_mul, ← map_add]
  rw [RingQuot.mkAlgHom_rel ℤ (ArnoldRel.threeTerm i j k h h' h''), map_zero]

/-- A coefficient on the pairs gives a homomorphism into the dual numbers, so the generators of
different pairs are independent. -/
theorem exists_coefficient {n : ℕ} (a b : Fin n) :
    ∃ Φ : ArnoldAlgebra n →ₐ[ℤ] DualNumber ℤ,
      ∀ i j : Fin n, i ≠ j → Φ (ArnoldAlgebra.gen i j) =
        if s(i, j) = s(a, b) then DualNumber.eps else 0 := by
  let f : ({p : Sym2 (Fin n) // ¬ p.IsDiag} →₀ ℤ) →ₗ[ℤ] DualNumber ℤ :=
    Finsupp.linearCombination ℤ fun r => if r.1 = s(a, b) then DualNumber.eps else 0
  have hf : ∀ v, ∃ c : ℤ, f v = c • DualNumber.eps := fun v => by
    refine Finsupp.induction_linear v ⟨0, by simp⟩ ?_ fun r c => ?_
    · rintro v w ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨x + y, by rw [map_add, hx, hy, add_smul]⟩
    · refine ⟨if r.1 = s(a, b) then c else 0, ?_⟩
      simp [f]
  let g := ExteriorAlgebra.lift ℤ ⟨f, fun v => by
    obtain ⟨c, hc⟩ := hf v
    rw [hc, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]⟩
  have hg : ∀ i j : Fin n, ∃ c : ℤ, g (arnoldExterior i j) = c • DualNumber.eps := fun i j => by
    rw [arnoldExterior]
    split_ifs
    · exact ⟨0, by simp⟩
    · rw [ExteriorAlgebra.lift_ι_apply]; exact hf _
  refine ⟨RingQuot.liftAlgHom ℤ ⟨g, fun x y h => ?_⟩, fun i j h => ?_⟩
  · obtain ⟨i, j, k, -, -, -⟩ := h
    obtain ⟨u, ha⟩ := hg i j
    obtain ⟨v, hb⟩ := hg j k
    obtain ⟨c, hc⟩ := hg k i
    simp only [map_add, map_mul, map_zero, ha, hb, hc, smul_mul_smul_comm, DualNumber.eps_mul_eps,
      smul_zero, add_zero]
  · rw [ArnoldAlgebra.gen, RingQuot.liftAlgHom_mkAlgHom_apply, arnoldExterior, dif_neg h,
      ExteriorAlgebra.lift_ι_apply]
    simp [f]

/-- A generator is not zero. -/
theorem gen_ne_zero {n : ℕ} {i j : Fin n} (h : i ≠ j) : ArnoldAlgebra.gen i j ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_coefficient i j
  intro h0
  have h' := congrArg TrivSqZeroExt.snd ((hΦ i j h).symm.trans (congrArg Φ h0))
  simp at h'

/-- Generators of different pairs differ. -/
theorem gen_injective {n : ℕ} {i j a b : Fin n} (h : i ≠ j) (h' : a ≠ b)
    (e : ArnoldAlgebra.gen i j = ArnoldAlgebra.gen a b) : s(i, j) = s(a, b) := by
  by_contra hne
  obtain ⟨Φ, hΦ⟩ := exists_coefficient a b
  have e' := congrArg TrivSqZeroExt.snd
    (((hΦ i j h).symm.trans (congrArg Φ e)).trans (hΦ a b h'))
  simp [hne] at e'

/-- In `A_3` the products `e_01 e_12` and `e_01 e_12 + e_12 e_20` do not vanish. -/
theorem gen_mul_ne_zero :
    ArnoldAlgebra.gen (0 : Fin 3) 1 * ArnoldAlgebra.gen (1 : Fin 3) 2 ≠ 0 ∧
      ArnoldAlgebra.gen (0 : Fin 3) 1 * ArnoldAlgebra.gen (1 : Fin 3) 2 +
        ArnoldAlgebra.gen (1 : Fin 3) 2 * ArnoldAlgebra.gen (2 : Fin 3) 0 ≠ 0 := by
  let a : ExteriorAlgebra ℤ (Fin 2 → ℤ) := ExteriorAlgebra.ι ℤ (Pi.single 0 1)
  let b : ExteriorAlgebra ℤ (Fin 2 → ℤ) := ExteriorAlgebra.ι ℤ (Pi.single 1 1)
  have hab : a * b ≠ 0 := by
    intro h
    let F : ∀ i, (Fin 2 → ℤ) [⋀^Fin i]→ₗ[ℤ] ℤ :=
      fun i => if hi : i = 2 then hi ▸ (Pi.basisFun ℤ (Fin 2)).det else 0
    have h' := congrArg (ExteriorAlgebra.liftAlternating F) h
    simp [a, b, F, ExteriorAlgebra.liftAlternating_ι_mul] at h'
    have h1 : Matrix.det (Matrix.of ![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single 1 1]) = 1 := by
      simp [Matrix.det_fin_two]
    exact one_ne_zero (h1.symm.trans h')
  have hsq : ∀ v : Fin 2 → ℤ, ExteriorAlgebra.ι ℤ v * ExteriorAlgebra.ι ℤ v = 0 :=
    ExteriorAlgebra.ι_sq_zero
  have hba : b * a = -(a * b) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  -- the images of `e_01`, `e_12` and `e_20`
  have key : ∀ c : ExteriorAlgebra ℤ (Fin 2 → ℤ),
      (∃ v, c = ExteriorAlgebra.ι ℤ v) → a * b + b * c + c * a = 0 →
      b * a + a * c + c * b = 0 →
      ∃ Φ : ArnoldAlgebra 3 →ₐ[ℤ] ExteriorAlgebra ℤ (Fin 2 → ℤ),
        Φ (ArnoldAlgebra.gen 0 1) = a ∧ Φ (ArnoldAlgebra.gen 1 2) = b ∧
          Φ (ArnoldAlgebra.gen 2 0) = c := by
    rintro _ ⟨v, rfl⟩ h1 h2
    let e : {p : Sym2 (Fin 3) // ¬ p.IsDiag} → (Fin 2 → ℤ) := fun p =>
      if p.1 = s(0, 1) then Pi.single 0 1 else if p.1 = s(1, 2) then Pi.single 1 1 else v
    let g := ExteriorAlgebra.lift ℤ
      ⟨(ExteriorAlgebra.ι ℤ).comp (Finsupp.linearCombination ℤ e), fun w => hsq _⟩
    have e01 : g (arnoldExterior 0 1) = a := by simp [g, e, a, arnoldExterior]
    have e12 : g (arnoldExterior 1 2) = b := by simp [g, e, b, arnoldExterior]
    have e20 : g (arnoldExterior 2 0) = ExteriorAlgebra.ι ℤ v := by simp [g, e, arnoldExterior]
    have e10 : g (arnoldExterior 1 0) = a := by simp [g, e, a, arnoldExterior]
    have e21 : g (arnoldExterior 2 1) = b := by simp [g, e, b, arnoldExterior]
    have e02 : g (arnoldExterior 0 2) = ExteriorAlgebra.ι ℤ v := by simp [g, e, arnoldExterior]
    suffices hrel : ∀ ⦃x y⦄, ArnoldRel 3 x y → g x = g y by
      refine ⟨RingQuot.liftAlgHom ℤ ⟨g, hrel⟩, ?_, ?_, ?_⟩ <;>
        rw [ArnoldAlgebra.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
      exacts [e01, e12, e20]
    intro x y h
    obtain ⟨i, j, k, hij, hjk, hki⟩ := h
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hjk
      | exact absurd rfl hki
      | (simp only [map_add, map_mul, map_zero]
         simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, e01, e12, e20, e10,
           e21, e02]
         first
         | exact h1
         | exact h2
         | (rw [← h1]; abel1)
         | (rw [← h2]; abel1))
  constructor
  · obtain ⟨Φ, h01, h12, -⟩ := key a ⟨_, rfl⟩ (by rw [hba, hsq]; abel)
      (by rw [hba, hsq]; abel)
    intro h
    have h' := congrArg Φ h
    rw [map_mul, map_zero, h01, h12] at h'
    exact hab h'
  · obtain ⟨Φ, h01, h12, h20⟩ := key b ⟨_, rfl⟩ (by rw [hba, hsq]; abel)
      (by rw [hba, hsq]; abel)
    intro h
    have h' := congrArg Φ h
    rw [map_add, map_mul, map_mul, map_zero, h01, h12, h20, hsq, add_zero] at h'
    exact hab h'

/-- In `A_4` the product of the generators of two disjoint pairs does not vanish. -/
theorem gen_mul_disjoint_ne_zero :
    ArnoldAlgebra.gen (0 : Fin 4) 1 * ArnoldAlgebra.gen (2 : Fin 4) 3 ≠ 0 := by
  intro h
  let a : ExteriorAlgebra ℤ (Fin 2 → ℤ) := ExteriorAlgebra.ι ℤ (Pi.single 0 1)
  let b : ExteriorAlgebra ℤ (Fin 2 → ℤ) := ExteriorAlgebra.ι ℤ (Pi.single 1 1)
  let e : {p : Sym2 (Fin 4) // ¬ p.IsDiag} → (Fin 2 → ℤ) := fun p =>
    if p.1 = s(0, 1) then Pi.single 0 1 else if p.1 = s(2, 3) then Pi.single 1 1 else 0
  let g := ExteriorAlgebra.lift ℤ
    ⟨(ExteriorAlgebra.ι ℤ).comp (Finsupp.linearCombination ℤ e),
      fun w => ExteriorAlgebra.ι_sq_zero (Finsupp.linearCombination ℤ e w)⟩
  have hrel : ∀ ⦃x y⦄, ArnoldRel 4 x y → g x = g y := by
    intro x y hxy
    obtain ⟨i, j, k, hij, hjk, hki⟩ := hxy
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [g, e, arnoldExterior]
  have e01 : g (arnoldExterior 0 1) = a := by simp [g, e, a, arnoldExterior]
  have e23 : g (arnoldExterior 2 3) = b := by simp [g, e, b, arnoldExterior]
  have hab := congrArg (RingQuot.liftAlgHom ℤ ⟨g, hrel⟩) h
  simp only [ArnoldAlgebra.gen, map_mul, map_zero, RingQuot.liftAlgHom_mkAlgHom_apply,
    e01, e23] at hab
  let F : ∀ i, (Fin 2 → ℤ) [⋀^Fin i]→ₗ[ℤ] ℤ :=
    fun i => if hi : i = 2 then hi ▸ (Pi.basisFun ℤ (Fin 2)).det else 0
  have h' := congrArg (ExteriorAlgebra.liftAlternating F) hab
  simp [a, b, F, ExteriorAlgebra.liftAlternating_ι_mul] at h'
  have h1 : Matrix.det (Matrix.of ![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single 1 1]) = 1 := by
    simp [Matrix.det_fin_two]
  exact one_ne_zero (h1.symm.trans h')

/-- In `A_4` the product of the three generators at one index does not vanish: sending each
generator to the coordinate of its larger index respects the relations. -/
theorem gen_mul_star_ne_zero :
    ArnoldAlgebra.gen (0 : Fin 4) 1 * ArnoldAlgebra.gen (0 : Fin 4) 2 *
      ArnoldAlgebra.gen (0 : Fin 4) 3 ≠ 0 := by
  intro h
  let u : Fin 3 → ExteriorAlgebra ℤ (Fin 3 → ℤ) := fun m => ExteriorAlgebra.ι ℤ (Pi.single m 1)
  let e : {p : Sym2 (Fin 4) // ¬ p.IsDiag} → (Fin 3 → ℤ) := fun p =>
    if 3 ∈ p.1 then Pi.single 2 1 else if 2 ∈ p.1 then Pi.single 1 1 else Pi.single 0 1
  let g := ExteriorAlgebra.lift ℤ
    ⟨(ExteriorAlgebra.ι ℤ).comp (Finsupp.linearCombination ℤ e),
      fun w => ExteriorAlgebra.ι_sq_zero (Finsupp.linearCombination ℤ e w)⟩
  have hsq : ∀ v : Fin 3 → ℤ, ExteriorAlgebra.ι ℤ v * ExteriorAlgebra.ι ℤ v = 0 :=
    ExteriorAlgebra.ι_sq_zero
  have hsw : ∀ v w : Fin 3 → ℤ, ExteriorAlgebra.ι ℤ v * ExteriorAlgebra.ι ℤ w +
      ExteriorAlgebra.ι ℤ w * ExteriorAlgebra.ι ℤ v = 0 :=
    ExteriorAlgebra.ι_add_mul_swap
  have hrel : ∀ ⦃x y⦄, ArnoldRel 4 x y → g x = g y := by
    intro x y hxy
    obtain ⟨i, j, k, hij, hjk, hki⟩ := hxy
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [g, e, arnoldExterior, Sym2.mem_iff]
  have h1 : g (arnoldExterior 0 1) = u 0 := by simp [g, e, u, arnoldExterior]
  have h2 : g (arnoldExterior 0 2) = u 1 := by simp [g, e, u, arnoldExterior]
  have h3 : g (arnoldExterior 0 3) = u 2 := by simp [g, e, u, arnoldExterior]
  have hab := congrArg (RingQuot.liftAlgHom ℤ ⟨g, hrel⟩) h
  simp only [ArnoldAlgebra.gen, map_mul, map_zero, RingQuot.liftAlgHom_mkAlgHom_apply,
    h1, h2, h3] at hab
  let F : ∀ i, (Fin 3 → ℤ) [⋀^Fin i]→ₗ[ℤ] ℤ :=
    fun i => if hi : i = 3 then hi ▸ (Pi.basisFun ℤ (Fin 3)).det else 0
  have h' := congrArg (ExteriorAlgebra.liftAlternating F) hab
  simp [u, F, mul_assoc, ExteriorAlgebra.liftAlternating_ι_mul] at h'
  have hd : Matrix.det (Matrix.of ![Pi.single (0 : Fin 3) (1 : ℤ), Pi.single 1 1,
      Pi.single 2 1]) = 1 := by
    simp [Matrix.det_fin_three]
  exact one_ne_zero (hd.symm.trans h')

/-! ### The classes -/

/-- The direction from the second point to the first. -/
noncomputable def arnoldDirection {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    C(TopCat.configurationSpace (Fin n) ℂ, Circle) :=
  puncturedPlaneRetraction.comp (arnoldDifference i j h)

/-- The direction from the second point to the first, in coordinates. -/
theorem arnoldDirection_apply {n : ℕ} (i j : Fin n) (h : i ≠ j)
    (z : TopCat.configurationSpace (Fin n) ℂ) :
    ((arnoldDirection i j h z : Circle) : ℂ) = (z.1 i - z.1 j) / ‖z.1 i - z.1 j‖ :=
  rfl

/-- The class is pulled back from the circle along the direction of the difference. -/
theorem arnoldClass_eq_direction {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    arnoldClass i j = singularCohomologyB.map ℤ ℤ 1 (arnoldDirection i j h)
      ((singularCohomologyOneCircle ℤ ℤ).symm 1) := by
  rw [arnoldClass, dif_neg h, puncturedPlaneClass_eq, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp]
  rfl

/-- The class of the punctured plane takes the value `1` on the loop
`t ↦ exp (2 π i t)`. -/
theorem evalLoop_puncturedPlaneClass :
    singularCohomologyB.evalLoop ℤ ℤ puncturedPlaneLoop puncturedPlaneClass = 1 :=
  (Classical.indefiniteDescription _ existsUnique_evalLoop_puncturedPlaneLoop.exists).property

/-- The class of the punctured plane is the only one with the value `1` on that loop. -/
theorem eq_puncturedPlaneClass (u : singularCohomologyB ℤ {z : ℂ // z ≠ 0} ℤ 1)
    (hu : singularCohomologyB.evalLoop ℤ ℤ puncturedPlaneLoop u = 1) : u = puncturedPlaneClass :=
  existsUnique_evalLoop_puncturedPlaneLoop.unique hu evalLoop_puncturedPlaneClass

/-- `ω_ii = 0`. -/
theorem arnoldClass_self {n : ℕ} (i : Fin n) : arnoldClass i i = 0 := dif_pos rfl

/-- `ω_ij = ω_ji`: a half turn carries the one direction to the other. -/
theorem arnoldClass_comm {n : ℕ} (i j : Fin n) : arnoldClass i j = arnoldClass j i := by
  by_cases h : i = j
  · rw [h]
  rw [arnoldClass_eq_direction h, arnoldClass_eq_direction (Ne.symm h)]
  refine LinearMap.congr_fun (singularCohomologyB.map_eq_of_homotopic ℤ ℤ 1 ⟨?_⟩) _
  refine
    { toFun := fun z => Circle.exp (Real.pi * (z.1 : ℝ)) * arnoldDirection i j h z.2
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp
      map_one_left := fun z => Circle.ext ?_ }
  simp [arnoldDirection_apply, Circle.coe_exp, norm_sub_rev (z.1 i) (z.1 j)]
  ring

/-- The loop of `n` points on which a class is evaluated. -/
def loopOf {n : ℕ} (f : Circle → Fin n → ℂ) (hf : Continuous f)
    (hi : ∀ w, Function.Injective (f w)) : C(Circle, TopCat.configurationSpace (Fin n) ℂ) :=
  ⟨fun w => ⟨f w, hi w⟩, hf.subtype_mk _⟩

/-- The value of `ω_ij` on a loop is that of the loop of directions. -/
theorem value_arnoldClass {n : ℕ} (γ : C(Circle, TopCat.configurationSpace (Fin n) ℂ))
    {i j : Fin n} (h : i ≠ j) :
    singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1 γ (arnoldClass i j)) =
      singularCohomologyOneCircle ℤ ℤ
      (singularCohomologyB.map ℤ ℤ 1 ((arnoldDirection i j h).comp γ)
        ((singularCohomologyOneCircle ℤ ℤ).symm 1)) := by
  rw [arnoldClass_eq_direction h, singularCohomologyB.map_comp]
  rfl

/-- A point running once counterclockwise around another one gives `1`, to both orders. -/
theorem value_counterclockwise :
    ∀ γ : C(Circle, TopCat.configurationSpace (Fin 2) ℂ),
      (∀ w, (γ w).1 = ![(w : ℂ), 0]) →
      singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1 γ (arnoldClass 0 1)) = 1 ∧
        singularCohomologyOneCircle ℤ ℤ
          (singularCohomologyB.map ℤ ℤ 1 γ (arnoldClass 1 0)) = 1 := by
  intro γ hγ
  have h1 : singularCohomologyOneCircle ℤ ℤ
      (singularCohomologyB.map ℤ ℤ 1 γ (arnoldClass 0 1)) = 1 := by
    rw [value_arnoldClass γ (by decide : (0 : Fin 2) ≠ 1)]
    have : (arnoldDirection (0 : Fin 2) 1 (by decide)).comp γ = ContinuousMap.id Circle := by
      ext w
      simp [arnoldDirection_apply, Circle.norm_coe, hγ]
    rw [this, singularCohomologyB.map_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  exact ⟨h1, by rw [arnoldClass_comm]; exact h1⟩

/-- The normalisation on cochains: a cocycle representing `ω_01` takes the value `1` on the
singular simplex of the loop `t ↦ (exp (2 π i t), 0)`. -/
theorem cocycle_value_counterclockwise
    (φ : singularCocyclesB ℤ (TopCat.configurationSpace (Fin 2) ℂ) ℤ 1)
    (hφ : Submodule.Quotient.mk φ = arnoldClass (0 : Fin 2) 1)
    {z : TopCat.configurationSpace (Fin 2) ℂ} (p : Path z z)
    (hp : ∀ t : unitInterval,
      (p t).1 = ![Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I), 0]) :
    (φ : singularCochain (TopCat.configurationSpace (Fin 2) ℂ) ℤ 1)
      (SingularSimplex.ofPath p) = 1 := by
  let γ := loopOf (fun w => ![(w : ℂ), 0]) (by fun_prop) fun w i j e => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have h := (value_counterclockwise γ fun w => rfl).1
  rw [← hφ, singularCohomologyB.map_mk, singularCohomologyOneCircle_mk] at h
  have e : (TopCat.toSSet.map (TopCat.ofHom γ)).app (Opposite.op (SimplexCategory.mk 1))
      (SingularSimplex.ofPath (Circle.loop 0 1)) = SingularSimplex.ofPath p := by
    rw [SingularSimplex.toSSet_map_ofPath]
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    refine Subtype.ext ?_
    rw [hp]
    show ![(_ : ℂ), 0] = _
    congr 1
    simp [Circle.loop, Circle.coe_exp]
    ring_nf
  rw [← e]
  exact h

/-- There is such a loop, so the class is not zero. -/
theorem arnoldClass_ne_zero : arnoldClass (0 : Fin 2) 1 ≠ 0 := by
  intro h
  have h1 := (value_counterclockwise
    (loopOf (fun w => ![(w : ℂ), 0]) (by fun_prop) fun w i j e => by
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]) fun w => rfl).1
  rw [h, map_zero, map_zero] at h1
  exact zero_ne_one h1

/-- A point running once clockwise around another one gives `-1`. -/
theorem value_clockwise (γ : C(Circle, TopCat.configurationSpace (Fin 2) ℂ))
    (hγ : ∀ w, (γ w).1 = ![((w⁻¹ : Circle) : ℂ), 0]) :
    singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1 γ (arnoldClass 0 1)) = -1 := by
  rw [value_arnoldClass γ (by decide : (0 : Fin 2) ≠ 1)]
  have : (arnoldDirection (0 : Fin 2) 1 (by decide)).comp γ = Circle.zpowMap (-1) := by
    ext w
    simp [arnoldDirection_apply, Circle.norm_coe, hγ, Circle.zpowMap]
  rw [this, singularCohomologyOneCircle_map_zpow, LinearEquiv.apply_symm_apply]
  rfl

/-- A point running around a second one does not run around a third one that is far away. -/
theorem value_far (γ : C(Circle, TopCat.configurationSpace (Fin 3) ℂ))
    (hγ : ∀ w, (γ w).1 = ![(w : ℂ), 0, 3]) :
    singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1 γ (arnoldClass 0 2)) = 0 ∧
      singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1 γ (arnoldClass 1 2)) = 0 := by
  constructor
  · rw [value_arnoldClass γ (by decide : (0 : Fin 3) ≠ 2)]
    have hne : ∀ (t : unitInterval) (w : Circle), ((1 - (t : ℝ) : ℝ) : ℂ) * w - 3 ≠ 0 := by
      intro t w h
      have h' := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.1 h)
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs] at h'
      rw [abs_of_nonneg (sub_nonneg.2 t.2.2)] at h'
      linarith [t.2.1]
    have hH : ((arnoldDirection (0 : Fin 3) 2 (by decide)).comp γ).Homotopic
        (ContinuousMap.const Circle (-1)) := by
      refine ⟨{
        toFun := fun z => ⟨(((1 - (z.1 : ℝ) : ℝ) : ℂ) * z.2 - 3) /
            ‖((1 - (z.1 : ℝ) : ℝ) : ℂ) * z.2 - 3‖, mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne _ _))])⟩
        continuous_toFun := Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop)
          fun z e => hne z.1 z.2 (norm_eq_zero.1 (Complex.ofReal_eq_zero.1 e))) _
        map_zero_left := fun w => ?_
        map_one_left := fun w => ?_ }⟩
      · ext
        simp [arnoldDirection_apply, Matrix.cons_val, hγ]
      · ext
        norm_num [Circle.coe_neg]
    rw [singularCohomologyB.map_eq_of_homotopic ℤ ℤ 1 hH,
      singularCohomologyB.map_const ℤ ℤ one_ne_zero, LinearMap.zero_apply, map_zero]
  · rw [value_arnoldClass γ (by decide : (1 : Fin 3) ≠ 2)]
    have : (arnoldDirection (1 : Fin 3) 2 (by decide)).comp γ =
        ContinuousMap.const Circle (-1) := by
      ext w
      rw [ContinuousMap.comp_apply, arnoldDirection_apply, hγ,
        show (![(w : ℂ), 0, 3] : Fin 3 → ℂ) 2 = 3 from rfl]
      norm_num [Circle.coe_neg]
    rw [this, singularCohomologyB.map_const ℤ ℤ one_ne_zero, LinearMap.zero_apply, map_zero]

/-! ### The periods -/

/-- The class of value `1` of the circle takes the value `k` on a loop with a lift that rises by
`2 π k`. -/
theorem evalLoop_circle_symm_one {x : Circle} (δ : Path x x) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = δ t) (k : ℤ) (hk : Γ 1 = Γ 0 + k * (2 * Real.pi)) :
    singularCohomologyB.evalLoop ℤ ℤ δ ((singularCohomologyOneCircle ℤ ℤ).symm 1) = k := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  set c := (singularCohomologyOneCircle ℤ ℤ).symm 1
  let q : Path x (Circle.exp 0) := PathConnectedSpace.somePath x (Circle.exp 0)
  rw [singularCohomologyB.evalLoop_eq_equivHom (Circle.exp 0) c δ q]
  have hcar : FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
        (Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd k) := by
    rw [MulEquiv.eq_symm_apply, Circle.fundamentalGroupEquiv_mulEquivOfPath]
    exact (Circle.fundamentalGroupEquiv_apply_eq_iff δ Γ hΓ k).2 hk
  have hpow : (Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd k) =
      ((Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd 1)) ^ k := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [hcar, hpow, ofMul_zpow, map_zsmul, ← singularCohomologyOneCircle_apply,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- **The class of the form `(1/2πi) d log (z_i - z_j)`.**  On every continuously differentiable
loop `2 π i` times the value of `ω_ij` is the integral of `d log` of the difference of the two
points. -/
theorem two_pi_I_mul_evalLoop_arnoldClass {n : ℕ} {i j : Fin n} (h : i ≠ j)
    {z : TopCat.configurationSpace (Fin n) ℂ} (p : Path z z) (g g' : ℝ → ℂ)
    (hg : ∀ t : unitInterval, g t = (p t).1 i - (p t).1 j)
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) (hc : Continuous g') (hne : ∀ t : ℝ, g t ≠ 0) :
    2 * Real.pi * Complex.I * (singularCohomologyB.evalLoop ℤ ℤ p (arnoldClass i j) : ℂ) =
      ∫ t in (0 : ℝ)..1, g' t / g t := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hq : Continuous fun t => g' t / g t := hc.div hgc hne
  set L : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, g' t / g t with hLdef
  have hL : ∀ t, HasDerivAt L (g' t / g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hL0 : L 0 = 0 := intervalIntegral.integral_same
  have hexp : ∀ t, g t = g 0 * Complex.exp (L t) := by
    intro t
    have hder : ∀ u, HasDerivAt (fun u => g u * Complex.exp (-L u)) 0 u := fun u => by
      have h' := (hd u).mul (hL u).neg.cexp
      refine h'.congr_deriv ?_
      field_simp [hne u]
      ring
    have hconst := is_const_of_deriv_eq_zero (fun u => (hder u).differentiableAt)
      (fun u => (hder u).deriv) t 0
    simp only [hL0, neg_zero, Complex.exp_zero, mul_one] at hconst
    rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have h1 : g 1 = g 0 := by
    have e0 := hg 0
    have e1 := hg 1
    simp only [Path.source, Path.target, Set.Icc.coe_zero, Set.Icc.coe_one] at e0 e1
    rw [e1, e0]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1
    (mul_left_cancel₀ (hne 0) ((hexp 1).symm.trans (h1.trans (mul_one _).symm)))
  have hval : singularCohomologyB.evalLoop ℤ ℤ p (arnoldClass i j) = k := by
    rw [arnoldClass_eq_direction h, singularCohomologyB.evalLoop_map]
    refine evalLoop_circle_symm_one _
      ⟨fun t => Complex.arg (g 0) + (L t).im, continuous_const.add (Complex.continuous_im.comp
        ((continuous_iff_continuousAt.2 fun t => (hL t).continuousAt).comp
          continuous_subtype_val))⟩ (fun t => Circle.ext ?_) k ?_
    · rw [Path.map_coe, Function.comp_apply, arnoldDirection_apply, ← hg t, hexp t,
        Circle.coe_exp, norm_mul, Complex.norm_exp]
      simp only [ContinuousMap.coe_mk]
      have hn : ((‖g 0‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne 0))
      have hr : ((Real.exp (L t).re : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
      push_cast
      rw [eq_div_iff (mul_ne_zero hn (by simp))]
      calc Complex.exp ((↑(Complex.arg (g 0)) + ↑(L t).im) * Complex.I) *
            (↑‖g 0‖ * Complex.exp ↑(L t).re)
          = (↑‖g 0‖ * Complex.exp (↑(Complex.arg (g 0)) * Complex.I)) *
            (Complex.exp ↑(L t).re * Complex.exp (↑(L t).im * Complex.I)) := by
            rw [add_mul, Complex.exp_add]; ring
        _ = g 0 * Complex.exp (L t) := by
            rw [Complex.norm_mul_exp_arg_mul_I, ← Complex.exp_add, Complex.re_add_im]
    · simp [hL0, hk]
  rw [hval]
  show _ = L 1
  rw [hk]
  ring

end Braid.ArnoldSanity
