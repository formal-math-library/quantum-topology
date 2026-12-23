import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.RationalForm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Group.MinimalAxioms

noncomputable section

namespace AlgebraicGroup.FormCoordExample

open CategoryTheory Polynomial TensorProduct
open AlgebraicGeometry.AffineGroupScheme

/-- The additive group `𝔾_a` on `F`-algebras, `R ↦ (R, +)`, written multiplicatively.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def ga (F : Type) [Field F] : CommAlgCat.{0} F ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Spec F[X]` corepresents `𝔾_a`: `Hom_F(F[X], R) ≃ R`, `f ↦ f(X)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def gaCorep (F : Type) [Field F] :
    (ga F ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of F F[X]) where
  homEquiv {Y} :=
    { toFun := fun f => (Multiplicative.ofAdd (f.hom X) : Multiplicative Y)
      invFun := fun y => CommAlgCat.ofHom (aeval (Multiplicative.toAdd (y : Multiplicative Y)))
      left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp))
      right_inv := fun y => by simp; rfl }
  homEquiv_comp _ _ := rfl

/-- `𝔾_a` is corepresentable.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instIsCorepresentableGa (F : Type) [Field F] :
    (ga F ⋙ forget GrpCat).IsCorepresentable :=
  (gaCorep F).isCorepresentable

/-- The universal coordinate `t ∈ O(𝔾_a)` of the chosen corepresentation.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def coord (F : Type) [Field F] : (ga F ⋙ forget GrpCat).coreprX :=
  Multiplicative.toAdd (show Multiplicative (ga F ⋙ forget GrpCat).coreprX from
    (ga F ⋙ forget GrpCat).corepresentableBy.homEquiv (𝟙 _))

/-- The map `O(𝔾_a) → Y` of a point `w ∈ 𝔾_a(Y)` sends the coordinate to `w`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem homEquiv_symm_coord (F : Type) [Field F] (Y : CommAlgCat.{0} F) (w : (ga F).obj Y) :
    ((ga F ⋙ forget GrpCat).corepresentableBy.homEquiv.symm w).hom (coord F) =
      Multiplicative.toAdd (show Multiplicative Y from w) := by
  have h := (ga F ⋙ forget GrpCat).corepresentableBy.homEquiv_comp
    ((ga F ⋙ forget GrpCat).corepresentableBy.homEquiv.symm w) (𝟙 _)
  rw [Category.id_comp, Equiv.apply_symm_apply] at h
  exact (congrArg (fun v : (ga F).obj Y => Multiplicative.toAdd (show Multiplicative Y from v))
    h).symm

/-- The scaling `x ↦ c x` of `(R, +)`, `c ≠ 0`, written multiplicatively.

See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
def scaleMulEquiv (c : ℝ) (hc : c ≠ 0) (R : CommAlgCat.{0} ℝ) :
    Multiplicative R ≃* Multiplicative R where
  toFun x := Multiplicative.ofAdd (c • Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (c⁻¹ • Multiplicative.toAdd x)
  left_inv x := by
    change Multiplicative.ofAdd (c⁻¹ • c • Multiplicative.toAdd x) = x
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rfl
  right_inv x := by
    change Multiplicative.ofAdd (c • c⁻¹ • Multiplicative.toAdd x) = x
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (c • (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (c • Multiplicative.toAdd x + c • Multiplicative.toAdd y)
    rw [smul_add]

/-- The scaling `x ↦ c x` of `𝔾_a` over `ℝ` restricted from `𝔾_a` over `ℚ`, `c ≠ 0`, an
isomorphism of group functors `𝔾_a/ℚ ∘ res ≅ 𝔾_a/ℝ`.

See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
def scaleIso (c : ℝ) (hc : c ≠ 0) :
    CommAlgCat.restrictScalarsToBase ℚ ⋙ ga ℚ ≅ ga ℝ :=
  NatIso.ofComponents
    (fun R => MulEquiv.toGrpIso (X := (CommAlgCat.restrictScalarsToBase ℚ ⋙ ga ℚ).obj R)
      (Y := (ga ℝ).obj R) (scaleMulEquiv c hc R))
    (fun {R S} f => by
      ext x
      change Multiplicative.ofAdd
          (c • f.hom (Multiplicative.toAdd (show Multiplicative R from x))) =
        Multiplicative.ofAdd (f.hom (c • Multiplicative.toAdd (show Multiplicative R from x)))
      exact congrArg Multiplicative.ofAdd (map_smul f.hom c _).symm)

/-- The `ℚ`-structure on `𝔾_a` over `ℝ` with `ℚ`-form `𝔾_a/ℚ` and comparison `x ↦ c x`.

See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
def scaledForm (c : ℝ) (hc : c ≠ 0) : RationalGroupStructure ℚ (ga ℝ) where
  form := ga ℚ
  hom := (scaleIso c hc).hom

/-- The inverse comparison of `scaledForm c` at `R` is scaling by `c⁻¹`: on additive
coordinates it sends `x` to `c⁻¹ • x`.

See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem scaledForm_inv_app (c : ℝ) (hc : c ≠ 0) (R : CommAlgCat.{0} ℝ) (x : (ga ℝ).obj R) :
    Multiplicative.toAdd (show Multiplicative R from
      ((inv (scaledForm c hc).hom).app R).hom x) =
      c⁻¹ • Multiplicative.toAdd (show Multiplicative R from x) := by
  change Multiplicative.toAdd (show Multiplicative R from
    ((inv (scaleIso c hc).hom).app R).hom x) = _
  rw [IsIso.Iso.inv_hom]
  rfl

/-- The real point `x ∈ 𝔾_a(ℝ)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def realPt (x : ℝ) : (ga ℝ ⋙ forget GrpCat).obj (CommAlgCat.of ℝ ℝ) :=
  (Multiplicative.ofAdd x : Multiplicative ℝ)

/-- At a point `w ∈ 𝔾_a(R)`, `R` an `ℝ`-algebra, the map `ℝ ⊗_ℚ O(𝔾_a/ℚ) → R` of the
`ℚ`-structure with comparison `y ↦ c y` sends `a ⊗ t` to `a · c⁻¹ w`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem formCorepresentableBy_symm_apply (c : ℝ) (hc : c ≠ 0) (R : CommAlgCat.{0} ℝ)
    (w : (ga ℝ ⋙ forget GrpCat).obj R) (a : ℝ) :
    ((formCorepresentableBy (scaledForm c hc)).homEquiv.symm w).hom (a ⊗ₜ[ℚ] coord ℚ) =
      algebraMap ℝ R a * (c⁻¹ • Multiplicative.toAdd (show Multiplicative R from w)) := by
  rw [formCorepresentableBy_homEquiv_symm]
  erw [baseChangeHomEquiv_symm_tmul]
  erw [homEquiv_symm_coord ℚ]
  erw [scaledForm_inv_app]

/-- At the point `x ∈ 𝔾_a(ℝ)`, the map `ℝ ⊗_ℚ O(𝔾_a/ℚ) → ℝ` of the `ℚ`-structure with comparison
`y ↦ c y` sends `a ⊗ t` to `a · c⁻¹ x`: the point is first carried back to `𝔾_a/ℚ(ℝ)`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem formCorepresentableBy_symm_value (c : ℝ) (hc : c ≠ 0) (x a : ℝ) :
    ((formCorepresentableBy (scaledForm c hc)).homEquiv.symm
      (realPt x)).hom
        (a ⊗ₜ[ℚ] coord ℚ) = a * (c⁻¹ * x) := by
  rw [formCorepresentableBy_symm_apply]
  rfl

/-- The standard `ℚ`-structure (comparison the identity): `a ⊗ t ↦ a x`; with `a = √2`, `x = 3`
the value is `3√2`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem formCorepresentableBy_symm_std :
    ((formCorepresentableBy (scaledForm 1 one_ne_zero)).homEquiv.symm
      (realPt 3)).hom
        (Real.sqrt 2 ⊗ₜ[ℚ] coord ℚ) = 3 * Real.sqrt 2 := by
  rw [formCorepresentableBy_symm_value]
  ring

/-- The twisted `ℚ`-structure (comparison `y ↦ 2y`) at `x = 3`: `√2 ⊗ t ↦ (3/2)√2`, not `3√2`.
Catches a reading of `formCorepresentableBy` that forgets the comparison `S.hom`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem formCorepresentableBy_symm_twisted :
    ((formCorepresentableBy (scaledForm 2 two_ne_zero)).homEquiv.symm
      (realPt 3)).hom
        (Real.sqrt 2 ⊗ₜ[ℚ] coord ℚ) = 3 / 2 * Real.sqrt 2 ∧
    3 / 2 * Real.sqrt 2 ≠ 3 * Real.sqrt 2 := by
  refine ⟨?_, ?_⟩
  · rw [formCorepresentableBy_symm_value]
    ring
  · have h : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    intro h'
    linarith

/-- Through `coordEquiv`: at the point `x = 3` of `𝔾_a(ℝ)`, the function
`coordEquiv⁻¹(√2 ⊗ t) ∈ O(𝔾_a/ℝ)` takes the value `(3/2)√2` for the twisted structure.
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem coordEquiv_symm_value :
    ((ga ℝ ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
      (realPt 3)).hom
        ((coordEquiv (scaledForm 2 two_ne_zero)).symm (Real.sqrt 2 ⊗ₜ[ℚ] coord ℚ)) =
      3 / 2 * Real.sqrt 2 := by
  rw [homEquiv_symm_eq_comp_coordEquiv (scaledForm 2 two_ne_zero), AlgEquiv.apply_symm_apply,
    formCorepresentableBy_symm_value]
  ring

/-- Through `coordEquiv`: the function `coordEquiv⁻¹(1 ⊗ t)` is `2⁻¹` times the coordinate of
`𝔾_a/ℝ`, read at every real point.
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem coordEquiv_symm_one_tmul (x : ℝ) :
    ((ga ℝ ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
      (realPt x)).hom
        ((coordEquiv (scaledForm 2 two_ne_zero)).symm ((1 : ℝ) ⊗ₜ[ℚ] coord ℚ)) =
      2⁻¹ * ((ga ℝ ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
        (realPt x)).hom (coord ℝ) := by
  rw [homEquiv_symm_eq_comp_coordEquiv (scaledForm 2 two_ne_zero), AlgEquiv.apply_symm_apply,
    formCorepresentableBy_symm_value, homEquiv_symm_coord]
  change 1 * (2⁻¹ * x) = 2⁻¹ * x
  ring

/-- `𝔾_a` over a field is an algebraic group: `O(𝔾_a) ≅ F[X]` is of finite type.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem isAlgebraicGroup_ga (F : Type) [Field F] : IsAlgebraicGroup (ga F) := by
  have e := (gaCorep F).isoCoreprX
  refine Algebra.FiniteType.of_surjective e.hom.hom fun y => ⟨e.inv.hom y, ?_⟩
  change (e.inv ≫ e.hom).hom y = y
  rw [e.inv_hom_id]
  rfl

/-- `isAlgebraicGroup_form` at the twisted `ℚ`-structure on `𝔾_a/ℝ`: its `ℚ`-form is algebraic.
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem isAlgebraicGroup_scaledForm : IsAlgebraicGroup (scaledForm 2 two_ne_zero).form :=
  isAlgebraicGroup_form (scaledForm 2 two_ne_zero) (isAlgebraicGroup_ga ℝ)

/-- `isCorepresentable_of_rationalGroupStructure` at the twisted `ℚ`-structure on `𝔾_a/ℝ`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem isCorepresentable_scaledForm : (ga ℝ ⋙ forget GrpCat).IsCorepresentable :=
  isCorepresentable_of_rationalGroupStructure (scaledForm 2 two_ne_zero)

/-- The counit of `𝔾_a/ℚ` sends the coordinate to `0`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem counit_coord : counit (ga ℚ) (coord ℚ) = 0 := by
  unfold counit
  rw [homEquiv_symm_coord]
  rfl

/-- `counit_eq_baseChangePoint` at the twisted `ℚ`-structure: the counit of `𝔾_a/ℝ` kills
`coordEquiv⁻¹(√2 ⊗ t)`, the base change `√2 · ε₀(t) = 0`.
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem counit_coordEquiv_symm :
    counit (ga ℝ) ((coordEquiv (scaledForm 2 two_ne_zero)).symm (Real.sqrt 2 ⊗ₜ[ℚ] coord ℚ)) =
      0 := by
  rw [counit_eq_baseChangePoint (scaledForm 2 two_ne_zero), AlgEquiv.apply_symm_apply]
  erw [baseChangePoint_tmul]
  erw [counit_coord]
  simp

/-- `baseChangePoint` of `X ↦ 3` sends `√2 ⊗ X²` to `9√2`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (extending a `k`-point of `A` to a
`K`-point of `K ⊗_k A`).
Catalogue: nt-def-adjoint-representation. -/
theorem baseChangePoint_value :
    baseChangePoint (K := ℝ) (aeval (3 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ) (Real.sqrt 2 ⊗ₜ[ℚ] (X ^ 2 : ℚ[X])) =
      9 * Real.sqrt 2 := by
  rw [baseChangePoint_tmul]
  norm_num
  ring

/-- The `ℚ`-point `X ↦ 0` of `ℚ[X]`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
abbrev ev0 : ℚ[X] →ₐ[ℚ] ℚ := aeval (0 : ℚ)

/-- `p ↦ p'(0)`, a `ℚ`-linear form on `ℚ[X]`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
abbrev derivZero : ℚ[X] →ₗ[ℚ] ℚ := leval 0 ∘ₗ derivative

/-- `p ↦ p'(0)` is a point derivation at `X ↦ 0`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem derivZero_mem : derivZero ∈ pointDer ev0 ℚ := by
  intro f g
  simp only [LinearMap.coe_comp, Function.comp_apply, derivative_mul, leval_apply, eval_add,
    eval_mul, coe_aeval_eq_eval, smul_eq_mul]
  ring

/-- `derValBaseChange (√2 ⊗ d₀)` at `X² + 5X` is `5√2` (`d₀ p = p'(0)`).
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (base change of derivations at a
rational point).
Catalogue: nt-def-adjoint-representation. -/
theorem derValBaseChange_value :
    derValBaseChange ℝ ev0 (Real.sqrt 2 ⊗ₜ[ℚ] ⟨derivZero, derivZero_mem⟩) (X ^ 2 + 5 * X) =
      5 * Real.sqrt 2 := by
  rw [derValBaseChange_tmul]
  norm_num
  ring

/-- `derBaseChangeEquiv (√2 ⊗ d₀)`, a derivation of `ℝ ⊗_ℚ ℚ[X]`, at `3 ⊗ (X² + 5X)` is `15√2`;
at `1 ⊗ X²` it is `0` (a derivation at `X ↦ 0`, not at another point).
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (base change of derivations at a
rational point).
Catalogue: nt-def-adjoint-representation. -/
theorem derBaseChangeEquiv_value :
    (derBaseChangeEquiv ℝ ev0 (Real.sqrt 2 ⊗ₜ[ℚ] ⟨derivZero, derivZero_mem⟩)).1
        ((3 : ℝ) ⊗ₜ[ℚ] (X ^ 2 + 5 * X : ℚ[X])) = 15 * Real.sqrt 2 ∧
      (derBaseChangeEquiv ℝ ev0 (Real.sqrt 2 ⊗ₜ[ℚ] ⟨derivZero, derivZero_mem⟩)).1
        ((1 : ℝ) ⊗ₜ[ℚ] (X ^ 2 : ℚ[X])) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [derBaseChangeEquiv_tmul_tmul]
    norm_num
    ring
  · rw [derBaseChangeEquiv_tmul_tmul]
    norm_num

/-- The point `1 + ε` of `Lie(𝔾_a/ℚ) ⊆ 𝔾_a(ℚ[ε])` (written additively: `ε`).

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def stdPt : lieAlgebra (ga ℚ) :=
  ⟨Multiplicative.ofAdd (DualNumber.eps : DualNumber ℚ), by
    refine MonoidHom.mem_ker.mpr ?_
    change Multiplicative.ofAdd ((TrivSqZeroExt.fstHom ℚ ℚ ℚ) (DualNumber.eps : DualNumber ℚ)) = 1
    simp⟩

/-- The tangent vector of `1 + ε` at the coordinate is `1`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem tangentDeriv_stdPt : tangentDeriv (ga ℚ) stdPt (coord ℚ) = 1 := by
  rw [LieBracket.tangentDeriv_apply, homEquiv_symm_coord]
  exact DualNumber.snd_eps

/-- `lieBaseChangeEquiv (√2 ⊗ (1 + ε))` for the twisted `ℚ`-structure (comparison `y ↦ 2y`) has
tangent `2√2` at the coordinate of `𝔾_a/ℝ`: it is the point `1 + 2√2 ε`. A reading of `g ≃ K ⊗k
g(k)` that forgets the comparison gives `√2`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (the Lie algebra of a group with a
`k`-form is the base change of the Lie algebra of the form).
Catalogue: nt-def-adjoint-representation. -/
theorem lieBaseChangeEquiv_value :
    LieBracket.tangentLinear (ga ℝ) (lieBaseChangeEquiv (scaledForm 2 two_ne_zero)
      (isAlgebraicGroup_ga ℝ) (Real.sqrt 2 ⊗ₜ[ℚ] LieBracket.toVec stdPt)) (coord ℝ) =
        2 * Real.sqrt 2 := by
  have h1 := tangentLinear_lieBaseChangeEquiv_tmul (scaledForm 2 two_ne_zero)
    (isAlgebraicGroup_ga ℝ) (Real.sqrt 2) (LieBracket.toVec stdPt) 1 (coord ℚ)
  have ht : LieBracket.tangentLinear (scaledForm 2 two_ne_zero).form (LieBracket.toVec stdPt)
      (coord ℚ) = 1 :=
    tangentDeriv_stdPt
  rw [ht, map_one, mul_one, one_mul] at h1
  have h2 (p : LieBracket.LieVec (ga ℝ)) : LieBracket.tangentLinear (ga ℝ) p
      ((coordEquiv (scaledForm 2 two_ne_zero)).symm ((1 : ℝ) ⊗ₜ[ℚ] coord ℚ)) =
      2⁻¹ * LieBracket.tangentLinear (ga ℝ) p (coord ℝ) := by
    change TrivSqZeroExt.snd (((ga ℝ ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
      (show (ga ℝ ⋙ forget GrpCat).obj (CommAlgCat.of ℝ (DualNumber ℝ)) from
        (LieBracket.ofVec p).1)).hom _) = (2⁻¹ : ℝ) * TrivSqZeroExt.snd
        (((ga ℝ ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
          (show (ga ℝ ⋙ forget GrpCat).obj (CommAlgCat.of ℝ (DualNumber ℝ)) from
            (LieBracket.ofVec p).1)).hom (coord ℝ))
    rw [homEquiv_symm_eq_comp_coordEquiv (scaledForm 2 two_ne_zero), AlgEquiv.apply_symm_apply,
      formCorepresentableBy_symm_apply, homEquiv_symm_coord, map_one, one_mul,
      TrivSqZeroExt.snd_smul, smul_eq_mul]
  rw [h2] at h1
  linarith

/-- `lieBaseChangeEquiv_one_tmul` at the twisted `ℚ`-structure: `1 ⊗ (1 + ε)` goes to the image of
`1 + ε` under `𝔾_a/ℚ(ℚ[ε]) → 𝔾_a/ℚ(ℝ[ε]) ≅ 𝔾_a/ℝ(ℝ[ε])`, the point `1 + 2ε` (written additively:
`2ε`). Catches a map `g(k) → g` that forgets the comparison (it would give `ε`).
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (the identification `g ≃ K ⊗_k g(k)`
for a group with a `k`-form).
Catalogue: nt-def-adjoint-representation. -/
theorem lieBaseChangeEquiv_one_tmul_value :
    Multiplicative.toAdd (α := DualNumber ℝ)
      (LieBracket.ofVec (lieBaseChangeEquiv (scaledForm 2 two_ne_zero) (isAlgebraicGroup_ga ℝ)
        ((1 : ℝ) ⊗ₜ[ℚ] LieBracket.toVec stdPt))).1 =
      (2 : ℝ) • (DualNumber.eps : DualNumber ℝ) := by
  erw [lieBaseChangeEquiv_one_tmul (scaledForm 2 two_ne_zero) (isAlgebraicGroup_ga ℝ) stdPt]
  change (2 : ℝ) • (show DualNumber ℝ from
    (LieBracket.dualNumberToBase (K := ℝ) ℚ).hom (DualNumber.eps : DualNumber ℚ)) = _
  simp [LieBracket.dualNumberToBase]

/-- `rationalFormStatement` at `ℚ ⊆ ℝ`: every `ℚ`-group over `ℝ` that is algebraic has its Lie
algebra the base change of the Lie algebra of its `ℚ`-form, naturally, `Ad`-stably.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (compatibility of the Lie algebra and
the adjoint representation with a rational form).
Catalogue: nt-def-adjoint-representation. -/
theorem rationalFormStatement_rat_real :
    LieBracket.RationalFormStatement.{0} (K := ℝ) ℚ :=
  rationalFormStatement (k := ℚ) (K := ℝ)

/-- The Heisenberg group on `R³`: `(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (a linear algebraic group).
Catalogue: nt-def-adjoint-representation. -/
def Heis (R : Type) : Type := R × R × R

/-- The law of `Heis R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instMulHeis (R : Type) [CommRing R] : Mul (Heis R) :=
  ⟨fun x y => ((x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1) : R × R × R)⟩

/-- The unit `(0, 0, 0)` of `Heis R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instOneHeis (R : Type) [CommRing R] : One (Heis R) := ⟨((0, 0, 0) : R × R × R)⟩

/-- The inverse `(a, b, c)⁻¹ = (-a, -b, -c + a b)` in `Heis R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instInvHeis (R : Type) [CommRing R] : Inv (Heis R) :=
  ⟨fun x => ((-x.1, -x.2.1, -x.2.2 + x.1 * x.2.1) : R × R × R)⟩

/-- The product of `Heis R`, unfolded.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem heis_mul_def {R : Type} [CommRing R] (x y : Heis R) :
    x * y = ((x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1) : R × R × R) := rfl

/-- The inverse of `Heis R`, unfolded.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem heis_inv_def {R : Type} [CommRing R] (x : Heis R) :
    x⁻¹ = ((-x.1, -x.2.1, -x.2.2 + x.1 * x.2.1) : R × R × R) := rfl

/-- `Heis R` is a group.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instGroupHeis (R : Type) [CommRing R] : Group (Heis R) :=
  Group.ofLeftAxioms
    (fun x y z => Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) (by
      change x.2.2 + y.2.2 + x.1 * y.2.1 + z.2.2 + (x.1 + y.1) * z.2.1 =
        x.2.2 + (y.2.2 + z.2.2 + y.1 * z.2.1) + x.1 * (y.2.1 + z.2.1)
      ring)))
    (fun x => Prod.ext (zero_add _) (Prod.ext (zero_add _) (by
      change 0 + x.2.2 + 0 * x.2.1 = x.2.2
      ring)))
    (fun x => Prod.ext (neg_add_cancel _) (Prod.ext (neg_add_cancel _) (by
      change -x.2.2 + x.1 * x.2.1 + x.2.2 + -x.1 * x.2.1 = 0
      ring)))

/-- The Heisenberg group functor on `F`-algebras, `R ↦ Heis R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def heis (F : Type) [Field F] : CommAlgCat.{0} F ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Heis R)
  map φ := GrpCat.ofHom
    { toFun := fun x => ((φ.hom x.1, φ.hom x.2.1, φ.hom x.2.2) : _ × _ × _)
      map_one' := Prod.ext (map_zero _) (Prod.ext (map_zero _) (map_zero _))
      map_mul' := fun x y => Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (by
        change φ.hom (x.2.2 + y.2.2 + x.1 * y.2.1) =
          φ.hom x.2.2 + φ.hom y.2.2 + φ.hom x.1 * φ.hom y.2.1
        simp)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Spec F[x, y, z]` corepresents the Heisenberg group: `f ↦ (f x, f y, f z)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def heisCorep (F : Type) [Field F] :
    (heis F ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of F (MvPolynomial (Fin 3) F)) where
  homEquiv {Y} :=
    { toFun := fun f => (show Heis Y from
        (f.hom (MvPolynomial.X 0), f.hom (MvPolynomial.X 1), f.hom (MvPolynomial.X 2)))
      invFun := fun y => CommAlgCat.ofHom (MvPolynomial.aeval
        ![(show Heis Y from y).1, (show Heis Y from y).2.1, (show Heis Y from y).2.2])
      left_inv := fun f => CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => by
        fin_cases i <;> simp)
      right_inv := fun y => by
        change ((MvPolynomial.aeval _ (MvPolynomial.X 0), MvPolynomial.aeval _ (MvPolynomial.X 1),
          MvPolynomial.aeval _ (MvPolynomial.X 2)) : Y × Y × Y) = (show Heis Y from y)
        simp
        rfl }
  homEquiv_comp _ _ := rfl

/-- The Heisenberg group is corepresentable.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
instance instIsCorepresentableHeis (F : Type) [Field F] :
    (heis F ⋙ forget GrpCat).IsCorepresentable :=
  (heisCorep F).isCorepresentable

/-- The Heisenberg group is an algebraic group: `O ≅ F[x, y, z]` is of finite type.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem isAlgebraicGroup_heis (F : Type) [Field F] : IsAlgebraicGroup (heis F) := by
  have e := (heisCorep F).isoCoreprX
  refine Algebra.FiniteType.of_surjective e.hom.hom fun y => ⟨e.inv.hom y, ?_⟩
  change (e.inv ≫ e.hom).hom y = y
  rw [e.inv_hom_id]
  rfl

/-- The Heisenberg group over `ℚ`, restricted to `ℝ`-algebras, is the Heisenberg group over `ℝ`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def heisFormIso : CommAlgCat.restrictScalarsToBase ℚ ⋙ heis ℚ ≅ heis ℝ :=
  Iso.refl _

/-- The standard `ℚ`-structure on the Heisenberg group over `ℝ`: `ℚ`-form the Heisenberg group over
`ℚ`, comparison the identity.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def heisForm : RationalGroupStructure ℚ (heis ℝ) where
  form := heis ℚ
  hom := heisFormIso.hom

/-- The rational point `g₀ = (1, 0, 0)` of the Heisenberg group over `ℚ`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def g0H : heisForm.form.obj (CommAlgCat.of ℚ ℚ) := show Heis ℚ from (1, 0, 0)

/-- The point `x₀ = (0, ε, 0)` of `Lie` of the Heisenberg group over `ℚ`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def x0H : lieAlgebra heisForm.form :=
  ⟨show Heis (DualNumber ℚ) from (0, DualNumber.eps, 0), by
    refine MonoidHom.mem_ker.mpr ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact map_zero _
    · change TrivSqZeroExt.fst (DualNumber.eps : DualNumber ℚ) = 0
      simp
    · exact map_zero _⟩

/-- The point `(0, ε, ε)` of the Heisenberg group over `ℝ[ε]`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def epsEpsH : (heis ℝ).obj (CommAlgCat.of ℝ (DualNumber ℝ)) :=
  show Heis (DualNumber ℝ) from (0, DualNumber.eps, DualNumber.eps)

/-- `adjoint_lieBaseChangeEquiv_one_tmul` on the Heisenberg group over `ℝ`: `Ad` of the rational
point `(1, 0, 0)` sends `1 ⊗ (0, ε, 0) ∈ ℝ ⊗ g(ℚ)` to the point `(0, ε, ε)`, again in `g(ℚ)`.
Non-commutative: `Ad` moves the vector. Catches an `Ad` taken without conjugation.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (`Ad` of a rational point preserves
the rational Lie algebra `g(k)`).
Catalogue: nt-def-adjoint-representation. -/
theorem adjoint_heis_value :
    (adjoint (heis ℝ)
      (((heisForm.form.map (CommAlgCat.ofHom (Algebra.ofId ℚ (CommAlgCat.carrier
        ((CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ))))) ≫
          heisForm.hom.app (CommAlgCat.of ℝ ℝ)).hom g0H))
      (LieBracket.ofVec (lieBaseChangeEquiv heisForm (isAlgebraicGroup_heis ℝ)
        ((1 : ℝ) ⊗ₜ[ℚ] LieBracket.toVec x0H)))).1 = epsEpsH := by
  rw [adjoint_lieBaseChangeEquiv_one_tmul, lieBaseChangeEquiv_one_tmul]
  change (heisForm.form.map (LieBracket.dualNumberToBase (K := ℝ) ℚ)).hom
    (adjoint heisForm.form g0H x0H).1 = epsEpsH
  rw [adjoint_val_eq_conj]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (LieBracket.dualNumberToBase (K := ℝ) ℚ).hom (algebraMap ℚ (DualNumber ℚ) 1 + 0 +
      -algebraMap ℚ (DualNumber ℚ) 1) = 0
    simp
  · change (LieBracket.dualNumberToBase (K := ℝ) ℚ).hom (algebraMap ℚ (DualNumber ℚ) 0 +
      DualNumber.eps + -algebraMap ℚ (DualNumber ℚ) 0) = DualNumber.eps
    simp [LieBracket.dualNumberToBase]
    rfl
  · change (LieBracket.dualNumberToBase (K := ℝ) ℚ).hom
      (algebraMap ℚ (DualNumber ℚ) 0 + 0 + algebraMap ℚ (DualNumber ℚ) 1 * DualNumber.eps +
        (-algebraMap ℚ (DualNumber ℚ) 0 + algebraMap ℚ (DualNumber ℚ) 1 *
          algebraMap ℚ (DualNumber ℚ) 0) +
        (algebraMap ℚ (DualNumber ℚ) 1 + 0) * -algebraMap ℚ (DualNumber ℚ) 0) = DualNumber.eps
    simp [LieBracket.dualNumberToBase]
    rfl
