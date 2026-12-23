import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.GeneralLinear
import Canon.Models.GeneralLinearCorep
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Group.MinimalAxioms

noncomputable section

namespace AlgebraicGroup.GLRationalFormExample

open CategoryTheory TensorProduct
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.LieBracket

/-- `GL_ℚ(ℚ)` is corepresentable: the library's `GL_{ℚ¹}` carried along `glMapIso` of
`ℚ¹ ≃ ℚ`.

See more: getz-hahn, Example 2.5 (`GL_V` affine for `V` finite free).
Catalogue: nt-def-adjoint-representation. -/
instance instIsCorepresentableGLRat :
    (Module.generalLinearGroupFunctor ℚ ℚ ⋙ forget GrpCat).IsCorepresentable :=
  corepresentable_of_natIso _
    (Functor.isoWhiskerRight (glMapIso (LinearEquiv.funUnique (Fin 1) ℚ ℚ)) (forget GrpCat))

/-- The scaling by a nonzero real `a` on `ℝ ⊗_ℝ (ℝ ⊗_ℚ ℚ)`, a point of `GL` over `ℝ`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def scaleGL (a : ℝ) (ha : a ≠ 0) :
    (Module.generalLinearGroupFunctor ℝ (ℝ ⊗[ℚ] ℚ)).obj (CommAlgCat.of ℝ ℝ) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.smulOfNeZero ℝ _ a ha)

/-- The scaling by `√2` on `GL(ℝ ⊗_ℚ ℚ)` over `ℝ` is not a `ℚ`-rational point for the `ℚ`-form
`GL_ℚ(ℚ)`: a rational point acts on `1 ⊗ (1 ⊗ 1)` by a rational number. A reading of the
`k`-structure that let every `K`-point be rational fails here.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem scaleGL_sqrt_two_not_rational :
    scaleGL (Real.sqrt 2) (by positivity) ∉
      (glRationalStructure ℚ (K := ℝ) ℚ).rationalPoints := by
  rw [glRationalStructure_mem_rationalPoints_iff]
  rintro ⟨F₀, h⟩
  have h1 := congrArg (fun x : ℝ ⊗[ℝ] (ℝ ⊗[ℚ] ℚ) =>
    TensorProduct.rid ℚ ℝ (TensorProduct.lid ℝ (ℝ ⊗[ℚ] ℚ) x)) (h 1)
  change TensorProduct.rid ℚ ℝ (TensorProduct.lid ℝ (ℝ ⊗[ℚ] ℚ)
    (Real.sqrt 2 • ((1 : ℝ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] (1 : ℚ))))) = _ at h1
  simp only [TensorProduct.lid_tmul, one_smul, smul_tmul', smul_eq_mul, mul_one,
    TensorProduct.rid_tmul, Rat.smul_def] at h1
  exact irrational_sqrt_two ⟨F₀ 1, h1.symm⟩

/-- The scaling by `2` on `GL(ℝ ⊗_ℚ ℚ)` over `ℝ` is a `ℚ`-rational point: the base change of the
scaling by `2` on `ℚ`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem scaleGL_two_rational :
    scaleGL 2 two_ne_zero ∈ (glRationalStructure ℚ (K := ℝ) ℚ).rationalPoints := by
  rw [glRationalStructure_mem_rationalPoints_iff]
  refine ⟨LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero, fun v => ?_⟩
  change (2 : ℝ) • ((1 : ℝ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] v)) =
    (1 : ℝ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] ((2 : ℚ) • v))
  rw [two_smul, two_smul, tmul_add, tmul_add]

/-- The `ℚ`-form `ℚ` of the `ℝ`-line, `ℝ ⊗_ℚ ℚ ≃ ℝ`, `a ⊗ q ↦ q a`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def lineForm : ℝ ⊗[ℚ] ℚ ≃ₗ[ℝ] ℝ :=
  TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ

/-- The scaling by a nonzero real `a` on `ℝ ⊗_ℝ ℝ`, a point of `GL(ℝ)` over `ℝ`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def scaleLine (a : ℝ) (ha : a ≠ 0) :
    (Module.generalLinearGroupFunctor ℝ ℝ).obj (CommAlgCat.of ℝ ℝ) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.smulOfNeZero ℝ _ a ha)

/-- On `GL(ℝ)` over `ℝ`, with the `ℚ`-structure `GL_ℚ(ℚ)` carried along `ℝ ⊗_ℚ ℚ ≃ ℝ`, the
scaling by `√2` is not `ℚ`-rational.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem scaleLine_sqrt_two_not_rational :
    scaleLine (Real.sqrt 2) (by positivity) ∉
      (glRationalStructureOfEquiv ℚ lineForm).rationalPoints := by
  rw [glRationalStructureOfEquiv_mem_rationalPoints_iff]
  rintro ⟨F₀, h⟩
  have h1 := congrArg (TensorProduct.lid ℝ ℝ) (h 1)
  change TensorProduct.lid ℝ ℝ (Real.sqrt 2 • ((1 : ℝ) ⊗ₜ[ℝ] lineForm ((1 : ℝ) ⊗ₜ[ℚ] (1 : ℚ)))) =
    _ at h1
  simp only [lineForm, AlgebraTensorModule.rid_tmul, map_smul, TensorProduct.lid_tmul,
    smul_eq_mul, mul_one, one_mul, Rat.smul_def, Rat.cast_one] at h1
  exact irrational_sqrt_two ⟨F₀ 1, h1.symm⟩

/-- On `GL(ℝ)` over `ℝ`, with the carried `ℚ`-structure, the scaling by `2` is `ℚ`-rational.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem scaleLine_two_rational :
    scaleLine 2 two_ne_zero ∈ (glRationalStructureOfEquiv ℚ lineForm).rationalPoints := by
  rw [glRationalStructureOfEquiv_mem_rationalPoints_iff]
  refine ⟨LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero, fun v => ?_⟩
  change (2 : ℝ) • ((1 : ℝ) ⊗ₜ[ℝ] lineForm ((1 : ℝ) ⊗ₜ[ℚ] v)) =
    (1 : ℝ) ⊗ₜ[ℝ] lineForm ((1 : ℝ) ⊗ₜ[ℚ] ((2 : ℚ) • v))
  rw [two_smul, two_smul, tmul_add, map_add, tmul_add]

/-- The swap of coordinates on `ℚ²`, a `ℚ`-point of `GL_ℚ(ℚ²)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def swapQ : (Module.generalLinearGroupFunctor ℚ (ℚ × ℚ)).obj (CommAlgCat.of ℚ ℚ) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    ((LinearEquiv.prodComm ℚ ℚ ℚ).baseChange ℚ ℚ (ℚ × ℚ) (ℚ × ℚ))

/-- The `ℚ`-rational point of `GL(ℝ ⊗_ℚ ℚ²)` over `ℝ` given by the swap of `ℚ²` (through
`GL_ℚ(ℚ²)(ℚ) → GL_ℚ(ℚ²)(ℝ)` and the comparison `glFormEquiv`) sends `1 ⊗ (1 ⊗ e₁)` to
`1 ⊗ (1 ⊗ e₂)`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glFormEquiv_swapQ :
    Units.val (α := Module.End ℝ (ℝ ⊗[ℝ] (ℝ ⊗[ℚ] (ℚ × ℚ))))
      (glFormEquiv ℚ (ℚ × ℚ) (CommAlgCat.of ℝ ℝ)
        (((Module.generalLinearGroupFunctor ℚ (ℚ × ℚ)).map (CommAlgCat.ofHom (Algebra.ofId ℚ
          (CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase ℚ).obj
            (CommAlgCat.of ℝ ℝ)))))).hom swapQ))
      ((1 : ℝ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ))) =
    (1 : ℝ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)) := by
  rw [glFormEquiv_map_apply]
  simp [swapQ]

/-- The diagonal automorphism `diag(2, 3)` of `ℝ ⊗_ℝ ℝ²`, a point of `GL(ℝ²)` over `ℝ`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def diagGL : (Module.generalLinearGroupFunctor ℝ (ℝ × ℝ)).obj (CommAlgCat.of ℝ ℝ) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    ((LinearEquiv.prodCongr (LinearEquiv.smulOfNeZero ℝ ℝ 2 two_ne_zero)
      (LinearEquiv.smulOfNeZero ℝ ℝ 3 three_ne_zero)).baseChange ℝ ℝ (ℝ × ℝ) (ℝ × ℝ))

/-- `GL(ℝ²) ≅ GL(ℝ²)` by the swap `e` sends `diag(2, 3)` to `diag(3, 2)`: on `1 ⊗ e₁` the
image acts by `3`, not by `2` (conjugation, not the matrix carried over unchanged).
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glMapIso_diagGL :
    Units.val (α := Module.End ℝ (ℝ ⊗[ℝ] (ℝ × ℝ)))
      (((glMapIso (LinearEquiv.prodComm ℝ ℝ ℝ)).hom.app (CommAlgCat.of ℝ ℝ)).hom diagGL)
      ((1 : ℝ) ⊗ₜ[ℝ] ((1, 0) : ℝ × ℝ)) = (3 : ℝ) • ((1 : ℝ) ⊗ₜ[ℝ] ((1, 0) : ℝ × ℝ)) := by
  change (LinearEquiv.baseChange ℝ ℝ _ _ (LinearEquiv.prodComm ℝ ℝ ℝ))
      (Units.val (α := Module.End ℝ (ℝ ⊗[ℝ] (ℝ × ℝ))) diagGL
        ((LinearEquiv.baseChange ℝ ℝ _ _ (LinearEquiv.prodComm ℝ ℝ ℝ)).symm
          ((1 : ℝ) ⊗ₜ[ℝ] ((1, 0) : ℝ × ℝ)))) = _
  simp [diagGL, smul_tmul']
  rw [show ((3 : ℝ), (0 : ℝ)) = (3 : ℝ) • ((1 : ℝ), (0 : ℝ)) by simp, ← smul_tmul, smul_eq_mul,
    mul_one]

/-- The scaling by `i` on `ℂ ⊗_ℚ ℚ`, a point of `GL(ℚ)` over `ℂ`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def scaleI : LinearMap.GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.smulOfNeZero ℂ _ Complex.I Complex.I_ne_zero)

/-- The naturality of `glBaseChangeEquiv` at complex conjugation `ℂ → ℂ` over `ℝ` (`k = ℚ`,
`K = ℝ`, `V₀ = ℚ`) and the scaling by `i`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glBaseChangeEquiv_conj :
    (glBaseChangeEquiv ℚ (K := ℝ) ℚ ℂ
        (Units.map (Module.End.baseChangeAlgHom (Complex.conjAe.toAlgHom.restrictScalars ℚ))
          scaleI) : Module.End ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] ℚ))) =
      Module.End.baseChangeAlgHom Complex.conjAe.toAlgHom
        (glBaseChangeEquiv ℚ (K := ℝ) ℚ ℂ scaleI : Module.End ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] ℚ))) :=
  glBaseChangeEquiv_baseChange ℚ ℚ Complex.conjAe.toAlgHom scaleI

/-- The scaling by `i` on `ℂ ⊗_ℝ ℝ²`, a point of `GL(ℝ²)` over `ℂ`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def scaleIPlane : (Module.generalLinearGroupFunctor ℝ (ℝ × ℝ)).obj (CommAlgCat.of ℝ ℂ) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.smulOfNeZero ℂ (ℂ ⊗[ℝ] (ℝ × ℝ)) Complex.I Complex.I_ne_zero)

/-- The naturality of `glMapApp` for the swap of `ℝ²` at complex conjugation `ℂ → ℂ` over `ℝ`
and the scaling by `i`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glMapApp_conj :
    glMapApp (LinearEquiv.prodComm ℝ ℝ ℝ) (CommAlgCat.of ℝ ℂ)
        (((Module.generalLinearGroupFunctor ℝ (ℝ × ℝ)).map
          (CommAlgCat.ofHom Complex.conjAe.toAlgHom)).hom scaleIPlane) =
      ((Module.generalLinearGroupFunctor ℝ (ℝ × ℝ)).map
          (CommAlgCat.ofHom Complex.conjAe.toAlgHom)).hom
        (glMapApp (LinearEquiv.prodComm ℝ ℝ ℝ) (CommAlgCat.of ℝ ℂ) scaleIPlane) :=
  glMapApp_naturality _ _ scaleIPlane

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

/-- `GL_ℚ(g(ℚ))`, `g(ℚ)` the Lie algebra of the Heisenberg group over `ℚ`, is corepresentable:
`g(ℚ)` is finite-dimensional (the dual of the cotangent space at the unit of the finite-type
`O(G₀)`), so `g(ℚ) ≅ ℚⁿ` and the library's `GL_{ℚⁿ}` is carried along `glMapIso`.

See more: getz-hahn, Example 2.5 (`GL_V` affine for `V` finite free).
Catalogue: nt-def-adjoint-representation. -/
instance instIsCorepresentableGLLieHeis :
    (Module.generalLinearGroupFunctor ℚ (LieVec heisForm.form) ⋙
      forget GrpCat).IsCorepresentable := by
  have hA : Algebra.FiniteType ℚ (heisForm.form ⋙ forget GrpCat).coreprX :=
    isAlgebraicGroup_heis ℚ
  have h1 := finite_cotangent (counit heisForm.form)
  have h2 : Module.Finite ℚ (pointDer (counit heisForm.form) ℚ) :=
    Module.Finite.equiv (pointDerEquivCotangentDual (counit heisForm.form) ℚ).symm
  have h3 : Module.Finite ℚ (LieVec heisForm.form) :=
    Module.Finite.equiv (lieVecEquivPointDer heisForm.form).symm
  exact corepresentable_of_natIso _ (Functor.isoWhiskerRight
    (glMapIso (Module.finBasis ℚ (LieVec heisForm.form)).equivFun.symm) (forget GrpCat))

/-- `adjointRep_mem_rationalPoints` on the Heisenberg group over `ℝ` with its `ℚ`-form: `Ad` of the
rational point `(1, 0, 0)` (which moves `g`: it is not central) is a `ℚ`-rational point of `GL(g)`
for the `ℚ`-structure `GL(g(ℚ))`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRep_heis_rational :
    ((adjointRep (isAlgebraicGroup_heis ℝ)).app (CommAlgCat.of ℝ ℝ)).hom
        ((heisForm.form.map (CommAlgCat.ofHom (Algebra.ofId ℚ (CommAlgCat.carrier
          ((CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ))))) ≫
          heisForm.hom.app (CommAlgCat.of ℝ ℝ)).hom g0H) ∈
      (glLieRationalStructure ℚ heisForm (isAlgebraicGroup_heis ℝ)).rationalPoints :=
  adjointRep_mem_rationalPoints ℚ heisForm (isAlgebraicGroup_heis ℝ) g0H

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

/-- The scaling by a nonzero real `a` on `ℝ ⊗_ℝ g`, `g` the Lie algebra of the Heisenberg group
over `ℝ`, a point of `GL(g)` over `ℝ`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def scaleLie (a : ℝ) (ha : a ≠ 0) :
    (Module.generalLinearGroupFunctor ℝ (LieVec (heis ℝ))).obj (CommAlgCat.of ℝ ℝ) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.smulOfNeZero ℝ _ a ha)

/-- On `GL(g)` over `ℝ`, `g` the Lie algebra of the Heisenberg group, the scaling by `√2` is not
`ℚ`-rational for the `ℚ`-structure `GL(g(ℚ))`: read through `g ≃ ℝ ⊗_ℚ g(ℚ)` and a `ℚ`-linear
form `φ` with `φ(x₀) ≠ 0`, a rational point gives `√2 φ(x₀) ∈ ℚ`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem scaleLie_sqrt_two_not_rational :
    scaleLie (Real.sqrt 2) (by positivity) ∉
      (glLieRationalStructure ℚ heisForm (isAlgebraicGroup_heis ℝ)).rationalPoints := by
  rw [glLieRationalStructure, glRationalStructureOfEquiv_mem_rationalPoints_iff]
  rintro ⟨F₀, h⟩
  have hv : toVec x0H ≠ 0 := by
    intro h0
    have h1 := congrArg (fun y : LieVec heisForm.form =>
      (show Heis (DualNumber ℚ) from (ofVec y).1).2.1) h0
    have h2 := congrArg TrivSqZeroExt.snd h1
    change TrivSqZeroExt.snd (DualNumber.eps : DualNumber ℚ) = TrivSqZeroExt.snd (0 : DualNumber ℚ)
      at h2
    simp at h2
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hv
  set e := lieBaseChangeEquiv heisForm (isAlgebraicGroup_heis ℝ)
  let Ψ : ℝ ⊗[ℝ] LieVec (heis ℝ) → ℝ := fun x =>
    TensorProduct.rid ℚ ℝ (φ.lTensor ℝ (e.symm (TensorProduct.lid ℝ (LieVec (heis ℝ)) x)))
  have h1 := congrArg Ψ (h (toVec x0H))
  change Ψ (Real.sqrt 2 • ((1 : ℝ) ⊗ₜ[ℝ] e ((1 : ℝ) ⊗ₜ[ℚ] toVec x0H))) = _ at h1
  simp only [Ψ, map_smul, TensorProduct.lid_tmul, one_smul, LinearEquiv.symm_apply_apply,
    smul_tmul', smul_eq_mul, mul_one, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    Rat.smul_def] at h1
  refine irrational_sqrt_two ⟨φ (F₀ (toVec x0H)) / φ (toVec x0H), ?_⟩
  rw [Rat.cast_div, ← h1, mul_div_cancel_left₀ _ (Rat.cast_ne_zero.mpr hφ)]

end AlgebraicGroup.GLRationalFormExample
