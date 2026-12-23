import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.GeneralLinear
import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.Pi

universe u

open CategoryTheory MonoidalCategory TensorProduct
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGroup

section GeneralLinearFinite

variable (F : Type u) [Field F] (n : ℕ)

/-- `Aut_R(R ⊗_F Fⁿ) ≃* GLₙ(R)`, an automorphism taken to its matrix in the standard basis
(`R ⊗_F Fⁿ ≃ Rⁿ` by Mathlib's `piScalarRight`).

See more: getz-hahn, Example 2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
def glFinMatEquiv (R : Type u) [CommRing R] [Algebra F R] :
    (Module.End R (R ⊗[F] (Fin n → F)))ˣ ≃* (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.mapEquiv (((TensorProduct.piScalarRight F R R (Fin n)).conjRingEquiv).trans
    (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin n)).toRingEquiv).toMulEquiv

/-- The `(i, j)` entry of the matrix of `g` is the `i`-th coordinate of `g (1 ⊗ eⱼ)`.

See more: getz-hahn, Example 2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinMatEquiv_apply (R : Type u) [CommRing R] [Algebra F R]
    (g : (Module.End R (R ⊗[F] (Fin n → F)))ˣ) (i j : Fin n) :
    ((glFinMatEquiv F n R g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) i j =
      TensorProduct.piScalarRight F R R (Fin n)
        ((g : Module.End R _) ((1 : R) ⊗ₜ Pi.single j 1)) i := by
  simp [glFinMatEquiv, LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conjRingEquiv]

/-- The coordinates of `(φ ⊗ 1) w` are the images under `φ` of those of `w`.

See more: getz-hahn, Example 2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem piScalarRight_rTensor {R S : Type u} [CommRing R] [Algebra F R] [CommRing S]
    [Algebra F S] (φ : R →ₐ[F] S) (w : R ⊗[F] (Fin n → F)) (i : Fin n) :
    TensorProduct.piScalarRight F S S (Fin n) (φ.toLinearMap.rTensor _ w) i =
      φ (TensorProduct.piScalarRight F R R (Fin n) w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => simp [TensorProduct.piScalarRightHom_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- Base change of `Aut_R(R ⊗_F Fⁿ)` along `φ` is the entrywise map on matrices.

See more: getz-hahn, Example 2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinMatEquiv_map {R S : Type u} [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    (φ : R →ₐ[F] S) (g : (Module.End R (R ⊗[F] (Fin n → F)))ˣ) :
    glFinMatEquiv F n S (Units.map (Module.End.baseChangeAlgHom φ) g) =
      Units.map (φ.toRingHom.mapMatrix : Matrix (Fin n) (Fin n) R →+* _).toMonoidHom
        (glFinMatEquiv F n R g) := by
  apply Units.ext
  ext i j
  rw [glFinMatEquiv_apply]
  change _ = φ (((glFinMatEquiv F n R g : (Matrix (Fin n) (Fin n) R)ˣ) :
    Matrix (Fin n) (Fin n) R) i j)
  rw [glFinMatEquiv_apply, ← piScalarRight_rTensor]
  simp [Module.End.baseChangeAlgHom]

/-- The generic matrices `X = (x_ij)` (`b = false`) and `Y = (y_ij)` (`b = true`) over the
polynomial ring `F[x_ij, y_ij]`.

See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
def glFinMat (b : Bool) : Matrix (Fin n) (Fin n) (MvPolynomial (Bool × Fin n × Fin n) F) :=
  Matrix.of fun i j => MvPolynomial.X (b, i, j)

/-- The relations of `GLₙ`: the entries of `XY - 1` and of `YX - 1`.

See more: getz-hahn, Example 2.4, pdf p. 7 (the print adjoins `1/det`; here the inverse matrix `Y`
is adjoined, the same ring up to isomorphism, which is not proved here).
Catalogue: nt-def-adjoint-representation. -/
def glFinRel : Set (MvPolynomial (Bool × Fin n × Fin n) F) :=
  Set.range (fun ij : Fin n × Fin n => (glFinMat F n false * glFinMat F n true - 1) ij.1 ij.2) ∪
  Set.range (fun ij : Fin n × Fin n => (glFinMat F n true * glFinMat F n false - 1) ij.1 ij.2)

/-- The coordinate ring `F[x_ij, y_ij] / (XY - 1, YX - 1)` of `GLₙ`.

See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
abbrev glFinRing : Type u :=
  MvPolynomial (Bool × Fin n × Fin n) F ⧸ Ideal.span (glFinRel F n)

/-- A map that kills the relations sends `X` and `Y` to mutually inverse matrices.

See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinMat_map_mul {Y : Type u} [CommRing Y] [Algebra F Y]
    (g : MvPolynomial (Bool × Fin n × Fin n) F →ₐ[F] Y)
    (hg : ∀ r ∈ glFinRel F n, g r = 0) (b : Bool) :
    (glFinMat F n b).map g * (glFinMat F n (!b)).map g = 1 := by
  have hb : ∀ i j, ((glFinMat F n b * glFinMat F n (!b) - 1) i j) ∈ glFinRel F n := by
    intro i j
    cases b
    · exact Or.inl ⟨(i, j), rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have key : g.toRingHom.mapMatrix (glFinMat F n b * glFinMat F n (!b) - 1) = 0 := by
    ext i j
    exact hg _ (hb i j)
  rw [map_sub, map_mul, map_one, sub_eq_zero] at key
  exact key

/-- Evaluation of `x_ij`, `y_ij` at an invertible matrix `U` and at its inverse.

See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
def glFinEval {Y : Type u} [CommRing Y] [Algebra F Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    MvPolynomial (Bool × Fin n × Fin n) F →ₐ[F] Y :=
  MvPolynomial.aeval fun x : Bool × Fin n × Fin n =>
    if x.1 then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) x.2.1 x.2.2
    else (U : Matrix (Fin n) (Fin n) Y) x.2.1 x.2.2

/-- Evaluation at `U` sends `X` to `U` and `Y` to `U⁻¹`.

See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinEval_glFinMat {Y : Type u} [CommRing Y] [Algebra F Y]
    (U : (Matrix (Fin n) (Fin n) Y)ˣ) (b : Bool) :
    (glFinEval F n U).toRingHom.mapMatrix (glFinMat F n b) =
      if b then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) else U := by
  ext i j
  cases b <;> simp [glFinEval, glFinMat]

/-- Evaluation at an invertible matrix kills the relations.

See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinEval_rel {Y : Type u} [CommRing Y] [Algebra F Y]
    (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    Ideal.span (glFinRel F n) ≤ RingHom.ker (glFinEval F n U).toRingHom := by
  rw [Ideal.span_le]
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · change (glFinEval F n U).toRingHom ((glFinMat F n false * glFinMat F n true - 1) i j) = 0
    rw [show (glFinEval F n U).toRingHom ((glFinMat F n false * glFinMat F n true - 1) i j) =
      ((glFinEval F n U).toRingHom.mapMatrix (glFinMat F n false * glFinMat F n true - 1)) i j
      from rfl, map_sub, map_mul, map_one, glFinEval_glFinMat, glFinEval_glFinMat]
    simp
  · change (glFinEval F n U).toRingHom ((glFinMat F n true * glFinMat F n false - 1) i j) = 0
    rw [show (glFinEval F n U).toRingHom ((glFinMat F n true * glFinMat F n false - 1) i j) =
      ((glFinEval F n U).toRingHom.mapMatrix (glFinMat F n true * glFinMat F n false - 1)) i j
      from rfl, map_sub, map_mul, map_one, glFinEval_glFinMat, glFinEval_glFinMat]
    simp

/-- `F`-algebra maps `glFinRing → Y` are the invertible `n × n` matrices over `Y`: `f ↦ f(X)`,
with inverse `f(Y)`.

See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
def glFinPoints (Y : Type u) [CommRing Y] [Algebra F Y] :
    (glFinRing F n →ₐ[F] Y) ≃ (Matrix (Fin n) (Fin n) Y)ˣ where
  toFun f :=
    have hg : ∀ r ∈ glFinRel F n, (f.comp (Ideal.Quotient.mkₐ F _)) r = 0 := fun r hr => by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr)]
    ⟨(glFinMat F n false).map (f.comp (Ideal.Quotient.mkₐ F _)),
      (glFinMat F n true).map (f.comp (Ideal.Quotient.mkₐ F _)),
      glFinMat_map_mul F n _ hg false, glFinMat_map_mul F n _ hg true⟩
  invFun U := Ideal.Quotient.liftₐ _ (glFinEval F n U) fun r hr => glFinEval_rel F n U hr
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro ⟨b, i, j⟩
    cases b
    · exact congrFun (congrFun (glFinEval_glFinMat F n _ false) i) j |>.trans (by simp [glFinMat])
    · exact congrFun (congrFun (glFinEval_glFinMat F n _ true) i) j |>.trans (by simp [glFinMat])
  right_inv U := by
    apply Units.ext
    exact glFinEval_glFinMat F n U false

/-- `GL_{Fⁿ}`, `R ↦ Aut_R(R ⊗_F Fⁿ)`, is corepresented by `glFinRing F n`.

See more: getz-hahn, Examples 2.4–2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
def glFinCorep :
    (Module.generalLinearGroupFunctor F (Fin n → F) ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of F (glFinRing F n)) where
  homEquiv {Y} :=
    { toFun := fun f => (glFinMatEquiv F n Y).symm (glFinPoints F n Y f.hom)
      invFun := fun g => CommAlgCat.ofHom ((glFinPoints F n Y).symm (glFinMatEquiv F n Y g))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        simp
      right_inv := fun g => by
        change (glFinMatEquiv F n Y).symm ((glFinPoints F n Y) ((glFinPoints F n Y).symm
          (glFinMatEquiv F n Y g))) = g
        rw [Equiv.apply_symm_apply]
        exact (glFinMatEquiv F n Y).symm_apply_apply
          (g : (Module.End Y (Y ⊗[F] (Fin n → F)))ˣ) }
  homEquiv_comp {Y Y'} f g := by
    apply (glFinMatEquiv F n Y').injective
    change glFinMatEquiv F n Y' ((glFinMatEquiv F n Y').symm _) =
      glFinMatEquiv F n Y' (Units.map (Module.End.baseChangeAlgHom f.hom)
        ((glFinMatEquiv F n Y).symm _))
    rw [glFinMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply Units.ext
    ext i j
    rfl

/-- `GL_V` is corepresentable for every finite-dimensional `F`-vector space `V`: a basis
`V ≃ Fⁿ` carries `glFinCorep` along `glMapIso`.

See more: getz-hahn, Example 2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem isCorepresentable_gl_of_finite (V : Type u) [AddCommGroup V] [Module F V]
    [Module.Finite F V] :
    (Module.generalLinearGroupFunctor F V ⋙ forget GrpCat).IsCorepresentable :=
  haveI := (glFinCorep F (Module.finrank F V)).isCorepresentable
  corepresentable_of_natIso _ (Functor.isoWhiskerRight
    (glMapIso (Module.finBasis F V).equivFun.symm) (forget GrpCat))

/-- `GL_V`, `V` a finite-dimensional `F`-vector space, is an algebraic group: its coordinate ring is
`glFinRing F n`, a quotient of a polynomial ring in finitely many variables, hence of finite type.

See more: getz-hahn, Examples 2.4–2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem isAlgebraicGroup_gl_of_finite (V : Type u) [AddCommGroup V] [Module F V]
    [Module.Finite F V] :
    @IsAlgebraicGroup F _ (Module.generalLinearGroupFunctor F V)
      (isCorepresentable_gl_of_finite F V) := by
  have := isCorepresentable_gl_of_finite F V
  have : Algebra.FiniteType F (glFinRing F (Module.finrank F V)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F _) (Ideal.Quotient.mkₐ_surjective F _)
  have e := ((glFinCorep F (Module.finrank F V)).ofIso (Functor.isoWhiskerRight
    (glMapIso (Module.finBasis F V).equivFun.symm) (forget GrpCat))).isoCoreprX
  refine Algebra.FiniteType.of_surjective e.hom.hom fun y => ⟨e.inv.hom y, ?_⟩
  change (e.inv ≫ e.hom).hom y = y
  rw [e.inv_hom_id]
  rfl

end GeneralLinearFinite

/-- `GL(g)`, `g = Lie G` of an algebraic group `G`, is corepresentable (`g` is
finite-dimensional: the standing `finite_lieVec`): the target of `Ad` is an affine group.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem isCorepresentable_glLieVec {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsAlgebraicGroup G) :
    (Module.generalLinearGroupFunctor K (LieVec G) ⋙ forget GrpCat).IsCorepresentable :=
  haveI := finite_lieVec G hG
  isCorepresentable_gl_of_finite K (LieVec G)

/-- `GL(g)`, `g = Lie G` of an algebraic group `G`, is an algebraic group, so that
`Ad : G → GL(g)` is a homomorphism between algebraic groups.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem isAlgebraicGroup_glLieVec {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsAlgebraicGroup G) :
    @IsAlgebraicGroup K _ (Module.generalLinearGroupFunctor K (LieVec G))
      (isCorepresentable_glLieVec hG) :=
  haveI := finite_lieVec G hG
  isAlgebraicGroup_gl_of_finite K (LieVec G)

/-- `GL_k(g(k))`, `g(k) = Lie G₀` of the `k`-form of an algebraic group, is corepresentable:
`G₀` is algebraic (`isAlgebraicGroup_form`), so `g(k)` is finite-dimensional.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem isCorepresentable_glLie {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
    (S : RationalGroupStructure k G) (hG : IsAlgebraicGroup G) :
    (Module.generalLinearGroupFunctor k (LieVec S.form) ⋙ forget GrpCat).IsCorepresentable :=
  isCorepresentable_glLieVec (isAlgebraicGroup_form S hG)

variable (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K]

/-- The `k`-algebra map `k[ε] ⊗_k R → K[ε] ⊗_K R`, `c ⊗ r ↦ c ⊗ r`, for a `K`-algebra `R` seen
over `k` (the target restricted to `k`): the map through which an `R`-point of the Lie algebra of
a `k`-form is compared with an `R`-point of the Lie algebra of the `K`-group.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2 (sequence before Lemma
8.2.1; Remark 8.2.4).
Catalogue: nt-def-adjoint-representation. -/
def dualTensorToBase (R : CommAlgCat.{u} K) :
    CommAlgCat.of k (DualNumber k) ⊗ (CommAlgCat.restrictScalarsToBase k).obj R ⟶
      (CommAlgCat.restrictScalarsToBase k).obj (CommAlgCat.of K (DualNumber K) ⊗ R) :=
  ConcreteCategory.ofHom (C := CommAlgCat.{u} k)
    (Algebra.TensorProduct.lift (S := k) (A := DualNumber k)
      (B := CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase k).obj R))
      (C := CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase k).obj
        (CommAlgCat.of K (DualNumber K) ⊗ R)))
      (dualNumberToBase k ≫ (CommAlgCat.restrictScalarsToBase k).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (R := K) (S := K)
          (A := DualNumber K) (B := (R : Type u))) :
          CommAlgCat.of K (DualNumber K) ⟶ CommAlgCat.of K (DualNumber K) ⊗ R)).hom
      ((CommAlgCat.restrictScalarsToBase k).map
        ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ R))).hom
      (fun _ _ => Commute.all _ _))

/-- The map `k[ε] → K[ε]` of the library: `a + bε ↦ a + bε`, coefficients through `k → K`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem dualNumberToBase_apply (c : DualNumber k) :
    @id (DualNumber K) ((dualNumberToBase (K := K) k).hom c) =
      TrivSqZeroExt.inl (algebraMap k K (TrivSqZeroExt.fst c)) +
        TrivSqZeroExt.inr (algebraMap k K (TrivSqZeroExt.snd c)) := by
  change algebraMap k (DualNumber K) (TrivSqZeroExt.fst c) +
    algebraMap k (DualNumber K) (TrivSqZeroExt.snd c) * (DualNumber.eps : DualNumber K) = _
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [TrivSqZeroExt.algebraMap_eq_inl']
  · simp [Algebra.algebraMap_eq_smul_one]

/-- `dualTensorToBase (c ⊗ r) = c ⊗ r`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2 (sequence before Lemma
8.2.1; Remark 8.2.4).
Catalogue: nt-def-adjoint-representation. -/
theorem dualTensorToBase_tmul (R : CommAlgCat.{u} K) (c : DualNumber k)
    (r : (CommAlgCat.restrictScalarsToBase k).obj R) :
    (dualTensorToBase k R).hom (c ⊗ₜ[k] r) =
      @id (DualNumber K ⊗[K] R)
        ((@id (DualNumber K) ((dualNumberToBase k).hom c)) ⊗ₜ[K] (@id (R : Type u) r)) := by
  change (@id (DualNumber K) ((dualNumberToBase k).hom c)) ⊗ₜ[K] (1 : R) *
    ((TrivSqZeroExt.inlAlgHom K K K (1 : K)) ⊗ₜ[K] (@id (R : Type u) r)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, map_one, mul_one, one_mul]
  rfl

/-- The `ε`-part is kept: `epsPart_R (ψ z) = epsPart_R z` for `ψ = dualTensorToBase`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2 (sequence before Lemma
8.2.1; Remark 8.2.4).
Catalogue: nt-def-adjoint-representation. -/
theorem epsPart_dualTensorToBase (R : CommAlgCat.{u} K)
    (z : DualNumber k ⊗[k] ((CommAlgCat.restrictScalarsToBase k).obj R)) :
    epsPart R ((dualTensorToBase k R).hom z) =
      epsPart ((CommAlgCat.restrictScalarsToBase k).obj R) z := by
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact map_zero (epsPart R)
  | tmul c r =>
    rw [dualTensorToBase_tmul]
    erw [epsPart_tmul, epsPart_tmul, dualNumberToBase_apply]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    rw [Algebra.smul_def]
    exact (Algebra.smul_def (R := k) (A := (CommAlgCat.restrictScalarsToBase k).obj R) _ _).symm
  | add a b ha hb =>
    erw [map_add, map_add, ha, hb, map_add]
    rfl

/-- The constant part is kept: `ψ` followed by `K[ε] ⊗ R → R` equals the map
`k[ε] ⊗_k R → R` that takes the constant part of `k[ε]` and then applies the left unitor.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2 (sequence before Lemma
8.2.1; Remark 8.2.4).
Catalogue: nt-def-adjoint-representation. -/
theorem dualTensorToBase_comp_constPart (R : CommAlgCat.{u} K) :
    dualTensorToBase k R ≫ (CommAlgCat.restrictScalarsToBase k).map
        ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom) =
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) ▷
          (CommAlgCat.restrictScalarsToBase k).obj R) ≫
        (λ_ ((CommAlgCat.restrictScalarsToBase k).obj R)).hom := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c r =>
    change ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom
      ((dualTensorToBase k R).hom (c ⊗ₜ[k] r)) = _
    rw [dualTensorToBase_tmul]
    erw [constPart_tmul, constPart_tmul, dualNumberToBase_apply]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    rw [Algebra.smul_def]
    exact (Algebra.smul_def (R := k) (A := (CommAlgCat.restrictScalarsToBase k).obj R) _ _).symm
  | add a b ha hb => erw [map_add, map_add, ha, hb]

/-- `ψ` is compatible with the inclusions `R → k[ε] ⊗ R` and `R → K[ε] ⊗ R`, `r ↦ 1 ⊗ r`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2 (sequence before Lemma
8.2.1; Remark 8.2.4).
Catalogue: nt-def-adjoint-representation. -/
theorem iota_comp_dualTensorToBase (R : CommAlgCat.{u} K) :
    ((λ_ ((CommAlgCat.restrictScalarsToBase k).obj R)).inv ≫
        (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷
          (CommAlgCat.restrictScalarsToBase k).obj R)) ≫ dualTensorToBase k R =
      (CommAlgCat.restrictScalarsToBase k).map
        ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ R)) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
  change (dualTensorToBase k R).hom ((TrivSqZeroExt.inlAlgHom k k k (1 : k)) ⊗ₜ[k] r) =
    @id (DualNumber K ⊗[K] R)
      ((TrivSqZeroExt.inlAlgHom K K K (1 : K)) ⊗ₜ[K] (@id (R : Type u) r))
  rw [dualTensorToBase_tmul, map_one, map_one, map_one]
  rfl

variable {k}
variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} (S : RationalGroupStructure k G)

/-- The map `𝔤₀(R) → 𝔤(R)` of a `k`-structure `S` on `G`, `R` a `K`-algebra: `x ↦ S.hom(ψ_* x)`,
`ψ : k[ε] ⊗_k R → K[ε] ⊗_K R` (`dualTensorToBase`); a homomorphism of groups.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def lieFormMap (R : CommAlgCat.{u} K) :
    lieAlgebraPoints S.form ((CommAlgCat.restrictScalarsToBase k).obj R) →*
      lieAlgebraPoints G R :=
  ((S.form.map (dualTensorToBase k R) ≫
      S.hom.app (CommAlgCat.of K (DualNumber K) ⊗ R)).hom.comp
    (Subgroup.subtype _)).codRestrict _ fun x => by
    have hn := congrArg (fun φ => φ.hom ((S.form.map (dualTensorToBase k R)).hom x.1))
      (S.hom.naturality ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom))
    simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at hn
    refine MonoidHom.mem_ker.mpr ?_
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, GrpCat.hom_comp]
    rw [← hn]
    change (S.hom.app R).hom ((S.form.map (dualTensorToBase k R) ≫ S.form.map
      ((CommAlgCat.restrictScalarsToBase k).map
        ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom))).hom x.1) = 1
    rw [← Functor.map_comp, dualTensorToBase_comp_constPart, MonoidHom.mem_ker.mp x.2, map_one]

/-- `lieFormMap x = S.hom(ψ_* x)` in `G(K[ε] ⊗ R)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem lieFormMap_val (R : CommAlgCat.{u} K)
    (x : lieAlgebraPoints S.form ((CommAlgCat.restrictScalarsToBase k).obj R)) :
    (lieFormMap S R x).1 = (S.hom.app (CommAlgCat.of K (DualNumber K) ⊗ R)).hom
      ((S.form.map (dualTensorToBase k R)).hom x.1) :=
  rfl

/-- `lieFormMap` carries `Ad₀` to `Ad`: `Φ(Ad₀(g₀) x) = Ad(S.hom g₀)(Φ x)` for `g₀ ∈ G₀(R)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem lieFormMap_adjointAt (R : CommAlgCat.{u} K)
    (g₀ : S.form.obj ((CommAlgCat.restrictScalarsToBase k).obj R))
    (x : lieAlgebraPoints S.form ((CommAlgCat.restrictScalarsToBase k).obj R)) :
    lieFormMap S R (adjointAt S.form _ g₀ x) =
      adjointAt G R ((S.hom.app R).hom g₀) (lieFormMap S R x) := by
  have hn := congrArg (fun φ => φ.hom g₀)
    (S.hom.naturality ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ R)))
  simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at hn
  have hι : (S.hom.app (CommAlgCat.of K (DualNumber K) ⊗ R)).hom
      ((S.form.map (dualTensorToBase k R)).hom
        ((S.form.map ((λ_ ((CommAlgCat.restrictScalarsToBase k).obj R)).inv ≫
          (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷
            (CommAlgCat.restrictScalarsToBase k).obj R))).hom g₀)) =
      (G.map ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ R))).hom
        ((S.hom.app R).hom g₀) := by
    rw [← hn]
    change (S.hom.app _).hom ((S.form.map _ ≫ S.form.map _).hom g₀) = _
    rw [← Functor.map_comp, iota_comp_dualTensorToBase]
    rfl
  refine Subtype.ext ?_
  rw [lieFormMap_val, adjointAt_val, adjointAt_val, map_mul, map_mul, map_inv, map_mul, map_mul,
    map_inv, hι, lieFormMap_val]

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- Read through `𝔤(R) ≃ R ⊗_K g` and `𝔤₀(R) ≃ R ⊗_k g(k)`, `lieFormMap` is `1 ⊗ e` on
`r ⊗ x₀`, where `e : K ⊗_k g(k) ≃ g` is the given comparison: the point `r ⊗ x₀` of `𝔤₀(R)`
goes to the point `r ⊗ e(1 ⊗ x₀)` of `𝔤(R)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem lieFormMap_lieVecAtEquiv_symm_tmul (hG : IsAlgebraicGroup G) (R : CommAlgCat.{u} K)
    (r : (CommAlgCat.restrictScalarsToBase k).obj R) (x₀ : LieVec S.form) :
    lieFormMap S R (Additive.toMul ((lieVecAtEquiv ((CommAlgCat.restrictScalarsToBase k).obj R)
      (isAlgebraicGroup_form S hG)).symm (r ⊗ₜ[k] x₀))) =
      Additive.toMul ((lieVecAtEquiv R hG).symm
        ((@id (R : Type u) r) ⊗ₜ[K] lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] x₀))) := by
  refine tangentDerivAt_injective G R (LinearMap.ext fun f => ?_)
  rw [tangentDerivAt_lieVecAtEquiv_symm_tmul]
  obtain ⟨x, rfl⟩ : ∃ x, f = (coordEquiv S).symm x :=
    ⟨coordEquiv S f, ((coordEquiv S).symm_apply_apply f).symm⟩
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add]
    exact (mul_add _ _ _).symm
  | tmul c a =>
    set w := (lieVecAtEquiv ((CommAlgCat.restrictScalarsToBase k).obj R)
      (isAlgebraicGroup_form S hG)).symm (r ⊗ₜ[k] x₀) with hw
    have h1 : ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
        (lieFormMap S R (Additive.toMul w)).1).hom ((coordEquiv S).symm (c ⊗ₜ[k] a)) =
        algebraMap K (CommAlgCat.carrier (CommAlgCat.of K (DualNumber K) ⊗ R)) c *
          @id (CommAlgCat.carrier (CommAlgCat.of K (DualNumber K) ⊗ R))
          ((dualTensorToBase k R).hom
            (((S.form ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
              (Additive.toMul w).1).hom a)) := by
      rw [homEquiv_symm_eq_comp_coordEquiv S, AlgEquiv.apply_symm_apply, lieFormMap_val,
        formCorepresentableBy_homEquiv_symm]
      erw [baseChangeHomEquiv_symm_tmul, inv_hom_app_apply, homEquiv_symm_map]
      rfl
    have h2 := tangentDerivAt_lieVecAtEquiv_symm_tmul ((CommAlgCat.restrictScalarsToBase k).obj R)
      (isAlgebraicGroup_form S hG) r x₀ a
    rw [← hw, tangentDerivAt_apply] at h2
    have h3 := tangentLinear_lieBaseChangeEquiv_tmul S hG 1 x₀ c a
    change epsPart R (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
        (lieFormMap S R (Additive.toMul w)).1).hom ((coordEquiv S).symm (c ⊗ₜ[k] a))) =
      @id (R : Type u) r * algebraMap K R (tangentLinear G (lieBaseChangeEquiv S hG
        ((1 : K) ⊗ₜ[k] x₀)) ((coordEquiv S).symm (c ⊗ₜ[k] a)))
    rw [h1, h3, ← Algebra.smul_def, map_smul]
    erw [epsPart_dualTensorToBase, h2]
    change c • (@id (R : Type u) r * algebraMap K R (algebraMap k K (tangentLinear S.form x₀ a))) =
      @id (R : Type u) r * algebraMap K R (c * (1 * algebraMap k K (tangentLinear S.form x₀ a)))
    rw [Algebra.smul_def, one_mul, map_mul]
    ring

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- An `R`-linear map out of `R ⊗_K V` is determined by its values on `1 ⊗ e(1 ⊗ v)`, for a
`K`-linear `e : K ⊗_k V₀ ≃ V` and `v ∈ V₀`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glEquiv_ext {V₀ V : Type u} [AddCommGroup V₀] [Module k V₀] [AddCommGroup V]
    [Module K V] (e : K ⊗[k] V₀ ≃ₗ[K] V) {R M : Type u} [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] {f g : R ⊗[K] V →ₗ[R] M}
    (h : ∀ v : V₀, f ((1 : R) ⊗ₜ[K] e ((1 : K) ⊗ₜ[k] v)) =
      g ((1 : R) ⊗ₜ[K] e ((1 : K) ⊗ₜ[k] v))) :
    f = g := by
  have H : f ∘ₗ (e.baseChange K R _ _).toLinearMap = g ∘ₗ (e.baseChange K R _ _).toLinearMap :=
    glCancel_ext k V₀ fun v => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.baseChange_tmul]
      exact h v
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun H ((e.baseChange K R _ _).symm x)
  simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply] using hx

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- The transported `k`-structure on `GL_K(V)` at `R`: the image of a `k`-side automorphism `f`
sends `1 ⊗ e(1 ⊗ v)` to `(1 ⊗ e)(c⁻¹(f(1 ⊗ v)))`, where `c : R ⊗_K (K ⊗_k V₀) ≃ R ⊗_k V₀`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glMapEquiv_glBaseChangeEquiv_apply {V₀ V : Type u} [AddCommGroup V₀] [Module k V₀]
    [AddCommGroup V] [Module K V] (e : K ⊗[k] V₀ ≃ₗ[K] V) (R : Type u) [CommRing R]
    [Algebra K R] [Algebra k R] [IsScalarTower k K R]
    (f : LinearMap.GeneralLinearGroup R (R ⊗[k] V₀)) (v : V₀) :
    (glMapEquiv e R (glBaseChangeEquiv k V₀ R f) : Module.End R (R ⊗[K] V))
        ((1 : R) ⊗ₜ[K] e ((1 : K) ⊗ₜ[k] v)) =
      e.baseChange K R _ _ ((glCancelEquiv k V₀ R).symm
        ((f : Module.End R (R ⊗[k] V₀)) ((1 : R) ⊗ₜ[k] v))) := by
  rw [glMapEquiv_apply, LinearEquiv.baseChange_symm_tmul, LinearEquiv.symm_apply_apply,
    glBaseChangeEquiv_apply]
  simp only [glCancelEquiv, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

/-- The adjoint representation is defined over `k` (Clay, pdf p. 394), stated as a natural square
on every `K`-algebra: for a `k`-structure `S` on an algebraic group `G`, `Ad : G → GL(g)` is the
base change of the adjoint representation `Ad₀ : G₀ → GL(g(k))` of the `k`-form, for the
`k`-structure `glLieRationalStructure` on `GL(g)` (form `GL(g(k))`, through `g ≃ K ⊗_k g(k)`;
`GL(g(k))` corepresentable by `isCorepresentable_glLie`):
`Ad₀ ∘ res` followed by the comparison of `GL(g)` is `S.hom` followed by `Ad`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRep_isDefinedOver (hG : IsAlgebraicGroup G) :
    Functor.whiskerLeft (CommAlgCat.restrictScalarsToBase k)
        (adjointRep (isAlgebraicGroup_form S hG)) ≫
        (@glLieRationalStructure k K _ _ _ G _ S hG (isCorepresentable_glLie S hG)).hom =
      S.hom ≫ adjointRep hG := by
  refine NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g₀ => Units.ext ?_))
  let : Algebra k R := Algebra.compHom _ (algebraMap k K)
  have : IsScalarTower k K R := .of_algebraMap_eq' rfl
  have tie : ∀ y : (CommAlgCat.restrictScalarsToBase k).obj R ⊗[k] LieVec S.form,
      lieVecAtEquiv R hG (Additive.ofMul (lieFormMap S R (Additive.toMul
        ((lieVecAtEquiv _ (isAlgebraicGroup_form S hG)).symm y)))) =
        (lieBaseChangeEquiv S hG).baseChange K R _ _
          ((glCancelEquiv k (LieVec S.form) R).symm y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero =>
      have h1 : lieFormMap S R (Additive.toMul ((lieVecAtEquiv _ (isAlgebraicGroup_form S hG)).symm
          (0 : (CommAlgCat.restrictScalarsToBase k).obj R ⊗[k] LieVec S.form))) = 1 :=
        (congrArg (fun v => lieFormMap S R (Additive.toMul v)) (map_zero _)).trans (map_one _)
      rw [h1]
      change lieVecAtEquiv R hG 0 = _
      rw [map_zero]
      exact ((congrArg ((lieBaseChangeEquiv S hG).baseChange K R _ _)
        (map_zero (glCancelEquiv k (LieVec S.form) R).symm)).trans (map_zero _)).symm
    | tmul r x₀ =>
      rw [lieFormMap_lieVecAtEquiv_symm_tmul S hG R r x₀]
      refine ((lieVecAtEquiv R hG).apply_symm_apply _).trans ?_
      simp only [glCancelEquiv]
      rfl
    | add a b ha hb =>
      have h1 : lieFormMap S R (Additive.toMul ((lieVecAtEquiv _ (isAlgebraicGroup_form S hG)).symm
          (a + b))) = lieFormMap S R (Additive.toMul
            ((lieVecAtEquiv _ (isAlgebraicGroup_form S hG)).symm a)) *
          lieFormMap S R (Additive.toMul ((lieVecAtEquiv _ (isAlgebraicGroup_form S hG)).symm b)) :=
        (congrArg (fun v => lieFormMap S R (Additive.toMul v)) (map_add _ a b)).trans
          (map_mul _ _ _)
      rw [h1]
      change lieVecAtEquiv R hG (Additive.ofMul (lieFormMap S R (Additive.toMul
          ((lieVecAtEquiv _ (isAlgebraicGroup_form S hG)).symm a))) +
        Additive.ofMul (lieFormMap S R (Additive.toMul
          ((lieVecAtEquiv _ (isAlgebraicGroup_form S hG)).symm b)))) = _
      refine ((lieVecAtEquiv R hG).map_add _ _).trans ((congrArg₂ (· + ·) ha hb).trans ?_)
      exact ((congrArg ((lieBaseChangeEquiv S hG).baseChange K R _ _)
        (map_add (glCancelEquiv k (LieVec S.form) R).symm a b)).trans (map_add _ _ _)).symm
  refine glEquiv_ext (lieBaseChangeEquiv S hG) fun x₀ => ?_
  set w := (lieVecAtEquiv ((CommAlgCat.restrictScalarsToBase k).obj R)
    (isAlgebraicGroup_form S hG)).symm ((1 : (CommAlgCat.restrictScalarsToBase k).obj R) ⊗ₜ[k] x₀)
    with hw
  have hL : ((1 : (CommAlgCat.restrictScalarsToBase k).obj R) ⊗ₜ[k] x₀) =
      lieVecAtEquiv _ (isAlgebraicGroup_form S hG) w := (LinearEquiv.apply_symm_apply _ _).symm
  have hR : ((1 : R) ⊗ₜ[K] lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] x₀)) =
      lieVecAtEquiv R hG (Additive.ofMul (lieFormMap S R (Additive.toMul w))) := by
    rw [hw, lieFormMap_lieVecAtEquiv_symm_tmul S hG R 1 x₀]
    exact ((lieVecAtEquiv R hG).apply_symm_apply _).symm
  change (glMapEquiv (lieBaseChangeEquiv S hG) R (glBaseChangeEquiv k (LieVec S.form) R
      (((adjointRep (isAlgebraicGroup_form S hG)).app
        ((CommAlgCat.restrictScalarsToBase k).obj R)).hom g₀)) : Module.End R (R ⊗[K] LieVec G))
      ((1 : R) ⊗ₜ[K] lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] x₀)) =
    Units.val (α := Module.End R (R ⊗[K] LieVec G)) (((adjointRep hG).app R).hom
      ((S.hom.app R).hom g₀)) ((1 : R) ⊗ₜ[K] lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] x₀))
  have hA₀ : Units.val (α := Module.End ((CommAlgCat.restrictScalarsToBase k).obj R)
      ((CommAlgCat.restrictScalarsToBase k).obj R ⊗[k] LieVec S.form))
      (((adjointRep (isAlgebraicGroup_form S hG)).app
        ((CommAlgCat.restrictScalarsToBase k).obj R)).hom g₀)
      ((1 : (CommAlgCat.restrictScalarsToBase k).obj R) ⊗ₜ[k] x₀) =
      lieVecAtEquiv _ (isAlgebraicGroup_form S hG)
        (adjointLinearAt S.form ((CommAlgCat.restrictScalarsToBase k).obj R) g₀ w) := by
    rw [hL]
    exact adjointRep_app_apply (isAlgebraicGroup_form S hG) _ g₀ w
  have hA : Units.val (α := Module.End R (R ⊗[K] LieVec G)) (((adjointRep hG).app R).hom
      ((S.hom.app R).hom g₀)) ((1 : R) ⊗ₜ[K] lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] x₀)) =
      lieVecAtEquiv R hG (adjointLinearAt G R ((S.hom.app R).hom g₀)
        (Additive.ofMul (lieFormMap S R (Additive.toMul w)))) := by
    rw [hR]
    exact adjointRep_app_apply hG R _ _
  refine (glMapEquiv_glBaseChangeEquiv_apply (lieBaseChangeEquiv S hG) R _ x₀).trans
    (Eq.trans ?_ hA.symm)
  refine (congrArg (fun y => (lieBaseChangeEquiv S hG).baseChange K R _ _
    ((glCancelEquiv k (LieVec S.form) R).symm y)) hA₀).trans ?_
  refine (tie _).symm.trans ?_
  refine (congrArg (fun v => lieVecAtEquiv R hG (Additive.ofMul (lieFormMap S R
    (Additive.toMul v)))) ((lieVecAtEquiv _ (isAlgebraicGroup_form S hG)).symm_apply_apply _)).trans
    ?_
  exact congrArg (lieVecAtEquiv R hG)
    (congrArg Additive.ofMul (lieFormMap_adjointAt S R g₀ (Additive.toMul w)))

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- A `k`-structure on a group functor `H` is a `k`-structure on its underlying functor of points
`H ⋙ forget` (the library's `RationalStructure`): the form is `H₀ ⋙ forget`, and the comparison
is read on underlying sets.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def rationalStructureOfGroup {H : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    (T : RationalGroupStructure k H) :
    AlgebraicGeometry.FunctorOfPoints.RationalStructure k (H ⋙ forget GrpCat) where
  form := T.form ⋙ forget GrpCat
  hom := Functor.whiskerRight T.hom (forget GrpCat)

/-- The adjoint representation is defined over `k`, stated with the library's notions:
`Ad : G → GL(g)`, read on underlying functors of points, is a `k`-morphism
(`RationalStructure.IsDefinedOver`, an existential) for the `k`-structures of `S` on `G` and
`glLieRationalStructure` on `GL(g)`; the witness in the proof is `Ad₀` of the `k`-form (the
square `adjointRep_isDefinedOver`).

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRep_isDefinedOver' (hG : IsAlgebraicGroup G) :
    (rationalStructureOfGroup S).IsDefinedOver
      (rationalStructureOfGroup
        (@glLieRationalStructure k K _ _ _ G _ S hG (isCorepresentable_glLie S hG)))
      (Functor.whiskerRight (adjointRep hG) (forget GrpCat)) := by
  refine ⟨Functor.whiskerRight (adjointRep (isAlgebraicGroup_form S hG)) (forget GrpCat), ?_⟩
  have h := congrArg (fun α => Functor.whiskerRight α (forget GrpCat))
    (adjointRep_isDefinedOver S hG)
  simp only [Functor.whiskerRight_comp] at h
  exact h

/-- For a linear algebraic group `G`, the component of `Ad` at `K` is, on `1 ⊗ v`, the standing
Lie automorphism `adjointLieEquiv`: `Ad g : g → g` is an isomorphism of Lie algebras.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRep_app_one_tmul_lieEquiv
    (hG : IsAlgebraicGroup G) (hL : IsLinear G) (g : G.obj (CommAlgCat.of K K))
    (x : lieAlgebra G) :
    Units.val (α := Module.End K (K ⊗[K] LieVec G))
        (((adjointRep hG).app (CommAlgCat.of K K)).hom g) ((1 : K) ⊗ₜ[K] toVec x) =
      (1 : K) ⊗ₜ[K] adjointLieEquiv G hL g (toVec x) :=
  adjointRep_app_one_tmul hG g x

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- `Int_g : G → G` (the standing `innerAut`, a morphism of group functors) is an automorphism
of `G`, with inverse `Int_{g⁻¹}`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem innerAut_comp_innerAut_inv (g : G.obj (CommAlgCat.of K K)) :
    innerAut G g ≫ innerAut G g⁻¹ = 𝟙 G ∧ innerAut G g⁻¹ ≫ innerAut G g = 𝟙 G := by
  constructor <;>
  · refine NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun x => ?_))
    simp [innerAut, map_inv, mul_assoc]

/-- The adjoint representation of an algebraic group `G` over `K` (Clay, §3, pdf p. 394; Poonen,
Remark 5.6.24): `Ad : G → GL(g)`, `g = Lie G`, the homomorphism of algebraic groups (of group
functors on `K`-algebras, working with `R`-valued points) `adjointRep`, with
(0) its target `GL(g)` an algebraic group (`isAlgebraicGroup_glLieVec`), as `G` is;
(1) its component at `K` the standing `Ad g = d(Int_g)` (`adjoint`), so `Ad(g⁻¹) = (Ad g)⁻¹`
and `Ad(g₁ g₂) = Ad g₁ ∘ Ad g₂`; for a linear `G`, `Ad g` is a Lie automorphism
(`adjointRep_app_one_tmul_lieEquiv`, beside this theorem);
(2) for every `k`-structure `S` on `G`: the natural `k`-structure `g(k) = Lie G₀` of `g`,
`g ≃ K ⊗_k g(k)` (`lieBaseChangeEquiv`), `g(k) → g` being `G₀(k[ε]) → G₀(K[ε]) ≅ G(K[ε])`;
(3) `Ad` defined over `k`, for the `k`-structure `GL(g(k))` on `GL(g)` (`GL(g(k))`
corepresentable by `isCorepresentable_glLie`), read on underlying functors of points.
No hypotheses beyond those of the source: `G` algebraic, `S` a `k`-structure.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2 (sequence before Lemma
8.2.1; Remark 8.2.4).
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRepresentation (hG : IsAlgebraicGroup G) :
    @IsAlgebraicGroup K _ (Module.generalLinearGroupFunctor K (LieVec G))
      (isCorepresentable_glLieVec hG) ∧
    (∀ (g : G.obj (CommAlgCat.of K K)) (x : lieAlgebra G),
      Units.val (α := Module.End K (K ⊗[K] LieVec G))
          (((adjointRep hG).app (CommAlgCat.of K K)).hom g) ((1 : K) ⊗ₜ[K] toVec x) =
        (1 : K) ⊗ₜ[K] toVec (adjoint G g x)) ∧
    ∀ (k : Type u) [Field k] [Algebra k K] (S : RationalGroupStructure k G),
      (∀ x₀ : lieAlgebra S.form, (ofVec (lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] toVec x₀))).1 =
        (S.hom.app (CommAlgCat.of K (DualNumber K))).hom
          ((S.form.map (dualNumberToBase k)).hom x₀.1)) ∧
      (rationalStructureOfGroup S).IsDefinedOver
        (rationalStructureOfGroup
          (@glLieRationalStructure k K _ _ _ G _ S hG (isCorepresentable_glLie S hG)))
        (Functor.whiskerRight (adjointRep hG) (forget GrpCat)) :=
  ⟨isAlgebraicGroup_glLieVec hG, fun g x => adjointRep_app_one_tmul hG g x, fun _ _ _ S =>
    ⟨fun x₀ => lieBaseChangeEquiv_one_tmul S hG x₀, adjointRep_isDefinedOver' S hG⟩⟩

end AlgebraicGroup
