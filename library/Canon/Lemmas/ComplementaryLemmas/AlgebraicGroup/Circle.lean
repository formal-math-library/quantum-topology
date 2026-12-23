import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.Lemmas.AlgebraicGroup.Trivial
import Canon.Lemmas.ComplementaryLemmas.AlgebraicGroup.CommutativeRepresentation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Complex.Module

/-!
# The circle group over the real numbers

* `ComplementaryLemmas.circleGroup`: the affine group `x ^ 2 + y ^ 2 = 1` over `ℝ`, the group of rotations
  of the plane.
* `ComplementaryLemmas.circlePlane`: its representation on the complex plane by multiplication, which is
  irreducible over `ℝ`, `ComplementaryLemmas.circlePlane_irreducible`.
* `ComplementaryLemmas.trivialSubgroup`: the trivial closed subgroup of an affine group over a field.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace ComplementaryLemmas

/-- The trivial closed subgroup of an affine group over a field. -/
def trivialSubgroup {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : ClosedSubgroup G where
  group := TrivialGroupScheme.trivialGroup K
  ι := TrivialGroupScheme.unitHom K G
  isClosedEmbedding := TrivialGroupScheme.isClosedEmbedding_unitHom K G

/-- The points `(x, y)` of the circle over a ring. -/
@[ext]
structure CirclePoint (R : Type) [CommRing R] where
  /-- The first coordinate. -/
  x : R
  /-- The second coordinate. -/
  y : R
  eq : x * x + y * y = 1

namespace CirclePoint

variable {R : Type} [CommRing R]

instance : Mul (CirclePoint R) :=
  ⟨fun a b => ⟨a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x, by
    linear_combination (b.x * b.x + b.y * b.y) * a.eq + b.eq⟩⟩

instance : One (CirclePoint R) := ⟨⟨1, 0, by ring⟩⟩

instance : Inv (CirclePoint R) := ⟨fun a => ⟨a.x, -a.y, by linear_combination a.eq⟩⟩

@[simp] theorem mul_x (a b : CirclePoint R) : (a * b).x = a.x * b.x - a.y * b.y := rfl

@[simp] theorem mul_y (a b : CirclePoint R) : (a * b).y = a.x * b.y + a.y * b.x := rfl

@[simp] theorem one_x : (1 : CirclePoint R).x = 1 := rfl

@[simp] theorem one_y : (1 : CirclePoint R).y = 0 := rfl

@[simp] theorem inv_x (a : CirclePoint R) : a⁻¹.x = a.x := rfl

@[simp] theorem inv_y (a : CirclePoint R) : a⁻¹.y = -a.y := rfl

instance : CommGroup (CirclePoint R) where
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp only [mul_x, inv_x, inv_y, one_x]
      linear_combination a.eq
    · simp only [mul_y, inv_x, inv_y, one_y]
      ring
  mul_comm a b := by ext <;> simp <;> ring

end CirclePoint

/-- The circle group over `ℝ`. -/
def circleGroup : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (CirclePoint R)
  map φ := GrpCat.ofHom
    { toFun := fun a => ⟨φ.hom a.x, φ.hom a.y, by
        rw [← map_mul, ← map_mul, ← map_add, a.eq, map_one]⟩
      map_one' := by ext <;> simp
      map_mul' := fun a b => by ext <;> simp }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The polynomial `X ^ 2 + Y ^ 2 - 1` of the circle. -/
def circlePolynomial : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 1 - 1

theorem aeval_circlePolynomial {R : Type} [CommRing R] [Algebra ℝ R] (a : CirclePoint R) :
    MvPolynomial.aeval ![a.x, a.y] circlePolynomial = 0 := by
  simp only [circlePolynomial, map_sub, map_add, map_mul, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact sub_eq_zero.2 a.eq

/-- The coordinate ring of the circle. -/
def circleCorepresentableBy : (circleGroup ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of ℝ (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {circlePolynomial})) where
  homEquiv {R} :=
    { toFun := fun f => (⟨(f.hom.comp (Ideal.Quotient.mkₐ ℝ _)) (MvPolynomial.X 0),
          (f.hom.comp (Ideal.Quotient.mkₐ ℝ _)) (MvPolynomial.X 1), by
            have h : (f.hom.comp (Ideal.Quotient.mkₐ ℝ (Ideal.span {circlePolynomial})))
                circlePolynomial = 0 := by
              rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
                Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
            simp only [circlePolynomial, map_sub, map_add, map_mul, map_one] at h
            exact sub_eq_zero.1 h⟩ : CirclePoint R)
      invFun := fun a => CommAlgCat.ofHom (Ideal.Quotient.liftₐ _
        (MvPolynomial.aeval ![(a : CirclePoint R).x, a.y]) fun p hp => by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
          rw [map_mul]
          exact mul_eq_zero_of_right _ (aeval_circlePolynomial (R := R) a))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> exact MvPolynomial.aeval_X _ _
      right_inv := fun a => CirclePoint.ext (MvPolynomial.aeval_X _ _)
        (MvPolynomial.aeval_X _ _) }
  homEquiv_comp _ _ := rfl

instance : (circleGroup ⋙ forget GrpCat).IsCorepresentable :=
  circleCorepresentableBy.isCorepresentable

/-- The element `x + y i` of `R ⊗ ℂ`, for a point `(x, y)` of the circle over `R`. -/
def circleElement {R : Type} [CommRing R] [Algebra ℝ R] (a : CirclePoint R) : R ⊗[ℝ] ℂ :=
  a.x ⊗ₜ 1 + a.y ⊗ₜ Complex.I

theorem circleElement_mul {R : Type} [CommRing R] [Algebra ℝ R] (a b : CirclePoint R) :
    circleElement (a * b) = circleElement a * circleElement b := by
  simp only [circleElement, CirclePoint.mul_x, CirclePoint.mul_y, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Complex.I_mul_I, TensorProduct.tmul_neg,
    TensorProduct.add_tmul, TensorProduct.sub_tmul]
  abel

theorem circleElement_one {R : Type} [CommRing R] [Algebra ℝ R] :
    circleElement (1 : CirclePoint R) = 1 := by
  simp [circleElement, Algebra.TensorProduct.one_def]

/-- Multiplication of `R ⊗ ℂ` by the points of the circle over `R`. -/
def circleAction (R : Type) [CommRing R] [Algebra ℝ R] :
    CirclePoint R →* LinearMap.GeneralLinearGroup R (R ⊗[ℝ] ℂ) :=
  MonoidHom.toHomUnits
    { toFun := fun a => LinearMap.mulLeft R (circleElement a)
      map_one' := by rw [circleElement_one, LinearMap.mulLeft_one]; rfl
      map_mul' := fun a b => by rw [circleElement_mul, LinearMap.mulLeft_mul]; rfl }

/-- The action of the circle group on the complex plane, a real vector space. -/
def circlePlane : Representation circleGroup ℂ where
  app R := GrpCat.ofHom (circleAction R)
  naturality R S φ := by
    refine GrpCat.hom_ext (MonoidHom.ext fun (a : CirclePoint R) =>
      Units.ext (LinearMap.ext fun x => ?_))
    change (φ.hom a.x ⊗ₜ[ℝ] (1 : ℂ) + φ.hom a.y ⊗ₜ[ℝ] Complex.I) * x =
      Module.End.baseChangeAlgHom φ.hom (LinearMap.mulLeft R (circleElement a)) x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul s z =>
      rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      simp [Module.End.baseChangeAlgHom, circleElement, add_mul, TensorProduct.smul_tmul', mul_comm]

/-- A real subspace of the complex plane stable under the circle group is zero or everything. -/
theorem circlePlane_irreducible (W : Submodule ℝ ℂ)
    (hW : ∀ (R : CommAlgCat.{0} ℝ) (g : circleGroup.obj R) (w : W),
      ((circlePlane.app R).hom g).val (1 ⊗ₜ (w : ℂ)) ∈ LinearMap.range (W.subtype.baseChange R)) :
    W = ⊥ ∨ W = ⊤ := by
  have hI : ∀ w ∈ W, Complex.I * w ∈ W := by
    intro w hw
    let g : CirclePoint ℝ := ⟨0, 1, by simp⟩
    have h1 := hW (.of ℝ ℝ) g ⟨w, hw⟩
    change ((0 : ℝ) ⊗ₜ[ℝ] (1 : ℂ) + (1 : ℝ) ⊗ₜ[ℝ] Complex.I) * (1 ⊗ₜ w) ∈ _ at h1
    rw [TensorProduct.zero_tmul, zero_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h1
    exact mem_of_tmul_mem_range W _ h1
  by_cases hb : W = ⊥
  · exact Or.inl hb
  refine Or.inr (eq_top_iff.2 fun z _ => ?_)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hz : z = (z / w).re • w + (z / w).im • (Complex.I * w) := by
    have h1 : ((z / w).re + (z / w).im * Complex.I) * w = z := by
      rw [Complex.re_add_im, div_mul_cancel₀ z hw0]
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, h1]
  rw [hz]
  exact W.add_mem (W.smul_mem _ hw) (W.smul_mem _ (hI w hw))

end ComplementaryLemmas
