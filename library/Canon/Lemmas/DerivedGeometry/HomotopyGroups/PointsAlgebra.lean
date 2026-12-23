import Canon.DerivedGeometry.PresheafAlgebra

/-!
# Maps into the algebra of a product-preserving presheaf from points

A natural map from the points of an algebra `M` to a product-preserving presheaf `F` gives a map
of algebras from `M` to the algebra of `F`: an element goes to the image of the point at one
variable that it is.

* `DerivedGeometry.AlgebraPresheaf.homOfPoints`: the map of algebras.
-/

universe u

open CategoryTheory MvPolynomial Opposite

noncomputable section

namespace DerivedGeometry.AlgebraPresheaf

variable {k : Type u} [CommRing k] {M : CommAlgCat.{u} k}
  {F G : (IsProductPreserving k).FullSubcategory}

/-- A point at `n` variables with given coordinates. -/
def pointOf {n : ℕ} (x : Fin n → M) : ((points k).obj M).obj (op ⟨n⟩) :=
  (aeval x : MvPolynomial (Fin n) k →ₐ[k] M)

theorem map_element_pointOf {n : ℕ} (x : Fin n → M) (p : MvPolynomial (Fin n) k) :
    ((points k).obj M).map (element p).op (pointOf x) = pointOf fun _ => aeval x p :=
  MvPolynomial.algHom_ext fun i =>
    ((congrArg (aeval x) (aeval_X (fun _ => p) i)).trans (aeval_X (fun _ : Fin 1 => aeval x p) i).symm)

variable (ρ : (points k).obj M ⟶ F.obj)

/-- The image of an element, as a point at one variable. -/
def elementImage (x : M) : Carrier F :=
  ρ.app (op ⟨1⟩) (pointOf fun _ => x)

/-- Polynomials act on images of elements through their values. -/
theorem eval_elementImage {n : ℕ} (p : MvPolynomial (Fin n) k) (x : Fin n → M) :
    eval F p (fun i => elementImage ρ (x i)) = elementImage ρ (aeval x p) := by
  have h : combine F (fun i => elementImage ρ (x i)) = ρ.app (op ⟨n⟩) (pointOf x) := by
    refine (coords_bijective F n).1 ((coords_combine F _).trans (funext fun i => ?_))
    refine Eq.trans ?_ (NatTrans.naturality_apply ρ (element (X i)).op (pointOf x))
    rw [map_element_pointOf, aeval_X]
    rfl
  rw [eval, h]
  refine (NatTrans.naturality_apply ρ (element p).op (pointOf x)).symm.trans ?_
  rw [map_element_pointOf]
  rfl

theorem eval_elementImage_two (p : MvPolynomial (Fin 2) k) (x y : M) :
    eval F p ![elementImage ρ x, elementImage ρ y] = elementImage ρ (aeval ![x, y] p) := by
  rw [← eval_elementImage]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

theorem eval_elementImage_none (p : MvPolynomial (Fin 0) k) :
    eval F p ![] = elementImage ρ (aeval ![] p) :=
  (congrArg _ (funext fun i => i.elim0)).trans (eval_elementImage ρ p ![])

/-- The map of algebras given by a natural map from the points of an algebra. -/
def homOfPoints : M →ₐ[k] Carrier F where
  toFun := elementImage ρ
  map_one' := by
    have h := eval_elementImage_none ρ 1
    rw [map_one] at h
    exact h.symm
  map_mul' x y := by
    have h := eval_elementImage_two ρ (X 0 * X 1) x y
    rw [map_mul, aeval_X, aeval_X] at h
    exact h.symm
  map_zero' := by
    have h := eval_elementImage_none ρ 0
    rw [map_zero] at h
    exact h.symm
  map_add' x y := by
    have h := eval_elementImage_two ρ (X 0 + X 1) x y
    rw [map_add, aeval_X, aeval_X] at h
    exact h.symm
  commutes' c := by
    have h := eval_elementImage_none ρ (C c)
    rw [aeval_C] at h
    exact h.symm

theorem homOfPoints_apply (x : M) :
    homOfPoints ρ x = ρ.app (op ⟨1⟩) (pointOf fun _ => x) :=
  rfl

end DerivedGeometry.AlgebraPresheaf

end
