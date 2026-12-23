import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricModification
import Canon.Lemmas.Bicategory.ProductModelIdentity

/-!
# Duality in the model of integers with multiplied values

Every object of `ProductModel.prodSym` is fully dualizable and every 1-cell is an equivalence,
while a 2-cell is invertible only if its value is a unit. A modification between transformations
into the model has a unit value at every object that has an evaluation.

* `ProductModel.equivalence`: a 1-cell with the 1-cell of opposite degree as inverse.
* `ProductModel.isFullyDualizableObject`: every object is fully dualizable.
* `ProductModel.isIso_app_of_evaluation`: the value of a modification at an object with an
  evaluation is invertible.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe w v u

namespace CategoryTheory.Bicategory.ProductModel

/-- The 1-cell in the other direction of opposite degree. -/
def negCell {a b : PModel} (f : a ⟶ b) : b ⟶ a :=
  PCell₁.mk (PCell₁.eq f).symm (-deg f)

/-- A 1-cell is left adjoint to the one of opposite degree, with cells of value `1`. -/
def adjOne {a b : PModel} (f : a ⟶ b) : f ⊣ negCell f where
  unit := cell (show deg (𝟙 a) = deg (f ≫ negCell f) from (add_neg_cancel _).symm) 1
  counit := cell (show deg (negCell f ≫ f) = deg (𝟙 b) from neg_add_cancel _) 1
  left_triangle := hom₂_ext (by simp only [leftZigzag, bicategoricalComp]; rfl)
  right_triangle := hom₂_ext (by simp only [rightZigzag, bicategoricalComp]; rfl)

/-- A 1-cell is an equivalence, with the 1-cell of opposite degree as inverse. -/
def equivalence {a b : PModel} (f : a ⟶ b) : Bicategory.Equivalence a b :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := f) (g := negCell f) (iso₁ (add_neg_cancel _).symm) (iso₁ (neg_add_cancel _))

/-- Every 1-cell has all adjoints. -/
theorem hasAllAdjoints {a b : PModel} (f : a ⟶ b) : HasAllAdjoints f := by
  refine ⟨fun _ _ _ => True, fun x y g _ =>
    ⟨⟨negCell g, trivial, ⟨?_⟩⟩, ⟨negCell g, trivial, ⟨adjOne g⟩⟩⟩, trivial⟩
  have h : negCell (negCell g) = g := by
    obtain ⟨e, k⟩ := g
    exact congrArg (PCell₁.mk e) (neg_neg k)
  have adj := adjOne (negCell g)
  rwa [h] at adj

/-- The dual pair of `a` and `-a`, with cells of degree `0` and value `1`. -/
def dualPair (a : PModel) : prodSym.monoidal.DualPair where
  left := a
  right := ⟨-a.n⟩
  ev := PCell₁.mk (show a.n + -a.n = 0 by ring) 0
  coev := PCell₁.mk (show (0 : ℤ) = -a.n + a.n by ring) 0
  cuspLeft := iso₁ rfl
  cuspRight := iso₁ rfl

/-- Every object is fully dualizable. -/
theorem isFullyDualizableObject (a : PModel) : prodSym.monoidal.IsFullyDualizableObject a :=
  ⟨dualPair a, rfl, hasAllAdjoints _, hasAllAdjoints _⟩

/-- A modification between transformations into the model is invertible at an object that has an
evaluation into the unit: the tensor, unit and naturality equations make its value a unit. -/
theorem isIso_app_of_evaluation {B : SymMonBicat.{w, v, u}} {x y : B.carrier}
    (ev : B.monoidal.tensorObj x y ⟶ B.monoidal.tensorUnit.unit)
    {Z Z' : SymmetricMonoidalHomomorphism B prodSym} {θ θ' : SymmetricMonoidalTransformation Z Z'}
    (m : θ.Modification θ') : IsIso (m.app x) := by
  have ht : val (m.app x) * val (m.app y) * val (θ'.tensorMod x y).hom =
      val (θ.tensorMod x y).hom * val (m.app (B.monoidal.tensorObj x y)) :=
    congrArg val (m.tensor_comm x y)
  have hu : val (m.app B.monoidal.tensorUnit.unit) * val θ'.unitMod.hom = val θ.unitMod.hom :=
    congrArg val m.unit_comm
  have hn : val (m.app B.monoidal.tensorUnit.unit) * val (θ'.naturality ev).hom =
      val (θ.naturality ev).hom * val (m.app (B.monoidal.tensorObj x y)) :=
    congrArg val (m.naturality ev)
  have hcell : ∀ {a b : PModel} {f g : a ⟶ b} (e : f ≅ g), IsUnit (val e.hom) := fun e =>
    IsUnit.of_mul_eq_one _ (val_hom_mul_val_inv e)
  have h₁ : IsUnit (val (m.app B.monoidal.tensorUnit.unit)) :=
    isUnit_of_mul_isUnit_left (hu ▸ hcell θ.unitMod)
  have h₂ : IsUnit (val (m.app (B.monoidal.tensorObj x y))) :=
    isUnit_of_mul_isUnit_right (hn ▸ h₁.mul (hcell (θ'.naturality ev)))
  have h₃ : IsUnit (val (m.app x)) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left
      (ht ▸ (hcell (θ.tensorMod x y)).mul h₂))
  exact (signIso (PCell₂.eq (m.app x)) (val (m.app x))
    (Int.isUnit_mul_self h₃)).isIso_hom

end CategoryTheory.Bicategory.ProductModel
