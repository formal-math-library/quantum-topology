/-
Dual pairs in the symmetric monoidal bicategory of integers.
-/
import Canon.Lemmas.Bicategory.IntegerModelAdjunction
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject

/-!
# Dual pairs in the integer model

In the symmetric monoidal bicategory of integers `IntegerModel.intSym` every object is
dualizable, and the cells of a dual pair are integers:

* `IntegerModel.dualPair a e α β`: the dual pair `(a, -a)` whose evaluation has degree `e`, whose
  coevaluation has degree `-e`, and whose cusp isomorphisms have the values `α` and `β`.
* `IntegerModel.deg_ev_add_deg_coev`: in every dual pair of the model the degrees of the
  evaluation and of the coevaluation are opposite.
* `IntegerModel.hasAllAdjoints`, `IntegerModel.isFullyDualizableObject`: every 1-cell has all
  adjoints and every object is fully dualizable.

With the adjunctions of `Canon.Lemmas.Bicategory.IntegerModelAdjunction` (every 1-cell `f` has
the right adjoint `negCell f`, with a unit of any value) these data test the direction of every
cell in a pasting built from a dual pair and the adjoints of its evaluation and coevaluation: an
equation between composite 2-cells of the model holds exactly when the values add up to the same
integer on both sides.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.IntegerModel

/-- The dual pair `(a, -a)` of the integer model with evaluation of degree `e`, coevaluation of
degree `-e` and cusp isomorphisms of values `α` and `β`. -/
def dualPair (a e α β : ℤ) : (intSym.{0}).monoidal.DualPair where
  left := ⟨a⟩
  right := ⟨-a⟩
  ev := GCell₁.mk (show a + -a = 0 by ring) e
  coev := GCell₁.mk (show (0 : ℤ) = -a + a by ring) (-e)
  cuspLeft := isoOfInt (by
    show ((0 : ℤ) + ((0 + -e) + (0 + ((e + 0) + 0)))) = 0
    ring) α
  cuspRight := isoOfInt (by
    show ((0 : ℤ) + ((-e + 0) + (0 + ((0 + e) + 0)))) = 0
    ring) β

/-- The evaluation of `dualPair a e α β` has degree `e`. -/
theorem deg_dualPair_ev (a e α β : ℤ) : deg (dualPair a e α β).ev = e := rfl

/-- The coevaluation of `dualPair a e α β` has degree `-e`. -/
theorem deg_dualPair_coev (a e α β : ℤ) : deg (dualPair a e α β).coev = -e := rfl

/-- The left cusp isomorphism of `dualPair a e α β` has value `α`. -/
theorem val_dualPair_cuspLeft (a e α β : ℤ) : val (dualPair a e α β).cuspLeft.hom = α := rfl

/-- The right cusp isomorphism of `dualPair a e α β` has value `β`. -/
theorem val_dualPair_cuspRight (a e α β : ℤ) : val (dualPair a e α β).cuspRight.hom = β := rfl

/-- In every dual pair of the integer model the evaluation and the coevaluation have opposite
degrees: the left cusp path has the degree of the identity. -/
theorem deg_ev_add_deg_coev (P : (intSym.{0}).monoidal.DualPair) :
    deg P.ev + deg P.coev = 0 := by
  have h : (0 : ℤ) + ((0 + deg P.coev) + (0 + ((deg P.ev + 0) + 0))) = 0 :=
    GCell₂.eq P.cuspLeft.hom
  omega

/-- Every 1-cell of the integer model has all adjoints: the 1-cell of the opposite degree is its
left adjoint and its right adjoint. -/
theorem hasAllAdjoints {a b : GModel.{0}} (f : a ⟶ b) : HasAllAdjoints f := by
  refine ⟨fun _ _ _ => True, fun x y g _ =>
    ⟨⟨negCell g, trivial, ⟨?_⟩⟩, ⟨negCell g, trivial, ⟨adjOfInt g 0⟩⟩⟩, trivial⟩
  have h : negCell (negCell g) = g := hom_ext (neg_neg _)
  have adj := adjOfInt (negCell g) 0
  rwa [h] at adj

/-- Every object of the integer model is fully dualizable. -/
theorem isFullyDualizableObject (a : GModel.{0}) :
    (intSym.{0}).monoidal.IsFullyDualizableObject a :=
  ⟨dualPair a.n 0 0 0, rfl, hasAllAdjoints _, hasAllAdjoints _⟩

end CategoryTheory.Bicategory.IntegerModel
