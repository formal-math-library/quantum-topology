/-
Adjoints of 2-morphisms of a presented `BrFus`.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.ExistenceProducts
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Detection
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.StandardAdjunctions
import Canon.Lemmas.BraidedDualizability.TwoCells.Constraints

/-!
# Adjoints of 2-morphisms

* `BraidedDualizability.TwoCells.isLeftAdjoint_and_isRightAdjoint_label`: in the bicategory of
  labelled 2-morphisms between two objects of a presented `BrFus` every 1-morphism has both
  adjoints.
-/

universe u v w w' u'

namespace BraidedDualizability.TwoCells

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A} {X Y : S.Obj}
  {B : Type u'} [Bicategory.{w, w'} B] {K : Comparison (isComplete_oneHom P X Y) B}

/-- **Adjoints of 2-morphisms.** In a presented `BrFus` every labelled 2-morphism has both
adjoints. -/
theorem isLeftAdjoint_and_isRightAdjoint_label (hS : S.IsBrFus)
    {i j : (twoLabels P X Y).Bicat K} (f : i ⟶ j) : IsLeftAdjoint f ∧ IsRightAdjoint f := by
  have := hS.1
  obtain ⟨W, -, ⟨π⟩⟩ := Closure.exists_obj_product (S := S) X.1 Y.1.bop X.2
    (obj_bop_of_isBrFus hS Y.2)
  exact isLeftAdjoint_and_isRightAdjoint (base π hS K)
    (fun f => (exists_isSplitPair P K hS f).1) (fun g => (exists_isSplitPair P K hS g).2)
    (fun s z h => isIso_of_comp_eq_id hS s z h) (fun z h => isIso_of_points hS π z h)
    (fun D => exists_cover_isIso hS π D) f

end BraidedDualizability.TwoCells
