/-
The passage of a pair as a square.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.ColourMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadSquares

/-!
# The passage of a pair as a square

## Main results

* `Push.tensor_id_square`: a square with an identity in front.
* `Push.pairPass_eq`: the passage of a pair is its square.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (compTensorLeft tensorIso tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- A square with an identity in front, read by the comparisons of composites. -/
theorem tensor_id_square {M : Type*} [Bicategory M] [Canon.SymmetricMonoidalBicategory M] (l : M)
    {a a' b b' : M} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) :
    BicatSquare.tensor (BicatSquare.id (𝟙 l)) s =
      compTensorLeft l f v ≪≫ tensorIso (Iso.refl _) s ≪≫ (compTensorLeft l u g).symm := by
  ext
  simp [BicatSquare.tensor, BicatSquare.id, unitors_equal, tensorHom,
    ← PrelaxFunctor.map₂_comp_assoc]

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The passage of a pair along a 1-cell which carries its two colours is the square of the
pair. -/
theorem pairPass_eq {q r : ℕ} {F : Forest.slots D.obj q ⟶ Forest.slots D.obj r} {a b : Fin q}
    {a' b' : Fin r} {fa : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul r a') F}
    {fb : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul r b') F} :
    pairPass D fa fb = Forest.pairSquare (D.unit ≫ D.comul) fa fb := by
  simp only [pairPass, Forest.pairSquare, tensor_id_square]

end BordismPresentation.Push
