/-
Boundaries at curves which come from no labels.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowHead
import Canon.FusionFieldTheory.Proofs.Extension.RowImage
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PairingCap

/-!
# Boundaries at curves from no labels

Over no labels every 1-morphism is invertible and maps of labels keep invertible 1-morphisms. So
at the image of a curve over no labels some boundary is invertible, and with it that to any pin.

## Main results

* `FusionFieldTheory.Extension.exists_isInvertible_boundary`: **the invertible boundary.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ} (g : @Quiver.Hom SegalGamma _ (0 : ℕ) m)
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk 0 (cellIndex 0 0))}
  {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {u₀ : levelPoint (pinned (labelCells M 0)) 0} {u : levelPoint (pinned (labelCells M m)) 0}
  {e a : LabelBicat hM m}

/-- **The invertible boundary.** At the image of a curve over no labels the boundary from the
image of a pin of the head to every pin is invertible. -/
theorem exists_isInvertible_boundary (hW₀ : IsStrictBoundary φ W 0 h₀)
    (hW : IsStrictBoundary φ W m h₁) (hu₀ : imageAt (pinnedι _) u₀ = headValue h₀ 0)
    (hu : imageAt (pinnedι _) u = headValue h₁ 0) (hg : labelPin g u₀ = u)
    (hue : markOf (pinnedMark _) u = e.mark) (ζ : (F.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌)
    {x : levelPoint (pinned (labelCells M m)) 0}
    (hx : imageAt (pinnedι _) x = (curveCells φ m 0 0).app (op ⦋0⦌) (labelCut g ζ))
    (hxa : markOf (pinnedMark _) x = a.mark) :
    ∃ P : e ⟶ a, IsBoundary W u (labelCut g ζ) x P.edge ∧ IsInvertible P := by
  let y : levelPoint (labelCells M 0) 0 := (curveCells φ 0 0 0).app (op ⦋0⦌) ζ
  let e₀ : LabelBicat hM (0 : ℕ) := ⟨markOf (pinnedMark _) u₀⟩
  let a₀ : LabelBicat hM (0 : ℕ) := ⟨y⟩
  have hy : imageAt (pinnedι _) (pinPoint y) = y := mapPoint_pinnedι_pinPoint y
  obtain ⟨F₀, hF₀⟩ := exists_isBoundary (a := a₀) (e := e₀) hW₀ hu₀ rfl (x := pinPoint y) (κ := ζ)
    hy (markOf_pinPoint y)
  have he : (labelMap hM g).obj e₀ = e := by
    have h := (markOf_labelPin g (a := e₀) rfl (x := u₀) rfl).symm.trans
      ((congrArg (markOf _) hg).trans hue)
    exact congrArg MarkedBicat.mk h
  let a' : LabelBicat hM m := (labelMap hM g).obj a₀
  have hinv : IsInvertible ((labelHom hM g he (rfl : _ = a')).obj F₀) := by
    have h₀' : IsInvertible F₀ := UnderUnits.isInvertible_noLabel F₀
    revert he
    rintro rfl
    exact BicatCoslice.isInvertible_map (labelMap hM g) h₀'
  have hF' : IsBoundary W u (labelCut g ζ) (labelPin g (pinPoint y))
      ((labelHom hM g he (rfl : _ = a')).obj F₀).edge := by
    rw [edge_labelHom hM g he rfl, ← hg]
    exact hF₀.map_label g
  obtain ⟨P, hP⟩ := exists_isBoundary (a := a) (e := e) hW hu hue hx hxa
  obtain ⟨Q, V, -, hQ, -, hV⟩ := exists_pinChangeRow hW hu hx (imageAt_labelPin_eq g hy) hxa
    (markOf_labelPin g (a := a₀) rfl (markOf_pinPoint y)) hP hF'
  exact ⟨P, hP, (hinv.comp hQ).of_iso (asIso V)⟩

end FusionFieldTheory.Extension
