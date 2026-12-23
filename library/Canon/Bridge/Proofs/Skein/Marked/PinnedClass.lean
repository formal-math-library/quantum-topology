/-
Classes of framed curves with ends over `B` are the classes of links of the marked surface.
-/
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Bridge.Proofs.Skein.Marked.Pinning
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.LinkSpan

/-!
# Classes of framed curves and classes of links of a marked surface

When `B` is dual to the marked points, lowering the heights into `(0, 1)` is a bijection from the
isotopy classes of framed curves of `(F, B)` onto the classes of links of the marked surface.

## Main definitions and results

* `Skein.MarkedBridge.lowerClass`, `Skein.MarkedBridge.bijective_lowerClass`.
-/

noncomputable section

open Canon Canon.Skein Function
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- The class of the tangle of a system of framed curves, among the classes of links. -/
def lowerClass (hB : IsDual S B) :
    Quot (MarkedCurves.IsStep (F := S.carrier) (B := B)) → S.linkClasses :=
  Quot.lift
    (fun T => ⟨TangleClass.mk (T.toTangle hB),
      Submonoid.subset_closure ⟨_, T.isLink_toTangle hB, rfl⟩⟩)
    fun _ _ h => Subtype.ext (Quotient.sound (Relation.EqvGen.rel _ _ (h.toTangle hB)))

/-- On a system of framed curves it lowers the heights. -/
theorem coe_lowerClass_mk (hB : IsDual S B) (T : MarkedCurves S.carrier B) :
    (lowerClass hB (Quot.mk _ T) : TangleClass S.punctured) = TangleClass.mk (T.toTangle hB) :=
  rfl

/-- **The classes of framed curves are the classes of links.** -/
theorem bijective_lowerClass (hB : IsDual S B) : Bijective (lowerClass hB) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T⟩ ⟨T'⟩ h
    have hi : (T.toTangle hB).IsIsotopic (T'.toTangle hB) :=
      Quotient.exact (congrArg Subtype.val h)
    have hp := (isPinnedStep_of_isIsotopic hB (T.isLink_toTangle hB) (T.endsOver_toTangle hB)
      (T'.endsOver_toTangle hB) hi).curvesOf hB (T.endsOver_toTangle hB) (T'.endsOver_toTangle hB)
    calc Quot.mk _ T = Quot.mk _ (curvesOf hB (T.toTangle hB) (T.endsOver_toTangle hB)) :=
          (Quot.sound (isStep_curvesOf_toTangle hB T)).symm
      _ = Quot.mk _ (curvesOf hB (T'.toTangle hB) (T'.endsOver_toTangle hB)) := Quot.sound hp
      _ = Quot.mk _ T' := Quot.sound (isStep_curvesOf_toTangle hB T')
  · rintro ⟨x, hx⟩
    obtain ⟨α, hα, rfl⟩ := MarkedSurface.exists_isLink_of_mem_linkClasses hx
    obtain ⟨β, hαβ, hβ, hβB⟩ := exists_isIsotopic_endsOver hB hα
    exact ⟨Quot.mk _ (curvesOf hB β hβB), Subtype.ext ((Quotient.sound
      (Relation.EqvGen.rel _ _ (isotopyStep_toTangle_curvesOf hB β hβB hβ.1))).trans (Quotient.sound
          hαβ).symm)⟩

end Skein.MarkedBridge
