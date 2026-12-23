/-
The gluing at a puncture is a universal shift.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureShiftExists
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureShiftUnique
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftUniversal

/-!
# The gluing at a puncture is a universal shift

In a factorization homology of marked surfaces the gluing of the punctured surface and the marked
plane, read in the category of the glued surface, is a universal shift between the attachments at
the puncture and at the marked point.

* `exists_isUniversal_punctureShift`: the universal shift.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor MarkedPointSurface

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hFH : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} [Small.{w} S] {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {A T₀ : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A)
  (eT : readObj (markedData 𝔾) ⟨markedOne (ofChart e), trivial⟩ = single T₀)
  (hslit : ∀ {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V) x y P m,
    (markedLayerGlue h hFH.2.2.1 hr D x y).IsSlitProduct
      (ringFilling h hFH.2.2.1 hr (R := roundAttachments h hFH.2.2.1 hr hA) (Iso.refl _)
        (Iso.refl _)) P m)

attribute [local instance] markedPreadditive markedLinear

include hslit in
/-- **The gluing at a puncture is a universal shift.** -/
theorem exists_isUniversal_punctureShift :
    ∃ Q : MarkedShift (punctureAttachments h hFH.2.2.1 hr hA) k T₀.carrier,
      Q.IsUniversal ∧ Q.functor =
        (pairPairing h hFH.2.2.1 (unmarked S') markedPlane).along
            (V := ⟨markedOne (ofChart e), trivial⟩) (glueMu hr) ⋙
          (Functor.whiskeringRight _ _ _).obj (oneEval eT) := by
  obtain ⟨P₀, eO⟩ := exists_eq_single
    (card_markedData h ⟨markedOne (unmarked S'), trivial⟩)
  obtain ⟨M₀, eN⟩ := exists_eq_single (card_markedData h ⟨markedOne markedPlane, trivial⟩)
  exact ⟨punctureShiftValue h hFH.2.2.1 hr hA eO eN eT,
    ⟨exists_factor_punctureShiftValue h hFH.2.2.1 hr hA eO eN eT hFH hslit,
      nonempty_iso_id_of_punctureShiftValue h hFH hr hA hslit eT eO eN⟩, rfl⟩

end FactorizationHomology.Bridge

end
