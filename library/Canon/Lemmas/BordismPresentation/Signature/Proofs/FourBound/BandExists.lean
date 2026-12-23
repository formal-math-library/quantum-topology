/-
A band of saddles is a surgery and its handles.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.Band
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandGluing

/-!
# A band of saddles is a surgery and its handles

After conjugating the second planes of some boxes the feet of a band of saddles are a surgery
gluing, and the larger filling is the smaller one extended by the handles of this surgery.

## Main results

* `BordismPresentation.Signature.IsFlowBand.exists_iso`.
-/

open scoped Manifold ContDiff Topology
open Canon
open Canon.Link (discFlip)

noncomputable section

namespace BordismPresentation.Signature.IsFlowBand

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
  {o : Manifold.Orientation (𝓡 4) X}
  {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {A K A' K' : Set X}
  {Y Y' : BordismB.ClosedOrientedManifold 3} {κ : Y.carrier → X} {κ' : Y'.carrier → X}
  {J : Type} {c : J → ℂ × ℂ → X} [Nonempty Y.carrier] [Nonempty Y'.carrier]

/-- The filling by the larger part of a band of saddles is the filling by the smaller one
extended by the handles of a surgery. -/
theorem exists_iso [Finite J] (hA : IsFlowEnd φ V o A K κ) (hA' : IsFlowEnd φ V o A' K' κ')
    (h : IsFlowBand φ A A' κ κ' c) :
    ∃ (τ : J → Circle × ℂ → Y.carrier) (σ : J → Circle × ℂ → Y'.carrier)
      (ψ : Y.carrier → Y'.carrier)
      (g : IsFramedSurgeryGluing Y.toOther.orientation Y'.toOther.orientation τ σ ψ),
      Nonempty (Filling.Iso (hA.filling.extend (handleCobordism g)) hA'.filling) := by
  obtain ⟨b, hb⟩ := h.exists_flip hA
  have h' := h.comp_discFlip b
  obtain ⟨C, M, S, D, hS⟩ := h'.exists_bandTime hA hA'
  exact ⟨_, _, _, h'.isFramedSurgeryGluing hA hA' hb fun y hy =>
      h'.preservesAt_exitMap hA hA' hS hy,
    h'.nonempty_iso_extend hA hA' _⟩

end BordismPresentation.Signature.IsFlowBand

end
