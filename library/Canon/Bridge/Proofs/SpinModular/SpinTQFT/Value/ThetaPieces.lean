/-
The values of θ_p on closed linked bordisms, computed on pieces.
-/
import Canon.Bridge.Proofs.Bordism.EmptyEnds
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Pieces
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue

/-!
# `θ_p` of a closed linked bordism on its pieces

A closed linked bordism between surfaces without points is read as one between empty surfaces.
Its value of `θ_p` is the power of `κ` of its weight times values of the pieces of any cover with
the parts of the link they carry.

## Main results

* `Canon.LinkedBordism.ClosedPieces.exists_eq_thetaValue`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.LinkedBordism.ClosedPieces

/-- **The value of `θ_p` on pieces.** -/
theorem exists_eq_thetaValue {S T : ExtendedSurface} [IsEmpty S.surface.carrier]
    [IsEmpty T.surface.carrier] {W : LinkedBordism S T} (D : W.ClosedPieces) {p : ℕ} {a : ℂˣ}
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ V, LinkedBordism.IsThetaValue p a V (θ V)) :
    ∃ v : Fin D.n → ℂ, (∀ l, (D.piece l).IsPairValue p a (D.link l) (v l)) ∧
      θ W.withEmptySource.withEmptyTarget = LinkDiagram.bhmvKappa p a ^ W.weight * ∏ l, v l := by
  obtain ⟨K, v, hK, hv, e⟩ := IsThetaValue.exists_links
    (W := W.withEmptySource.withEmptyTarget) (M := D.piece) (f := D.map) D.isEmbedding
    D.disjoint D.cover (hθ _)
  refine ⟨v, fun l => (hv l).of_diffeomorph
    (φ := Diffeomorph.refl (𝓡 3) (D.piece l).carrier ∞) (isOrientationPreserving_id _) ?_, e⟩
  show tangentMap (𝓡 3) (𝓡 3) id '' (K l).support = (D.link l).support
  rw [tangentMap_id, image_id, hK l]
  exact (D.support_link l).symm

end Canon.LinkedBordism.ClosedPieces

end
