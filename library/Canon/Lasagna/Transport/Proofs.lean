/-
Diffeomorphism invariance of skein lasagna modules: proof.
-/
import Canon.Lasagna.Transport.Statements
import Canon.Lasagna.Transport.Proofs.Existence
import Canon.Lasagna.Transport.Proofs.Invariance

/-!
# Diffeomorphism invariance of skein lasagna modules: proof

Functorial link homology over the integers is a lasagna algebra, and the image of a filling under
an orientation-preserving diffeomorphism has the same links and labels, so that its class depends
only on the balls, the surface, the orientation and the framing.

## Main results

* `Lasagna.skeinModule_diffeomorph_invariance_proved`: the proof.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

/-- Proof of `Lasagna.skeinModule_diffeomorph_invariance`.

Route: the source announces the invariance and writes no proof of it.  Here fillings are pushed
forward; this carries relators to relators and is inverted by the inverse diffeomorphism
(`Lasagna.SkeinModule.exists_linearEquiv_push`), and another image of a filling has the same class
(`Lasagna.SkeinModule.mk_eq_of_eqOn_balls`).  The module is made from the source's theorem that link
homology is a lasagna algebra, for `N ≥ 2` `KhovanovStudies.LasagnaIntegral.exists_isFoamKhRAlgebra`.
Of what the published proof of that theorem cites, functoriality in space is
`FurtherProofs.LasagnaAlgebra.hasLinkMaps`, with one map for every movie
(`FloerLinks.TwoColours.hasOneMovieMap`), the sweep-around property is
`FurtherProofs.LasagnaAlgebra.sphereBlind`, and monoidality, by the Künneth theorem over the
integers, is `KhovanovStudies.RingMachine.mirrorSplitProduct`.  Departures: the source compares
identifications of a ball with space by families of diffeomorphisms and movie moves, and here the
link is moved instead; the choice of the motion is harmless, as full turns have the identity as
their map (`FurtherProofs.LasagnaAlgebra.forgetsTurns`).  The source treats every `N ≥ 1` at once,
and here the algebra of one pigment is constructed separately
(`KhovanovStudies.LasagnaOne.exists_isFoamKhRAlgebra_one`). -/
theorem skeinModule_diffeomorph_invariance_proved {N : ℕ} (hN : 1 ≤ N) :
    (∃ A : Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ {R : Type} [CommRing R] (A : Theory.{0} R N) {W W' : Type} [TopologicalSpace W] [T2Space W]
      [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace W']
      [T2Space W'] [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
      (o : Manifold.Orientation (𝓡∂ 4) W) (o' : Manifold.Orientation (𝓡∂ 4) W')
      (bd : OrientedFramedLink (𝓡∂ 4) W) (bd' : OrientedFramedLink (𝓡∂ 4) W')
      (f : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'), o.Preserves o' f → bd.IsMappedTo f bd' →
    ∃ Φ : SkeinModule A o bd ≃ₗ[R] SkeinModule A o' bd',
      (∀ p, Submodule.map (Φ : SkeinModule A o bd →ₗ[R] SkeinModule A o' bd')
          (SkeinModule.gradedPiece A o bd p) = SkeinModule.gradedPiece A o' bd' p) ∧
      (∀ F : LabelledFilling A o bd, ∃ G : Filling o' bd' F.link,
        IsImageUnder f F.filling.ball F.filling.surface G.ball G.surface) ∧
      ∀ (F : LabelledFilling A o bd) (G : Filling o' bd' F.link),
        IsImageUnder f F.filling.ball F.filling.surface G.ball G.surface →
        Φ (SkeinModule.mk F) =
          SkeinModule.mk ⟨F.numBalls, F.link, G, F.labelDegree, F.label⟩ :=
  ⟨StatementNotions.exists_isFoamKhRAlgebra_of_one_le hN ℤ,
    fun A _ _ _ _ _ _ _ _ _ _ o o' bd bd' f hf hbd =>
      StatementNotions.exists_skeinModule_linearEquiv A o o' bd bd' f hf hbd⟩

end Lasagna

end
