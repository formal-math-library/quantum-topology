/-
Skein lasagna modules of any lasagna algebra are invariant under diffeomorphisms.
-/
import Canon.Lemmas.Lasagna.Transport.SkeinModule

/-!
# Diffeomorphism invariance, for every lasagna algebra

An orientation-preserving diffeomorphism of oriented manifolds that carries the boundary link of
one to that of the other gives an isomorphism of skein lasagna modules that keeps bidegrees and
sends the class of a labelled filling to the class of each image of it with the same labels.  This
uses only the axioms of a lasagna algebra.

## Main results

* `StatementNotions.exists_skeinModule_linearEquiv`
-/

open scoped Manifold ContDiff
open Lasagna

noncomputable section

namespace StatementNotions

universe u v w

/-- **Diffeomorphism invariance of skein lasagna modules**, for every lasagna algebra over every
commutative ring and for manifolds with any model: fillings have images, and an isomorphism that
keeps bidegrees sends the class of a filling to the class of each of its images. -/
theorem exists_skeinModule_linearEquiv {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I ∞ W] [T2Space W]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {W' : Type u} [TopologicalSpace W'] [ChartedSpace H' W']
    [IsManifold I' ∞ W'] [T2Space W']
    (o : Manifold.Orientation I W) (o' : Manifold.Orientation I' W')
    (bd : OrientedFramedLink I W) (bd' : OrientedFramedLink I' W')
    (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f) (hbd : bd.IsMappedTo f bd') :
    ∃ Φ : SkeinModule A o bd ≃ₗ[R] SkeinModule A o' bd',
      (∀ p, Submodule.map (Φ : SkeinModule A o bd →ₗ[R] SkeinModule A o' bd')
          (SkeinModule.gradedPiece A o bd p) = SkeinModule.gradedPiece A o' bd' p) ∧
      (∀ F : LabelledFilling A o bd, ∃ G : Filling o' bd' F.link,
        IsImageUnder f F.filling.ball F.filling.surface G.ball G.surface) ∧
      ∀ (F : LabelledFilling A o bd) (G : Filling o' bd' F.link),
        IsImageUnder f F.filling.ball F.filling.surface G.ball G.surface →
        Φ (SkeinModule.mk F) =
          SkeinModule.mk ⟨F.numBalls, F.link, G, F.labelDegree, F.label⟩ := by
  obtain ⟨Φ, hΦ, hgr⟩ := SkeinModule.exists_linearEquiv_push (A := A) f hf hbd
  refine ⟨Φ, hgr, fun F => ⟨F.filling.push f hf hbd, fun _ _ _ => rfl, rfl, rfl, rfl⟩,
    fun F G hG => (hΦ F).trans ?_⟩
  obtain ⟨hb, hc, hfr, hn⟩ := hG
  exact SkeinModule.mk_eq_of_eqOn_balls hb hc hfr hn F.labelDegree F.label

end StatementNotions

end
