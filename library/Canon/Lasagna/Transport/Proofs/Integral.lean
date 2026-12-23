/-
The skein lasagna module of the 4-ball over the integers: proof.
-/
import Canon.Lasagna.Transport.Statements
import Canon.Lemmas.KhovanovStudies.LasagnaIntegral.Proofs.Exists
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Proofs.UnitBall

/-!
# The skein lasagna module of the 4-ball is link homology: proof

## Main results

* `Lasagna.skeinModule_unitBall_eq_linkHomology_proved`: the proof.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

-- So that model spaces get the charted space structure that they have in the statement.
attribute [local instance 2000] chartedSpaceSelf

/-- Proof of `Lasagna.skeinModule_unitBall_eq_linkHomology`.

Route: the source's proof of the example, for any lasagna algebra, in
`Lasagna.skeinModule_unitBall_eq_linkHomology_of_algebra`: evaluation is well defined on classes
(`Lasagna.IsUnitBall.exists_evaluationMap`), onto by radial fillings
(`Lasagna.Diagram.exists_isRadial`), and one to one as a class is that of a radial filling
(`Lasagna.IsUnitBall.mk_eq_of_split`). It cites the theorem that link homology is a lasagna algebra,
for `N ≥ 2` `KhovanovStudies.LasagnaIntegral.exists_isFoamKhRAlgebra`. Of what the published proof of
that theorem cites, functoriality in space is `FurtherProofs.LasagnaAlgebra.hasLinkMaps`, with one
map for every movie (`FloerLinks.TwoColours.hasOneMovieMap`), the sweep-around property is
`FurtherProofs.LasagnaAlgebra.sphereBlind`, and monoidality, by the Künneth theorem over the
integers, is `KhovanovStudies.RingMachine.mirrorSplitProduct`. Departures: the source joins the inner
balls by a tree outside the surface, and here their links are multiplied in one by one, in any order
(`KhovanovStudies.RingMachine.CappedSystem.fold_independent`); the source compares identifications of a
ball with space by families of diffeomorphisms and movie moves, and here such an identification
moves the link, the choice of the motion being harmless as full turns have the identity as their map
(`FurtherProofs.LasagnaAlgebra.forgetsTurns`); the source treats every `N ≥ 1` at once, and here
the algebra of one colour is constructed separately
(`KhovanovStudies.LasagnaOne.exists_isFoamKhRAlgebra_one`). -/
theorem skeinModule_unitBall_eq_linkHomology_proved {N : ℕ} (hN : 1 ≤ N) :
    (∃ A : Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ A : Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A → ∀ {W : Type} [TopologicalSpace W]
      [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
      (o : Manifold.Orientation (𝓡∂ 4) W) (j : W → EuclideanSpace ℝ (Fin 4)), IsUnitBall o j →
    ∀ (L : OrientedFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (bd : OrientedFramedLink (𝓡∂ 4) W)
      (K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))), bd.IsMappedTo j K →
      L.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (x : EuclideanSpace ℝ (Fin 4))) K →
    (∀ r : ℝ, 0 < r → r < 1 → ∃ (D : Diagram (fun _ : Unit => L) L)
      (F : Filling o bd fun _ : Fin 1 => L), D.IsRadial ∧
      IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface ∧
      ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun q = r • q) ∧
    ∀ (D : Diagram (fun _ : Unit => L) L) (F : Filling o bd fun _ : Fin 1 => L), D.IsRadial →
      IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface →
      ∃ Φ : (⨁ p, A.space L p) ≃+ SkeinModule A o bd,
        (∀ p (v : A.space L p), Φ (DirectSum.of (fun p => A.space L p) p v) =
          SkeinModule.mk ⟨1, fun _ => L, F, fun _ => p, fun _ => v⟩) ∧
        ∀ p, Φ '' Set.range (DirectSum.of (fun p => A.space L p) p) =
          SkeinModule.gradedPiece A o bd p :=
  KhovanovStudies.LasagnaOne.skeinModule_unitBall_of_two_le
    (fun _ h => KhovanovStudies.LasagnaIntegral.exists_isFoamKhRAlgebra h) hN

end Lasagna

end
