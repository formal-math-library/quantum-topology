/-
The skein lasagna module of the 4-ball, for any lasagna algebra.
-/
import Canon.Lasagna.Transport.Statements
import Canon.Models.LasagnaBall.Equiv

/-!
# The skein lasagna module of the 4-ball is link homology, for a lasagna algebra

## Main results

* `Lasagna.skeinModule_unitBall_eq_linkHomology_of_algebra`: the isomorphism, for any algebra.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

-- So that model spaces get the charted space structure that they have in the statement.
attribute [local instance 2000] chartedSpaceSelf

/-- The part of `Lasagna.skeinModule_unitBall_eq_linkHomology` after the existence of the algebra,
for a lasagna algebra over any commutative ring.

Route: the source's proof of the example on p.28, with evaluation as the inverse. That equivalent
fillings have equal evaluation (the source cites its theorem that link homology is a lasagna
algebra, here the axioms of `Theory`) is `IsUnitBall.exists_evaluationMap`; that every label is the
evaluation of a radial filling is `Diagram.exists_isRadial` with `Theory.evaluate_radial'`; the
equivalence of a filling with the radial filling of its evaluation, asserted in the source, is
carried out by straightening near the boundary (`Diagram.exists_isStraight_image`), invariance under
isotopy (`IsUnitBall.mk_eq_of_isImageUnder`) and insertion of the split diagram
(`IsUnitBall.mk_eq_of_split`). Departure: only the axioms of a lasagna algebra are used. -/
theorem skeinModule_unitBall_eq_linkHomology_of_algebra {R : Type} [CommRing R] {N : ℕ}
    (A : Theory.{0} R N) {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (o : Manifold.Orientation (𝓡∂ 4) W) (j : W → EuclideanSpace ℝ (Fin 4))
    (hj : IsUnitBall o j)
    (L : OrientedFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (bd : OrientedFramedLink (𝓡∂ 4) W)
    (K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (hbd : bd.IsMappedTo j K)
    (hL : L.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) K) :
    (∀ r : ℝ, 0 < r → r < 1 → ∃ (D : Diagram (fun _ : Unit => L) L)
      (F : Filling o bd fun _ : Fin 1 => L), D.IsRadial ∧
      IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface ∧
      ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun q = r • q) ∧
    ∀ (D : Diagram (fun _ : Unit => L) L) (F : Filling o bd fun _ : Fin 1 => L), D.IsRadial →
      IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface →
      ∃ Φ : (⨁ p, A.space L p) ≃ₗ[R] SkeinModule A o bd,
        (∀ p (v : A.space L p), Φ (DirectSum.of (fun p => A.space L p) p v) =
          SkeinModule.mk ⟨1, fun _ => L, F, fun _ => p, fun _ => v⟩) ∧
        ∀ p, Submodule.map (Φ : (⨁ p, A.space L p) →ₗ[R] SkeinModule A o bd)
            (LinearMap.range (DirectSum.lof R (ℤ × ℤ) (fun p => A.space L p) p)) =
          SkeinModule.gradedPiece A o bd p :=
  skeinModule_unitBall_equiv A o j hj L bd K hbd hL

end Lasagna

end
