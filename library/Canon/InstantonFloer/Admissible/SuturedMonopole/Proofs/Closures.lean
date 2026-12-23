/-
Sutured instanton and monopole homology do not depend on the closure: the proof.
-/
import Canon.InstantonFloer.Admissible.SuturedMonopole.Statements
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureIndependence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.AllLaws

/-!
# Independence of the closure: the proof

The laws of instanton homology and those of monopole homology give the isomorphisms between the
groups of two closures.

## Main results

* `InstantonFloer.Admissible.nonempty_linearEquiv_closures_proved`
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace InstantonFloer.Admissible

/-- **Independence of the closure**, proved.

Route: for closures of one genus, the argument of Kronheimer and Mrowka. Excision, which they take
from Floer and prove for monopoles, is `FurtherProofs.InstantonKnot.Excision.multiplies` and, for
monopoles, `FurtherProofs.MonopoleKnot.Values.excision`. The top summand of a surface times a
circle is a line (`FurtherProofs.InstantonKnot.ValueLaws.finrank_topEigenspace`), for monopoles
`ℤ` (`FurtherProofs.MonopoleKnot.Values.nonempty_equiv_int_of_product`), and by excision so is
that of a surface bundle (`FurtherProofs.MonopoleKnot.Laws.exists_isHomologySum_mappingTorus`).
With a bundle as second manifold excision shows that closures of the same genus have isomorphic
groups (`FurtherProofs.InstantonKnot.Marked.IsBundleSum.hasSameSummands`,
`FurtherProofs.MonopoleKnot.Laws.nonempty_equiv_of_areReglued`).

Departures: the genus is not raised step by step by excision along tori. So local coefficients, for
instantons a second line bundle, are not needed, nor are the excision theorem, the value for
products and the Künneth theorem for them. Two closures are compared with a third one, whose
surface has the class of some copies of theirs and a torus
(`FurtherProofs.InstantonKnot.joined_closures`,
`FurtherProofs.MonopoleKnot.Laws.nonempty_equiv_closures`). The torus changes nothing: its
operator has no other eigenvalue than zero
(`FurtherProofs.InstantonKnot.IsNull.maxGenEigenspace_le`), and the monopole groups vanish where
it has another value (`FurtherProofs.MonopoleKnot.Values.subsingleton_of_lt_abs`). The value for a
bundle is found without the duality that the source uses. The eigenvalues for a surface times a
circle, quoted from Muñoz, come from surgery triangles and from the surfaces of genus one and two
(`FurtherProofs.InstantonKnot.ValueLaws.laws`). -/
theorem nonempty_linearEquiv_closures_proved
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
    (γ : Sutured.SuturedManifold o) (hγ : γ.IsBalanced) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y),
        2 ≤ C.genus ∧ C.HasNonseparatingCurve ∧ IsStandardCurve C w) ∧
      ∀ (Y Y' : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
        [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
        [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [CompactSpace Y']
        (oY : Manifold.Orientation (𝓡 3) Y) (oY' : Manifold.Orientation (𝓡 3) Y')
        (C : γ.Closure oY) (C' : γ.Closure oY'),
        2 ≤ C.genus → C.HasNonseparatingCurve → 2 ≤ C'.genus → C'.HasNonseparatingCurve →
          ((∃ w, IsOddCurve C w) ∧
            (∀ w, IsOddCurve C w →
              (∃ a : FloerData oY w, Nonempty (OrientationData a)) ∧
              ∀ (a : FloerData oY w) (d : OrientationData a),
                FiniteDimensional ℂ ↥(d.suturedHomology C) ∧
                  d.suturedHomology C =
                    Module.End.maxGenEigenspace (d.mu C.dual) (2 * (C.genus : ℂ) - 2)) ∧
            ∀ (w : Set Y) (w' : Set Y'),
              IsStandardCurve C w ∧ IsStandardCurve C' w' ∨
                IsOddCurve C w ∧ IsOddCurve C' w' ∧
                  MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) C.inclM w C'.inclM w' →
              ∀ (a : FloerData oY w) (a' : FloerData oY' w')
                (d : OrientationData a) (d' : OrientationData a'),
                Nonempty (↥(d.suturedHomology C) ≃ₗ[ℂ] ↥(d'.suturedHomology C'))) ∧
          ((∃ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V) ∧
            ∀ V V' : ModuleCat.{0} ℤ, C.IsMonopoleHomology V → C'.IsMonopoleHomology V' →
              Nonempty (V ≃ₗ[ℤ] V')) :=
  FurtherProofs.InstantonKnot.nonempty_linearEquiv_closures_of_laws
    FurtherProofs.InstantonKnot.allLaws FurtherProofs.MonopoleKnot.allLaws γ hγ

end InstantonFloer.Admissible
