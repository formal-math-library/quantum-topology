/-
Prime non-split alternating links are hyperbolic: proof.
-/
import Canon.Bridge.Proofs.Knot.Menasco.Hyperbolicity
import Canon.Knot.Menasco.Statements
import Canon.Manifold3.Hyperbolisation.Proofs

/-!
# Prime alternating links are hyperbolic

The proof of the last of Menasco's theorems, from the hyperbolisation of Haken manifolds bounded
by tori.

## Main results

* `Knot.isHyperbolic_of_isAlternating_of_not_isTwoStrandTorusLink_proved`
-/

open scoped Manifold

namespace Knot

-- with these imports `ℝ³` has a second charted-space structure, which the statement does not take
attribute [local instance 2000] chartedSpaceSelf

/-- **Menasco's hyperbolicity theorem.**

Route: the source deduces the theorem from its Corollaries 11.8 and 11.21, Proposition 11.18 and
Thurston's Theorem 8.17. A prime non-split alternating link that is no two-strand torus link has a
reduced prime alternating diagram that is no necklace of bigons
(`Knot.Link.exists_diagram_not_isNecklace`). Corollary 11.8: the complement is irreducible and its
boundary incompressible, here because the link is not split
(`Knot.Link.isIrreducible_complement`,
`Knot.Tube.isPi1Injective_boundary_exterior_of_not_isSplitLink`). Theorem 8.17 is
`Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved`.
Departures: the angled polyhedra of Proposition 11.7 and the flypes of Lemma 11.12 do not occur; in
place of tori in normal position (Corollary 11.21), the action of the group of the link on the
trees of walls of its Dehn complex makes every free abelian subgroup of rank two peripheral
(`Knot.Tube.exists_mem_peripheralStructureB_of_isAlternating`); in place of annuli
(Proposition 11.18), two interval bundles are excluded
(`Knot.Tube.isEmpty_homeomorph_torusProduct_of_not_isNecklace`,
`Knot.Tube.not_isIBundle_exterior_of_isNonorientableOfGenus`). -/
theorem isHyperbolic_of_isAlternating_of_not_isTwoStrandTorusLink_proved {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hL : L.IsAlternating)
    (hs : ¬L.IsSplitLink) (hp : L.toSphere.IsPrime) (ht : ¬L.toSphere.IsTwoStrandTorusLink) :
    L.toSphere.IsHyperbolic :=
  Link.isHyperbolic_of_isAlternating_of_hyperbolisation
    Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved
    L hn hL hs hp ht

end Knot
