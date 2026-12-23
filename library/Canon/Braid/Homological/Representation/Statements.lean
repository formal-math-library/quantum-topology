import Canon.Braid.Homological.Representation

/-!
# Faithfulness of the homological Lawrence–Krammer representation

The statement of Bigelow's theorem that the Lawrence–Krammer representation of the braid group,
defined through the second homology of a covering space of the configuration space of pairs of
points in the punctured disc, is faithful.
-/

namespace Braid

/-- For every non-empty finite set `P` of marked interior points of the disc, the
Lawrence–Krammer representation of the braid group of the disc with marked points `P` on the
second homology of the covering space `LKCover P` is faithful: two braids that induce the same
automorphism of the homology are equal.

Catalogue: qt-thm-linearity-of-the-braid-group
First proved or stated (we believe): Bigelow (2001), Braid groups are linear; Krammer (2002), Braid groups are linear [later, different proof, matrix form]. -/
theorem coverHomologyRep_injective (P : Finset (Metric.ball (0 : ℂ) 1)) (hP : P.Nonempty) :
    Function.Injective (coverHomologyRep P 2) :=
  sorry

end Braid
