/-
The hat knot Floer homology of a link that is counted by holomorphic disks is the one of its grid
diagrams: statement.
-/
import Canon.Grid.Link
import Canon.KnotFloer.HatHomology
import Canon.FurtherNotions.KnotFloer.LinkHatHomology

/-!
# Holomorphic disks and grid diagrams

The hat knot Floer homology of an oriented link in the three-sphere is defined by counting
holomorphic disks: for a knot on its Heegaard diagrams with two basepoints, for a link with several
components on those of the knot that it becomes in a connected sum of copies of `S² × S¹`.  With
integer coefficients it needs a coherent system of orientations.  A grid diagram of the link, with
a sign assignment, gives abelian groups by counting rectangles.

## Main statement

* `ComparisonTheorems.HatHomology.isLinkHatHomology_iff_and_isHatHomology_iff`: the two constructions give
  isomorphic groups in every bidegree.
-/

open scoped Manifold

namespace ComparisonTheorems.HatHomology

open FurtherNotions.KnotFloer KnotFloer

/-- **Hat knot Floer homology from grid diagrams.**  Let the grid diagram `G` present the oriented
link `L` in the three-sphere, with at least one component.  Let `S` be a sign assignment and let `u`
choose one column on each component of `G`.  Then the groups `KnotFloer.hatHomology G S u d i` that
count rectangles are the hat knot Floer homology of `L` with integer coefficients that counts
holomorphic disks: the bigraded abelian groups with this property are exactly those which are
isomorphic to the groups of `G` for every Maslov grading `d` and every Alexander grading `i`.

The holomorphic disks are those of a Heegaard diagram of the knot that `L` becomes in a connected
sum of copies of `S² × S¹`, counted with the signs of the system of orientations for which the
homology of this connected sum is a free abelian group.  If `L` is a knot, then the groups of `G`
are also the homology of `L` for every coherent system of orientations on every diagram of `L` with
two basepoints.

Catalogue: qt-thm-w-std-bridge-1-34-hat-homology
First proved or stated (we believe): Manolescu, Ozsváth and Sarkar (2009), A combinatorial description of knot Floer homology; Sarkar (2011), A note on sign conventions in link Floer homology. -/
theorem isLinkHatHomology_iff_and_isHatHomology_iff :
    (∀ (m n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
      (G : Grid.Diagram n), G.Presents L → ∀ (S : Grid.SignAssignment n)
      (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (H : ℚ → ℤ → ModuleCat ℤ),
      IsLinkHatHomology ℤ L H ↔ ∀ d i, Nonempty (H d i ≃ₗ[ℤ] hatHomology G S u d i)) ∧
    ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (G : Grid.Diagram n), G.Presents K → ∀ (S : Grid.SignAssignment n)
      (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (H : ℤ → ℤ → ModuleCat ℤ),
      IsHatHomology ℤ K H ↔ ∀ d i : ℤ, Nonempty (H d i ≃ₗ[ℤ] hatHomology G S u d i) :=
  sorry

end ComparisonTheorems.HatHomology
