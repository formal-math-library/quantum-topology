/-
The hat knot Floer homology of a link that is counted by holomorphic disks is the one of its grid
diagrams: proof.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Assembly
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.LinkReduction
import Canon.FurtherNotions.HatHomology.Statements

/-!
# Holomorphic disks and grid diagrams: proof

A link in the three-sphere becomes a knot in a connected sum of copies of `S² × S¹`.  Tubes on the
torus of a grid diagram of the link give a diagram of this knot.  It has as many pairs of basepoints
as the grid has columns, and its holomorphic disks off all basepoints are the rectangles of the
grid.  Its groups are copies of those of a diagram with one pair of basepoints, and copies can be
cancelled.

## Main results

* `ComparisonTheorems.HatHomology.isLinkHatHomology_iff_and_isHatHomology_iff_proved`.
-/

open scoped Manifold

namespace ComparisonTheorems.HatHomology

open FurtherNotions.KnotFloer KnotFloer

/-- **Hat knot Floer homology from grid diagrams**: proof.

Route: the published identification of the groups of grid diagrams with those that count holomorphic
disks is due to Manolescu, Ozsváth and Sarkar, and with signs to Manolescu, Ozsváth, Szabó and
Thurston. It cites the following results. (1) The groups of the diagrams of a knot with several
pairs of basepoints are copies of those of a diagram with one pair:
`ComparisonTheorems.HatHomology.holdsForGenericPath_hasCopies`, with the invariance under the moves in
`ComparisonTheorems.HatHomology.arePartners_of_isMove` and one more pair of basepoints in
`ComparisonTheorems.HatHomology.isDoubledByFingers_hasCopies`. (2) On the torus of a grid diagram the
disks off the basepoints are the rectangles, each counted once up to sign:
`ComparisonTheorems.HatHomology.BeltTower.exists_isBeltedCount`. (3) The signs of the disks are those of
a sign assignment: `ComparisonTheorems.HatHomology.IsBeltedCount.exists_regauge`. (4) The homology of a
link is that of its knot in a connected sum of copies of `S² × S¹`: here tubes and belts on the
torus give a diagram of this knot, `ComparisonTheorems.HatHomology.exists_belted_tower`. (5) The absolute
gradings: `ComparisonTheorems.HatHomology.holdsForGenericPath_finrank_group` for the Maslov grading and
`ComparisonTheorems.HatHomology.holdsForGenericPath_isGreatest_second` for the Alexander grading.
Departures: the multi-graded homology of links is not used. The system of orientations is recognised
by the rank of the homology without the second basepoints. The copies are cancelled in
`ComparisonTheorems.HatHomology.nonempty_addEquiv_hatGroup_of_belted`, which is possible because the
groups are finitely generated. -/
theorem isLinkHatHomology_iff_and_isHatHomology_iff_proved :
    (∀ (m n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
      (G : Grid.Diagram n), G.Presents L → ∀ (S : Grid.SignAssignment n)
      (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (H : ℚ → ℤ → ModuleCat ℤ),
      IsLinkHatHomology ℤ L H ↔ ∀ d i, Nonempty (H d i ≃ₗ[ℤ] hatHomology G S u d i)) ∧
    ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (G : Grid.Diagram n), G.Presents K → ∀ (S : Grid.SignAssignment n)
      (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (H : ℤ → ℤ → ModuleCat ℤ),
      IsHatHomology ℤ K H ↔ ∀ d i : ℤ, Nonempty (H d i ≃ₗ[ℤ] hatHomology G S u d i) :=
  ⟨fun _ _ _ _ hG S u => isLinkHatHomology_iff_of_isReadOn hG S u
    fun _ _ _ _ _ _ _ => isReadOn_iff_nonempty_linearEquiv_hatGroup hG S u,
    fun _ _ _ hG S u => isHatHomology_iff hG S u⟩

end ComparisonTheorems.HatHomology
