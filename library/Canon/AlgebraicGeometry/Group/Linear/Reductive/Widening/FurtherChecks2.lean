import Canon.AlgebraicGeometry.Group.Linear.Reductive

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K]
  {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
  {H : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(H ⋙ forget GrpCat).IsCorepresentable]

/-- The printed form of `G^der` gives `IsDerivedSubgroup`: a closed embedding `ι : H → G` of a
smooth `H` whose `K̄`-points map onto the SET of commutators of `G(K̄)` is `IsDerivedSubgroup ι`,
since a range is a subgroup and the commutator subgroup is the closure of that set.
Not claimed: the converse (for reductive `G` over perfect `K`, Ree's theorem).
See more: getz-hahn, p. 10, prose, unnumbered.
Catalogue: nt-con-derived-subgroup. -/
theorem isDerivedSubgroup_of_range_eq_commutatorSet {ι : H ⟶ G} (hc : IsClosedEmbedding ι)
    (hs : IsSmooth H)
    (h : (((ι.app (CommAlgCat.of K (AlgebraicClosure K))).hom.range : Set _)) =
      commutatorSet (G.obj (CommAlgCat.of K (AlgebraicClosure K)))) :
    IsDerivedSubgroup ι := by
  refine ⟨hc, hs, ?_⟩
  rw [commutator_eq_closure, ← h, Subgroup.closure_eq]

end AlgebraicGeometry.AffineGroupScheme
