/-
Extended coloured cobordisms compose to one class.
-/
import Canon.DefectTQFT.HQFT.Surgery.Theory.Bordism
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Unique

/-!
# Composition of extended coloured cobordisms

Morphisms of extended coloured surfaces are classes of extended coloured cobordisms.  Two of them
that fit together have a composite, and all their composites have one class.

## Main results

* `DefectTQFT.ExtendedColouredXGraph.exists_isComposite_forall`
-/

open AlgebraicTopology CategoryTheory MonoidalCategory TensorCat
open FurtherTheory.GraphHQFT Supplements.GraphHQFT

universe w w' v u

namespace DefectTQFT.ExtendedColouredXGraph

/-- **The composite of two extended coloured cobordisms.**  Over a CW complex of type `K(G, 1)` the
extended coloured cobordisms `P` from `L` to `M` and `R` from `M` to `N` have a composite, and all
their composites represent the same morphism and have the same weight. -/
theorem exists_isComposite_forall {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    {S : BraidedGCrossed k G C} {X : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] (hX : IsEilenbergMacLaneOneB G X) {x : X}
    {φ : FundamentalGroup.Concat X x ≃* G} {L M N : ExtendedColouredSurface S φ}
    (P : ExtendedColouredXGraph L M) (R : ExtendedColouredXGraph M N) :
    ∃ Q : ExtendedColouredXGraph L N, P.IsComposite R Q ∧ ∀ Q', P.IsComposite R Q' →
      Q.toCobordism.SameMorphism Q'.toCobordism ∧ Q.weight = Q'.weight := by
  obtain ⟨Q, hQ, h⟩ := existsUnique_colouredComposite hX P.toCobordism R.toCobordism
  obtain ⟨β, hβ⟩ : ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1),
      (closedSurface M.toColouredSurface).IsCupPairing (p := 1) (q := 1) ℝ β :=
    M.isLagrangian.imp fun _ => And.left
  refine ⟨⟨Q, _⟩, ⟨hQ, β, hβ, rfl⟩, fun Q' ⟨hQ', β', hβ', hw⟩ => ⟨h _ hQ', ?_⟩⟩
  have e : β' = β :=
    BordismB.ClosedOrientedManifold.IsCupPairing.eq (k := 1)
      (M := closedSurface M.toColouredSurface) hβ' hβ
  exact e ▸ hw.symm

end DefectTQFT.ExtendedColouredXGraph
