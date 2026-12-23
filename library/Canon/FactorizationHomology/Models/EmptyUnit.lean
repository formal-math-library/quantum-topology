import Canon.FactorizationHomology.Models.MappingSpaces
import Canon.FactorizationHomology.Models.PushStrict
import Canon.Lemmas.FactorizationHomology.Invariant
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.CoherentIso

/-!
# The empty manifold is the unit of the disjoint union

The morphism from the empty family of manifolds to the family whose one member is an empty
manifold is strictly coCartesian: it is the morphism to the family of the disjoint unions along
the map `⟨0⟩ → ⟨1⟩`, followed by an isomorphism.  So the vertex of an empty manifold is the
target of a coCartesian edge of `MfldOp n` that starts over `⟨0⟩`: it is a unit object.

* `FactorizationHomology.Mfld.isoOfIsEmpty`: two empty manifolds are isomorphic.
* `FactorizationHomology.MfldOp.exists_isCoCartesianEdge_pt_of_isEmpty`: the coCartesian edge.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat SSet

namespace FactorizationHomology

variable {n : ℕ}

/-- Two empty manifolds are isomorphic in the category of manifolds and embeddings. -/
def Mfld.isoOfIsEmpty (M N : Mfld.{u} n) [IsEmpty M] [IsEmpty N] : M ≅ N where
  hom := ⟨⟨fun x => isEmptyElim x, continuous_iff_continuousAt.2 fun x => isEmptyElim x⟩,
    have : Subsingleton M := ⟨fun a => isEmptyElim a⟩
    Topology.IsEmbedding.of_subsingleton _⟩
  inv := ⟨⟨fun x => isEmptyElim x, continuous_iff_continuousAt.2 fun x => isEmptyElim x⟩,
    have : Subsingleton N := ⟨fun a => isEmptyElim a⟩
    Topology.IsEmbedding.of_subsingleton _⟩
  hom_inv_id := Subtype.ext (ContinuousMap.ext fun x => isEmptyElim x)
  inv_hom_id := Subtype.ext (ContinuousMap.ext fun x => isEmptyElim x)

namespace MfldOp

/-- An empty manifold is a unit of the disjoint union: for every empty manifold `M`, the vertex
of `M` is the target of an edge of `MfldOp n` that is coCartesian for the structure map and
whose source, the empty family, lies over `⟨0⟩`. -/
theorem exists_isCoCartesianEdge_pt_of_isEmpty (M : Mfld.{u} n) [IsEmpty M] :
    ∃ e : (MfldOp.{u} n) _⦋1⦌, IsCoCartesianEdge (proj.{u} n) e ∧
      (MfldOp.{u} n).δ 0 e = pt M ∧ (proj n).app _ ((MfldOp.{u} n).δ 1 e) = NFin.pt 0 := by
  let X : MfldOp.Fam.{u} n := ⟨0, fun i => i.elim0⟩
  let α : Fin X.1 → Option (Fin 1) := fun i => i.elim0
  let P : Mfld.{u} n := (Fam.push X α).2 (0 : Fin 1)
  have hP : IsEmpty P := ⟨fun x => Fin.elim0 x.1.1⟩
  have hpush : Fam.push X α = Fam.singleObj P :=
    congrArg (Sigma.mk 1) (funext fun j =>
      congrArg (Fam.push X α).2 (Subsingleton.elim j (0 : Fin 1)))
  let g : Fam.push X α ≅ Fam.singleObj M :=
    eqToIso hpush ≪≫ (Fam.single n).mapIso (Mfld.isoOfIsEmpty P M)
  refine ⟨(CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (Fam.pushHom X α ≫ g.hom)), ?_, ?_, ?_⟩
  · exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (MfldOp.Fam.indexFunctor n)
      (MfldOp.Fam.isConstantOnEdges_indexFunctor n) (proj n) (fun _ _ => rfl) _
      ((MfldOp.Fam.isStrictlyCoCartesian_pushHom X α).comp_iso g)
  · exact (δ_zero_ofNerve_app_mk₁ _).trans (ofNerve_app_family (pt M))
  · rw [δ_one_ofNerve_app_mk₁]
    apply nerveEquiv.injective
    rfl

end MfldOp

end FactorizationHomology
