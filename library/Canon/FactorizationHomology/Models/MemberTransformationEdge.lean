import Canon.FactorizationHomology.Models.MappingSpaces
import Canon.FactorizationHomology.Models.MemberTransformation
import Canon.Lemmas.InfinityCat.CoherentCoCartesian

/-!
# The components of the transformation to the members are coCartesian

The component at a family of the transformation from the families with `m` members to their
members of index `i` is the edge of the morphism from the family to the one-member family of
its member, and this edge is coCartesian for the structure map of `MfldOp n`.

## Main results

* `FactorizationHomology.MfldOp.memberTransformation_component`: the component is the edge of
  the morphism to the member.
* `FactorizationHomology.MfldOp.isCoCartesianEdge_memberTransformation_component`: the
  component is a coCartesian edge.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace FactorizationHomology

namespace MfldOp

variable {n : ℕ}

open MonoidalCategory CartesianMonoidalCategory InfinityCat

/-- On a simplicial functor from the simplicial thickening of `{0, 1}` over the pointed set
`⟨m⟩`, the conjugate by the retract data of an index `i` and the identity of `{0, 1}` is the
edge of a morphism: the morphism of the given edge followed by the morphism from its target to
the one-member family of the member of index `i`. -/
theorem cylData_functor_eq_ofOrderFunctor {m : ℕ}
    {σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) (MfldOp.Fam.{u} n)}
    (hσ : IsOver m σ) (i : Fin m) :
    (cylData hσ i ⟨ULift.down, fun _ _ h => h⟩).functor =
      CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁
        ((CoherentNerve.underlying σ).map
            (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) ≫
          Fam.memberHom (σ.obj ⟨⟨1⟩⟩) (Fin.cast (hσ.card ⟨1⟩).symm i))) := by
  have key : (CoherentNerve.underlying (cylData hσ i ⟨ULift.down, fun _ _ h => h⟩).functor).map
      (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        (CoherentNerve.underlying σ).map
            (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) ≫
          Fam.memberHom (σ.obj ⟨⟨1⟩⟩) (Fin.cast (hσ.card ⟨1⟩).symm i) := by
    rw [CoherentNerve.RetractData.underlying_functor_map]
    exact Category.id_comp _
  exact (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans
    (congrArg (fun f => CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f)) key)

/-- The retract data of an index `i` and the identity of `{0, 1}` on the degenerate edge at a
vertex `S` over the pointed set `⟨m⟩` give the edge of the morphism from the family of `S` to
the one-member family of its member of index `i`. -/
theorem cylData_functor_degenerate {m : ℕ}
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) (MfldOp.Fam.{u} n))
    (hS : IsOver m S) (i : Fin m) :
    (cylData (isOver_comap hS (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap) i
        ⟨ULift.down, fun _ _ h => h⟩).functor =
      CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁
        (Fam.memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i))) := by
  have h2 : (CoherentNerve.underlying ((SimplicialThickening.functor
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet S)).map
        (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) = 𝟙 (S.obj ⟨⟨0⟩⟩) := by
    rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_functor_map_edgePath]
    exact (congrArg (CoherentNerve.underlying S).map (CoherentNerve.edgePath_self _ _)).trans
      ((CoherentNerve.underlying S).map_id _)
  have h3 : (CoherentNerve.underlying ((SimplicialThickening.functor
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet S)).map
        (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) ≫
      Fam.memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i) =
      Fam.memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i) :=
    (congrArg (fun g => g ≫ Fam.memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i))
      h2).trans (Category.id_comp _)
  exact (cylData_functor_eq_ofOrderFunctor _ i).trans
    (congrArg (fun f => CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f)) h3)

/-- The component of the transformation to the members of index `i` at a family is the edge of
the morphism from the family to the one-member family of its member of index `i`. -/
theorem memberTransformation_component (m : ℕ) (i : Fin m)
    (k : (fibre (proj n) (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ memberTransformation.{u} (n := n) m i) =
      (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Fam.memberHom (family k.1)
          (Fin.cast ((isOver_of_mem_ofSimplex k.2).card ⟨0⟩).symm i))) :=
  cylData_functor_degenerate k.1 (isOver_of_mem_ofSimplex k.2) i

/-- The components of the transformation to the members of index `i` are coCartesian edges. -/
theorem isCoCartesianEdge_memberTransformation_component (m : ℕ) (i : Fin m)
    (k : (fibre (proj n) (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌) :
    IsCoCartesianEdge (proj n)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
        memberTransformation.{u} (n := n) m i)) := by
  rw [memberTransformation_component]
  exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (MfldOp.Fam.indexFunctor n)
    (MfldOp.Fam.isConstantOnEdges_indexFunctor n) (proj n) (fun _ _ => rfl) _
    (Fam.isStrictlyCoCartesian_memberHom _ _)

end MfldOp

end FactorizationHomology
