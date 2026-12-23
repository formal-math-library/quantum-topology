import Canon.Lemmas.SSet.RealizationComponents

/-!
# The points of the vertices of a simplicial set

Distinct vertices of a simplicial set give distinct points of its geometric realisation.

## Main results

* `CobordismGeneral.toTopVertex_injective`: the map from vertices to points is injective.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace CobordismGeneral

variable {X : SSet.{u}}

/-- Distinct vertices of a simplicial set give distinct points of its realisation: a function on
the vertices extends affinely over every simplex to a continuous function on the realisation. -/
theorem toTopVertex_injective : Function.Injective X.toTopVertex := by
  classical
  intro x y h
  let g : X _⦋0⦌ → ℝ := fun v => if v = x then 1 else 0
  let a : X ⟶ TopCat.toSSet.obj (TopCat.of (ULift.{u} ℝ)) :=
    { app := fun n => ↾fun s => (TopCat.toSSetObjEquiv _ n).symm
        ⟨fun z => ULift.up (∑ i, z i * g (HigherCat.vertex (n := n.unop) s i)),
          continuous_uliftUp.comp (continuous_finsetSum _ fun i _ =>
            ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)⟩
      naturality := fun n m f => by
        refine ConcreteCategory.hom_ext _ _ fun s => (TopCat.toSSetObjEquiv _ m).injective ?_
        refine ContinuousMap.ext fun z => ?_
        obtain ⟨f, rfl⟩ : ∃ f', f = Quiver.Hom.op f' := ⟨f.unop, rfl⟩
        refine Eq.trans ?_ (TopCat.toSSetObjEquiv_naturality_apply f
          ((TopCat.toSSetObjEquiv _ n).symm _) z).symm
        change (TopCat.toSSetObjEquiv _ m ((TopCat.toSSetObjEquiv _ m).symm _)) z = _
        simp only [Equiv.apply_symm_apply, ContinuousMap.coe_mk]
        refine congrArg ULift.up ?_
        simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
        rw [← Finset.sum_fiberwise Finset.univ f.toOrderHom]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
        exact congrArg (fun v => z i * g v) ((HigherCat.vertex_map f s i).trans
          (congrArg (HigherCat.vertex s) (Finset.mem_filter.1 hi).2)) }
  let A := (sSetTopAdj.homEquiv X _).symm a
  have key : ∀ v, A (X.toTopVertex v) = ULift.up (g v) := fun v => by
    have hA : sSetTopAdj.unit.app X ≫ TopCat.toSSet.map A = a :=
      (Adjunction.homEquiv_unit sSetTopAdj X _ A).symm.trans (Equiv.apply_symm_apply _ _)
    have h' := ConcreteCategory.congr_hom (congr_app hA (op ⦋0⦌)) v
    rw [SSet.toTopVertex_eq]
    refine (congr_arg (fun s => TopCat.toSSetObjEquiv _ _ s default) h').trans ?_
    simp [a]
    congr 1
    simp [HigherCat.vertex, SimplexCategory.const_eq_id]
  have h' := congrArg ULift.down ((key x).symm.trans ((congrArg A h).trans (key y)))
  by_contra hne
  simp [g, Ne.symm hne] at h'

end CobordismGeneral
