import Canon.InfinityCat.Colimit
import Canon.InfinityFoundations.MappingSpace

/-!
# Pointwise left Kan extensions along a functor of ∞-categories

For an object `d` of `D` the slice `D_{/d}` carries a tautological cone, the transformation from
the projection `D_{/d} ⟶ D` to the constant functor at `d`.  A transformation `η : F ⟶ G ∘ f`
exhibits `G : D ⟶ E` as a pointwise left Kan extension of `F : C ⟶ E` along `f : C ⟶ D` when,
for every `d`, the composite of `η` with the image under `G` of this cone makes `G d` the colimit
of `F` over the fibre product `C ×_D D_{/d}`.

## Main definitions

* `InfinityFoundations.sliceOverCone d`: the tautological cone on `D_{/d} ⟶ D` with vertex `d`.
* `InfinityFoundations.IsPointwiseLeftKanExtension`: the pointwise colimit formula.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace InfinityFoundations

variable {C D E : SSet.{u}}

/-- The point `((id, *), t)` of the prism over the simplex `Δ[n]` at a simplex `t` of `Δ[1]`. -/
noncomputable def graphPoint {n : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj n) :
    ((SSet.stdSimplex.{u}.obj n.unop ⊗ Δ[0]) ⊗ Δ[1]).obj n :=
  ((SSet.stdSimplex.objEquiv.symm (𝟙 n.unop),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)), t)

/-- The graph points commute with simplicial operators. -/
lemma map_graphPoint {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (t : (Δ[1] : SSet.{u}).obj n) :
    ((SSet.stdSimplex.map θ.unop ▷ Δ[0]) ▷ Δ[1]).app m (graphPoint (Δ[1].map θ t)) =
      ((SSet.stdSimplex.obj n.unop ⊗ Δ[0]) ⊗ Δ[1]).map θ (graphPoint t) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · exact SSet.stdSimplex.objEquiv.injective
      ((Category.id_comp θ.unop).trans (Category.comp_id θ.unop).symm)
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))

/-- The tautological cone `D_{/d} ⊗ Δ[1] ⟶ D` on the projection `D_{/d} ⟶ D`, with vertex `d`.
A simplex `s` of the slice is a map out of the cone on a simplex; a pair of `s` and a simplex `t`
of `Δ[1]` is sent to the restriction of `s` along the graph of `t` in the prism collapsed onto
that cone.  It is the adjoint form of the map to the fat slice `D^{/d}`. -/
noncomputable def sliceOverCone (d : D _⦋0⦌) : SSet.sliceOverVertex d ⊗ Δ[1] ⟶ D where
  app n := ↾fun st ↦ ((sliceOverToFat d).app n st.1).1.1.app n (graphPoint st.2)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun st ↦ ?_
    have h₁ : ((sliceOverToFat d).app m ((SSet.sliceOverVertex d).map θ st.1)).1.1 =
        (SSet.stdSimplex.map θ.unop ▷ Δ[0]) ▷ Δ[1] ≫ ((sliceOverToFat d).app n st.1).1.1 :=
      congrArg (fun z ↦ z.1.1) (NatTrans.naturality_apply (sliceOverToFat d) θ st.1)
    change ((sliceOverToFat d).app m ((SSet.sliceOverVertex d).map θ st.1)).1.1.app m
        (graphPoint (Δ[1].map θ st.2)) =
      D.map θ (((sliceOverToFat d).app n st.1).1.1.app n (graphPoint st.2))
    rw [h₁]
    exact (congrArg (((sliceOverToFat d).app n st.1).1.1.app m)
      (map_graphPoint θ st.2)).trans (NatTrans.naturality_apply _ θ _)

/-- A transformation `η : C ⊗ Δ[1] ⟶ E` exhibits `G : D ⟶ E` as a *pointwise left Kan extension*
of the functor `F : C ⟶ E` along `f : C ⟶ D`: it goes from `F` to `f ≫ G`, and for every object
`d` of `D` there is a colimit cocone with vertex `G d` on the restriction of `F` to
`C ×_D D_{/d}` that is a composite of the restriction of `η` and the image under `G` of the
tautological cone, a composite being witnessed by a map out of the product with `Δ[2]`.  Both
`D` and `E` are ∞-categories, so the slices `D_{/d}` are the overcategories and composites are
unique up to homotopy; `C` may be any simplicial set.

See more: standard textbooks
Convention: the pointwise colimit formula on the chosen fibre products `C ×_D D_{/d}`, legs composed with η (for a full subcategory and η the identity, Lurie's Definition 4.3.2.2); a composite is any map out of the product with Δ[2]. -/
def IsPointwiseLeftKanExtension [D.Quasicategory] [E.Quasicategory] (f : C ⟶ D) (F : C ⟶ E)
    (G : D ⟶ E) (η : C ⊗ Δ[1] ⟶ E) : Prop :=
  SSet.ι₀ ≫ η = F ∧ SSet.ι₁ ≫ η = f ≫ G ∧
    ∀ d : D _⦋0⦌, ∃ σ : pullback f (Export.sliceOverVertexForget d) ⊗ Δ[2] ⟶ E,
      (_ ◁ SSet.stdSimplex.δ 2) ≫ σ = (pullback.fst f _ ▷ Δ[1]) ≫ η ∧
        (_ ◁ SSet.stdSimplex.δ 0) ≫ σ = (pullback.snd f _ ▷ Δ[1]) ≫ sliceOverCone d ≫ G ∧
          InfinityCat.IsColimitCocone ((_ ◁ SSet.stdSimplex.δ 1) ≫ σ) (G.app _ d)

end InfinityFoundations
