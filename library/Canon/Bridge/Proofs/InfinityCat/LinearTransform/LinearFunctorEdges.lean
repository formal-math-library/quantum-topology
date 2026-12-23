import Canon.Bridge.Proofs.InfinityCat.LinearColimits.Underlying
import Canon.Lemmas.InfinityCat.RelativelyInitial

/-!
# Edges of linear functors as transformations

An edge of linear functors is a transformation over the monoidal infinity-category between its
ends, and its image at an object of the underlying infinity-category is the component there
(Lurie, *Higher algebra*, Definition 4.6.2.7).

## Main results

* `InfinityCat.exists_transformation_linearFunctorsOn`: the transformation of an edge.
* `InfinityCat.homVertexEquiv_symm_linearRestriction`: restriction at a vertex is composition.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A M L E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : L ⟶ A} {s : E ⟶ A}
  {P : (M ⟶ E) → Prop}

/-- The vertices of the map from `Δ[1]` of an edge are its ends. -/
private theorem yonedaEquiv_symm_app_ends {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = x ∧
      (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = y :=
  ⟨(congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => X.map φ.op e.edge)
      (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide)).trans e.src_eq,
    (congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => X.map φ.op e.edge)
      (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide)).trans e.tgt_eq⟩

/-- **An edge of linear functors is a transformation** over `A` between its ends, with the images
of the edge at the objects as components. -/
theorem exists_transformation_linearFunctorsOn
    {x z : (linearFunctorsOn p r s P : SSet.{u}) _⦋0⦌} (ν : Edge x z) :
    ∃ N : M ⊗ Δ[1] ⟶ E, N ≫ s = fst M Δ[1] ≫ r ∧
      ι₀ ≫ N = (homVertexEquiv M E).symm x.1 ∧ ι₁ ≫ N = (homVertexEquiv M E).symm z.1 ∧
      ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
        (ν.map (linearFunctorsUnderlying p r s P ≫
          SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m)).edge.1 =
        SSet.yonedaEquiv (lift (SSet.const m.1) (𝟙 Δ[1]) ≫ N) := by
  let Z := linearFunctorsOn p r s P
  let g : Δ[1] ⟶ (Z : SSet.{u}) := SSet.yonedaEquiv.symm ν.edge
  obtain ⟨e₀, e₁⟩ := yonedaEquiv_symm_app_ends ν
  have hend : ∀ i : Fin 2, (homVertexEquiv M E).symm (g.app _ (stdSimplex.obj₀Equiv.symm i)).1 =
      lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        MonoidalClosed.uncurry (g ≫ Z.ι) := fun i =>
    homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ Z.ι) _
  have hle : Z ≤ sections s r := inf_le_left.trans inf_le_left
  refine ⟨MonoidalClosed.uncurry (g ≫ Z.ι), ?_, ?_, ?_, fun m => ?_⟩
  · exact uncurry_sections_comp (g ≫ Subcomplex.homOfLE hle)
  · exact (hend 0).symm.trans (congrArg (fun v => (homVertexEquiv M E).symm v.1) e₀)
  · exact (hend 1).symm.trans (congrArg (fun v => (homVertexEquiv M E).symm v.1) e₁)
  · refine (congrArg (fun φ : (Z : SSet.{u}) ⟶ E => φ.app _ ν.edge)
      (restrictToFibre_evalAt (hZ := uncurry_linearFunctorsOn_comp (P := P)) m)).trans ?_
    rw [MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc, Category.id_comp]
    conv_lhs => rw [← SSet.yonedaEquiv.apply_symm_apply ν.edge]
    rw [← SSet.yonedaEquiv_comp]
    congr 1

/-- Restriction along a linear functor is precomposition, at a vertex. -/
theorem homVertexEquiv_symm_linearRestriction {Q : (L ⟶ E) → Prop} {F : M ⟶ L}
    (hF : IsLinearFunctor p r r' F)
    (hPQ : ∀ G : L ⟶ E, IsLinearFunctor p r' s G → Q G → P (F ≫ G))
    (v : (linearFunctorsOn p r' s Q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv M E).symm ((linearRestriction hF hPQ).app _ v).1 =
      F ≫ (homVertexEquiv L E).symm v.1 := by
  let Z := linearFunctorsOn p r' s Q
  refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry
    (linearRestriction hF hPQ ≫ (linearFunctorsOn p r s P).ι) v).trans ?_
  refine Eq.trans ?_ (congrArg (F ≫ ·) (homVertexEquiv_symm_app_eq_lift_comp_uncurry Z.ι v).symm)
  have h : MonoidalClosed.uncurry (Z.ι ≫ (MonoidalClosed.pre F).app E) =
      F ▷ _ ≫ MonoidalClosed.uncurry Z.ι := by
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry, ← MonoidalClosed.curry_pre_app,
      MonoidalClosed.curry_uncurry]
  rw [linearRestriction_ι, h, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc,
    Category.comp_id, comp_const]

end InfinityCat
