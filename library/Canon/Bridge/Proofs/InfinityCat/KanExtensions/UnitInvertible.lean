import Canon.AlgebraicTopology.Quasicategory.EdgeEquivalence
import Canon.AlgebraicTopology.Quasicategory.FunctorCategory
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.InfinityFoundations.KanExtension
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore

/-!
# The unit of left Kan extension along a fully faithful functor

Let `η : F ⟶ G ∘ f` exhibit `G` as a pointwise left Kan extension along a fully faithful `f`.  At
the identity of `f c` the tautological cone is degenerate, so the leg of the colimit cocone at this
point, which is invertible, is the component of `η` at `c` followed by an identity.  So `η` is
invertible, as a transformation and as an edge of the quasicategory of functors.

See more: Lurie, *Higher topos theory*, Propositions 4.3.2.15 and 4.3.3.7.

## Main results

* `InfinityCat.KanExtensions.isInvertibleTransformation_of_isFullyFaithful`
* `InfinityCat.KanExtensions.isEquivalence_unit_of_isFullyFaithful`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}}

/-- The tautological cone on a slice over a vertex is degenerate at the identity. -/
theorem sliceOverCone_idVertex {d : D _⦋0⦌} {v : (sliceOverVertex d) _⦋0⦌}
    (hv : (Export.SliceOverVertexBridge.iso d).hom.app _ v = overVertex.idVertex d) :
    (InfinityFoundations.sliceOverCone d).app (op ⦋1⦌)
      ((sliceOverVertex d).σ 0 v, stdSimplex.objMk₁ 1) = D.σ 0 d := by
  have h : InfinityFoundations.coneOver v = D.map (SimplexCategory.σ 0).op d :=
    congrArg Subtype.val hv
  change D.map _ (D.map _ (InfinityFoundations.coneOver v)) = D.map _ d
  simp only [h, ← Functor.map_comp_apply]
  exact congrArg (fun g ↦ D.map g d)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

variable [Quasicategory C] [Quasicategory D] [Quasicategory E] {f : C ⟶ D} {F : C ⟶ E}
  {G : D ⟶ E}

/-- A transformation exhibiting a pointwise left Kan extension along a fully faithful functor is
invertible. -/
theorem isInvertibleTransformation_of_isFullyFaithful {η : C ⊗ Δ[1] ⟶ E}
    (hη : InfinityFoundations.IsPointwiseLeftKanExtension f F G η) (hf : IsFullyFaithful f) :
    IsInvertibleTransformation η := by
  rw [isInvertibleTransformation_iff_edges]
  intro c
  obtain ⟨σ, h₂, h₀, hk⟩ := hη.2.2 (f.app _ c)
  let P : SSet.{u} := pullback f (Export.sliceOverVertexForget (f.app _ c))
  let e := Export.SliceOverVertexBridge.iso (f.app _ c)
  let v : (sliceOverVertex (f.app _ c)) _⦋0⦌ := e.inv.app _ (overVertex.idVertex _)
  have hv : e.hom.app _ v = overVertex.idVertex _ := Iso.inv_hom_id_app_apply e _ _
  let w : P _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const c) (SSet.const v) (by
    rw [const_comp, const_comp, sliceOverVertexForget_eq, NatTrans.comp_app_apply, hv,
      overVertex.forget_idVertex]) : (Δ[0] : SSet.{u}) ⟶ P)
  have hw₁ : (pullback.fst _ _ : P ⟶ C).app _ w = c := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, yonedaEquiv_const]
  have hw₂ : (pullback.snd _ _ : P ⟶ sliceOverVertex _).app _ w = v := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, yonedaEquiv_const]
  have hleg := (isInvertibleEdge_iff_isEquivalenceEdge _).1
    (isInvertibleEdge_leg_pullback hf c hk w hw₁ (by rw [hw₂, hv]))
  let t : E _⦋2⦌ := σ.app (op ⦋2⦌) (P.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op w,
    stdSimplex.objEquiv.symm (𝟙 _))
  have face : ∀ (i : Fin 3) (k : P ⊗ Δ[1] ⟶ E), P ◁ stdSimplex.δ i ≫ σ = k →
      E.δ i t = k.app (op ⦋1⦌) (P.σ 0 w, stdSimplex.objMk₁ 1) := by
    rintro i k rfl
    refine (δ_naturality_apply σ i _).symm.trans (congrArg (σ.app _) (Prod.ext ?_ ?_))
    · show P.map _ (P.map _ w) = P.map _ w
      rw [← Functor.map_comp_apply]
      exact congrArg (fun g ↦ P.map g w)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    · refine stdSimplex.objEquiv.injective ?_
      ext j : 3
      fin_cases j <;> rfl
  have ht₀ : IsEquivalenceEdge_o (Edge.mk' (E.δ 0 t)) := by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (E.σ 0 (G.app _ (f.app _ c)))) ?_
      (isEquivalenceEdge_σ _)
    refine Eq.trans ?_ (face 0 _ h₀).symm
    show E.σ 0 _ = G.app _ ((InfinityFoundations.sliceOverCone _).app (op ⦋1⦌)
      ((pullback.snd _ _ : P ⟶ sliceOverVertex _).app _ (P.σ 0 w), stdSimplex.objMk₁ 1))
    rw [σ_naturality_apply, hw₂, sliceOverCone_idVertex hv, σ_naturality_apply]
  have ht₁ : IsEquivalenceEdge_o (Edge.mk' (E.δ 1 t)) :=
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (face 1 _ rfl).symm hleg
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (E.δ 2 t)) ?_
    ((Canon.isEquivalenceEdge_triangle t ht₀).2 ht₁)
  refine (face 2 _ h₂).trans ?_
  show η.app _ ((pullback.fst _ _ : P ⟶ C).app _ (P.σ 0 w), stdSimplex.objMk₁ 1) = η.app _ _
  rw [σ_naturality_apply, hw₁]

/-- The edge of the quasicategory of functors given by the unit of a pointwise left Kan extension
along a fully faithful functor is an equivalence. -/
theorem isEquivalence_unit_of_isFullyFaithful (η : Δ[1] ⟶ SSet.Fun C E)
    (hη : InfinityFoundations.IsPointwiseLeftKanExtension f F G (uncurry η))
    (hf : IsFullyFaithful f) : (Edge.mk' (yonedaEquiv η)).IsEquivalence := by
  have h := (isInvertibleTransformation_iff_edges _).1
    (isInvertibleTransformation_of_isFullyFaithful hη hf)
  obtain ⟨I⟩ := (isEquivalenceEdge_iff_evalVertex (yonedaEquiv η)).2 fun c ↦
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (by
      conv_rhs => rw [← curry_uncurry η, evalVertex_yonedaEquiv_curry]
      refine congrArg ((uncurry η).app _) (Prod.ext ?_ ?_)
      · exact congrArg (fun g ↦ C.map (Quiver.Hom.op g) c) (Subsingleton.elim _ _)
      · refine stdSimplex.objEquiv.injective ?_
        ext j : 3
        fin_cases j <;> rfl) (h c)
  exact SSet.isIso_homMk_of_invStruct I

end InfinityCat.KanExtensions
