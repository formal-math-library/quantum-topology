import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.Comparison
import Canon.InfinityFoundations.KanExtension
import Canon.InfinityFoundations.MappingSpace.Proofs
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory

/-!
# Pointwise left Kan extensions and invertible transformations

The tautological cone on a slice over a vertex is the collapsing cylinder of the slice by simplices
of one dimension more.  A pointwise left Kan extension followed by an invertible transformation of
its values on the target is again a pointwise left Kan extension.

## Main results

* `InfinityCat.KanExtensions.sliceOverCone_eq`
* `InfinityCat.KanExtensions.isPointwiseLeftKanExtension_of_isInvertibleTransformation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityFoundations (sliceOverCone IsPointwiseLeftKanExtension)
open InfinityCat.MapEdge (cls)

universe u

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}}

/-- The tautological cone on a slice over a vertex is the collapsing cylinder. -/
theorem sliceOverCone_eq (d : D _⦋0⦌) :
    sliceOverCone d =
      (Export.SliceOverVertexBridge.iso d).hom ▷ Δ[1] ≫ (SSet.overVertex.toConst d).h := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  change D.map _ (InfinityFoundations.coneOver p.1) =
    D.map (SSet.overVertex.collapseMap n.unop (stdSimplex.objEquiv p.2)).op
      (InfinityFoundations.coneOver p.1)
  refine congrArg (fun g ↦ D.map (Quiver.Hom.op g) (InfinityFoundations.coneOver p.1))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  change (if (stdSimplex.objEquiv p.2).toOrderHom i = 0
      then (AugmentedSimplexCategory.inl' n.unop ⦋0⦌).toOrderHom i
      else (AugmentedSimplexCategory.inr' n.unop ⦋0⦌).toOrderHom 0) =
    (if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then i.castSucc else Fin.last _)
  rw [Export.SliceOverVertexBridge.inl_point, Export.SliceOverVertexBridge.inr_point]
  rfl

/-- The tautological cone starts at the projection of the slice. -/
theorem ι₀_sliceOverCone (d : D _⦋0⦌) :
    ι₀ ≫ sliceOverCone d = Export.sliceOverVertexForget d := by
  rw [sliceOverCone_eq, ι₀_comp_assoc, (SSet.overVertex.toConst d).h₀, sliceOverVertexForget_eq]

/-- The tautological cone ends at the vertex of the slice. -/
theorem ι₁_sliceOverCone (d : D _⦋0⦌) : ι₁ ≫ sliceOverCone d = SSet.const d := by
  rw [sliceOverCone_eq, ι₁_comp_assoc, (SSet.overVertex.toConst d).h₁, comp_const]

theorem ι₀_δ_one {K : SSet.{u}} (σ : K ⊗ Δ[2] ⟶ E) :
    ι₀ ≫ K ◁ stdSimplex.δ (1 : Fin 3) ≫ σ = ι₀ ≫ K ◁ stdSimplex.δ 2 ≫ σ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    congrArg (σ.app m) (Prod.ext rfl ?_)
  exact SSet.stdSimplex.ext _ _ (fun _ ↦ rfl)

variable [Quasicategory E]

/-- A cocone that is a colimit cocone followed by an invertible edge is a colimit cocone. -/
theorem isColimitCocone_of_cls_comp {K : SSet.{u}} {p : K ⟶ E} {h c : K ⊗ Δ[1] ⟶ E}
    {a b : E _⦋0⦌} (hh : IsColimitCocone h a) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = SSet.const a)
    (c₀ : ι₀ ≫ c = p) (c₁ : ι₁ ≫ c = SSet.const b) (u : Edge a b) (hu : IsInvertibleEdge u)
    (e : cls h h₀ h₁ ≫ constCls K u = cls c c₀ c₁) : IsColimitCocone c b := by
  subst h₀
  obtain ⟨v, hv⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq rfl h₁ c₀ c₁ u e
  rw [hh.iff_isInvertibleEdge h₁ c₀ c₁ (Edge.mk v.edge v.src_eq v.tgt_eq)]
  exact isInvertibleEdge_of_edge_eq (f := u) hv.symm hu

/-- A pointwise left Kan extension followed by an invertible transformation of its values is a
pointwise left Kan extension. -/
theorem isPointwiseLeftKanExtension_of_isInvertibleTransformation [Quasicategory D] {f : C ⟶ D}
    {F : C ⟶ E} {G G' : D ⟶ E} {η η' : C ⊗ Δ[1] ⟶ E} (hη : IsPointwiseLeftKanExtension f F G η)
    (θ : D ⊗ Δ[1] ⟶ E) (θ₀ : ι₀ ≫ θ = G) (θ₁ : ι₁ ≫ θ = G')
    (hθ : IsInvertibleTransformation θ) (η'₀ : ι₀ ≫ η' = F) (η'₁ : ι₁ ≫ η' = f ≫ G')
    (e : cls η hη.1 hη.2.1 ≫
        cls (f := f ≫ G) (g := f ≫ G') (f ▷ Δ[1] ≫ θ) (by rw [ι₀_comp_assoc, θ₀])
          (by rw [ι₁_comp_assoc, θ₁]) =
      cls η' η'₀ η'₁) :
    IsPointwiseLeftKanExtension f F G' η' := by
  refine ⟨η'₀, η'₁, fun d ↦ ?_⟩
  obtain ⟨σ, h₂, h₀, hk⟩ := hη.2.2 d
  let P : SSet.{u} := pullback f (Export.sliceOverVertexForget d)
  let p : P ⟶ C := pullback.fst f _
  let c : P ⊗ Δ[1] ⟶ D := pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫ sliceOverCone d
  have hc₀ : ι₀ ≫ c = p ≫ f := by
    rw [ι₀_comp_assoc, ι₀_sliceOverCone]
    exact pullback.condition.symm
  have hc₁ : ι₁ ≫ c = SSet.const d := by rw [ι₁_comp_assoc, ι₁_sliceOverCone, comp_const]
  have hcG₀ : ∀ (Z : D ⟶ E), ι₀ ≫ c ≫ Z = p ≫ f ≫ Z := fun Z ↦ by
    rw [← Category.assoc, hc₀, Category.assoc]
  have hcG₁ : ∀ (Z : D ⟶ E), ι₁ ≫ c ≫ Z = SSet.const (Z.app _ d) := fun Z ↦ by
    rw [← Category.assoc, hc₁, const_comp]
  have hη₀ : ι₀ ≫ p ▷ Δ[1] ≫ η = p ≫ F := by rw [ι₀_comp_assoc, hη.1]
  have hη₁ : ι₁ ≫ p ▷ Δ[1] ≫ η = p ≫ f ≫ G := by rw [ι₁_comp_assoc, hη.2.1]
  let k : P ⊗ Δ[1] ⟶ E := P ◁ stdSimplex.δ 1 ≫ σ
  have hk₀ : ι₀ ≫ k = p ≫ F := by rw [ι₀_δ_one, h₂, hη₀]
  have hk₁ : ι₁ ≫ k = SSet.const (G.app _ d) := hk.1
  have h₀' : P ◁ stdSimplex.δ 0 ≫ σ = c ≫ G := h₀.trans (Category.assoc _ _ _).symm
  have e₁ := (MapEdge.cls_comp_cls_iff (p ▷ Δ[1] ≫ η) (c ≫ G) k hη₀ hη₁ (hcG₀ G) (hcG₁ G)
    hk₀ hk₁).2 ⟨σ, h₂, h₀', rfl⟩
  have hη'₀ : ι₀ ≫ p ▷ Δ[1] ≫ η' = p ≫ F := by rw [ι₀_comp_assoc, η'₀]
  have hη'₁ : ι₁ ≫ p ▷ Δ[1] ≫ η' = p ≫ f ≫ G' := by rw [ι₁_comp_assoc, η'₁]
  have hfθ₀ : ι₀ ≫ p ▷ Δ[1] ≫ f ▷ Δ[1] ≫ θ = p ≫ f ≫ G := by
    rw [ι₀_comp_assoc, ι₀_comp_assoc, θ₀]
  have hfθ₁ : ι₁ ≫ p ▷ Δ[1] ≫ f ▷ Δ[1] ≫ θ = p ≫ f ≫ G' := by
    rw [ι₁_comp_assoc, ι₁_comp_assoc, θ₁]
  have e₂ := MapEdge.cls_comp_cls_restrict e p (a' := p ▷ Δ[1] ≫ η)
    (b' := p ▷ Δ[1] ≫ f ▷ Δ[1] ≫ θ) (c' := p ▷ Δ[1] ≫ η') rfl rfl rfl
    hη₀ hη₁ hfθ₀ hfθ₁ hη'₀ hη'₁
  let α : Edge (G.app _ d) (G'.app _ d) := MapEdge.component θ θ₀ θ₁ d
  have hα : IsInvertibleEdge α := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hθ d)
  have hαc : ((ι₁ : P ⟶ P ⊗ Δ[1]) ▷ Δ[1]) ≫ c ▷ Δ[1] ≫ θ = constEdge P α := by
    rw [← comp_whiskerRight_assoc, hc₁, constEdge]
    exact (Adjunction.snd_component P θ d).symm
  have sq := MapEdge.cls_square (c ▷ Δ[1] ≫ θ) (f := p ≫ f ≫ G)
    (g := SSet.const (G.app _ d)) (g' := p ≫ f ≫ G') (k := SSet.const (G'.app _ d))
    (c ≫ G) (constEdge P α) (p ▷ Δ[1] ≫ f ▷ Δ[1] ≫ θ) (c ≫ G')
    (hcG₀ G) (hcG₁ G) (ι₀_constEdge α) (ι₁_constEdge α) hfθ₀ hfθ₁ (hcG₀ G') (hcG₁ G')
    (by rw [ι₀_comp_assoc, θ₀]) hαc
    (by rw [← comp_whiskerRight_assoc, hc₀, comp_whiskerRight_assoc])
    (by rw [ι₁_comp_assoc, θ₁])
  obtain ⟨k', k'₀, k'₁, hk'⟩ := MapEdge.exists_cls_eq (cls k hk₀ hk₁ ≫ constCls P α)
  have e₃ : cls (p ▷ Δ[1] ≫ η') hη'₀ hη'₁ ≫ cls (c ≫ G') (hcG₀ G') (hcG₁ G') =
      cls k' k'₀ k'₁ := by
    refine (congrArg (· ≫ cls (c ≫ G') (hcG₀ G') (hcG₁ G')) e₂.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ constCls P α) e₁).trans hk'.symm))))
  obtain ⟨σ', h'₂, h'₀, h'₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 e₃
  refine ⟨σ', h'₂, h'₀.trans (Category.assoc _ _ _), ?_⟩
  show IsColimitCocone (P ◁ stdSimplex.δ 1 ≫ σ') (G'.app _ d)
  rw [h'₁]
  exact isColimitCocone_of_cls_comp hk hk₀ hk₁ k'₀ k'₁ α hα hk'.symm

end InfinityCat.KanExtensions
