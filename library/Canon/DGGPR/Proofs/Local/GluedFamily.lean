/-
Cube families glued to a cobordism and united with one.
-/
import Canon.Lemmas.DGGPR.LawsHold.UnionCongr
import Canon.DGGPR.Proofs.Local.ImageFamily
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Cube families glued to a cobordism and united with one

Gluings of the members of a cube family with one cobordism, on either side, and disjoint unions
with one cobordism on either side form cube families.

## Main results

* `DGGPR.Spanning.IsCubeFamily.glued_left`, `DGGPR.Spanning.IsCubeFamily.glued_right`.
* `DGGPR.Spanning.IsCubeFamily.union_left`, `DGGPR.Spanning.IsCubeFamily.union_right`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function Manifold

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' T : DecoratedSurface C} {ι : Type w} {X Y : FreeMonoidalCategory (C × Bool)}
  {W : ι → DecoratedCobordism S S'} {E : ι → RibbonDiagramB C X Y}
  {B : BordismB S.surface S'.surface} {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)}
  {rest : BordismFigure C B.carrier} {n : ℤ}

namespace IsCubeFamilyIn

variable (h : IsCubeFamilyIn W E B χ U rest n)
include h

/-- The chart avoids the outgoing end. -/
theorem ne_outEnd {p : ℝ × ℝ × ℝ} (hp : p ∈ U) (y : S'.surface.carrier) : χ p ≠ B.outEnd y :=
  fun e => h.notMem_boundary hp (by rw [← B.range_boundaryMap]; exact ⟨Sum.inr y, e.symm⟩)

/-- The chart avoids the incoming end. -/
theorem ne_inEnd {p : ℝ × ℝ × ℝ} (hp : p ∈ U) (y : S.surface.carrier) : χ p ≠ B.inEnd y :=
  fun e => h.notMem_boundary hp (by rw [← B.range_boundaryMap]; exact ⟨Sum.inl y, e.symm⟩)

/-- The chart avoids the outgoing face. -/
theorem notMem_outFace {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    χ p ∉ B.outCollar '' {q | q.1.1 0 = 0} := by
  rintro ⟨⟨u, y⟩, hu, e⟩
  obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
  exact h.ne_outEnd hp y e.symm

/-- The chart avoids the incoming face. -/
theorem notMem_inFace {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    χ p ∉ B.inCollar '' {q | q.1.1 0 = 0} := by
  rintro ⟨⟨u, y⟩, hu, e⟩
  obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
  exact h.ne_inEnd hp y e.symm

/-- Cobordisms glued from the members and one cobordism after them are a family. -/
theorem glued_left {N : DecoratedCobordism S' T} {V : ι → DecoratedCobordism S T}
    (hV : ∀ i, (W i).IsGluing N (V i)) : IsCubeFamily V E := by
  obtain ⟨Xb, j₁, j₂, hg⟩ := BordismB.exists_isGluing B N.toBordismB
  obtain ⟨β, hβ, -⟩ := S'.isLagrangian
  have hcolU := h.column_subset
  refine h.isCubeFamily_image j₁ hg.continuous_left hg.injective_left
    (fun p hp => ⟨hg.isLocalDiffeomorphAt_left _ (h.notMem_outFace hp),
      hg.preservesAt_left _ (h.notMem_outFace hp)⟩)
    (N.graph.figure.map j₂) ?_ ?_
    ((S'.finite_marks.image MarkedPoint.pt).image (j₁ ∘ B.outEnd)) ?_
    (n + N.weight - β.maslovIndexB (B.pushLagrangian S.lagrangian) S'.lagrangian
      (N.toBordismB.pullLagrangian T.lagrangian)) V fun i => ?_
  · rintro _ ⟨z, -, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, e⟩
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 e
    exact h.ne_outEnd (hcolU hp) y hy
  · rintro _ ⟨w, -, rfl⟩ q ⟨_, ⟨p, hp, rfl⟩, e⟩
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 e
    exact h.ne_outEnd (hcolU hp) y hy
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, -, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, e⟩
    exact h.ne_outEnd (hcolU hp) y (hg.injective_left e)
  obtain ⟨ψ, hψ, hn, hfig⟩ := h.member i
  obtain ⟨k₁, k₂, hk, hsupp, hf₁, hf₂, β', hβ', hw⟩ := hV i
  have hA := hg.congr_left hψ
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := hk.exists_isBordismEquiv hA
  obtain ⟨hGs, hG₁, hG₂⟩ :=
    DecoratedCobordism.joined_graph_map hk (V i).graph hsupp hf₁ hf₂ θ hθ hθ₁ hθ₂
  have hd : ∀ z ∈ (W i).graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (ψ z.1) := by
    intro z hz
    have hz' : _ ∈ ((W i).graph.map ψ hψ).figure.1 :=
      ((W i).graph.figure_map ψ hψ).ge.1 ⟨z, hz, rfl⟩
    exact (hg.isLocalDiffeomorphAt_left _
      (((W i).graph.map ψ hψ).fst_mem_of_mem_figure hz').2.2).mdifferentiableAt (by simp)
  have hmap : (W i).graph.figure.map (j₁ ∘ ψ) = BordismFigure.map j₁
      (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i))) := by
    rw [← hfig, BordismFigure.map_map_of_mem ψ j₁ _ (fun z _ => ψ.mdifferentiable (by simp) _) hd]
  have hseam : (j₁ ∘ ψ) ∘ (W i).toBordismB.outEnd = j₁ ∘ B.outEnd :=
    funext fun y => congrArg j₁ (hψ.apply_outEnd y)
  refine ⟨θ, hθ, ?_, (V i).graph.map θ hθ, (V i).graph.figure_map θ hθ, ?_, ?_, ?_⟩
  · rw [hw, hn, hβ'.eq (k := 1) hβ, hψ.pushLagrangian_eq]
  · rw [hGs]
    rintro _ ⟨y, hy, rfl⟩
    exact .inl ⟨(W i).toBordismB.outEnd y, (((W i).graph.outEnd_mem_support_iff y).2 hy),
      congrFun hseam y⟩
  · rw [← hmap, ← hG₁, hseam]
    ext z
    refine ⟨fun hz => ⟨hz.1, fun hr => hz.2 ?_⟩,
      fun hz => ⟨hz.1, fun hF => hz.2 (image_subset_range _ _ hF)⟩⟩
    rw [← hseam] at hr ⊢
    exact DecoratedCobordism.fst_mem_of_mem_range_seam hA _ hGs hz.1 hr
  · rw [← hmap]
    exact hG₂

/-- Cobordisms glued from one cobordism and the members after it are a family. -/
theorem glued_right {M : DecoratedCobordism T S} {V : ι → DecoratedCobordism T S'}
    (hV : ∀ i, M.IsGluing (W i) (V i)) : IsCubeFamily V E := by
  obtain ⟨Xb, j₁, j₂, hg⟩ := BordismB.exists_isGluing M.toBordismB B
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  have hcolU := h.column_subset
  refine h.isCubeFamily_image j₂ hg.continuous_right hg.injective_right
    (fun p hp => ⟨hg.isLocalDiffeomorphAt_right _ (h.notMem_inFace hp),
      hg.preservesAt_right _ (h.notMem_inFace hp)⟩)
    (M.graph.figure.map j₁) ?_ ?_
    ((S.finite_marks.image MarkedPoint.pt).image (j₁ ∘ M.toBordismB.outEnd)) ?_
    (M.weight + n - β.maslovIndexB (M.toBordismB.pushLagrangian T.lagrangian) S.lagrangian
      (B.pullLagrangian S'.lagrangian)) V fun i => ?_
  · rintro _ ⟨z, -, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, e⟩
    obtain ⟨y, -, hy⟩ := (hg.eq_iff _ _).1 e.symm
    exact h.ne_inEnd (hcolU hp) y hy
  · rintro _ ⟨w, -, rfl⟩ q ⟨_, ⟨p, hp, rfl⟩, e⟩
    obtain ⟨y, -, hy⟩ := (hg.eq_iff _ _).1 e.symm
    exact h.ne_inEnd (hcolU hp) y hy
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, -, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, e⟩
    obtain ⟨y', -, hy'⟩ := (hg.eq_iff _ _).1 e.symm
    exact h.ne_inEnd (hcolU hp) y' hy'
  obtain ⟨ψ, hψ, hn, hfig⟩ := h.member i
  obtain ⟨k₁, k₂, hk, hsupp, hf₁, hf₂, β', hβ', hw⟩ := hV i
  have hA := hg.congr_right hψ
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := hk.exists_isBordismEquiv hA
  obtain ⟨hGs, hG₁, hG₂⟩ :=
    DecoratedCobordism.joined_graph_map hk (V i).graph hsupp hf₁ hf₂ θ hθ hθ₁ hθ₂
  have hd : ∀ z ∈ (W i).graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (ψ z.1) := by
    intro z hz
    have hz' : _ ∈ ((W i).graph.map ψ hψ).figure.1 :=
      ((W i).graph.figure_map ψ hψ).ge.1 ⟨z, hz, rfl⟩
    exact (hg.isLocalDiffeomorphAt_right _
      (((W i).graph.map ψ hψ).fst_mem_of_mem_figure hz').2.1).mdifferentiableAt (by simp)
  have hmap : (W i).graph.figure.map (j₂ ∘ ψ) = BordismFigure.map j₂
      (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i))) := by
    rw [← hfig, BordismFigure.map_map_of_mem ψ j₂ _ (fun z _ => ψ.mdifferentiable (by simp) _) hd]
  refine ⟨θ, hθ, ?_, (V i).graph.map θ hθ, (V i).graph.figure_map θ hθ, ?_, ?_, ?_⟩
  · rw [hw, hn, hβ'.eq (k := 1) hβ, hψ.pullLagrangian_eq]
  · rw [hGs]
    rintro _ ⟨y, hy, rfl⟩
    exact .inl ⟨M.toBordismB.outEnd y, (M.graph.outEnd_mem_support_iff y).2 hy, rfl⟩
  · rw [← hmap, union_comm, ← hG₁]
    ext z
    exact ⟨fun hz => ⟨hz.1, fun hr => hz.2
      (DecoratedCobordism.fst_mem_of_mem_range_seam hA _ hGs hz.1 hr)⟩,
      fun hz => ⟨hz.1, fun hF => hz.2 (image_subset_range _ _ hF)⟩⟩
  · rw [← hmap, union_comm]
    exact hG₂

end IsCubeFamilyIn

/-- Gluings of the members of a cube family with one cobordism after them form a cube family. -/
theorem IsCubeFamily.glued_left (h : IsCubeFamily W E) {N : DecoratedCobordism S' T}
    {V : ι → DecoratedCobordism S T} (hV : ∀ i, (W i).IsGluing N (V i)) : IsCubeFamily V E := by
  obtain ⟨B, χ, U, rest, n, h⟩ := h
  exact h.glued_left hV

/-- Gluings of one cobordism with the members of a cube family after it form a cube family. -/
theorem IsCubeFamily.glued_right (h : IsCubeFamily W E) {M : DecoratedCobordism T S}
    {V : ι → DecoratedCobordism T S'} (hV : ∀ i, M.IsGluing (W i) (V i)) : IsCubeFamily V E := by
  obtain ⟨B, χ, U, rest, n, h⟩ := h
  exact h.glued_right hV

variable {S₂ S₂' : DecoratedSurface C}

/-- An identity is an identification of bordisms. -/
private theorem isBordismEquiv_refl {M N : ClosedOrientedManifold 2} (V : BordismB M N) :
    CGP.IsBordismEquiv V V (Diffeomorph.refl _ V.carrier _) :=
  ⟨fun x => V.orientation.preservesAt_id x, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- Unions of the members of a cube family with one cobordism form a cube family. -/
theorem IsCubeFamily.union_left (h : IsCubeFamily W E) {N : DecoratedCobordism S₂ S₂'}
    {V : ι → DecoratedCobordism (S.sum S₂) (S'.sum S₂')}
    (hV : ∀ i, (W i).IsDisjointUnion N (V i)) : IsCubeFamily V E := by
  obtain ⟨B, χ, U, rest, n, h⟩ := h
  have hjl : ∀ x : B.carrier, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
      (Sum.inl : B.carrier → (B.sum N.toBordismB).carrier) x :=
    fun x => isLocalDiffeomorphAt_inl x
  have hjo : ∀ x : B.carrier, B.orientation.PreservesAt (B.sum N.toBordismB).orientation
      (Sum.inl : B.carrier → (B.sum N.toBordismB).carrier) x :=
    B.orientation.preserves_inl N.toBordismB.orientation
  refine h.isCubeFamily_image (B' := B.sum N.toBordismB)
    (Sum.inl : B.carrier → (B.sum N.toBordismB).carrier) continuous_inl Sum.inl_injective
    (fun p _ => ⟨hjl _, hjo _⟩) ?_ ?_ ?_ finite_empty (empty_disjoint _) (n + N.weight) V fun i => ?_
  · exact BordismFigure.map (Sum.inr : N.toBordismB.carrier → (B.sum N.toBordismB).carrier)
      N.graph.figure
  · rintro _ ⟨z, -, rfl⟩ ⟨x, -, e⟩
    exact Sum.inl_ne_inr e
  · rintro _ ⟨w, -, rfl⟩ q ⟨x, -, e⟩
    exact Sum.inl_ne_inr e
  obtain ⟨ψ, hψ, hn, hfig⟩ := h.member i
  obtain ⟨φ, hφ, hf₁, hf₂, hw⟩ := hV i
  let σ : ((W i).toBordismB.sum N.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      (B.sum N.toBordismB).carrier :=
    Diffeomorph.sumCongr ψ (Diffeomorph.refl (𝓡∂ (2 + 1)) N.toBordismB.carrier ∞)
  have hσ : CGP.IsBordismEquiv ((W i).toBordismB.sum N.toBordismB) (B.sum N.toBordismB) σ :=
    isBordismEquiv_sumCongr hψ (isBordismEquiv_refl N.toBordismB)
  have hθ := hφ.symm.trans hσ
  have hl : ((φ.symm.trans σ) ∘ (φ ∘ Sum.inl) : (W i).toBordismB.carrier → _) =
      (Sum.inl : B.carrier → (B.sum N.toBordismB).carrier) ∘ ψ :=
    funext fun x => congrArg σ (φ.symm_apply_apply _)
  have hr : ((φ.symm.trans σ) ∘ (φ ∘ Sum.inr) : N.toBordismB.carrier → _) =
      (Sum.inr : N.toBordismB.carrier → (B.sum N.toBordismB).carrier) :=
    funext fun x => congrArg σ (φ.symm_apply_apply _)
  have e₁ : ((W i).graph.figure.map (φ ∘ Sum.inl)).map (φ.symm.trans σ) =
      BordismFigure.map (Sum.inl : B.carrier → (B.sum N.toBordismB).carrier)
      (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i))) := by
    rw [← hfig, BordismFigure.map_map_of_mem (φ ∘ Sum.inl) (φ.symm.trans σ) _
        (fun z _ => (Manifold.mdifferentiableAt_comp_inl φ _).2 (φ.mdifferentiable (by simp) _))
        (fun z _ => (φ.symm.trans σ).mdifferentiable (by simp) _), hl,
      BordismFigure.map_map_of_mem ψ _ _ (fun z _ => ψ.mdifferentiable (by simp) _)
        (fun z _ => (hjl _).mdifferentiableAt (by simp))]
    rfl
  have e₂ : (N.graph.figure.map (φ ∘ Sum.inr)).map (φ.symm.trans σ) =
      BordismFigure.map (Sum.inr : N.toBordismB.carrier → (B.sum N.toBordismB).carrier)
        N.graph.figure := by
    rw [BordismFigure.map_map_of_mem (φ ∘ Sum.inr) (φ.symm.trans σ) _
        (fun z _ => (Manifold.mdifferentiableAt_comp_inr φ _).2 (φ.mdifferentiable (by simp) _))
        (fun z _ => (φ.symm.trans σ).mdifferentiable (by simp) _), hr]
    rfl
  refine ⟨_, hθ, hw.trans (by rw [hn]), (V i).graph.map _ hθ, (V i).graph.figure_map _ hθ,
    empty_subset _, ?_, ?_⟩
  · have h₁ := ((congrArg (image _) hf₁).trans (image_union _ _ _)).trans
      (congrArg₂ (· ∪ ·) (congrArg Prod.fst e₁) (congrArg Prod.fst e₂))
    simp only [mem_empty_iff_false, not_false_eq_true, and_true, ofPred_mem_eq]
    exact (congrArg Prod.fst ((V i).graph.figure_map _ hθ)).trans h₁
  · exact (congrArg Prod.snd ((V i).graph.figure_map _ hθ)).trans
      (((congrArg (image _) hf₂).trans (image_union _ _ _)).trans
        (congrArg₂ (· ∪ ·) (congrArg Prod.snd e₁) (congrArg Prod.snd e₂)))

/-- Unions of one cobordism with the members of a cube family form a cube family. -/
theorem IsCubeFamily.union_right (h : IsCubeFamily W E) {N : DecoratedCobordism S₂ S₂'}
    {V : ι → DecoratedCobordism (S₂.sum S) (S₂'.sum S')}
    (hV : ∀ i, N.IsDisjointUnion (W i) (V i)) : IsCubeFamily V E := by
  obtain ⟨B, χ, U, rest, n, h⟩ := h
  have hjl : ∀ x : B.carrier, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
      (Sum.inr : B.carrier → (N.toBordismB.sum B).carrier) x :=
    fun x => isLocalDiffeomorphAt_inr x
  have hjo : ∀ x : B.carrier, B.orientation.PreservesAt (N.toBordismB.sum B).orientation
      (Sum.inr : B.carrier → (N.toBordismB.sum B).carrier) x :=
    N.toBordismB.orientation.preserves_inr B.orientation
  refine h.isCubeFamily_image (B' := N.toBordismB.sum B)
    (Sum.inr : B.carrier → (N.toBordismB.sum B).carrier) continuous_inr Sum.inr_injective
    (fun p _ => ⟨hjl _, hjo _⟩) ?_ ?_ ?_ finite_empty (empty_disjoint _) (N.weight + n) V fun i => ?_
  · exact BordismFigure.map (Sum.inl : N.toBordismB.carrier → (N.toBordismB.sum B).carrier)
      N.graph.figure
  · rintro _ ⟨z, -, rfl⟩ ⟨x, -, e⟩
    exact Sum.inr_ne_inl e
  · rintro _ ⟨w, -, rfl⟩ q ⟨x, -, e⟩
    exact Sum.inr_ne_inl e
  obtain ⟨ψ, hψ, hn, hfig⟩ := h.member i
  obtain ⟨φ, hφ, hf₁, hf₂, hw⟩ := hV i
  let σ : (N.toBordismB.sum (W i).toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      (N.toBordismB.sum B).carrier :=
    Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (2 + 1)) N.toBordismB.carrier ∞) ψ
  have hσ : CGP.IsBordismEquiv (N.toBordismB.sum (W i).toBordismB) (N.toBordismB.sum B) σ :=
    isBordismEquiv_sumCongr (isBordismEquiv_refl N.toBordismB) hψ
  have hθ := hφ.symm.trans hσ
  have hl : ((φ.symm.trans σ) ∘ (φ ∘ Sum.inr) : (W i).toBordismB.carrier → _) =
      (Sum.inr : B.carrier → (N.toBordismB.sum B).carrier) ∘ ψ :=
    funext fun x => congrArg σ (φ.symm_apply_apply _)
  have hr : ((φ.symm.trans σ) ∘ (φ ∘ Sum.inl) : N.toBordismB.carrier → _) =
      (Sum.inl : N.toBordismB.carrier → (N.toBordismB.sum B).carrier) :=
    funext fun x => congrArg σ (φ.symm_apply_apply _)
  have e₁ : ((W i).graph.figure.map (φ ∘ Sum.inr)).map (φ.symm.trans σ) =
      BordismFigure.map (Sum.inr : B.carrier → (N.toBordismB.sum B).carrier)
      (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i))) := by
    rw [← hfig, BordismFigure.map_map_of_mem (φ ∘ Sum.inr) (φ.symm.trans σ) _
        (fun z _ => (Manifold.mdifferentiableAt_comp_inr φ _).2 (φ.mdifferentiable (by simp) _))
        (fun z _ => (φ.symm.trans σ).mdifferentiable (by simp) _), hl,
      BordismFigure.map_map_of_mem ψ _ _ (fun z _ => ψ.mdifferentiable (by simp) _)
        (fun z _ => (hjl _).mdifferentiableAt (by simp))]
    rfl
  have e₂ : (N.graph.figure.map (φ ∘ Sum.inl)).map (φ.symm.trans σ) =
      BordismFigure.map (Sum.inl : N.toBordismB.carrier → (N.toBordismB.sum B).carrier)
        N.graph.figure := by
    rw [BordismFigure.map_map_of_mem (φ ∘ Sum.inl) (φ.symm.trans σ) _
        (fun z _ => (Manifold.mdifferentiableAt_comp_inl φ _).2 (φ.mdifferentiable (by simp) _))
        (fun z _ => (φ.symm.trans σ).mdifferentiable (by simp) _), hr]
    rfl
  refine ⟨_, hθ, hw.trans (by rw [hn]), (V i).graph.map _ hθ, (V i).graph.figure_map _ hθ,
    empty_subset _, ?_, ?_⟩
  · have h₁ := (((congrArg (image _) hf₁).trans (image_union _ _ _)).trans (union_comm _ _)).trans
      (congrArg₂ (· ∪ ·) (congrArg Prod.fst e₁) (congrArg Prod.fst e₂))
    simp only [mem_empty_iff_false, not_false_eq_true, and_true, ofPred_mem_eq]
    exact (congrArg Prod.fst ((V i).graph.figure_map _ hθ)).trans h₁
  · exact (congrArg Prod.snd ((V i).graph.figure_map _ hθ)).trans
      ((((congrArg (image _) hf₂).trans (image_union _ _ _)).trans (union_comm _ _)).trans
        (congrArg₂ (· ∪ ·) (congrArg Prod.snd e₁) (congrArg Prod.snd e₂)))

end DGGPR.Spanning

end
