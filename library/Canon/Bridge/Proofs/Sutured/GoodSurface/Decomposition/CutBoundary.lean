/-
The boundary of the cut manifold inside the manifold.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.BoundaryMove
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.PlaneMotion
import Canon.Bridge.Proofs.Sutured.CutSmoothing.Boundary
import Canon.Sutured.DecomposingSurface

/-!
# The boundary of the cut

An embedding of a manifold onto the cut carries its boundary onto what is left of the boundary of
`M` and the two copies of the surface.  A plane motion of this set extends inwards without moving
deep points.

## Main definitions

* `Sutured.DecomposingSurface.cutBoundary`: the boundary of the cut, as a subset of `M`.

## Main results

* `Sutured.DecomposingSurface.image_boundary_eq`: it is the image of the boundary.
* `Sutured.DecomposingSurface.exists_deep`: plane motions of it extend inwards.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

theorem isOpenEmbedding_tube : IsOpenEmbedding S.tube :=
  S.isDecomposingTube.2.1

theorem injective_tube : Injective S.tube :=
  S.isOpenEmbedding_tube.injective

theorem tube_mem_cut_iff {p : S.Surface × ℝ} : S.tube p ∈ S.cut ↔ p.2 ∉ Ioo (-1 : ℝ) 1 := by
  rw [cut, mem_compl_iff, S.injective_tube.mem_set_image]
  rfl

theorem mem_side_iff {σ : ℤˣ} {y : M} :
    y ∈ S.side σ ↔ ∃ x, S.tube (x, -((σ : ℤ) : ℝ)) = y := by
  constructor
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    exact ⟨x, by rw [show t = _ from ht]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, _), rfl, rfl⟩

theorem tube_mem_side_iff {σ : ℤˣ} {p : S.Surface × ℝ} :
    S.tube p ∈ S.side σ ↔ p.2 = -((σ : ℤ) : ℝ) := by
  rw [side, S.injective_tube.mem_set_image]
  rfl

theorem side_subset_cut (σ : ℤˣ) : S.side σ ⊆ S.cut := by
  rintro _ ⟨p, hp, rfl⟩
  refine S.tube_mem_cut_iff.2 fun h => ?_
  rw [show p.2 = _ from hp] at h
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h

theorem isCompact_side (σ : ℤˣ) : IsCompact (S.side σ) := by
  have h : S.side σ = S.tube '' (univ ×ˢ {-((σ : ℤ) : ℝ)}) := by
    rw [side]
    congr 1
    ext p
    simp
  rw [h]
  exact (isCompact_univ.prod isCompact_singleton).image S.isOpenEmbedding_tube.continuous

theorem isClosed_cut : IsClosed S.cut :=
  (S.isOpenEmbedding_tube.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl

theorem disjoint_sides : Disjoint (S.side 1) (S.side (-1)) := by
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨p, hp, rfl⟩ := hy
  have h := S.tube_mem_side_iff.1 hy'
  rw [show p.2 = _ from hp] at h
  norm_num at h

/-- The boundary of the cut as a subset of `M`. -/
def cutBoundary : Set M :=
  (S.cut ∩ (𝓡∂ 3).boundary M) ∪ (S.side 1 ∪ S.side (-1))

theorem side_subset_cutBoundary (σ : ℤˣ) : S.side σ ⊆ S.cutBoundary := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  exacts [fun y hy => Or.inr (Or.inl hy), fun y hy => Or.inr (Or.inr hy)]

theorem cutBoundary_subset_cut : S.cutBoundary ⊆ S.cut :=
  union_subset inter_subset_left (union_subset (S.side_subset_cut 1) (S.side_subset_cut (-1)))

theorem isCompact_cutBoundary : IsCompact S.cutBoundary :=
  ((S.isClosed_cut.inter (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞)
    (by simp))).isCompact).union ((S.isCompact_side 1).union (S.isCompact_side (-1)))

/-- Interior points of the cut off the two copies are inner points of it. -/
theorem cut_mem_nhds {y : M} (hy : y ∈ S.cut) (h : y ∉ S.side 1) (h' : y ∉ S.side (-1)) :
    S.cut ∈ 𝓝 y := by
  have hc : IsClosed (S.tube '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image S.isOpenEmbedding_tube.continuous).isClosed
  refine mem_of_superset (hc.isOpen_compl.mem_nhds ?_) ?_
  · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    have ht' : t ∉ Ioo (-1 : ℝ) 1 := S.tube_mem_cut_iff.1 hy
    rcases ht.1.eq_or_lt with e | e
    · exact h (S.tube_mem_side_iff.2 (by simpa using e.symm))
    rcases ht.2.eq_or_lt with e' | e'
    · exact h' (S.tube_mem_side_iff.2 (by simpa using e'))
    · exact ht' ⟨e, e'⟩
  · rintro z hz ⟨⟨x, t⟩, ht, rfl⟩
    exact hz ⟨(x, t), ⟨mem_univ _, Ioo_subset_Icc_self ht⟩, rfl⟩

/-- A point of a copy is not an inner point of the cut. -/
theorem not_cut_mem_nhds_of_mem_side {σ : ℤˣ} {y : M} (hy : y ∈ S.side σ) : S.cut ∉ 𝓝 y := by
  obtain ⟨x, rfl⟩ := S.mem_side_iff.1 hy
  intro h
  have hline : Continuous fun t : ℝ => S.tube (x, t) :=
    S.isOpenEmbedding_tube.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hline.continuousAt.preimage_mem_nhds h)
  have hmin : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine S.tube_mem_cut_iff.1 (hball (show (-1 + min (δ / 2) 1 : ℝ) ∈ Metric.ball _ δ from ?_)) ?_
    · rw [Metric.mem_ball, Real.dist_eq]
      norm_num
      rw [abs_of_pos hmin]
      linarith [min_le_left (δ / 2) 1]
    · exact ⟨by linarith, by linarith [min_le_right (δ / 2) 1]⟩
  · refine S.tube_mem_cut_iff.1 (hball (show (1 - min (δ / 2) 1 : ℝ) ∈ Metric.ball _ δ from ?_)) ?_
    · rw [Metric.mem_ball, Real.dist_eq]
      norm_num
      rw [abs_of_pos hmin]
      linarith [min_le_left (δ / 2) 1]
    · exact ⟨by linarith [min_le_right (δ / 2) 1], by linarith⟩

variable {S} {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {h : M' → M}

omit [CompactSpace M'] [T2Space M'] in
/-- An embedding onto the cut carries the boundary onto the boundary of the cut. -/
theorem image_boundary_eq (hh : IsEmbedding h) (hr : range h = S.cut) :
    h '' (𝓡∂ 3).boundary M' = S.cutBoundary := by
  obtain ⟨hopen, hint⟩ := Manifold3.SmoothUniqueness.isOpenEmbedding_comp_interiorOpens
    (I := 𝓡∂ 3) hh.continuous hh.injective
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    by_contra hy
    have hcut : h p ∈ S.cut := hr ▸ mem_range_self p
    simp only [cutBoundary, mem_union, mem_inter_iff, not_or, not_and] at hy
    have hyi : (𝓡∂ 3).IsInteriorPoint (h p) :=
      ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint _).resolve_right (hy.1 hcut)
    have hn := S.cut_mem_nhds hcut hy.2.1 hy.2.2
    obtain ⟨e, he⟩ :=
      (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) (h p)).1 hyi
    have : Nonempty M' := ⟨p⟩
    have hOr : interior S.cut ⊆ range h := hr ▸ interior_subset
    -- near `p` the manifold is a copy of an open subset of `M`
    let k : OpenPartialHomeomorph M' M :=
      { toFun := h
        invFun := Function.invFun h
        source := h ⁻¹' interior S.cut
        target := interior S.cut
        map_source' := fun x hx => hx
        map_target' := fun y hy => by
          show h (Function.invFun h y) ∈ interior S.cut
          rwa [Function.invFun_eq (hOr hy)]
        left_inv' := fun x _ => Function.leftInverse_invFun hh.injective x
        right_inv' := fun y hy => Function.invFun_eq (hOr hy)
        open_source := isOpen_interior.preimage hh.continuous
        open_target := isOpen_interior
        continuousOn_toFun := hh.continuous.continuousOn
        continuousOn_invFun := hh.isInducing.continuousOn_iff.2
          (continuousOn_id.congr fun y hy => Function.invFun_eq (hOr hy)) }
    exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint p).1 hp
      ((Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) p).2
        ⟨k.trans e, ⟨mem_interior_iff_mem_nhds.2 hn, he⟩⟩)
  · intro hy
    obtain ⟨p, rfl⟩ : y ∈ range h := hr ▸ S.cutBoundary_subset_cut hy
    refine ⟨p, ?_, rfl⟩
    by_contra hp
    have hpi : (𝓡∂ 3).IsInteriorPoint p :=
      ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint _).resolve_right hp
    rcases hy with ⟨-, hb⟩ | hs | hs
    · exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb (hint p hpi)
    all_goals
      refine S.not_cut_mem_nhds_of_mem_side hs (mem_of_superset
        (hopen.isOpen_range.mem_nhds ⟨⟨p, hpi⟩, rfl⟩) ?_)
      rintro _ ⟨x, rfl⟩
      exact hr ▸ mem_range_self x.1

/-- **Motions of the boundary of the cut extend inwards.**  Given a compact set `Y` of interior
points there are an open set `V` and a closed set `P ⊆ V`, a neighbourhood of `Y` and of a point
in every component of the interior, such that every plane motion of the boundary of the cut is
induced by a homeomorphism of the manifold that rests on `V`. -/
theorem exists_deep (hh : IsEmbedding h) (hr : range h = S.cut) {Y : Set M'} (hY : IsCompact Y)
    (hYi : Y ⊆ (𝓡∂ 3).interior M') :
    ∃ V P : Set M', IsOpen V ∧ IsClosed P ∧ P ⊆ V ∧ (∀ y ∈ Y, P ∈ 𝓝 y) ∧
      (∀ x ∈ (𝓡∂ 3).interior M', ∃ y ∈ connectedComponentIn ((𝓡∂ 3).interior M') x, P ∈ 𝓝 y) ∧
      ∀ ψ : S.cutBoundary ≃ₜ S.cutBoundary, GoodSurface.IsPlaneMotion ψ →
        ∃ T : M' ≃ₜ M', EqOn T id V ∧ ∀ b ∈ (𝓡∂ 3).boundary M', ∀ hb : h b ∈ S.cutBoundary,
          T b ∈ (𝓡∂ 3).boundary M' ∧ h (T b) = ψ ⟨h b, hb⟩ := by
  obtain ⟨V, P, hV, hP, hPV, hPY, hmeet, hext⟩ := GoodSurface.exists_shallowMoves hY hYi
  have him := image_boundary_eq hh hr
  let β : (𝓡∂ 3).boundary M' ≃ₜ S.cutBoundary :=
    (hh.homeomorphImage ((𝓡∂ 3).boundary M')).trans (Homeomorph.setCongr him)
  refine ⟨V, P, hV, hP, hPV, hPY, hmeet, fun ψ hψ => ?_⟩
  induction hψ with
  | refl =>
    exact ⟨Homeomorph.refl M', fun _ _ => rfl, fun b hb _ => ⟨hb, rfl⟩⟩
  | chart f hf r C hC hout ψ hin hfix =>
    obtain ⟨T, hTV, hT, hTfix⟩ := hext (β.symm ∘ f) (β.symm.continuous.comp hf.continuous)
      (β.symm.injective.comp hf.injective) r C hC hout
    have hβ : ∀ x, h (β.symm (f x)) = f x := fun x =>
      congrArg Subtype.val (β.apply_symm_apply (f x))
    refine ⟨T, hTV, fun b hb hb' => ?_⟩
    by_cases hbC : (⟨h b, hb'⟩ : S.cutBoundary) ∈ f '' C
    · obtain ⟨x, -, hx⟩ := hbC
      have hbx : b = (β.symm (f x) : M') := hh.injective
        ((congrArg Subtype.val hx).symm.trans (hβ x).symm)
      have hTb : T b = (β.symm (f (r x)) : M') := hbx ▸ hT x
      refine ⟨hTb ▸ (β.symm (f (r x))).2, ?_⟩
      rw [hTb, hβ, ← hin, hx]
    · have hTb : T b = b := hTfix b hb fun ⟨x, hxC, hx⟩ => hbC ⟨x, hxC, Subtype.ext
        ((hβ x).symm.trans (congrArg h hx))⟩
      refine ⟨hTb.symm ▸ hb, ?_⟩
      rw [hTb, hfix _ hbC]
  | trans hφ hψ ihφ ihψ =>
    obtain ⟨T, hTV, hT⟩ := ihφ
    obtain ⟨T', hTV', hT'⟩ := ihψ
    refine ⟨T.trans T', fun x hx => ?_, fun b hb hb' => ?_⟩
    · show T' (T x) = x
      rw [show T x = x from hTV hx]
      exact hTV' hx
    · obtain ⟨hTb, hTb'⟩ := hT b hb hb'
      have hmem : h (T b) ∈ S.cutBoundary := hTb'.symm ▸ Subtype.coe_prop _
      obtain ⟨h₁, h₂⟩ := hT' (T b) hTb hmem
      refine ⟨h₁, h₂.trans ?_⟩
      simp only [Homeomorph.trans_apply]
      exact congrArg (fun z => ((_ : S.cutBoundary ≃ₜ S.cutBoundary) z : M)) (Subtype.ext hTb')

end DecomposingSurface

end Sutured
