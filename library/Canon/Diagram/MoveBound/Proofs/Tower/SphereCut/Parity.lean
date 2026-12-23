/-
The parity of the points that a cut surface with a side leaves on an edge.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.Separation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscArcs

/-!
# The parity of a cut on an edge

Let a surface cut by a triangulation hold the frontier in the polyhedron of a set, its side,
on which the cutting function is positive nearby.  Then the number of points that it leaves on an
edge is odd exactly when one end of the edge is on the side and the other is not.

## Main results

* `LowDimensionalTopology.Tower.count_pattern_eq_sides`
-/

open Set Topology Filter Canon Canon.TetraComplex Canon.Triangulation

open Riemannian.Surgery (mem_iff_mem_of_disjoint_frontier)

namespace LowDimensionalTopology.Tower

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}
  {K' : Geometry.SimplicialComplex ℝ (Fin T.numVertices → ℝ)}
  {h : (Fin T.numVertices → ℝ) → ℝ} {D W : Set (Fin T.numVertices → ℝ)}

/-- Along an edge of the subdivision the side changes exactly at a point of the cut. -/
theorem side_add_side (C : T.IsDiscCut K' h D)
    (hfr : ∀ x ∈ T.geometricComplex.space, x ∈ frontier W → x ∈ D)
    (hsign : ∀ z ∈ D, ∀ᶠ x in 𝓝[T.geometricComplex.space] z, x ∈ W ↔ 0 < vertexMap K' h x)
    {u w : Fin T.numVertices → ℝ} (huw : u ≠ w) (hσ : ({u, w} : Finset _) ∈ K'.faces) :
    W.indicator (1 : (Fin T.numVertices → ℝ) → ZMod 2) u + W.indicator 1 w =
      if ({u, w} : Finset _) ∈ C.piece.faces then 1 else 0 := by
  classical
  set σ : Finset (Fin T.numVertices → ℝ) := {u, w}
  have hhull : convexHull ℝ (σ : Set (Fin T.numVertices → ℝ)) = segment ℝ u w := by
    simp [σ, convexHull_pair]
  have hspace : segment ℝ u w ⊆ T.geometricComplex.space :=
    hhull ▸ C.isSubdivision.space_eq ▸ K'.convexHull_subset_space hσ
  let γ : ℝ → Fin T.numVertices → ℝ := fun t => (1 - t) • u + t • w
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ u w := fun t ht =>
    ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  obtain ⟨a, ha⟩ := exists_affine_interpolation (K'.indep hσ) h
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, vertexMap K' h (γ t) = (1 - t) * h u + t * h w := fun t ht => by
    rw [vertexMap_eq_affine hσ (hhull.symm ▸ hseg t ht) ha]
    have := Convex.combo_affine_apply (f := (a : (Fin T.numVertices → ℝ) →ᵃ[ℝ] ℝ))
      (x := u) (y := w) (sub_add_cancel (1 : ℝ) t)
    simpa [γ, ha u (by simp [σ]), ha w (by simp [σ])] using this
  have hγ : Continuous γ := by fun_prop
  have h0 : γ 0 = u := by simp [γ]
  have h1 : γ 1 = w := by simp [γ]
  have hcross : ∀ x ∈ segment ℝ u w, x ∈ D → σ ∈ C.piece.faces := fun x hx hxD => by
    obtain ⟨-, hx0⟩ := C.piece.mem_space hxD
    obtain ⟨τ, hτσ, hτ, hxτ⟩ := exists_mem_openFace (hhull.symm ▸ hx)
    refine C.piece.mem_faces.2 ⟨hσ,
      (isCrossed_of_mem_openFace C.piece.ne_zero (K'.down_closed hσ hτσ hτ) hxτ hx0).mono hτσ,
      C.piece.zeroCell_subset hσ ⟨hhull.symm ▸ hx, hx0⟩ hxD⟩
  by_cases hP : σ ∈ C.piece.faces
  swap
  · rw [if_neg hP]
    have hiff := mem_iff_mem_of_disjoint_frontier (P := W) (convex_segment u w).isPreconnected
      (disjoint_left.2 fun x hx hxf => hP (hcross x hx (hfr x (hspace hx) hxf)))
      (left_mem_segment ℝ u w) (right_mem_segment ℝ u w)
    by_cases hu : u ∈ W
    · simp [hu, hiff.1 hu, CharTwo.add_self_eq_zero]
    · simp [hu, mt hiff.2 hu]
  rw [if_pos hP]
  obtain ⟨-, hc, hcell⟩ := C.piece.mem_faces.1 hP
  -- the one zero
  have hopp : h u < 0 ∧ 0 < h w ∨ h w < 0 ∧ 0 < h u := by
    obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hc
    simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    exacts [absurd hp' hq'.not_gt, .inr ⟨hq', hp'⟩, .inl ⟨hq', hp'⟩, absurd hp' hq'.not_gt]
  have hd : h u - h w ≠ 0 := by rcases hopp with h' | h' <;> intro e <;> linarith [h'.1, h'.2]
  set t₀ := h u / (h u - h w)
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := by
    rcases hopp with h' | h'
    · refine ⟨div_pos_of_neg_of_neg h'.1 (by linarith [h'.2]), ?_⟩
      rw [div_lt_one_of_neg (by linarith [h'.1, h'.2])]
      linarith [h'.2]
    · refine ⟨div_pos h'.2 (by linarith [h'.1]), ?_⟩
      rw [div_lt_one (by linarith [h'.1, h'.2])]
      linarith [h'.1]
  have hzero : (1 - t₀) * h u + t₀ * h w = 0 := by
    simp only [t₀]
    field_simp
    ring
  have hz : γ t₀ ∈ D := hcell ⟨hhull.symm ▸ hseg t₀ (Ioo_subset_Icc_self ht₀),
    (hval t₀ (Ioo_subset_Icc_self ht₀)).trans hzero⟩
  have honly : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D → t = t₀ := fun t ht hD => by
    have := (hval t ht).symm.trans (C.piece.mem_space hD).2
    rw [eq_div_iff hd]
    linarith
  -- on each half the side is that near the zero
  have hhalf : ∀ {t} {J : Set ℝ}, J ⊆ Icc (0 : ℝ) 1 → IsPreconnected J → t₀ ∉ J → t ∈ J →
      t₀ ∈ closure J → ∃ t' ∈ J, (γ t ∈ W ↔ 0 < (1 - t') * h u + t' * h w) := by
    intro t J hJ hJc hout ht hcl
    have hto : Tendsto γ (𝓝[J] t₀) (𝓝[T.geometricComplex.space] (γ t₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ.continuousWithinAt,
        eventually_nhdsWithin_of_forall fun x hx => hspace (hseg x (hJ hx))⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨t', ht', hJt'⟩ :=
      ((hto.eventually (hsign _ hz)).and eventually_mem_nhdsWithin).exists
    refine ⟨t', hJt', (mem_iff_mem_of_disjoint_frontier (P := W) (hJc.image γ hγ.continuousOn)
      (disjoint_left.2 ?_) (mem_image_of_mem γ ht) (mem_image_of_mem γ hJt')).trans
      (hval t' (hJ hJt') ▸ ht')⟩
    rintro _ ⟨x, hx, rfl⟩ hxf
    exact hout (honly x (hJ hx) (hfr _ (hspace (hseg x (hJ hx))) hxf) ▸ hx)
  obtain ⟨s, hs, hsu⟩ := hhalf (J := Ico 0 t₀) (t := 0)
    (fun x hx => ⟨hx.1, (hx.2.trans ht₀.2).le⟩) isPreconnected_Ico (by simp)
    (left_mem_Ico.2 ht₀.1) (by rw [closure_Ico ht₀.1.ne]; exact right_mem_Icc.2 ht₀.1.le)
  obtain ⟨s', hs', hsw⟩ := hhalf (J := Ioc t₀ 1) (t := 1)
    (fun x hx => ⟨(ht₀.1.trans hx.1).le, hx.2⟩) isPreconnected_Ioc (by simp)
    (right_mem_Ioc.2 ht₀.2) (by rw [closure_Ioc ht₀.2.ne]; exact left_mem_Icc.2 ht₀.2.le)
  rw [h0] at hsu
  rw [h1] at hsw
  have key : (u ∈ W ∧ w ∉ W) ∨ (u ∉ W ∧ w ∈ W) := by
    rw [hsu, hsw]
    rcases hopp with h' | h'
    · exact .inr ⟨fun hp => by nlinarith [hs.2], by nlinarith [hs'.1]⟩
    · exact .inl ⟨by nlinarith [hs.2], fun hp => by nlinarith [hs'.1]⟩
  rcases key with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> simp [hu, hw]

open Classical in
/-- **The parity on an edge** of the points of a cut is the sum of the sides of its ends. -/
theorem count_pattern_eq_sides (C : T.IsDiscCut K' h D)
    (hfr : ∀ x ∈ T.geometricComplex.space, x ∈ frontier W → x ∈ D)
    (hsign : ∀ z ∈ D, ∀ᶠ x in 𝓝[T.geometricComplex.space] z, x ∈ W ↔ 0 < vertexMap K' h x)
    {e : Finset (Fin T.numVertices)} (he : e ∈ T.tetraComplex.edges) :
    (C.pattern.count e : ZMod 2) = ∑ v ∈ e, W.indicator 1 (unitVertex v) := by
  obtain ⟨s, hs, hes, he₂⟩ := T.tetraComplex.mem_edges.1 he
  obtain ⟨F, heF, hFs, hF₃⟩ := Finset.exists_subsuperset_card_eq hes (n := 3) (by omega)
    (by rw [T.tetraComplex.card_of_mem s hs]; omega)
  have hF : F ∈ T.tetraComplex.triangles :=
    (TetraComplex.mem_triangles _).2 ⟨s, hs, hFs, hF₃⟩
  obtain ⟨p, q, hpq, hepq⟩ : ∃ p q, p < q ∧ e = {p, q} := by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he₂
    rcases lt_or_gt_of_ne hab with h' | h'
    exacts [⟨a, b, h', rfl⟩, ⟨b, a, h', Finset.pair_comm a b⟩]
  have hψ : ∀ σ ∈ K'.faces, T.carrier σ ⊆ F → ∀ u w, u ≠ w → σ = {u, w} →
      W.indicator (1 : (Fin T.numVertices → ℝ) → ZMod 2) u + W.indicator 1 w =
        if σ ∈ C.nodes F then 1 else 0 := by
    rintro σ hσ hσF u w huw rfl
    refine (side_add_side C hfr hsign huw hσ).trans (if_congr ?_ rfl rfl)
    exact ⟨fun hP => C.mem_nodes.2 ⟨hP, Finset.card_pair huw, hσF⟩,
      fun hn => (C.mem_nodes.1 hn).1⟩
  have key := (C.label_along_edge hF heF he₂ subset_rfl hψ hpq hepq).2
  rw [hepq, Finset.sum_pair hpq.ne, add_comm, key, ← hepq]
  refine congrArg Nat.cast (Finset.card_bij (fun c _ => C.pointOf c) (fun c hc => ?_)
    (fun a ha b hb hab => ?_) fun x hx => ?_).symm
  · obtain ⟨hc, hce⟩ := Finset.mem_filter.1 hc
    obtain ⟨hcP, hc₂, -⟩ := C.mem_nodes.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hcP, hc₂, hce ▸ he₂⟩), hce⟩
  · obtain ⟨ha, hae⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, -⟩ := Finset.mem_filter.1 hb
    exact C.eq_of_pointOf_eq (C.mem_nodes.1 ha).1 (C.mem_nodes.1 hb).1 (C.mem_nodes.1 ha).2.1
      (C.mem_nodes.1 hb).2.1 (hae ▸ he₂) hab
  · obtain ⟨hx, hxe⟩ := Finset.mem_filter.1 hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨haP, ha₂, -⟩ := Finset.mem_filter.1 ha
    exact ⟨a, Finset.mem_filter.2 ⟨C.mem_nodes.2 ⟨haP, ha₂, hxe.subset.trans heF⟩, hxe⟩, rfl⟩

end LowDimensionalTopology.Tower
