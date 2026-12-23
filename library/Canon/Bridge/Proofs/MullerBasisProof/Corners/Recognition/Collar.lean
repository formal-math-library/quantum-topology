/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.Double
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.SideLine

/-!
# Collars of boundary sides

A point of a boundary side of a glued space of ideal triangles has, off any closed set which
misses it, a neighbourhood made of a connected part of the interior and of points of the side.

## Main statements

* `Surface.IdealRealization.exists_collar`: the neighbourhood.
* `Surface.IdealRealization.mem_disc_of_enters`: a path which sets out from a boundary point on
  the rim of a disc and does not meet the rim again before its end ends in the disc.
-/

open scoped Manifold Topology
open Set Metric

noncomputable section

namespace Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)]

/-- **A collar at a point of a boundary side.** -/
theorem exists_collar {f : F} {k : Fin 3} (hb : IsBoundarySide side f k) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {K : Set (IdealRealization side)} (hK : IsClosed K)
    (hmem : sidePt side f k t ∉ K) :
    ∃ W : Set (IdealRealization side), IsPreconnected W ∧
      Disjoint W ((𝓡∂ 2).boundary (IdealRealization side) ∪ K) ∧
      W ∪ sidePt side f k '' Ioo 0 1 ∈ 𝓝 (sidePt side f k t) := by
  set x₀ : idealTriangle := ⟨sideAt k t, sideAt_mem k ht.1 ht.2⟩
  rw [sidePt_eq_mk f k ht] at hmem ⊢
  obtain ⟨U, hU, hUK⟩ := isOpen_induced_iff.1 (hK.isOpen_compl.preimage (continuous_mk side f))
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x₀ ((Set.ext_iff.1 hUK x₀).2 hmem)
  set ε := min δ (min t (1 - t))
  have hε : 0 < ε := lt_min hδ (lt_min ht.1 (by linarith [ht.2]))
  set O : Set idealTriangle := {x | (x : Fin 3 → ℝ) ∈ ball (x₀ : Fin 3 → ℝ) ε}
  have hO : IsOpen O := isOpen_ball.preimage continuous_subtype_val
  have hOK : ∀ x ∈ O, mk side f x ∉ K := fun x hx =>
    (Set.ext_iff.1 hUK x).1 (hδU (ball_subset_ball (min_le_left _ _) hx))
  have hOpos : ∀ x ∈ O, 0 < (x : Fin 3 → ℝ) k ∧ 0 < (x : Fin 3 → ℝ) (k + 1) := by
    intro x hx
    have h : ∀ i, |(x : Fin 3 → ℝ) i - sideAt k t i| < ε := fun i => by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist (x : Fin 3 → ℝ) (sideAt k t) i).trans_lt hx
    have h0 := (abs_lt.1 (h k)).1
    have h1 := (abs_lt.1 (h (k + 1))).1
    rw [sideAt_self] at h0
    rw [sideAt_add_one] at h1
    have e2 : ε ≤ min t (1 - t) := min_le_right _ _
    constructor
    · linarith [e2.trans (min_le_right t (1 - t))]
    · linarith [e2.trans (min_le_left t (1 - t))]
  set W := mk side f '' (O ∩ {x | ∀ i, 0 < (x : Fin 3 → ℝ) i})
  refine ⟨W, ?_, ?_, ?_⟩
  · have e : W = mkOfPlane side f ''
        (idealTriangle ∩ (ball (x₀ : Fin 3 → ℝ) ε ∩ {x | ∀ i, 0 < x i})) := by
      ext z
      constructor
      · rintro ⟨x, ⟨hx, hpos⟩, rfl⟩
        exact ⟨x, ⟨x.2, hx, hpos⟩, mkOfPlane_coe f x⟩
      · rintro ⟨x, ⟨hx, hball, hpos⟩, rfl⟩
        exact ⟨⟨x, hx⟩, ⟨hball, hpos⟩, (mkOfPlane_of_mem f hx).symm⟩
    rw [e]
    refine IsPreconnected.image ?_ _ ((continuousOn_mkOfPlane side f).mono inter_subset_left)
    have hcv : Convex ℝ {x : Fin 3 → ℝ | ∀ i, 0 < x i} := by
      intro x hx y hy a b ha hb hab i
      show 0 < a * x i + b * y i
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab
        simp [hab, hy i]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)
    exact (convex_idealTriangle.inter ((convex_ball _ ε).inter hcv)).isPreconnected
  · rw [disjoint_left]
    rintro _ ⟨x, ⟨hx, hpos⟩, rfl⟩ (h | h)
    · obtain ⟨j, hj, -⟩ := (mk_mem_boundary_iff f x).1 h
      exact (hpos (j + 2)).ne' hj
    · exact hOK x hx h
  · set C : Set ((_ : F) × idealTriangle) := (Sigma.mk f '' O)ᶜ
    have hC : IsClosed C := (isOpenMap_sigmaMk (i := f) _ hO).isClosed_compl
    refine mem_nhds_iff.2 ⟨((fun p : (_ : F) × idealTriangle => mk side p.1 p.2) '' C)ᶜ, ?_,
      (isClosedMap_sigma_mk hs.out C hC).isOpen_compl, ?_⟩
    · intro z hz
      obtain ⟨g, y, rfl⟩ := exists_rep z
      obtain ⟨x, hx, e⟩ : ∃ x ∈ O, (⟨f, x⟩ : (_ : F) × idealTriangle) = ⟨g, y⟩ :=
        by_contra fun h => hz ⟨⟨g, y⟩, fun hm => h hm, rfl⟩
      cases e
      by_cases hpos : ∀ i, 0 < (y : Fin 3 → ℝ) i
      · exact Or.inl ⟨y, ⟨hx, hpos⟩, rfl⟩
      · obtain ⟨i, hi⟩ := not_forall.1 hpos
        have hi0 : (y : Fin 3 → ℝ) i = 0 :=
          le_antisymm (not_lt.1 hi) (idealTriangle_nonneg y.2 i)
        obtain ⟨p0, p1⟩ := hOpos y hx
        have hk : i = k + 2 := by
          rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
          exacts [absurd hi0 p0.ne', absurd hi0 p1.ne', rfl]
        subst hk
        exact Or.inr ⟨_, coord_mem_Ioo hi0, (mk_eq_sidePt f hi0).symm⟩
    · rintro ⟨⟨g, y⟩, hC', e⟩
      have e' : mk side g y = sidePt side f k t := e.trans (sidePt_eq_mk f k ht).symm
      obtain ⟨rfl, hy⟩ := eq_of_mk_eq_sidePt hb ht e'
      exact hC' ⟨y, show (y : Fin 3 → ℝ) ∈ ball _ ε by rw [hy]; exact mem_ball_self hε, rfl⟩

/-- **A path which enters a disc stays in it.**  A path which starts at a point of a boundary
side on the rim of a disc, near which the rim is in the boundary, and which until its end meets
neither the rim nor the side again, ends in the disc. -/
theorem mem_disc_of_enters {G : ℂ → IdealRealization side} (hG : Canon.IsDiscMap G)
    (hGb : ∀ z ∈ ball (0 : ℂ) 1, G z ∉ (𝓡∂ 2).boundary (IdealRealization side))
    (hGo : IsOpen (G '' ball 0 1)) {f : F} {k : Fin 3} (hb : IsBoundarySide side f k) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {K : Set (IdealRealization side)} (hK : IsClosed K)
    (hrim : G '' sphere 0 1 ⊆ K ∪ (𝓡∂ 2).boundary (IdealRealization side))
    {c : ℝ → IdealRealization side} (hc : ContinuousOn c (Icc 0 1))
    (h0 : c 0 = sidePt side f k t) (h0rim : c 0 ∈ G '' sphere 0 1) (h0K : c 0 ∉ K)
    (hoff : ∀ s ∈ Ioo (0 : ℝ) 1, c s ∉ G '' sphere 0 1 ∧ c s ∉ sidePt side f k '' Ioo 0 1) :
    c 1 ∈ G '' closedBall 0 1 := by
  have : T2Space (IdealRealization side) := t2Space_of_sideLeTwo hs.out
  obtain ⟨W, hW, hWd, hWn⟩ := exists_collar hb ht hK (h0 ▸ h0K)
  set D := G '' closedBall (0 : ℂ) 1
  have hDc : IsClosed D := hG.isCompact_image.isClosed
  have hsplit : D = G '' ball 0 1 ∪ G '' sphere 0 1 := by
    rw [← image_union, ball_union_sphere]
  have hdisj : Disjoint (G '' ball 0 1) Dᶜ :=
    disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
  have hcover : ∀ x, x ∉ G '' sphere 0 1 → x ∈ G '' ball 0 1 ∪ Dᶜ := fun x hx => by
    by_cases h : x ∈ D
    · rw [hsplit] at h
      exact Or.inl (h.resolve_right hx)
    · exact Or.inr h
  have hWU : W ⊆ G '' ball 0 1 := by
    refine hW.subset_left_of_subset_union hGo hDc.isOpen_compl hdisj (fun x hx => hcover x fun h =>
      disjoint_left.1 hWd hx (hrim h).symm) ?_
    obtain ⟨v, hv, ev⟩ := h0rim
    have hcl : c 0 ∈ closure (G '' ball 0 1) := by
      rw [← ev]
      refine ((hG.continuousOn v (sphere_subset_closedBall hv)).mono
        ball_subset_closedBall).mem_closure_image ?_
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact sphere_subset_closedBall hv
    rw [h0, mem_closure_iff_nhds] at hcl
    obtain ⟨x, hx, hxU⟩ := hcl _ hWn
    rcases hx with hx | ⟨u, hu, rfl⟩
    · exact ⟨x, hx, hxU⟩
    · obtain ⟨z, hz, e⟩ := hxU
      exact absurd (e ▸ sidePt_mem_boundary hb hu) (hGb z hz)
  have hin : (c '' Ioo 0 1 ∩ G '' ball 0 1).Nonempty := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ W ∪ sidePt side f k '' Ioo 0 1 :=
      ((hc 0 (left_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)).eventually
          (h0.symm ▸ hWn)
    obtain ⟨s, hs', hs01⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨c s, mem_image_of_mem c hs01, hWU (hs'.resolve_right (hoff s hs01).2)⟩
  have hsub : c '' Ioo 0 1 ⊆ G '' ball 0 1 :=
    (isPreconnected_Ioo.image c (hc.mono Ioo_subset_Icc_self)).subset_left_of_subset_union hGo
      hDc.isOpen_compl hdisj (image_subset_iff.2 fun s hs' => hcover _ (hoff s hs').1) hin
  refine closure_minimal (hsub.trans (image_mono ball_subset_closedBall)) hDc ?_
  refine ((hc 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).mem_closure_image ?_
  rw [closure_Ioo zero_ne_one]
  exact right_mem_Icc.2 zero_le_one

end Surface.IdealRealization
