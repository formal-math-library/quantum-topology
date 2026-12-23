/-
A small push of a manifold off its boundary that keeps a surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceSlab
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BoundaryCircle

/-!
# Small pushes along the collar of a cut frame

The collar of a cut frame gives a family of maps of the manifold starting at the identity, into
the interior afterwards, with the surface and its complement kept.

## Main results

* `Canon.CutFrame.exists_small_push`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A family of maps pushing into the interior and keeping the surface and its complement. -/
theorem CutFrame.exists_small_push (D : CutFrame S) :
    ∃ P : C(Icc (0 : ℝ) (1 / 4) × M, M), (∀ x, P (⟨0, by norm_num⟩, x) = x) ∧
      (∀ q, 0 < (q.1 : ℝ) → P q ∈ (𝓡∂ 3).interior M) ∧ ∀ q, P q ∈ S ↔ q.2 ∈ S := by
  classical
  let c := D.collar
  let e := D.isCollar.isOpenEmbedding.isEmbedding.toHomeomorph
  let μ : ℝ → ℝ → ℝ := fun κ t => t + κ * max 0 (1 / 2 - t)
  have hμ : ∀ κ ∈ Icc (0 : ℝ) (1 / 4), ∀ t ∈ Ico (0 : ℝ) 1, μ κ t ∈ Ico (0 : ℝ) 1 := by
    intro κ hκ t ht
    rcases le_total (1 / 2 - t) 0 with h | h
    · simp only [μ, max_eq_left h, mul_zero, add_zero]
      exact ht
    · simp only [μ, max_eq_right h]
      constructor <;> nlinarith [hκ.1, hκ.2, ht.1, ht.2]
  let g : Icc (0 : ℝ) (1 / 4) × (manifoldBoundary 3 M × Ico (0 : ℝ) 1) → M := fun q =>
    c (q.2.1, ⟨μ q.1 q.2.2, hμ _ q.1.2 _ q.2.2.2⟩)
  have hg : Continuous g := D.isCollar.isOpenEmbedding.continuous.comp (by fun_prop)
  let P : Icc (0 : ℝ) (1 / 4) × M → M := fun q =>
    if h : q.2 ∈ range c then g (q.1, e.symm ⟨q.2, h⟩) else q.2
  have hP : ∀ κ p, P (κ, c p) = g (κ, p) := fun κ p => by
    simp only [P, dif_pos (mem_range_self p)]
    exact congrArg (fun r => g (κ, r)) (e.symm_apply_apply p)
  have hPo : ∀ q : Icc (0 : ℝ) (1 / 4) × M, q.2 ∉ collarBand c (1 / 2) → P q = q.2 := by
    rintro ⟨κ, x⟩ hx
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      have hp : 1 / 2 < (p.2 : ℝ) := not_le.1 fun hle => hx ⟨p, hle, rfl⟩
      rw [hP]
      refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
      simp only [μ, max_eq_left (show 1 / 2 - (p.2 : ℝ) ≤ 0 by linarith), mul_zero, add_zero]
    · exact dif_neg h
  have hband : IsClosed (collarBand c (1 / 2)) := by
    have : CompactSpace (manifoldBoundary 3 M) := isCompact_iff_compactSpace.1
      isClosed_manifoldBoundary.isCompact
    refine (IsCompact.image ?_ D.isCollar.isOpenEmbedding.continuous).isClosed
    rw [show {p : manifoldBoundary 3 M × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ 1 / 2} =
      univ ×ˢ {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 2} by ext p; simp]
    refine isCompact_univ.prod (IsEmbedding.subtypeVal.isInducing.isCompact_iff.2 ?_)
    convert isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)
    ext s
    exact ⟨fun ⟨r, hr, hrs⟩ => hrs ▸ ⟨r.2.1, hr⟩,
      fun hs => ⟨⟨s, hs.1, hs.2.trans_lt (by norm_num)⟩, hs.2, rfl⟩⟩
  refine ⟨⟨P, continuous_iff_continuousAt.2 fun q => ?_⟩, fun x => ?_, fun q hq => ?_, fun q => ?_⟩
  · by_cases h : q.2 ∈ range c
    · obtain ⟨p, hp⟩ := h
      have hi : IsOpenEmbedding (fun r : Icc (0 : ℝ) (1 / 4) × (manifoldBoundary 3 M × Ico (0 : ℝ) 1) =>
          ((r.1, c r.2) : Icc (0 : ℝ) (1 / 4) × M)) :=
        IsOpenEmbedding.id.prodMap D.isCollar.isOpenEmbedding
      rw [show q = (q.1, c p) from Prod.ext rfl hp.symm]
      refine (hi.continuousAt_iff (x := (q.1, p))).1 ?_
      exact (hg.continuousAt (x := (q.1, p))).congr (Eventually.of_forall fun r => (hP r.1 r.2).symm)
    · refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.eventually (hband.isOpen_compl.mem_nhds fun hx =>
        h (image_subset_range _ _ hx))] with r hr
      exact (hPo r hr).symm
  · by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      refine (hP _ p).trans (congrArg c (Prod.ext rfl (Subtype.ext ?_)))
      show (p.2 : ℝ) + 0 * _ = p.2
      ring
    · exact dif_neg h
  · show P q ∈ _
    rw [← (𝓡∂ 3).compl_boundary, ← manifoldBoundary_eq_boundary, mem_compl_iff]
    obtain ⟨κ, x⟩ := q
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      rw [hP]
      intro hb
      have := D.isCollar.isOpenEmbedding.injective
        ((D.isCollar.apply_zero ⟨g (κ, p), hb⟩) : c _ = c (p.1, _))
      have h0 : μ κ p.2 = 0 := (congrArg (fun r : manifoldBoundary 3 M × Ico (0 : ℝ) 1 => (r.2 : ℝ))
        this).symm
      rcases le_total (1 / 2 - (p.2 : ℝ)) 0 with hh | hh
      · simp only [μ, max_eq_left hh] at h0
        linarith [p.2.2.1]
      · simp only [μ, max_eq_right hh] at h0
        have hκ : 0 < (κ : ℝ) := hq
        nlinarith [p.2.2.1, mul_nonneg hκ.le hh, κ.2.2]
    · rw [show P (κ, x) = x from dif_neg h]
      exact fun hb => h (D.boundary_subset hb)
  · show P q ∈ S ↔ _
    obtain ⟨κ, x⟩ := q
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      rw [hP, D.isCollar.mem_iff, D.isCollar.mem_iff]
    · rw [show P (κ, x) = x from dif_neg h]

end Canon

end
