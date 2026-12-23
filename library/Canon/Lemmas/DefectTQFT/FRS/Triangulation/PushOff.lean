/-
The collar of a surface pushed off.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.CollarExtension

/-!
# Pushing off a collar

The part of a surface beyond the depth `1` of a collar of the boundary is deformed onto the whole
surface along the lines of the collar.

## Main results

* `DefectTQFT.FRS.IsCollar.exists_pushOff`
-/

open Set Function Manifold Topology
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS

section Extend

variable {M X : Type*} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace X] [T2Space X]
  {C : EuclideanHalfSpace 1 × M → X}

/-- Maps along the lines of a collar map which fix all points beyond some depth are continuous in
families. -/
theorem continuous_extend_halfLine (hC : IsOpenEmbedding C) {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous (uncurry φ)) {b : ℝ} (hb : ∀ s, ∀ t ≥ b, φ s t = t) :
    Continuous fun q : ℝ × X => extend C
      (fun p => C (halfLineMk (φ q.1 (halfLineCoord p.1)), p.2)) id q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, x⟩
  by_cases hx : x ∈ range C
  · obtain ⟨p, rfl⟩ := hx
    refine ((IsOpenEmbedding.id.prodMap hC).continuousAt_iff (x := (s, p))).1 ?_
    refine Continuous.continuousAt ?_
    simp only [comp_def, Prod.map_fst, Prod.map_snd, hC.injective.extend_apply, id]
    exact hC.continuous.comp ((continuous_halfLineMk.comp (hφ.comp (continuous_fst.prodMk
      (continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd))))).prodMk
        (continuous_snd.comp continuous_snd))
  · have hK : IsClosed (C '' ((halfLineMk '' Icc 0 b) ×ˢ univ)) :=
      (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
        hC.continuous).isClosed
    refine continuousAt_snd.congr ?_
    filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
      (show (s, x) ∈ Prod.snd ⁻¹' (C '' ((halfLineMk '' Icc 0 b) ×ˢ univ))ᶜ from
        fun h => hx (image_subset_range _ _ h))] with q hq
    by_cases hqC : q.2 ∈ range C
    · obtain ⟨p, hp⟩ := hqC
      rw [← hp, hC.injective.extend_apply, hb, halfLineMk_coord]
      by_contra! h1
      exact hq ⟨p, ⟨⟨_, ⟨halfLineCoord_nonneg _, h1.le⟩, halfLineMk_coord _⟩, mem_univ _⟩, hp⟩
    · rw [extend_apply' _ _ _ hqC, id]

end Extend

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X] {d : X → ℝ} {π : X → X}

/-- **The collar is pushed off.**  The part of a surface beyond the depth `1` of a collar is
deformed onto the surface, along the lines of the collar, without moving a given closed set of
greater depth. -/
theorem IsCollar.exists_pushOff (o : Manifold.Orientation (𝓡∂ 2) X) (h : IsCollar d π) {K : Set X}
    (hK : IsClosed K) (hKd : ∀ x ∈ K, 1 < d x) :
    ∃ u : ℝ → X → X, ContinuousOn (uncurry u) (Icc 0 1 ×ˢ {x | 1 ≤ d x}) ∧
      (∀ x, 1 ≤ d x → u 0 x = x) ∧ (∀ s ∈ Icc (0 : ℝ) 1, InjOn (u s) {x | 1 ≤ d x}) ∧
      SurjOn (u 1) {x | 1 ≤ d x} univ ∧
      (∀ x, d x = 1 → u 1 x = π x ∧ ∀ s ∈ Icc (0 : ℝ) 1, u s x ∈ collarLine d π (π x)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, u s x = x := by
  obtain ⟨c, -⟩ := BoundaryCollar.exists_avoiding o isClosed_empty (empty_subset _)
  obtain ⟨C, hC, hinj, hCK, hdC, hsurj⟩ := h.exists_collarMap c hK hKd
  have hCo : IsOpenEmbedding C := hC.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  -- the depth along the collar
  have hd {p : EuclideanHalfSpace 1 × c.base.carrier} :
      1 ≤ d (C p) ↔ 1 ≤ halfLineCoord p.1 := by
    rcases le_total (halfLineCoord p.1) 1 with h1 | h1
    · rw [(hdC p h1).1]
    · refine iff_of_true (le_of_not_gt fun h2 => ?_) h1
      obtain ⟨p', h3, h4⟩ := hsurj _ h2.le
      rw [hinj h4] at h3
      exact not_lt.2 h1 (h3 ▸ h2)
  let φ (s t : ℝ) : ℝ := t - s * max 0 (2 - t)
  have hφ {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : 1 ≤ t) : 0 ≤ φ s t := by
    have h1 : s * max 0 (2 - t) ≤ 1 * 1 := mul_le_mul hs.2 (max_le zero_le_one (by linarith))
      (le_max_left _ _) zero_le_one
    simp only [φ]
    linarith
  have hφm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : StrictMono (φ s) := fun t t' ht => by
    have h1 : s * max 0 (2 - t') ≤ s * max 0 (2 - t) :=
      mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hs.1
    simp only [φ]
    linarith
  let u (s : ℝ) : X → X := extend C (fun p => C (halfLineMk (φ s (halfLineCoord p.1)), p.2)) id
  have hu (s : ℝ) (p) : u s (C p) = C (halfLineMk (φ s (halfLineCoord p.1)), p.2) :=
    hinj.extend_apply _ _ p
  have hu' {s : ℝ} {x} (hx : x ∉ range C) : u s x = x := extend_apply' _ _ _ hx
  refine ⟨u, (continuous_extend_halfLine hCo (φ := φ) (by fun_prop) (b := 2)
    fun s t ht => ?_).continuousOn, fun x hx => ?_, fun s hs x hx y hy hxy => ?_, fun x _ => ?_,
    fun x hx => ?_, fun s _ x hx => hu' ?_⟩
  · simp [φ, ge_iff_le.1 ht]
  · by_cases hxC : x ∈ range C
    · obtain ⟨p, rfl⟩ := hxC
      simp [hu, φ]
    · exact hu' hxC
  · by_cases hxC : x ∈ range C <;> by_cases hyC : y ∈ range C
    · obtain ⟨p, rfl⟩ := hxC
      obtain ⟨q, rfl⟩ := hyC
      rw [hu, hu] at hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj hxy)
      have h3 := congrArg halfLineCoord h1
      rw [halfLineCoord_mk_of_nonneg (hφ hs (hd.1 hx)),
        halfLineCoord_mk_of_nonneg (hφ hs (hd.1 hy))] at h3
      refine congrArg C (Prod.ext ?_ h2)
      rw [← halfLineMk_coord p.1, (hφm hs).injective h3, halfLineMk_coord]
    · obtain ⟨p, rfl⟩ := hxC
      exact absurd ⟨_, (hu s p).symm.trans (hxy.trans (hu' hyC))⟩ hyC
    · obtain ⟨q, rfl⟩ := hyC
      exact absurd ⟨_, (hu s q).symm.trans (hxy.symm.trans (hu' hxC))⟩ hxC
    · rwa [hu' hxC, hu' hyC] at hxy
  · by_cases hxC : x ∈ range C
    · obtain ⟨p, rfl⟩ := hxC
      obtain ⟨t, ht, h1⟩ : ∃ t, 1 ≤ t ∧ φ 1 t = halfLineCoord p.1 := by
        have h0 := halfLineCoord_nonneg p.1
        rcases le_total 2 (halfLineCoord p.1) with h2 | h2
        · exact ⟨_, one_le_two.trans h2, by simp [φ, h2]⟩
        · refine ⟨(halfLineCoord p.1 + 2) / 2, by linarith, ?_⟩
          simp only [φ]
          rw [max_eq_right (by linarith)]
          ring
      have h2 := halfLineCoord_mk_of_nonneg (zero_le_one.trans ht)
      refine ⟨C (halfLineMk t, p.2), hd.2 (h2.symm ▸ ht), ?_⟩
      rw [hu, h2, h1, halfLineMk_coord]
    · exact ⟨x, le_of_not_gt fun h1 => hxC ((hsurj x (le_of_lt h1)).imp fun p hp => hp.2), hu' hxC⟩
  · obtain ⟨p, h1, rfl⟩ := hsurj x hx.le
    have hp : halfLineCoord p.1 = 1 := h1.trans hx
    have h2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        d (u s (C p)) = 1 - s ∧ π (u s (C p)) = π (C p) := by
      have h3 : halfLineCoord (halfLineMk (φ s (halfLineCoord p.1))) = 1 - s := by
        rw [halfLineCoord_mk_of_nonneg (hφ hs hp.ge), hp]
        simp only [φ]
        norm_num
      rw [hu, (hdC p hp.le).2, ← h3]
      exact hdC (_, p.2) (h3.trans_le (by linarith [hs.1]))
    refine ⟨?_, fun s hs => ⟨(h2 s hs).1.trans_le (by linarith [hs.1]), (h2 s hs).2⟩⟩
    obtain ⟨h3, h4⟩ := h2 1 (right_mem_Icc.2 zero_le_one)
    rw [← h4, h.2.2.1 _ ((h.1.eq_zero_iff _).1 (h3.trans (sub_self 1)))]
  · rintro ⟨p, rfl⟩
    exact hCK p hx

end DefectTQFT.FRS
