/-
A height on the surgered cylinder which is the time nearer to the new core.
-/
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.LevelFunction

/-!
# The height with a narrow cutoff

The height on a cylinder surgered along a band with the cutoff about the new core narrowed to the
radius `1 / 4`, so that it is the time minus one half near the heights `± 1 / 2` of the band.  It
is a positive multiple of the height.

## Main definitions

* `Canon.DecoratedSurface.BandSurgery.levelHeight`.

## Main results

* `Canon.DecoratedSurface.BandSurgery.exists_levelHeight_eq`.
* `Canon.DecoratedSurface.BandSurgery.contMDiff_levelHeight`.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface.BandSurgery

/-- A cutoff of the new solid torus narrower than `coreBump`. -/
def tubeBump : ContDiffBump (0 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} (B : S.BandSurgery)

/-- The height with the cutoff `tubeBump` in place of `coreBump`. -/
def levelHeight (x : B.manifold.carrier) : ℝ :=
  B.height x + extend (B.newTube 0) (fun q : Circle × ℂ => (tubeBump q.2 - coreBump q.2) *
    (((B.sign : ℤ) : ℝ) * (q.1 : ℂ).im -
      arctan (‖q.2‖ * (((B.sign : ℤ) : ℝ) * (q.1 : ℂ).im)) / (2 * π))) (fun _ => 0) x

theorem levelHeight_newTube (q : Circle × ℂ) :
    B.levelHeight (B.newTube 0 q) = tubeBump q.2 * (((B.sign : ℤ) : ℝ) * (q.1 : ℂ).im) +
      (1 - tubeBump q.2) *
        (arctan (‖q.2‖ * (((B.sign : ℤ) : ℝ) * (q.1 : ℂ).im)) / (2 * π)) := by
  rw [levelHeight, B.injective_newTube.extend_apply, B.height_newTube, tubeHeight]
  ring

theorem levelHeight_of_notMem {x : B.manifold.carrier} (hx : x ∉ range (B.newTube 0)) :
    B.levelHeight x = B.height x := by
  rw [levelHeight, extend_apply' _ _ _ hx, add_zero]

/-- Off the tube the height is the time minus one half. -/
theorem levelHeight_glue {p : S.Tube} (hp : p ∉ range B.tube) :
    B.levelHeight (B.glue p) = (p.2 : ℝ) - 1 / 2 := by
  have hp' : p ∈ B.exterior := fun h => hp (coreCircle_subset_range _ h)
  rw [B.levelHeight_of_notMem, B.height_glue hp]
  rintro ⟨⟨w, v⟩, hq⟩
  rcases eq_or_ne v 0 with rfl | hv
  · exact B.glue_notMem_core hp' (B.coreCircle_coreTube.ge ⟨w, hq⟩)
  · rw [(B.newTube_eq (q := (w, v)) hv).1] at hq
    exact hp (B.injOn_glue (B.newTube_eq (q := (w, v)) hv).2 hp' hq ▸ mem_range_self _)

/-- A convex combination of a number and the scaled arctangent of a nonnegative multiple of it
is a positive multiple of it. -/
theorem exists_mul_eq_cutoff {a ρ : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hρ : 0 ≤ ρ)
    (h : ρ = 0 → 0 < a) (s : ℝ) :
    ∃ k, 0 < k ∧ a * s + (1 - a) * (arctan (ρ * s) / (2 * π)) = k * s := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨1, one_pos, by simp⟩
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · exact ⟨a, h rfl, by simp⟩
  have hρ' := hρ.lt_of_ne' hρ0
  refine ⟨a + (1 - a) * (arctan (ρ * s) / s / (2 * π)), ?_, by field_simp⟩
  have hk : 0 < arctan (ρ * s) / s := by
    rcases hs.lt_or_gt with h | h
    · exact div_pos_of_neg_of_neg (arctan_lt_zero.2 (mul_neg_of_pos_of_neg hρ' h)) h
    · exact div_pos (arctan_pos.2 (mul_pos hρ' h)) h
  rcases ha₁.lt_or_eq with h1 | h1
  · exact add_pos_of_nonneg_of_pos ha₀ (mul_pos (sub_pos.2 h1) (div_pos hk two_pi_pos))
  · simp [h1]

/-- The height is a positive multiple of the one with the wide cutoff. -/
theorem exists_levelHeight_eq (x : B.manifold.carrier) :
    ∃ k, 0 < k ∧ B.levelHeight x = k * B.height x := by
  by_cases hx : x ∈ range (B.newTube 0)
  swap
  · exact ⟨1, one_pos, by rw [B.levelHeight_of_notMem hx, one_mul]⟩
  obtain ⟨⟨w, v⟩, rfl⟩ := hx
  have hv : ∀ κ : ContDiffBump (0 : ℂ), ‖v‖ = 0 → 0 < κ v := fun κ h =>
    κ.pos_of_mem_ball (by simp [norm_eq_zero.1 h, κ.rOut_pos])
  obtain ⟨k₂, hk₂, e₂⟩ := exists_mul_eq_cutoff (tubeBump.nonneg (x := v)) tubeBump.le_one
    (norm_nonneg v) (hv tubeBump) (((B.sign : ℤ) : ℝ) * (w : ℂ).im)
  obtain ⟨k₁, hk₁, e₁⟩ := exists_tubeHeight_eq B.sign (w, v)
  exact ⟨k₂ / k₁, div_pos hk₂ hk₁, by
    rw [B.levelHeight_newTube, B.height_newTube, e₁, e₂]; field_simp⟩

theorem levelHeight_eq_zero_iff (x : B.manifold.carrier) :
    B.levelHeight x = 0 ↔ B.height x = 0 := by
  obtain ⟨k, hk, e⟩ := B.exists_levelHeight_eq x
  rw [e, mul_eq_zero, or_iff_right hk.ne']

theorem levelHeight_nonpos_iff (x : B.manifold.carrier) :
    B.levelHeight x ≤ 0 ↔ B.height x ≤ 0 := by
  obtain ⟨k, hk, e⟩ := B.exists_levelHeight_eq x
  rw [e]
  exact ⟨fun h => nonpos_of_mul_nonpos_right h hk, mul_nonpos_of_nonneg_of_nonpos hk.le⟩

theorem levelHeight_nonneg_iff (x : B.manifold.carrier) :
    0 ≤ B.levelHeight x ↔ 0 ≤ B.height x := by
  obtain ⟨k, hk, e⟩ := B.exists_levelHeight_eq x
  rw [e, mul_nonneg_iff_of_pos_left hk]

/-- The height is smooth. -/
theorem contMDiff_levelHeight : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ B.levelHeight := by
  refine B.contMDiff_height.add fun x => ?_
  set D : Circle × ℂ → ℝ := fun q => (tubeBump q.2 - coreBump q.2) *
    (((B.sign : ℤ) : ℝ) * (q.1 : ℂ).im -
      arctan (‖q.2‖ * (((B.sign : ℤ) : ℝ) * (q.1 : ℂ).im)) / (2 * π)) with hD
  set K := B.newTube 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2))
  have hK : IsClosed K := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    (B.isSurgery.gluing.newTube_isOpenEmbedding 0).continuous).isClosed
  by_cases hx : x ∈ K
  swap
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    by_cases hy' : y ∈ range (B.newTube 0)
    · obtain ⟨⟨w, v⟩, rfl⟩ := hy'
      have hv : 1 / 2 ≤ ‖v‖ :=
        le_of_lt (by simpa using fun hle => hy ⟨(w, v), ⟨mem_univ _, hle⟩, rfl⟩)
      rw [B.injective_newTube.extend_apply]
      simp [hD, coreBump.zero_of_le_dist (x := v) (by simpa [coreBump] using hv),
        tubeBump.zero_of_le_dist (x := v) (by
          simpa [tubeBump] using le_trans (by norm_num) hv)]
    · exact extend_apply' _ _ _ hy'
  obtain ⟨z, -, rfl⟩ := hx
  refine (B.isSurgery.gluing.newTube_isLocalDiffeomorph 0 z).contMDiffAt_comp_iff_o.1 ?_
  rw [show extend (B.newTube 0) D (fun _ => 0) ∘ B.newTube 0 = D from
    funext fun q => B.injective_newTube.extend_apply _ _ _]
  rcases eq_or_ne z.2 0 with hz | hz
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h : ∀ κ : ContDiffBump (0 : ℂ), ∀ᶠ q : Circle × ℂ in 𝓝 z, κ q.2 = 1 := fun κ =>
      (continuous_snd.tendsto' z 0 hz).eventually κ.eventuallyEq_one
    filter_upwards [h tubeBump, h coreBump] with q h1 h2
    simp [hD, h1, h2]
  · have := finrank_real_complex_fact'
    let G : ℂ × ℂ → ℝ := fun p => (tubeBump p.2 - coreBump p.2) *
      (((B.sign : ℤ) : ℝ) * p.1.im - arctan (‖p.2‖ * (((B.sign : ℤ) : ℝ) * p.1.im)) / (2 * π))
    have hs : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ((B.sign : ℤ) : ℝ) * p.1.im) ((z.1 : ℂ), z.2) :=
      contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)
    have hG : ContDiffAt ℝ ∞ G ((z.1 : ℂ), z.2) :=
      (((tubeBump.contDiff.contDiffAt).comp _ contDiffAt_snd).sub
        ((coreBump.contDiff.contDiffAt).comp _ contDiffAt_snd)).mul
        (hs.sub ((contDiff_arctan.contDiffAt.comp _
          (((contDiffAt_snd (p := ((z.1 : ℂ), z.2))).norm ℝ hz).mul hs)).div_const _))
    have he : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun q : Circle × ℂ => ((q.1 : ℂ), q.2)) z :=
      (((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst).prodMk_space contMDiff_snd) z
    exact ContMDiffAt.comp (g := G) z hG.contMDiffAt he

end Canon.DecoratedSurface.BandSurgery

end
