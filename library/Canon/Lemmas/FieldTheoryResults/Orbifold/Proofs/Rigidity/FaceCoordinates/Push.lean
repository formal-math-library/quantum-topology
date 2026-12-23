/-
A point of a plane pushed to the origin by a diffeomorphism of a thin layer.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Motion

/-!
# Pushing in a thin layer

A point `x₀` of an open convex subset of the plane, seen as the plane of depth zero in space, is
moved to the origin by a diffeomorphism of space that keeps all depths, rests outside a thin
layer over the subset and translates every vertical near the point by a factor of the depth
alone.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_push`
-/

open Set Filter Function Metric
open scoped Topology ContDiff Manifold NNReal

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- **A push in a layer.** -/
theorem exists_push {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hconv : Convex ℝ O) (h0 : 0 ∈ O)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ O) :
    ∃ r > 0, ∀ δ > 0,
      ∃ (g : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) (σ : ℝ → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ s, σ s ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ s in 𝓝 0, σ s = 1) ∧
      (∀ s, δ ≤ |s| → σ s = 0) ∧ (x₀ = 0 → ∀ x, g x = x) ∧ (∀ x, (g x).2.2 = x.2.2) ∧
      (∀ x, ((x.1, x.2.1) ∉ O ∨ δ ≤ |x.2.2|) → g x = x) ∧
      ∀ x, ‖((x.1, x.2.1) : ℝ × ℝ) - x₀‖ < r →
        g x = (x.1 - σ x.2.2 * x₀.1, x.2.1 - σ x.2.2 * x₀.2, x.2.2) := by
  -- a cut-off that is one around the segment
  have hsegc : IsCompact (segment ℝ x₀ 0) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨r, hr, hrO⟩ := hsegc.exists_cthickening_subset_open hO (hconv.segment_subset hx₀ h0)
  have hKc : IsCompact (cthickening (r / 2) (segment ℝ x₀ 0)) := hsegc.cthickening
  obtain ⟨L, hLc, hKL, hLO⟩ := exists_compact_between hKc hO
    ((cthickening_mono (by linarith) _).trans hrO)
  obtain ⟨χ, hχ1, hχ0, hχ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × ℝ)
    (n := (⊤ : ℕ∞)) hKc.isClosed hKL
  have hχs : ContDiff ℝ ∞ (χ : ℝ × ℝ → ℝ) := χ.contMDiff.contDiff
  refine ⟨r / 2, by linarith, fun δ hδ => ?_⟩
  -- a cut-off in the depth
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  let u : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    (χ (x.1, x.2.1) * b x.2.2) • ((-x₀.1, -x₀.2, 0) : ℝ × ℝ × ℝ)
  have hu : ContDiff ℝ ∞ u :=
    ((hχs.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul
      (b.contDiff.comp contDiff_snd.snd)).smul contDiff_const
  have hout : ∀ x : ℝ × ℝ × ℝ, (x.1, x.2.1) ∉ L ∨ δ / 2 ≤ |x.2.2| → u x = 0 := fun x hx => by
    rcases hx with hx | hx
    · simp [u, hχ0 _ hx]
    · simp [u, b.zero_of_le_dist (x := x.2.2) (by rwa [Real.dist_eq, sub_zero])]
  have hcs : HasCompactSupport u := by
    refine HasCompactSupport.intro (K := (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) ''
      (L ×ˢ Icc (-δ) δ)) ((hLc.prod isCompact_Icc).image (by fun_prop)) fun x hx => hout x ?_
    by_contra h
    rw [not_or, not_not, not_le] at h
    exact hx ⟨((x.1, x.2.1), x.2.2), ⟨h.1, abs_le.1 (by linarith [h.2])⟩, rfl⟩
  obtain ⟨C, hC⟩ := (hu.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * C) 0)
  have hN0 : (0 : ℝ) < N := (le_max_right _ _).trans_lt hN
  have hsmall : ∀ x, ‖fderiv ℝ (fun x => (N : ℝ)⁻¹ • u x) x‖₊ ≤ 1 / 2 := fun x => by
    rw [fderiv_fun_const_smul (hu.differentiable (by simp) x), ← NNReal.coe_le_coe, coe_nnnorm,
      norm_smul, Real.norm_of_nonneg (inv_pos.2 hN0).le, inv_mul_le_iff₀ hN0]
    push_cast
    linarith [hC x, le_max_left (2 * C) 0]
  have hus : ContDiff ℝ ∞ fun x => (N : ℝ)⁻¹ • u x := hu.const_smul _
  obtain ⟨Ki, hKi, hl, hr'⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (by simp) hus
    (c := 1 / 2) (by rw [← NNReal.coe_lt_coe]; norm_num) hsmall
  let step : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := fun x => x + (N : ℝ)⁻¹ • u x
      invFun := Ki
      left_inv := hl
      right_inv := hr'
      contMDiff_toFun := (contDiff_id.add hus).contMDiff
      contMDiff_invFun := hKi.contMDiff }
  have hstep : ∀ x, step x = x + (N : ℝ)⁻¹ • u x := fun x => rfl
  suffices key : ∀ k ≤ N, ∃ g : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ x, (g x).2.2 = x.2.2) ∧ (∀ x, ((x.1, x.2.1) ∉ O ∨ δ ≤ |x.2.2|) → g x = x) ∧
      (x₀ = 0 → ∀ x, g x = x) ∧
      ∀ x, ‖((x.1, x.2.1) : ℝ × ℝ) - x₀‖ < r / 2 →
        g x = x + ((k : ℝ) / N * b x.2.2) • ((-x₀.1, -x₀.2, 0) : ℝ × ℝ × ℝ) by
    obtain ⟨g, hg, hgo, hg0, hgr⟩ := key N le_rfl
    refine ⟨g, b, b.contDiff, fun s => ⟨b.nonneg, b.le_one⟩,
      b.eventuallyEq_one, fun s hs => b.zero_of_le_dist
        (x := s) (by rw [Real.dist_eq, sub_zero]; change δ / 2 ≤ |s|; linarith),
      hg0, hg, hgo, fun x hx => ?_⟩
    rw [hgr x hx, div_self hN0.ne', one_mul]
    ext <;> simp <;> ring
  intro k hk
  induction k with
  | zero =>
    exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun x _ => by simp⟩
  | succ k ih =>
    obtain ⟨g, hg, hgo, hg0, hgr⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨g.trans step, fun x => ?_, fun x hx => ?_, fun h₀ x => ?_, fun x hx => ?_⟩
    · show (step (g x)).2.2 = _
      simp [hstep, u, hg]
    · show step (g x) = x
      rw [hgo x hx, hstep, hout x (hx.imp (fun h h' => h (hLO h')) fun h => by linarith)]
      simp
    · show step (g x) = x
      rw [hg0 h₀ x, hstep]
      simp [u, h₀]
    · show step (g x) = _
      have hgx := hgr x hx
      have hz : ((g x).1, (g x).2.1) ∈ cthickening (r / 2) (segment ℝ x₀ 0) := by
        set l : ℝ := (k : ℝ) / N * b x.2.2
        have hl : l ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (by positivity) b.nonneg,
          mul_le_one₀ ((div_le_one hN0).2 (by exact_mod_cast Nat.le_of_succ_le hk)) b.nonneg
            b.le_one⟩
        refine mem_cthickening_of_dist_le _ ((1 - l) • x₀) _ _
          ⟨1 - l, l, sub_nonneg.2 hl.2, hl.1, sub_add_cancel 1 l, by simp⟩ ?_
        have e : (((g x).1, (g x).2.1) : ℝ × ℝ) - (1 - l) • x₀ = (x.1, x.2.1) - x₀ := by
          rw [hgx]
          ext <;> simp [l] <;> ring
        rw [dist_eq_norm, e]
        exact hx.le
      rw [hstep, hg x |> fun e => show u (g x) = (b x.2.2) • ((-x₀.1, -x₀.2, 0) : ℝ × ℝ × ℝ) by
        simp only [u, e, hχ1.self_of_nhdsSet _ hz, one_mul]]
      rw [hgx]
      push_cast
      ext <;> simp <;> field_simp <;> ring

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
