/-
Motions along the fibres of a band.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Parity

/-!
# Motions along the fibres of a band

Two graphs over the core of a band are carried to one another by a map isotopic to the identity
inside the band.  Every point moves along its fibre, so a set which meets the band in one fibre
is carried to itself.

## Main results

* `HandleCalculus.exists_isotopy_graph`.
-/

open Set Function Filter Canon
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HandleCalculus

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {e : ℝ × ℝ → F} {f g : ℝ → ℝ}

/-- The case of a band of the plane. -/
theorem exists_isotopy_graph_of_isAnnularBand (he : IsAnnularBand (𝓡 2) e)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf1 : Periodic f 1) (hg1 : Periodic g 1) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) (range e) h ∧ (∀ x, h (e (x, f x)) = e (x, g x)) ∧
      ∀ x, h '' range (fun s => e (x, s)) = range fun s => e (x, s) := by
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_periodic hf.continuous hf1
  obtain ⟨D, hD⟩ := exists_forall_norm_le_of_periodic (hg.sub hf).continuous (hg1.sub hf1)
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C, hC⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous
    (hχ.continuous_deriv (by simp))
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hDC : 0 ≤ D * C :=
    mul_nonneg ((norm_nonneg _).trans (hD 0)) ((norm_nonneg _).trans (hC 0))
  -- a displacement so tall that it is injective on the fibres
  obtain ⟨L, hL⟩ : ∃ L, B + D * C < L := exists_gt _
  have hL0 : 0 < L := by linarith
  set w : ℝ × ℝ → ℝ := fun q => χ (q.2 / L) * (g - f) q.1 with hw
  have hws : ContDiff ℝ ∞ w :=
    (hχ.comp (contDiff_snd.div_const L)).mul ((hg.sub hf).comp contDiff_fst)
  have hwD : ∀ q, |w q| ≤ D := fun q => by
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (hD q.1)
  have hpos : ∀ q, 0 < 1 + fderiv ℝ w q (0, 1) := fun q => by
    have h₁ : HasDerivAt (fun s => w (q.1, s)) (deriv χ (q.2 / L) * (1 / L) * (g - f) q.1) q.2 :=
      ((hχ.differentiable (by simp) (q.2 / L)).hasDerivAt.comp q.2
        ((hasDerivAt_id' q.2).div_const L)).mul_const ((g - f) q.1)
    have h₂ : HasDerivAt (fun s => w (q.1, s)) (fderiv ℝ w q (0, 1)) q.2 :=
      (hws.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
        (f := fun s => (q.1, s)) ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
    have h₃ : |deriv χ (q.2 / L) * (1 / L) * (g - f) q.1| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / L), mul_right_comm,
        ← div_eq_mul_one_div, div_lt_one hL0]
      refine lt_of_le_of_lt ?_ (show D * C < L by linarith)
      rw [mul_comm D]
      exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((norm_nonneg _).trans (hC 0))
    rw [h₂.unique h₁]
    linarith [(abs_lt.1 h₃).1]
  obtain ⟨h, hh, he'⟩ := he.exists_isIsotopicToIdIn_apply_eq_add
    (X := fun q => w q • ((0, 1) : ℝ × ℝ)) (r := 2 * L) (V := range e)
    (fun q => by simp [hw, hf1 q.1, hg1 q.1]) (fun q hq => by
      rw [hw]
      simp only
      rw [χ.zero_of_le_dist, zero_mul, zero_smul]
      rwa [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL0, le_div_iff₀ hL0])
    (exists_isotopy_along hws hwD _ hpos) fun x s _ => mem_range_self _
  have hmove : ∀ x s, h (e (x, s)) = e (x, s + w (x, s)) := fun x s => by
    rw [he']
    congr 1
    ext <;> simp
  refine ⟨h, hh, fun x => ?_, fun x => ?_⟩
  · rw [hmove, hw]
    simp only
    rw [χ.one_of_mem_closedBall, one_mul, Pi.sub_apply, add_sub_cancel]
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hL0, div_le_one hL0]
    exact (hB x).trans (by linarith)
  · have hs : Surjective fun s => s + w (x, s) :=
      (continuous_id.add (hws.continuous.comp (Continuous.prodMk_right x))).surjective
        (tendsto_atTop_add_right_of_le _ (-D) tendsto_id fun s => (abs_le.1 (hwD _)).1)
        (tendsto_atBot_add_right_of_ge _ D tendsto_id fun s => (abs_le.1 (hwD _)).2)
    exact (range_comp _ _).symm.trans
      ((congrArg range (funext (hmove x))).trans (hs.range_comp fun s => e (x, s)))

/-- **A motion along the fibres of a band.**  The graph of one function over the core is carried
to that of another one by a map isotopic to the identity inside the band which keeps every set
that meets the band in the fibre over zero. -/
theorem exists_isotopy_graph {w : ℝ} (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf1 : Periodic f 1) (hg1 : Periodic g 1)
    (hfw : ∀ x, |f x| < w) (hgw : ∀ x, |g x| < w) {S : Set F}
    (hS : S ∩ e '' strip w = (fun s => e (0, s)) '' Ioo (-w) w) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) (e '' strip w) h ∧ (∀ x, h (e (x, f x)) = e (x, g x)) ∧
      h '' S = S := by
  have hw := he.pos
  obtain ⟨hb, hr⟩ := he.isBand_squeezeLine
  have htan : ∀ {k : ℝ → ℝ}, ContDiff ℝ ∞ k → (∀ x, |k x| < w) →
      ContDiff ℝ ∞ fun x => Real.tan (k x * π / (2 * w)) := fun {k} hk hkw =>
    contDiff_iff_contDiffAt.2 fun x => (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (abs_lt.1 (by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 * w),
        div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [hkw x, Real.pi_pos]))).ne').comp x
        ((hk.mul contDiff_const).div_const _).contDiffAt
  obtain ⟨h, hh, hfg, hfib⟩ := exists_isotopy_graph_of_isAnnularBand hb (htan hf hfw)
    (htan hg hgw) (fun x => by simp only [hf1 x]) (fun x => by simp only [hg1 x])
  have hS' : S ∩ e '' strip w = range fun s => e (0, squeezeLine w s) := by
    refine hS.trans (subset_antisymm ?_ ?_)
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨Real.tan (s * π / (2 * w)), by simp only [squeezeLine_tan hw (abs_lt.2 hs)]⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, abs_lt.1 (abs_squeezeLine_lt hw s), rfl⟩
  refine ⟨h, hr ▸ hh, fun x => ?_, ?_⟩
  · have := hfg x
    simpa only [squeezeLine_tan hw (hfw x), squeezeLine_tan hw (hgw x)] using this
  · rw [← inter_union_sdiff S (e '' strip w), image_union, hS', hfib 0]
    congr 1
    exact (image_congr fun z hz => hh.apply_of_notMem (hr ▸ hz.2)).trans (image_id' _)

end HandleCalculus

end
