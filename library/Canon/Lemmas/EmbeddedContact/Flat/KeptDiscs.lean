/-
Holomorphic discs across a closed orbit, and changes of the structure near the orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FlatDiscs

/-!
# Discs that are kept

Let the holomorphic discs across a closed orbit be planes near the orbit.  They stay holomorphic if
the almost complex structure changes only there and the planes stay complex.

## Main results

* `EmbeddedContact.Flat.HasNormalDiscs.norm_sub_le`: the distance between the discs and the planes.
* `EmbeddedContact.Flat.HasNormalDiscs.of_eq`: the discs stay holomorphic.
-/

open Complex Filter Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

/-- The change of a function between the axis and a point. -/
theorem norm_sub_le_of_norm_fderiv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℂ → V} (hf : Differentiable ℝ f) {c : ℝ} {p : ℝ × ℂ}
    (h : ∀ q : ℝ × ℂ, ‖q.2‖ ≤ ‖p.2‖ → ‖fderiv ℝ f q‖ ≤ c) : ‖f p - f (p.1, 0)‖ ≤ c * ‖p.2‖ := by
  have h1 : {q : ℝ × ℂ | ‖q.2‖ ≤ ‖p.2‖} = (LinearMap.snd ℝ ℝ ℂ) ⁻¹' Metric.closedBall 0 ‖p.2‖ := by
    ext q
    simp
  have h2 := (h1 ▸ (convex_closedBall 0 ‖p.2‖).linear_preimage (LinearMap.snd ℝ ℝ ℂ) :
    Convex ℝ {q : ℝ × ℂ | ‖q.2‖ ≤ ‖p.2‖}).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
      (fun q _ => hf q) h (x := (p.1, 0)) (y := p) (norm_zero.trans_le (norm_nonneg p.2))
      (le_refl ‖p.2‖)
  have h3 : p - (p.1, 0) = (0, p.2) := by ext <;> simp
  rwa [h3, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at h2

variable {K K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {T r C s : ℝ} {G : ℝ × ℂ → ℝ × ℝ × ℂ}

/-- The distance between the discs and the planes. -/
theorem HasNormalDiscs.norm_sub_le (hG : HasNormalDiscs K T r C G) {p : ℝ × ℂ} (hp : ‖p.2‖ < r) :
    ‖G p - (0, p)‖ ≤ C * ‖p.2‖ ^ 2 := by
  obtain ⟨h1, -, h2, h3⟩ := hG.sub
  have h4 : fderiv ℝ (fun p => G p - (0, p)) = fun p =>
      fderiv ℝ G p - ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ) := funext fun q =>
    ((hG.contDiff.differentiable (by simp) q).hasFDerivAt.fun_sub
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)).hasFDerivAt).fderiv
  have h5 (q : ℝ × ℂ) (hq : ‖q.2‖ ≤ ‖p.2‖) : ‖fderiv ℝ (fun p => G p - (0, p)) q‖ ≤ C * ‖p.2‖ := by
    have h5 := norm_sub_le_of_norm_fderiv_le (c := C) (p := q)
      ((h1.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) fun q' hq' => by
        rw [h4, fderiv_sub_const]
        exact hG.norm_le q' ((hq'.trans hq).trans_lt hp)
    rw [h3, sub_zero] at h5
    have hC : 0 ≤ C := (ContinuousLinearMap.opNorm_nonneg _).trans (hG.norm_le p hp)
    exact h5.trans (by gcongr)
  have h6 := norm_sub_le_of_norm_fderiv_le (h1.differentiable (by simp)) h5
  rwa [h2, sub_zero, mul_assoc, ← sq] at h6

/-- **The discs stay holomorphic.** -/
theorem HasNormalDiscs.of_eq (hG : HasNormalDiscs K T r C G) (hr : C * r ≤ 1 / 2)
    (hGs : ∀ p : ℝ × ℂ, ‖p.2‖ < s → G p = (0, p))
    (hK : ∀ (p : ℝ × ℂ) w, ‖p.2‖ < s → K' p (0, 0, w) = (0, 0, I * w))
    (heq : ∀ p : ℝ × ℂ, s / 2 ≤ ‖p.2‖ → ‖p.2‖ < 2 * r → K' p = K p) :
    HasNormalDiscs K' T r C G :=
  { hG with
    apply_fderiv := fun p w hp => by
      rcases lt_or_ge ‖p.2‖ s with h | h
      · have h1 : G =ᶠ[𝓝 p] ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ) := by
          filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h] with q hq
          exact hGs q hq
        rw [hGs p h, h1.fderiv_eq, ContinuousLinearMap.fderiv]
        exact hK p w h
      · have hC : 0 ≤ C := (ContinuousLinearMap.opNorm_nonneg _).trans (hG.norm_le p hp)
        have h1 : ‖(G p).2.2 - p.2‖ ≤ ‖p.2‖ / 2 := by
          refine ((norm_snd_le _).trans (norm_snd_le (G p - (0, p)))).trans
            ((hG.norm_sub_le hp).trans ?_)
          calc _ = C * ‖p.2‖ * ‖p.2‖ := by ring
            _ ≤ C * r * ‖p.2‖ := by gcongr
            _ ≤ 1 / 2 * ‖p.2‖ := by gcongr
            _ = _ := by ring
        have h2 := norm_sub_norm_le p.2 (G p).2.2
        have h3 := norm_sub_norm_le (G p).2.2 p.2
        rw [norm_sub_rev] at h2
        rw [heq _ (by linarith) (by linarith)]
        exact hG.apply_fderiv p w hp }

end EmbeddedContact.Flat
