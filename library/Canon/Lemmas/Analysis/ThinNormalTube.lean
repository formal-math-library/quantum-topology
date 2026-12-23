/-
Thin normal tubes around periodic strips in an inner product space.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Canon.Lemmas.Analysis.NormalPairExtension

/-!
# Thin normal tubes around strips

Let finitely many twice continuously differentiable immersed strips `G i : ℝ × ℝ → E`, periodic
in the first variable, be embedded and disjoint over a compact interval of the second variable,
and let `a i`, `b i` be continuous independent fields orthogonal to the tangent planes. Then the
points `G i p + x • a i p + y • b i p` determine `i`, `p` up to the period, and `x + iy`, as soon
as `x + iy` is small. The fields need not be differentiable: two normal vectors with the same
end point are compared through the second-order error of the strip alone.

## Main results

* `NormalTube.eventually_eq_of_point_eq`: the statement near one point.
* `NormalTube.exists_pos_injective`: the statement over a compact interval.
-/

open Set Metric Filter
open scoped Topology RealInnerProductSpace

namespace NormalTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The point of the normal tube over `p` with disc coordinate `w`. -/
def point (G a b : ℝ × ℝ → E) (p : ℝ × ℝ) (w : ℂ) : E :=
  G p + (w.re • a p + w.im • b p)

/-- Near a point where a twice continuously differentiable strip is immersed, a small normal
vector determines its base point. -/
theorem eventually_eq_of_point_eq {G a b : ℝ × ℝ → E} (hG : ContDiff ℝ 2 G)
    (ha : Continuous a) (hb : Continuous b) (p₀ : ℝ × ℝ)
    (hinj : Function.Injective (fderiv ℝ G p₀))
    (hna : ∀ p v, ⟪a p, fderiv ℝ G p v⟫ = 0) (hnb : ∀ p v, ⟪b p, fderiv ℝ G p v⟫ = 0)
    (hab : ∀ p, PairPerp.Indep (a p) (b p)) :
    ∀ᶠ z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((0, 0), p₀, p₀),
      point G a b z.2.1 z.1.1 = point G a b z.2.2 z.1.2 → z.2.1 = z.2.2 ∧ z.1.1 = z.1.2 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  obtain ⟨C, U, hU, hC⟩ := hd.contDiffAt.exists_lipschitzOnWith (x := p₀)
  obtain ⟨K, hK0, hK⟩ := (LinearMap.injective_iff_antilipschitz
    (fderiv ℝ G p₀ : ℝ × ℝ →ₗ[ℝ] E)).1 hinj
  have hKv : ∀ v, ‖v‖ ≤ K * ‖fderiv ℝ G p₀ v‖ := fun v => by
    have := hK.le_mul_dist v 0
    simpa using this
  obtain ⟨ρ, hρ, hρU⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ x in 𝓝 p₀, x ∈ U from hU).and
    (hd.continuous.continuousAt.eventually (ball_mem_nhds _
      (show (0 : ℝ) < 1 / (2 * K) by positivity))))
  let η : ℝ := 1 / (8 * (K : ℝ) ^ 2 * ((C : ℝ) + 1))
  have hη : 0 < η := by positivity
  let n : ℂ × (ℝ × ℝ) → E := fun q => q.1.re • a q.2 + q.1.im • b q.2
  have hn : Continuous n := by fun_prop
  have hn0 : n (0, p₀) = 0 := by simp [n]
  have hz : ∀ᶠ z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((0, 0), p₀, p₀),
      (z.2.1 ∈ ball p₀ ρ ∧ z.2.2 ∈ ball p₀ ρ) ∧
        ‖n (z.1.1, z.2.1)‖ < η ∧ ‖n (z.1.2, z.2.2)‖ < η := by
    have h1 : Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) => ‖n (z.1.1, z.2.1)‖ :=
      (hn.comp (by fun_prop)).norm
    have h2 : Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) => ‖n (z.1.2, z.2.2)‖ :=
      (hn.comp (by fun_prop)).norm
    have e1 : Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) => z.2.1 := by fun_prop
    have e2 : Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) => z.2.2 := by fun_prop
    exact ((e1.tendsto ((0, 0), p₀, p₀)).eventually (ball_mem_nhds p₀ hρ)).and
      ((e2.tendsto ((0, 0), p₀, p₀)).eventually (ball_mem_nhds p₀ hρ)) |>.and
      (((h1.tendsto ((0, 0), p₀, p₀)).eventually (Iio_mem_nhds (by simpa [hn0] using hη))).and
        ((h2.tendsto ((0, 0), p₀, p₀)).eventually (Iio_mem_nhds (by simpa [hn0] using hη))))
  filter_upwards [hz] with ⟨⟨w, w'⟩, p, q⟩ ⟨⟨hp, hq⟩, hw, hw'⟩ heq
  change point G a b p w = point G a b q w' at heq
  have key : q = p := by
    by_contra hne
    have hv : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hdiff : ∀ x, HasFDerivAt G (fderiv ℝ G x) x := fun x =>
      (hG.differentiable (by simp) x).hasFDerivAt
    have hsub : ∀ x y, x ∈ ball p₀ ρ → y ∈ ball p₀ ρ →
        ‖G y - G x - fderiv ℝ G x (y - x)‖ ≤ C * ‖y - x‖ * ‖y - x‖ := by
      intro x y hx hy
      have hs : segment ℝ x y ⊆ ball p₀ ρ := (convex_ball p₀ ρ).segment_subset hx hy
      refine (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z _ => (hdiff z).hasFDerivWithinAt) (fun z hz => ?_) (left_mem_segment ℝ x y)
        (right_mem_segment ℝ x y)
      have h1 := hC.norm_sub_le (hρU (hs hz)).1 (hρU hx).1
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) C.2)
    have hlow : ‖q - p‖ / (2 * K) ≤ ‖G q - G p‖ := by
      have h1 : ‖G q - G p - fderiv ℝ G p₀ (q - p)‖ ≤ 1 / (2 * K) * ‖q - p‖ :=
        (convex_ball p₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (fun z _ => (hdiff z).hasFDerivWithinAt) (fun z hz => by
            simpa [dist_eq_norm] using (hρU hz).2.le) hp hq
      have h2 : ‖fderiv ℝ G p₀ (q - p)‖ ≤ ‖G q - G p‖ + ‖G q - G p - fderiv ℝ G p₀ (q - p)‖ := by
        have := norm_sub_le (G q - G p) (G q - G p - fderiv ℝ G p₀ (q - p))
        simpa using this
      have h3 := hKv (q - p)
      have hK' : (0 : ℝ) < K := hK0
      rw [div_le_iff₀ (by positivity)]
      have h4 : (K : ℝ) * (1 / (2 * K) * ‖q - p‖) = ‖q - p‖ / 2 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h1 _)) hK'.le]
    have hbound : ∀ (x y : ℝ × ℝ) (z : ℂ), x ∈ ball p₀ ρ → y ∈ ball p₀ ρ → ‖n (z, x)‖ < η →
        |⟪n (z, x), G y - G x⟫| ≤ η * (C * ‖y - x‖ * ‖y - x‖) := by
      intro x y z hx hy hz
      have horth : ⟪n (z, x), fderiv ℝ G x (y - x)⟫ = 0 := by
        simp only [n, inner_add_left, real_inner_smul_left, hna, hnb, mul_zero, add_zero]
      calc |⟪n (z, x), G y - G x⟫|
          = |⟪n (z, x), G y - G x - fderiv ℝ G x (y - x)⟫| := by
            simp only [inner_sub_right, horth, sub_zero]
        _ ≤ ‖n (z, x)‖ * ‖G y - G x - fderiv ℝ G x (y - x)‖ := abs_real_inner_le_norm _ _
        _ ≤ η * (C * ‖y - x‖ * ‖y - x‖) :=
            mul_le_mul hz.le (hsub x y hx hy) (norm_nonneg _) hη.le
    have hΔ : G q - G p = n (w, p) - n (w', q) := by
      simp only [point] at heq
      simp only [n]
      rw [sub_eq_sub_iff_add_eq_add, add_comm _ (G p), heq]
    have h5 : ‖G q - G p‖ ^ 2 ≤ 2 * (η * (C * ‖q - p‖ * ‖q - p‖)) := by
      have e : ‖G q - G p‖ ^ 2 = ⟪n (w, p), G q - G p⟫ + ⟪n (w', q), G p - G q⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← neg_sub (G q) (G p), inner_neg_right, ← sub_eq_add_neg,
          ← inner_sub_left, ← hΔ]
      have h6 := hbound p q w hp hq hw
      have h7 := hbound q p w' hq hp hw'
      rw [norm_sub_rev p q] at h7
      rw [e]
      linarith [(le_abs_self ⟪n (w, p), G q - G p⟫), (le_abs_self ⟪n (w', q), G p - G q⟫)]
    have h8 : (‖q - p‖ / (2 * K)) ^ 2 ≤ ‖G q - G p‖ ^ 2 := by
      gcongr
    have hK' : (0 : ℝ) < K := hK0
    have h9 : 2 * η * C < 1 / (4 * (K : ℝ) ^ 2) := by
      simp only [η]
      rw [mul_one_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [C.2, sq_pos_of_pos hK']
    have h10 : (‖q - p‖ / (2 * K)) ^ 2 = 1 / (4 * (K : ℝ) ^ 2) * ‖q - p‖ ^ 2 := by
      field_simp
      ring
    nlinarith [mul_lt_mul_of_pos_right h9 (pow_pos hv 2)]
  subst key
  refine ⟨rfl, ?_⟩
  have h : (w - w').re • a q + (w - w').im • b q = 0 := by
    have h' := add_left_cancel heq
    simp only [Complex.sub_re, Complex.sub_im, sub_smul]
    rw [← sub_eq_zero.2 h']
    abel
  obtain ⟨h1, h2⟩ := hab q _ _ h
  exact sub_eq_zero.1 (Complex.ext h1 h2)

/-- Over a compact interval of the second parameter a small disc coordinate is determined,
together with the strip and the base point, by the point of the tube. -/
theorem exists_pos_injective [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    (G a b : ι → ℝ × ℝ → E) (hG : ∀ i, ContDiff ℝ 2 (G i)) (ha : ∀ i, Continuous (a i))
    (hb : ∀ i, Continuous (b i))
    (hGp : ∀ i t u, G i (t + 2 * Real.pi, u) = G i (t, u))
    (hap : ∀ i t u, a i (t + 2 * Real.pi, u) = a i (t, u))
    (hbp : ∀ i t u, b i (t + 2 * Real.pi, u) = b i (t, u))
    (hinj : ∀ i p, Function.Injective (fderiv ℝ (G i) p))
    (hna : ∀ i p v, ⟪a i p, fderiv ℝ (G i) p v⟫ = 0)
    (hnb : ∀ i p v, ⟪b i p, fderiv ℝ (G i) p v⟫ = 0)
    (hab : ∀ i p, PairPerp.Indep (a i p) (b i p)) (lo hi : ℝ)
    (hemb : ∀ i j s t u v, G i (s, u) = G j (t, v) →
      i = j ∧ u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ r > 0, ∀ i j s t u v (w w' : ℂ), u ∈ Icc lo hi → v ∈ Icc lo hi → ‖w‖ < r → ‖w'‖ < r →
      point (G i) (a i) (b i) (s, u) w = point (G j) (a j) (b j) (t, v) w' →
        i = j ∧ u = v ∧ (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ w = w' := by
  have per : ∀ i (k : ℤ) t u (w : ℂ), point (G i) (a i) (b i) (t + k * (2 * Real.pi), u) w =
      point (G i) (a i) (b i) (t, u) w := fun i k t u w =>
    (show Function.Periodic (fun t => point (G i) (a i) (b i) (t, u) w) (2 * Real.pi) from
      fun t => by simp only [point, hGp, hap, hbp]).int_mul k t
  let S : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc lo hi
  have hS : IsCompact (S ×ˢ S) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  let Good : ι → ι → ℂ × ℂ → (ℝ × ℝ) × (ℝ × ℝ) → Prop := fun i j w pq =>
    point (G i) (a i) (b i) pq.1 w.1 = point (G j) (a j) (b j) pq.2 w.2 →
      i = j ∧ pq.1.2 = pq.2.2 ∧ (∃ k : ℤ, pq.1.1 - pq.2.1 = k * (2 * Real.pi)) ∧ w.1 = w.2
  have hloc : ∀ i j, ∀ pq ∈ S ×ˢ S,
      ∀ᶠ z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((0, 0), pq), Good i j z.1 z.2 := by
    rintro i j ⟨⟨s₀, u₀⟩, t₀, v₀⟩ -
    by_cases he : G i (s₀, u₀) = G j (t₀, v₀)
    · obtain ⟨rfl, rfl, k, hk⟩ := hemb _ _ _ _ _ _ he
      let sh : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) := fun z =>
        (z.1, z.2.1, (z.2.2.1 + k * (2 * Real.pi), z.2.2.2))
      have hsh : Continuous sh := by fun_prop
      have hsh0 : sh ((0, 0), (s₀, u₀), t₀, u₀) = ((0, 0), (s₀, u₀), (s₀, u₀)) := by
        simp only [sh, ← hk, add_sub_cancel]
      have hev := (hsh.tendsto' _ _ hsh0).eventually (eventually_eq_of_point_eq (hG i) (ha i)
        (hb i) (s₀, u₀) (hinj i _) (hna i) (hnb i) (hab i))
      filter_upwards [hev] with ⟨⟨w, w'⟩, ⟨s, u⟩, t, v⟩ h heq
      obtain ⟨hpq, hw⟩ := h (by simpa only [sh, per] using heq)
      simp only [sh, Prod.mk.injEq] at hpq
      exact ⟨rfl, hpq.2, ⟨k, by rw [hpq.1, add_sub_cancel_left]⟩, hw⟩
    · have hc : ∀ i, Continuous fun z : ℂ × (ℝ × ℝ) => point (G i) (a i) (b i) z.2 z.1 := by
        intro i
        have := (hG i).continuous
        simp only [point]
        fun_prop
      have h1 : Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) =>
          point (G i) (a i) (b i) z.2.1 z.1.1 := (hc i).comp (by fun_prop :
            Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1))
      have h2 : Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) =>
          point (G j) (a j) (b j) z.2.2 z.1.2 := (hc j).comp (by fun_prop :
            Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2, z.2.2))
      filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds (show ((0, 0), (s₀, u₀), t₀, v₀) ∈ _ by
        simpa [point] using he)] with z hz heq
      exact absurd heq hz
  have hall : ∀ᶠ w : ℂ × ℂ in 𝓝 (0, 0), ∀ i j, ∀ pq ∈ S ×ˢ S, Good i j w pq :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      hS.eventually_forall_of_forall_eventually (hloc i j)
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨r, hr, fun i j s t u v w w' hu hv hw hw' heq => ?_⟩
  have red : ∀ s : ℝ, ∃ s' ∈ Icc (0 : ℝ) (2 * Real.pi), ∃ k : ℤ, s = s' + k * (2 * Real.pi) := by
    intro s
    refine ⟨toIcoMod Real.two_pi_pos 0 s, ?_, toIcoDiv Real.two_pi_pos 0 s, ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 s
      exact ⟨this.1, by linarith [this.2]⟩
    · have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s
      rw [zsmul_eq_mul] at h
      exact h.symm
  obtain ⟨s', hs', k, rfl⟩ := red s
  obtain ⟨t', ht', l, rfl⟩ := red t
  rw [per, per] at heq
  obtain ⟨h1, h2, ⟨c, h3⟩, h4⟩ := @hgood (w, w') (by simp [Prod.dist_eq, hw, hw']) i j
    ((s', u), t', v) ⟨⟨hs', hu⟩, ht', hv⟩ heq
  exact ⟨h1, h2, ⟨c + k - l, by push_cast; linarith⟩, h4⟩

end NormalTube
