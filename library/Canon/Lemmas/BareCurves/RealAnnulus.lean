/-
Lemmas only: double covers of a disc with a real structure.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Annulus
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Two discs or an annulus, with a real structure

A double cover of a disc with two sheets over the outer ring consists of two discs, or it is an
annulus, on which the function is `m + a - ρ / a` in a coordinate `a`.  If the cover has a real
structure, then the numbers `m` and `ρ` are real.

## Main definition

* `BareCurves.neckRoot`: the square root of `(z - m) ^ 2 + 4 * ρ` near `z - m`.

## Main result

* `BareCurves.exists_discs_or_real_annulus`
-/

open Filter Function Manifold Metric Set Topology
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

/-- Holomorphic functions on a disc that agree on a ring are equal. -/
theorem eqOn_ball_of_ring {f g : ℂ → ℂ} {r R : ℝ} (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hg : DifferentiableOn ℂ g (ball 0 R))
    (h : ∀ z, r < ‖z‖ → ‖z‖ < R → f z = g z) : EqOn f g (ball 0 R) := by
  obtain ⟨s, hs, hsR⟩ := exists_between (max_lt hrR hR)
  have hs' : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_of_nonneg ((le_max_right _ _).trans hs.le)]
  have h1 : (s : ℂ) ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
    rw [mem_ofPred_eq, hs']
    exact ⟨(le_max_left _ _).trans_lt hs, hsR⟩
  have h2 : IsOpen {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  exact (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_zero_iff.2 h1.2)
      (eventually_of_mem (h2.mem_nhds h1) fun z hz => h z hz.1 hz.2)

/-- The conjugate of a holomorphic function is holomorphic in the conjugate variable. -/
theorem differentiableOn_conj_conj {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R)) :
    DifferentiableOn ℂ (fun z => conj (f (conj z))) (ball 0 R) := fun z hz => by
  have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds
    (show conj z ∈ ball (0 : ℂ) R by simpa using hz))).conj_conj
  rw [Complex.conj_conj] at h1
  exact h1.differentiableWithinAt

/-- A holomorphic function on a disc that is real, or imaginary, on a ring has this symmetry. -/
theorem conj_of_ring {f : ℂ → ℂ} {r R : ℝ} (hR : 0 < R) (hrR : r < R) {s : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (h : ∀ z, r < ‖z‖ → ‖z‖ < R → f (conj z) = s * conj (f z)) :
    ∀ z ∈ ball (0 : ℂ) R, f (conj z) = s * conj (f z) := fun z hz => by
  have h1 := eqOn_ball_of_ring hR hrR hf ((differentiableOn_conj_conj hf).const_mul s)
    fun z hz hz' => by
      rw [← h (conj z) (by rwa [Complex.norm_conj]) (by rwa [Complex.norm_conj]),
        Complex.conj_conj]
  have h2 := h1 (show conj z ∈ ball (0 : ℂ) R by simpa using hz)
  simpa using h2

/-- The zeros of the square of the difference of two sheets are symmetric. -/
theorem conj_eq_of_sheets {r R : ℝ} (hr : r < 1) (hR : 1 < R) {m ρ s : ℂ} (hρ : ρ ≠ 0)
    (hm : ∀ τ : ℂ, τ ^ 2 = -ρ → ‖m + 2 * τ‖ ≤ r) {V d : ℂ → ℂ}
    (hV : DifferentiableOn ℂ V (ball 0 R)) (hV0 : ∀ z, ‖z‖ ≤ 1 → V z ≠ 0) (hs : s ^ 2 = 1)
    (hd : ∀ z, r < ‖z‖ → ‖z‖ < R → d z ^ 2 = V z ^ 2 * ((z - m) ^ 2 + 4 * ρ))
    (hdc : ∀ z, r < ‖z‖ → ‖z‖ < R → d (conj z) = s * conj (d z)) : conj m = m ∧ conj ρ = ρ := by
  have h1 := conj_of_ring (f := fun z => V z ^ 2 * ((z - m) ^ 2 + 4 * ρ)) (s := 1)
    (one_pos.trans hR) (hr.trans hR) (by fun_prop) fun z hz hz' => by
      rw [← hd z hz hz', ← hd (conj z) (by rwa [Complex.norm_conj]) (by rwa [Complex.norm_conj]),
        hdc z hz hz', mul_pow, hs, map_pow]
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (-ρ) two_pos
  have hτ0 : τ ≠ 0 := fun h => hρ (by simpa [h, eq_comm] using hτ)
  have key (τ : ℂ) (hτ : τ ^ 2 = -ρ) : (m + 2 * τ - conj m) ^ 2 + 4 * conj ρ = 0 := by
    have h2 := hm τ hτ
    have h3 := h1 (conj (m + 2 * τ)) (mem_ball_zero_iff.2 (by
      rw [Complex.norm_conj]
      linarith))
    have h4 : (m + 2 * τ - m) ^ 2 + 4 * ρ = 0 := by linear_combination 4 * hτ
    rw [Complex.conj_conj, h4, mul_zero, one_mul, eq_comm, map_eq_zero, mul_eq_zero] at h3
    have h5 := congrArg conj (h3.resolve_left (pow_ne_zero 2 (hV0 _ (by
      rw [Complex.norm_conj]
      linarith))))
    simpa [Complex.conj_ofNat] using h5
  have h2 := key τ hτ
  have h3 := key (-τ) (by rwa [neg_sq])
  have h4 : conj m = m := by
    have h5 : τ * (m - conj m) = 0 := by linear_combination (h2 - h3) / 8
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hτ0)).symm
  refine ⟨h4, ?_⟩
  rw [h4] at h2
  linear_combination h2 / 4 - hτ

/-- The square root of `1 + x` with positive real part. -/
def halfPlaneRoot (x : ℂ) : ℂ :=
  Complex.exp (Complex.log (1 + x) / 2)

variable {x : ℂ}

theorem sq_halfPlaneRoot (hx : ‖x‖ < 1) : halfPlaneRoot x ^ 2 = 1 + x := by
  rw [halfPlaneRoot, ← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hx))]

theorem re_halfPlaneRoot_pos (hx : ‖x‖ < 1) : 0 < (halfPlaneRoot x).re := by
  rw [halfPlaneRoot, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := Complex.mem_slitPlane_iff_arg.1 (Complex.mem_slitPlane_of_norm_lt_one hx)
  have h2 : (Complex.log (1 + x) / 2).im = (1 + x).arg / 2 := by
    rw [← Complex.log_im]
    simp
  rw [h2]
  have h3 := Complex.neg_pi_lt_arg (1 + x)
  have h4 := (Complex.arg_le_pi (1 + x)).lt_of_ne h1.1
  constructor <;> linarith

theorem halfPlaneRoot_conj (hx : ‖x‖ < 1) : halfPlaneRoot (conj x) = conj (halfPlaneRoot x) := by
  have h1 := Complex.mem_slitPlane_iff_arg.1 (Complex.mem_slitPlane_of_norm_lt_one hx)
  rw [halfPlaneRoot, halfPlaneRoot, ← Complex.exp_conj, map_div₀, ← Complex.log_conj _ h1.1]
  simp [Complex.conj_ofNat]

theorem differentiableAt_halfPlaneRoot (hx : ‖x‖ < 1) : DifferentiableAt ℂ halfPlaneRoot x := by
  have h1 : DifferentiableAt ℂ (fun x => Complex.log (1 + x)) x :=
    DifferentiableAt.clog (by fun_prop) (Complex.mem_slitPlane_of_norm_lt_one hx)
  exact (h1.div_const 2).cexp

/-- Square roots with positive real part are unique. -/
theorem eq_of_sq_eq_of_re_pos {v w : ℂ} (h : v ^ 2 = w ^ 2) (hv : 0 < v.re) (hw : 0 < w.re) :
    v = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · rfl
  · rw [Complex.neg_re] at hv
    linarith

theorem re_add_div_sub_pos {v w : ℂ} (h : ‖w‖ < ‖v‖) : 0 < ((v + w) / (v - w)).re := by
  have h1 : v - w ≠ 0 := sub_ne_zero.2 fun h2 => h.ne' (congrArg norm h2)
  have h2 := pow_lt_pow_left₀ h (norm_nonneg w) two_ne_zero
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h2
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ (Complex.normSq_pos.2 h1)
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
  linarith

/-- A square root of `(z - m) ^ 2 + 4 * ρ` near `z - m`. -/
def neckRoot (m ρ : ℝ) (z : ℂ) : ℂ :=
  (z - m) * halfPlaneRoot (4 * ρ / (z - m) ^ 2)

section Root

variable {m ρ : ℝ} {z : ℂ} (h : 4 * |ρ| < ‖z - m‖ ^ 2)
include h

theorem norm_div_sq_lt : ‖4 * (ρ : ℂ) / (z - m) ^ 2‖ < 1 := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
    div_lt_one ((by positivity : 0 ≤ 4 * |ρ|).trans_lt h)]
  exact h

theorem sub_ne_zero_of_lt : z - m ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h
  norm_num at h
  linarith [abs_nonneg ρ]

theorem sq_neckRoot : neckRoot m ρ z ^ 2 = (z - m) ^ 2 + 4 * ρ := by
  have h1 := sub_ne_zero_of_lt h
  rw [neckRoot, mul_pow, sq_halfPlaneRoot (norm_div_sq_lt h)]
  field_simp

theorem re_neckRoot_div_pos : 0 < (neckRoot m ρ z / (z - m)).re := by
  rw [neckRoot, mul_div_cancel_left₀ _ (sub_ne_zero_of_lt h)]
  exact re_halfPlaneRoot_pos (norm_div_sq_lt h)

theorem eq_neckRoot {w : ℂ} (hw : w ^ 2 = (z - m) ^ 2 + 4 * ρ) (hw' : 0 < (w / (z - m)).re) :
    w = neckRoot m ρ z :=
  (div_left_inj' (sub_ne_zero_of_lt h)).1 (eq_of_sq_eq_of_re_pos
    (by rw [div_pow, div_pow, hw, sq_neckRoot h]) hw' (re_neckRoot_div_pos h))

theorem neckRoot_conj : neckRoot m ρ (conj z) = conj (neckRoot m ρ z) := by
  rw [neckRoot, neckRoot, map_mul, ← halfPlaneRoot_conj (norm_div_sq_lt h)]
  simp [Complex.conj_ofNat]

theorem differentiableAt_neckRoot : DifferentiableAt ℂ (neckRoot m ρ) z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 4 * (ρ : ℂ) / (z - m) ^ 2) z :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 (sub_ne_zero_of_lt h))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => halfPlaneRoot (4 * (ρ : ℂ) / (z - m) ^ 2)) z :=
    DifferentiableAt.comp (g := halfPlaneRoot) z
      (differentiableAt_halfPlaneRoot (norm_div_sq_lt h)) h1
  exact DifferentiableAt.mul (by fun_prop) h2

end Root

open StableMappingClass.Moduli.Necks in
/-- **Two discs or an annulus, with a real structure.** -/
theorem exists_discs_or_real_annulus {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [RiemannSurface D] {τ : D → D} (hτ : Involutive τ) {N : Set D} {F g : D → ℂ} {r R : ℝ} {c : ℂ}
    {e : Fin 2 → ℂ → D} (hr : 0 < r) (hr1 : 2 * r < 1) (hR : 1 < R) (hN : IsOpen N)
    (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F N) (hFm : MapsTo F N (ball 0 R))
    (hFc : ∀ K ⊆ ball 0 R, IsCompact K → IsCompact (N ∩ F ⁻¹' K))
    (hFn : ∀ x ∈ N, ¬∀ᶠ y in 𝓝 x, F y = F x)
    (hec : ∀ k, ContinuousOn (e k) {z | r < ‖z‖ ∧ ‖z‖ < R})
    (he : ∀ k z, r < ‖z‖ → ‖z‖ < R → e k z ∈ N ∧ F (e k z) = z)
    (hne : ∀ z, r < ‖z‖ → ‖z‖ < R → e 0 z ≠ e 1 z)
    (hall : ∀ x ∈ N, r < ‖F x‖ → x = e 0 (F x) ∨ x = e 1 (F x))
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g N)
    (hgc : ∀ z, ‖z‖ = 1 → ‖(g (e 0 z) - g (e 1 z)) / 2 - c * z‖ < ‖c‖)
    (hNτ : ∀ x ∈ N, τ x ∈ N) (hFτ : ∀ x ∈ N, F (τ x) = conj (F x))
    (hgτ : ∀ x ∈ N, g (τ x) = conj (g x))
    (hc : (c = 1 ∧ ∀ k z, r < ‖z‖ → ‖z‖ < R → τ (e k z) = e k (conj z)) ∨
      (c = Complex.I ∧ ∀ z, r < ‖z‖ → ‖z‖ < R → τ (e 0 z) = e 1 (conj z))) :
    (∃ e' : Fin 2 → ℂ → D, (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e' k) (ball 0 R) ∧
        EqOn (e' k) (e k) {z | r < ‖z‖ ∧ ‖z‖ < R} ∧ ∀ z ∈ ball 0 R, e' k z ∈ N ∧ F (e' k z) = z) ∧
      (∀ z ∈ ball 0 R, e' 0 z ≠ e' 1 z) ∧ (∀ x ∈ N, x = e' 0 (F x) ∨ x = e' 1 (F x)) ∧
      ∀ f : D → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f N → (∀ x ∈ N, f (τ x) = conj (f x)) →
        ∃ A B : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 R) ∧ DifferentiableOn ℂ B (ball 0 R) ∧
          ∀ z ∈ ball (0 : ℂ) R, A (conj z) = conj (A z) ∧ B (conj z) = conj (B z) ∧
            f (e' 0 z) = A z + c * B z ∧ f (e' 1 z) = A z - c * B z) ∨
    ∃ (m ρ : ℝ) (a : D → ℂ), ρ ≠ 0 ∧ |m| ≤ r ∧ 4 * |ρ| ≤ r ^ 2 ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a N ∧ BijOn a N {ζ | ζ ≠ 0 ∧ ‖m + ζ - ρ / ζ‖ < R} ∧
      (∀ x ∈ N, F x = m + a x - ρ / a x) ∧
      (∀ z, r < ‖z‖ → ‖z‖ < R → |ρ| < ‖a (e 0 z)‖ ^ 2 ∧ a (e 1 z) = -ρ / a (e 0 z)) ∧
      (∀ z, 2 * r < ‖z‖ → ‖z‖ < R → a (e 0 z) + ρ / a (e 0 z) = neckRoot m ρ z) ∧
      (∀ x ∈ N, ‖F x‖ ≤ 1 → (c = 1 → a (τ x) = conj (a x)) ∧
        (c = Complex.I → a (τ x) = -ρ / conj (a x))) ∧
      (∀ f : D → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f N → (∀ x ∈ N, f (τ x) = conj (f x)) →
        ∃ A B : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 R) ∧ DifferentiableOn ℂ B (ball 0 R) ∧
          (∀ z ∈ ball (0 : ℂ) R, A (conj z) = conj (A z) ∧ B (conj z) = conj (B z)) ∧
            ∀ x ∈ N, f x = A (F x) + c * B (F x) * (a x + ρ / a x)) ∧
      ∃ A V : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 R) ∧ DifferentiableOn ℂ V (ball 0 R) ∧
        (∀ z ∈ ball (0 : ℂ) R, A (conj z) = conj (A z) ∧ V (conj z) = conj (V z)) ∧
          (∀ z, ‖z‖ ≤ 1 → V z ≠ 0) ∧
            ∀ x ∈ N, g x = A (F x) + c * V (F x) * (a x + ρ / a x) := by
  have hrR : r < R := by linarith
  -- the symmetry of the sheets
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (c = 1 ∧ s = 1 ∧ ∀ k z, r < ‖z‖ → ‖z‖ < R → τ (e k z) = e k (conj z)) ∨
      (c = Complex.I ∧ s = -1 ∧ ∀ z, r < ‖z‖ → ‖z‖ < R → τ (e 0 z) = e 1 (conj z)) := by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hc
    exacts [⟨1, .inl ⟨h1, rfl, h2⟩⟩, ⟨-1, .inr ⟨h1, rfl, h2⟩⟩]
  have hs2 : s ^ 2 = 1 := by
    obtain ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ := hs <;> norm_num
  have hcs : conj c = s * c := by
    obtain ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ := hs <;> simp
  have hc0 : c ≠ 0 := by
    obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := hs <;> simp
  have hcn {z : ℂ} (hz : r < ‖z‖) (hz' : ‖z‖ < R) : r < ‖conj z‖ ∧ ‖conj z‖ < R := by
    rw [Complex.norm_conj]
    exact ⟨hz, hz'⟩
  have hsym (f : D → ℂ) (hf : ∀ x ∈ N, f (τ x) = conj (f x)) (z : ℂ) (hz : r < ‖z‖)
      (hz' : ‖z‖ < R) : f (e 0 (conj z)) + f (e 1 (conj z)) = conj (f (e 0 z) + f (e 1 z)) ∧
        f (e 0 (conj z)) - f (e 1 (conj z)) = s * conj (f (e 0 z) - f (e 1 z)) := by
    have h0 := hf _ (he 0 z hz hz').1
    have h1 := hf _ (he 1 z hz hz').1
    obtain ⟨-, rfl, h⟩ | ⟨-, rfl, h⟩ := hs
    · rw [h 0 z hz hz'] at h0
      rw [h 1 z hz hz'] at h1
      rw [h0, h1, map_add, map_sub]
      exact ⟨rfl, (one_mul _).symm⟩
    · have h2 : τ (e 1 z) = e 0 (conj z) := by
        have h3 := h (conj z) (hcn hz hz').1 (hcn hz hz').2
        rw [Complex.conj_conj] at h3
        rw [← h3, hτ]
      rw [h z hz hz'] at h0
      rw [h2] at h1
      rw [h0, h1, map_add, map_sub]
      exact ⟨add_comm _ _, by ring⟩
  have hdiv {B : ℂ → ℂ} (hB : ∀ z ∈ ball (0 : ℂ) R, B (conj z) = s * conj (B z)) (z : ℂ)
      (hz : z ∈ ball (0 : ℂ) R) : B (conj z) / c = conj (B z / c) := by
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs2
    rw [hB z hz, map_div₀, hcs]
    field_simp
    rw [hs2, one_mul]
  obtain ⟨e', he', he'0, he'all⟩ | ⟨m, ρ, a, hρ, hm, had, hab, haF, hae, hf, A, V, hA, hV, hV0,
    hgV⟩ := exists_discs_or_annulus hr (by linarith) hR hN hF hFm hFc hFn hec he hne hall hg hgc
  · refine .inl ⟨e', he', he'0, he'all, fun f hf hf' => ?_⟩
    have hfe (k : Fin 2) : DifferentiableOn ℂ (fun z => f (e' k z)) (ball 0 R) :=
      (hf.comp (he' k).1 fun z hz => ((he' k).2.2 z hz).1).differentiableOn
    have heq (k : Fin 2) (z : ℂ) (hz : r < ‖z‖) (hz' : ‖z‖ < R) : e' k z = e k z :=
      (he' k).2.1 ⟨hz, hz'⟩
    have h1 := conj_of_ring (s := 1) (by linarith) hrR ((hfe 0).fun_add (hfe 1)) fun z hz hz' => by
      rw [heq 0 z hz hz', heq 1 z hz hz', heq 0 _ (hcn hz hz').1 (hcn hz hz').2,
        heq 1 _ (hcn hz hz').1 (hcn hz hz').2, (hsym f hf' z hz hz').1, one_mul]
    have h2 := conj_of_ring (by linarith) hrR ((hfe 0).fun_sub (hfe 1)) fun z hz hz' => by
      rw [heq 0 z hz hz', heq 1 z hz hz', heq 0 _ (hcn hz hz').1 (hcn hz hz').2,
        heq 1 _ (hcn hz hz').1 (hcn hz hz').2]
      exact (hsym f hf' z hz hz').2
    refine ⟨fun z => (f (e' 0 z) + f (e' 1 z)) / 2, fun z => (f (e' 0 z) - f (e' 1 z)) / c / 2,
      ((hfe 0).fun_add (hfe 1)).div_const 2, (((hfe 0).fun_sub (hfe 1)).div_const c).div_const 2,
      fun z hz => ⟨?_, ?_, ?_, ?_⟩⟩
    · dsimp only
      rw [h1 z hz, one_mul, map_div₀, Complex.conj_ofNat]
    · have h3 := hdiv (B := fun z => f (e' 0 z) - f (e' 1 z)) h2 z hz
      dsimp only at h3 ⊢
      rw [h3, map_div₀ _ _ (2 : ℂ), Complex.conj_ofNat]
    · field_simp
      ring
    · field_simp
      ring
  right
  have ha0 : ∀ x ∈ N, a x ≠ 0 := fun x hx => (hab.mapsTo hx).1
  -- functions on the two sheets
  have hsheet {f : D → ℂ} {A B : ℂ → ℂ} (hf : ∀ x ∈ N, f x = A (F x) + B (F x) * (a x + ρ / a x))
      (z : ℂ) (hz : r < ‖z‖) (hz' : ‖z‖ < R) : f (e 0 z) + f (e 1 z) = 2 * A z ∧
        f (e 0 z) - f (e 1 z) = 2 * B z * (a (e 0 z) + ρ / a (e 0 z)) := by
    have h0 := he 0 z hz hz'
    have h1 := he 1 z hz hz'
    have h2 := ha0 _ h0.1
    rw [hf _ h0.1, hf _ h1.1, h0.2, h1.2, (hae z hz hz').2]
    constructor <;> field_simp <;> ring
  have hW (z : ℂ) (hz : r < ‖z‖) (hz' : ‖z‖ < R) :
      (a (e 0 z) + ρ / a (e 0 z)) ^ 2 = (z - m) ^ 2 + 4 * ρ := by
    have h0 := he 0 z hz hz'
    have h1 := haF _ h0.1
    have h2 := ha0 _ h0.1
    rw [h0.2] at h1
    have h3 : z - m = a (e 0 z) - ρ / a (e 0 z) := by linear_combination h1
    rw [h3]
    field_simp
    ring
  obtain ⟨hm', hρ'⟩ := conj_eq_of_sheets (by linarith) hR hρ hm hV hV0 hs2
    (d := fun z => (g (e 0 z) - g (e 1 z)) / 2) (fun z hz hz' => by
      rw [(hsheet hgV z hz hz').2, ← hW z hz hz']
      ring) fun z hz hz' => by
        rw [(hsym g hgτ z hz hz').2]
        simp [Complex.conj_ofNat, mul_div_assoc]
  obtain ⟨m, rfl⟩ := Complex.conj_eq_iff_real.1 hm'
  obtain ⟨ρ, rfl⟩ := Complex.conj_eq_iff_real.1 hρ'
  -- the size of the numbers
  obtain ⟨hmr, hρr⟩ : |m| ≤ r ∧ 4 * |ρ| ≤ r ^ 2 := by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(ρ : ℂ)) two_pos
    have h1 := hm t ht
    have h2 := hm (-t) (by rwa [neg_sq])
    have h3 : ‖(m : ℂ)‖ ≤ r := by
      have h4 : (m : ℂ) = 2⁻¹ * ((m + 2 * t) + (m + 2 * -t)) := by ring
      rw [h4, norm_mul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add_le ((m : ℂ) + 2 * t) (m + 2 * -t)]
    have h5 : ‖t‖ ≤ r / 2 := by
      have h4 : t = 4⁻¹ * ((m + 2 * t) - (m + 2 * -t)) := by ring
      rw [h4, norm_mul, norm_inv, Complex.norm_ofNat]
      linarith [norm_sub_le ((m : ℂ) + 2 * t) (m + 2 * -t)]
    have h6 : |ρ| = ‖t‖ ^ 2 := by
      rw [← norm_pow, ht, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    exact ⟨h3, by nlinarith [norm_nonneg t]⟩
  -- the root on the first sheet
  have hlt {z : ℂ} (hz : 2 * r < ‖z‖) : 4 * |ρ| < ‖z - m‖ ^ 2 := by
    have h1 := norm_sub_norm_le z m
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact hρr.trans_lt (pow_lt_pow_left₀ (by linarith) hr.le two_ne_zero)
  have hroot (z : ℂ) (hz : 2 * r < ‖z‖) (hz' : ‖z‖ < R) :
      a (e 0 z) + ρ / a (e 0 z) = neckRoot m ρ z := by
    have hz1 : r < ‖z‖ := by linarith
    have h0 := he 0 z hz1 hz'
    have h1 := haF _ h0.1
    have h2 := ha0 _ h0.1
    rw [h0.2] at h1
    have h3 : z - m = a (e 0 z) - ρ / a (e 0 z) := by linear_combination h1
    refine eq_neckRoot (hlt hz) (hW z hz1 hz') ?_
    rw [h3]
    refine re_add_div_sub_pos ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_iff₀ (norm_pos_iff.2 h2), ← sq]
    simpa using (hae z hz1 hz').1
  have hroot0 {z : ℂ} (hz : 2 * r < ‖z‖) : neckRoot m ρ z ≠ 0 := fun h0 => by
    have h1 := re_neckRoot_div_pos (hlt hz)
    rw [h0] at h1
    simp at h1
  have hrR2 : 2 * r < R := by linarith
  -- the functions are real
  have hreal {f : D → ℂ} (hf' : ∀ x ∈ N, f (τ x) = conj (f x)) {A B : ℂ → ℂ}
      (hA : DifferentiableOn ℂ A (ball 0 R)) (hB : DifferentiableOn ℂ B (ball 0 R))
      (hf : ∀ x ∈ N, f x = A (F x) + B (F x) * (a x + ρ / a x)) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      A (conj z) = conj (A z) ∧ B (conj z) = s * conj (B z) := by
    constructor
    · have h1 := conj_of_ring (s := 1) (by linarith) hrR hA (fun z hz hz' => by
        have h2 := (hsym f hf' z hz hz').1
        rw [(hsheet hf z hz hz').1, (hsheet hf _ (hcn hz hz').1 (hcn hz hz').2).1, map_mul,
          Complex.conj_ofNat] at h2
        rw [one_mul]
        exact mul_left_cancel₀ two_ne_zero h2) z hz
      rwa [one_mul] at h1
    · refine conj_of_ring (by linarith) hrR2 hB (fun z hz hz' => ?_) z hz
      have hz1 : r < ‖z‖ := by linarith
      have hz2 : 2 * r < ‖conj z‖ := by rwa [Complex.norm_conj]
      have h2 := (hsym f hf' z hz1 hz').2
      rw [(hsheet hf z hz1 hz').2, (hsheet hf _ (hcn hz1 hz').1 (hcn hz1 hz').2).2,
        hroot z hz hz', hroot _ hz2 (hcn hz1 hz').2, neckRoot_conj (hlt hz), map_mul, map_mul,
        Complex.conj_ofNat] at h2
      have h3 : conj (neckRoot m ρ z) ≠ 0 := (map_ne_zero _).2 (hroot0 hz)
      refine mul_right_cancel₀ h3 (mul_left_cancel₀ two_ne_zero ?_)
      linear_combination h2
  have hVs := hreal hgτ hA hV hgV
  refine ⟨m, ρ, a, by simpa using hρ, hmr, hρr, had, hab, haF, fun z hz hz' => ?_, hroot,
    fun x hx hx1 => ?_, fun f hfd hf' => ?_, A, fun z => V z / c, hA, hV.div_const c,
      fun z hz => ⟨(hVs z hz).1, hdiv (fun z hz => (hVs z hz).2) z hz⟩,
        fun z hz => div_ne_zero (hV0 z hz) hc0, fun x hx => ?_⟩
  · simpa using hae z hz hz'
  · have hFx := hVs _ (hFm hx)
    have h1 := hgV _ (hNτ x hx)
    have h2 := haF _ (hNτ x hx)
    have h3 : conj (V (F x)) ≠ 0 := (map_ne_zero _).2 (hV0 _ hx1)
    have h4 := ha0 _ hx
    have h5 : a (τ x) + ρ / a (τ x) = s * conj (a x + ρ / a x) := by
      rw [hgτ x hx, hFτ x hx, hFx.1, hFx.2, hgV x hx, map_add, map_mul] at h1
      refine mul_left_cancel₀ h3 ?_
      linear_combination (-s) * h1 - conj (V (F x)) * (a (τ x) + ρ / a (τ x)) * hs2
    have h6 := haF x hx
    rw [hFτ x hx, h6] at h2
    simp only [map_add, map_sub, map_div₀, Complex.conj_ofReal] at h2 h5
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨-, rfl, -⟩ | ⟨rfl, -⟩ := hs
      · linear_combination (h5 - h2) / 2
      · exact absurd (congrArg Complex.im h) (by simp)
    · obtain ⟨rfl, -⟩ | ⟨-, rfl, -⟩ := hs
      · exact absurd (congrArg Complex.im h) (by simp)
      · linear_combination (h5 - h2) / 2
  · obtain ⟨A, B, hA, hB, hfA⟩ := hf f hfd
    have hs := hreal hf' hA hB hfA
    refine ⟨A, fun z => B z / c, hA, hB.div_const c,
      fun z hz => ⟨(hs z hz).1, hdiv (fun z hz => (hs z hz).2) z hz⟩, fun x hx => ?_⟩
    rw [mul_div_cancel₀ _ hc0]
    exact hfA x hx
  · rw [mul_div_cancel₀ _ hc0]
    exact hgV x hx

end BareCurves
