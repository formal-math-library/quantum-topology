/-
Continuous logarithms on a convex set with a round hole: every nowhere vanishing continuous
function is a power of `p - c` times an exponential, and the power is unique.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Continuous logarithms on an annular region

Let `K` be a compact convex subset of `ℂ` containing the closed disc of radius `r > 0` about
`c`.  On `K` minus the open disc, every continuous nowhere vanishing function `f` can be written
as `(p - c) ^ d * exp (φ p)` with `d : ℤ` and `φ` continuous
(`ContinuousLog.exists_zpow_hasLogOn_annulus`), and a power `(p - c) ^ d` has a continuous
logarithm on the circle only for `d = 0` (`ContinuousLog.eq_zero_of_hasLogOn_zpow_sphere`).

The two branches `logUpper c` and `logLower c` of the logarithm of `p - c` are continuous on the
closed upper and lower half-planes through `c` (with `c` removed); they agree on the ray to the
right of `c` and differ by `2 π i` on the ray to the left of `c`.
-/

open Set Complex Metric
open scoped ComplexConjugate

namespace ContinuousLog

section Glue

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- If `f = exp ∘ φ` on a closed set `A` and `f = exp ∘ ψ` on a closed set `B`, with `φ` and
`ψ` continuous there and equal on `A ∩ B`, then `f` has a continuous logarithm on `A ∪ B`. -/
theorem HasLogOn.of_eqOn_inter {f : X → ℂ} {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {φ ψ : X → ℂ} (hφ : ContinuousOn φ A) (hψ : ContinuousOn ψ B)
    (hfA : ∀ x ∈ A, f x = Complex.exp (φ x)) (hfB : ∀ x ∈ B, f x = Complex.exp (ψ x))
    (h : ∀ x ∈ A ∩ B, φ x = ψ x) : HasLogOn f (A ∪ B) := by
  refine ⟨fun x => if x ∈ A then φ x else ψ x, ?_, ?_⟩
  · refine ContinuousOn.union_of_isClosed (hφ.congr fun x hx => by simp [hx])
      (hψ.congr fun x hx => ?_) hA hB
    by_cases hxA : x ∈ A
    · simp [hxA, h x ⟨hxA, hx⟩]
    · simp [hxA]
  · rintro x (hx | hx)
    · simp [hx, hfA x hx]
    · by_cases hxA : x ∈ A
      · simp [hxA, hfA x hxA]
      · simp [hxA, hfB x hx]

end Glue

section Branches

/-- The branch of the logarithm of `p - c` used on the closed upper half-plane through `c`:
the principal logarithm of `p - c`, with imaginary part in `[0, π]` there. -/
noncomputable def logUpper (c p : ℂ) : ℂ := Complex.log (p - c)

/-- The branch of the logarithm of `p - c` used on the closed lower half-plane through `c`:
the conjugate of the principal logarithm of the conjugate of `p - c`, with imaginary part in
`[-π, 0]` there. -/
noncomputable def logLower (c p : ℂ) : ℂ := conj (Complex.log (conj (p - c)))

/-- `logUpper c` is a logarithm of `p - c`. -/
theorem exp_logUpper {c p : ℂ} (h : p ≠ c) : Complex.exp (logUpper c p) = p - c :=
  Complex.exp_log (sub_ne_zero.2 h)

/-- `logLower c` is a logarithm of `p - c`. -/
theorem exp_logLower {c p : ℂ} (h : p ≠ c) : Complex.exp (logLower c p) = p - c := by
  have h' : conj (p - c) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact sub_ne_zero.2 h
  rw [logLower, Complex.exp_conj, Complex.exp_log h', Complex.conj_conj]

/-- The principal logarithm is continuous on the closed upper half-plane minus the origin. -/
theorem continuousOn_log_upper : ContinuousOn Complex.log {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  rintro z ⟨hz, hz0⟩
  by_cases hslit : z ∈ Complex.slitPlane
  · exact (continuousAt_clog hslit).continuousWithinAt
  · have hre : z.re < 0 ∧ z.im = 0 := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hslit
      refine ⟨lt_of_le_of_ne hslit.1 fun h0 => hz0 (Complex.ext h0 hslit.2), hslit.2⟩
    exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre.1 hre.2).mono
      fun w hw => hw.1

/-- `logUpper c` is continuous on the closed upper half-plane through `c`, minus `c`. -/
theorem continuousOn_logUpper (c : ℂ) :
    ContinuousOn (logUpper c) {p : ℂ | 0 ≤ (p - c).im ∧ p ≠ c} := by
  refine continuousOn_log_upper.comp (continuous_id.sub continuous_const).continuousOn ?_
  rintro p ⟨hp, hpc⟩
  exact ⟨hp, sub_ne_zero.2 hpc⟩

/-- `logLower c` is continuous on the closed lower half-plane through `c`, minus `c`. -/
theorem continuousOn_logLower (c : ℂ) :
    ContinuousOn (logLower c) {p : ℂ | (p - c).im ≤ 0 ∧ p ≠ c} := by
  refine Complex.continuous_conj.comp_continuousOn (continuousOn_log_upper.comp
    (Complex.continuous_conj.comp (continuous_id.sub continuous_const)).continuousOn ?_)
  rintro p ⟨hp, hpc⟩
  refine ⟨?_, ?_⟩
  · simpa using hp
  · rw [Ne, map_eq_zero]
    exact sub_ne_zero.2 hpc

/-- On the closed upper half-plane the imaginary part of `logUpper c` lies in `[0, π]`. -/
theorem im_logUpper_mem {c p : ℂ} (h : 0 ≤ (p - c).im) : (logUpper c p).im ∈ Icc 0 Real.pi := by
  rw [logUpper, Complex.log_im]
  exact ⟨Complex.arg_nonneg_iff.2 h, Complex.arg_le_pi _⟩

/-- On the closed lower half-plane the imaginary part of `logLower c` lies in `[-π, 0]`. -/
theorem im_logLower_mem {c p : ℂ} (h : (p - c).im ≤ 0) :
    (logLower c p).im ∈ Icc (-Real.pi) 0 := by
  rw [logLower, Complex.conj_im, Complex.log_im]
  have h1 : 0 ≤ (conj (p - c)).im := by simpa using h
  exact ⟨neg_le_neg (Complex.arg_le_pi _), neg_nonpos.2 (Complex.arg_nonneg_iff.2 h1)⟩

/-- If `exp w = z` then `exp (i · im w) = z / ‖z‖`. -/
theorem exp_im_mul_I_of_exp_eq {w z : ℂ} (h : Complex.exp w = z) :
    Complex.exp ((w.im : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hnorm : ‖z‖ = Real.exp w.re := by rw [← h, Complex.norm_exp]
  have hne : ((Real.exp w.re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos w.re).ne'
  rw [hnorm, eq_div_iff hne, ← h]
  conv_rhs => rw [hw, Complex.exp_add]
  rw [mul_comm, Complex.ofReal_exp]

/-- To the right of `c` on the horizontal line through `c` the two branches agree. -/
theorem logUpper_eq_logLower_of_pos {c p : ℂ} (him : (p - c).im = 0) (hre : 0 < (p - c).re) :
    logUpper c p = logLower c p := by
  have hz : conj (p - c) = p - c := Complex.conj_eq_iff_im.2 him
  have harg : Complex.arg (p - c) = 0 := Complex.arg_eq_zero_iff.2 ⟨hre.le, him⟩
  rw [logUpper, logLower, hz]
  apply Complex.ext
  · simp
  · simp [Complex.log_im, harg]

/-- To the left of `c` on the horizontal line through `c` the two branches differ by
`2 π i`. -/
theorem logUpper_eq_logLower_add_of_neg {c p : ℂ} (him : (p - c).im = 0)
    (hre : (p - c).re < 0) :
    logUpper c p = logLower c p + 2 * Real.pi * Complex.I := by
  have hz : conj (p - c) = p - c := Complex.conj_eq_iff_im.2 him
  have harg : Complex.arg (p - c) = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hre, him⟩
  rw [logUpper, logLower, hz]
  apply Complex.ext
  · simp
  · simp [Complex.log_im, harg]
    ring

/-- To the right of `c` the imaginary part of `logUpper c` vanishes. -/
theorem im_logUpper_of_pos {c p : ℂ} (him : (p - c).im = 0) (hre : 0 < (p - c).re) :
    (logUpper c p).im = 0 := by
  rw [logUpper, Complex.log_im]
  exact Complex.arg_eq_zero_iff.2 ⟨hre.le, him⟩

/-- To the left of `c` the imaginary part of `logUpper c` is `π`. -/
theorem im_logUpper_of_neg {c p : ℂ} (him : (p - c).im = 0) (hre : (p - c).re < 0) :
    (logUpper c p).im = Real.pi := by
  rw [logUpper, Complex.log_im]
  exact Complex.arg_eq_pi_iff.2 ⟨hre, him⟩

/-- To the right of `c` the imaginary part of `logLower c` vanishes. -/
theorem im_logLower_of_pos {c p : ℂ} (him : (p - c).im = 0) (hre : 0 < (p - c).re) :
    (logLower c p).im = 0 := by
  rw [← logUpper_eq_logLower_of_pos him hre, im_logUpper_of_pos him hre]

/-- To the left of `c` the imaginary part of `logLower c` is `-π`. -/
theorem im_logLower_of_neg {c p : ℂ} (him : (p - c).im = 0) (hre : (p - c).re < 0) :
    (logLower c p).im = -Real.pi := by
  have h := congrArg Complex.im (logUpper_eq_logLower_add_of_neg him hre)
  rw [im_logUpper_of_neg him hre] at h
  simp at h
  linarith

end Branches

section Annulus

/-- The points `c + r e^{iθ}` lie on the circle of radius `r` about `c`. -/
theorem circlePoint_mem_sphere (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sphere c r := by
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- **Functions on an annular region.** Let `K ⊆ ℂ` be compact and convex and contain the
closed disc of radius `r > 0` about `c`.  Every continuous nowhere vanishing function `f` on
`K` minus the open disc becomes, after division by a suitable integer power of `p - c`, a
function with a continuous logarithm. -/
theorem exists_zpow_hasLogOn_annulus {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hball : closedBall c r ⊆ K) {f : ℂ → ℂ}
    (hf : ContinuousOn f (K \ ball c r)) (h0 : ∀ p ∈ K \ ball c r, f p ≠ 0) :
    ∃ d : ℤ, HasLogOn (fun p => f p * (p - c) ^ (-d)) (K \ ball c r) := by
  classical
  set P : Set ℂ := K \ ball c r with hPdef
  have hPc : IsCompact P := hK.diff isOpen_ball
  have hnorm : ∀ p ∈ P, r ≤ ‖p - c‖ := by
    intro p hp
    have h2 := hp.2
    rw [mem_ball, not_lt, dist_eq_norm] at h2
    exact h2
  have hnormpos : ∀ p ∈ P, 0 < ‖p - c‖ := fun p hp => lt_of_lt_of_le hr (hnorm p hp)
  have hne : ∀ p ∈ P, p ≠ c := by
    intro p hp h
    have h1 := hnormpos p hp
    rw [h, sub_self, norm_zero] at h1
    exact lt_irrefl _ h1
  have hcK : c ∈ K := hball (mem_closedBall_self hr.le)
  -- the radial homotopy from the identity to the projection onto the circle
  let lam : ℂ × ℝ → ℝ := fun z => 1 - z.2 + z.2 * (r / ‖z.1 - c‖)
  let Γ : ℂ × ℝ → ℂ := fun z => c + (lam z : ℂ) * (z.1 - c)
  have hlam : ∀ z ∈ P ×ˢ Icc (0 : ℝ) 1, lam z ∈ Icc (0 : ℝ) 1 ∧ r ≤ lam z * ‖z.1 - c‖ := by
    rintro ⟨p, t⟩ ⟨hp, ht0, ht1⟩
    have hn := hnorm p hp
    have hnp := hnormpos p hp
    have ha0 : 0 < r / ‖p - c‖ := div_pos hr hnp
    have ha1 : r / ‖p - c‖ ≤ 1 := (div_le_one hnp).2 hn
    simp only [lam]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : 0 ≤ t * (r / ‖p - c‖) := mul_nonneg ht0 ha0.le
      linarith
    · have : t * (r / ‖p - c‖) ≤ t * 1 := mul_le_mul_of_nonneg_left ha1 ht0
      linarith
    · have h1 : (1 - t + t * (r / ‖p - c‖)) * ‖p - c‖ = (1 - t) * ‖p - c‖ + t * r := by
        field_simp
      rw [h1]
      have h2 : (1 - t) * r ≤ (1 - t) * ‖p - c‖ :=
        mul_le_mul_of_nonneg_left hn (by linarith)
      linarith
  have hΓmem : MapsTo Γ (P ×ˢ Icc (0 : ℝ) 1) P := by
    intro z hz
    obtain ⟨hl, hl2⟩ := hlam z hz
    refine ⟨?_, ?_⟩
    · have := hconv.add_smul_sub_mem hcK hz.1.1 hl
      simpa [Γ, Complex.real_smul] using this
    · rw [mem_ball, not_lt, dist_eq_norm]
      simp only [Γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg hl.1]
      exact hl2
  have hΓcont : ContinuousOn Γ (P ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun z : ℂ × ℝ => ‖z.1 - c‖) (P ×ˢ Icc (0 : ℝ) 1) := by fun_prop
    have h2 : ContinuousOn (fun z : ℂ × ℝ => r / ‖z.1 - c‖) (P ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_const.div h1 fun z hz => (hnormpos z.1 hz.1).ne'
    have h3 : ContinuousOn lam (P ×ˢ Icc (0 : ℝ) 1) :=
      (continuousOn_const.sub continuousOn_snd).add (continuousOn_snd.mul h2)
    exact continuousOn_const.add
      ((Complex.continuous_ofReal.comp_continuousOn h3).mul
        (continuousOn_fst.sub continuousOn_const))
  obtain ⟨ψ, hψ, hψeq⟩ := exists_log_of_homotopy hPc (fun z => f (Γ z))
    (hf.comp hΓcont hΓmem) (fun z hz => h0 _ (hΓmem hz))
  have hΓ0 : ∀ p, Γ (p, 0) = p := fun p => by simp [Γ, lam]
  have hΓ1 : ∀ p, Γ (p, 1) = c + ((r / ‖p - c‖ : ℝ) : ℂ) * (p - c) := fun p => by
    simp [Γ, lam]
  -- the function on the circle, read in the angle
  let F : ℝ → ℂ := fun θ => f (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hcircle : ∀ θ : ℝ, c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ P := by
    intro θ
    have hs := circlePoint_mem_sphere c hr.le θ
    refine ⟨hball (sphere_subset_closedBall hs), ?_⟩
    rw [mem_ball, not_lt]
    exact (mem_sphere.1 hs).ge
  have hFcont : ContinuousOn F (Icc (-Real.pi) Real.pi) :=
    hf.comp (by fun_prop) fun θ _ => hcircle θ
  obtain ⟨Λ, hΛ, hFΛ⟩ := hasLogOn_of_isCompact_convex isCompact_Icc (convex_Icc _ _) hFcont
    fun θ _ => h0 _ (hcircle θ)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hFpi : F Real.pi = F (-Real.pi) := by
    simp only [F]
    rw [Complex.exp_pi_mul_I]
    have : ((-Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg_pi_mul_I]
  obtain ⟨d, hd⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (Λ Real.pi) = Complex.exp (Λ (-Real.pi)) by
      rw [← hFΛ _ ⟨by linarith, le_rfl⟩, ← hFΛ _ ⟨le_rfl, by linarith⟩, hFpi])
  refine ⟨d, ?_⟩
  -- the two closed halves
  let A : Set ℂ := P ∩ {p | 0 ≤ (p - c).im}
  let B : Set ℂ := P ∩ {p | (p - c).im ≤ 0}
  have hA : IsClosed A := hPc.isClosed.inter
    (isClosed_le continuous_const (Complex.continuous_im.comp (continuous_id.sub continuous_const)))
  have hB : IsClosed B := hPc.isClosed.inter
    (isClosed_le (Complex.continuous_im.comp (continuous_id.sub continuous_const)) continuous_const)
  let φA : ℂ → ℂ := fun p => Λ (logUpper c p).im + ((-d : ℤ) : ℂ) * logUpper c p
  let φB : ℂ → ℂ := fun p => Λ (logLower c p).im + ((-d : ℤ) : ℂ) * logLower c p
  have hφA : ContinuousOn φA A := by
    have h1 : ContinuousOn (logUpper c) A :=
      (continuousOn_logUpper c).mono fun p hp => ⟨hp.2, hne p hp.1⟩
    refine (hΛ.comp (Complex.continuous_im.comp_continuousOn h1) fun p hp => ?_).add
      (continuousOn_const.mul h1)
    have := im_logUpper_mem (c := c) (p := p) hp.2
    show (logUpper c p).im ∈ Icc (-Real.pi) Real.pi
    exact ⟨by linarith [this.1], this.2⟩
  have hφB : ContinuousOn φB B := by
    have h1 : ContinuousOn (logLower c) B :=
      (continuousOn_logLower c).mono fun p hp => ⟨hp.2, hne p hp.1⟩
    refine (hΛ.comp (Complex.continuous_im.comp_continuousOn h1) fun p hp => ?_).add
      (continuousOn_const.mul h1)
    have := im_logLower_mem (c := c) (p := p) hp.2
    show (logLower c p).im ∈ Icc (-Real.pi) Real.pi
    exact ⟨this.1, by linarith [this.2]⟩
  -- the value of `F` at the angle of `p` is the value of `f` at the radial projection
  have hkey : ∀ p ∈ P, ∀ w : ℂ, Complex.exp w = p - c → w.im ∈ Icc (-Real.pi) Real.pi →
      f (Γ (p, 1)) * (p - c) ^ (-d) = Complex.exp (Λ w.im + ((-d : ℤ) : ℂ) * w) := by
    intro p hp w hw hwim
    rw [Complex.exp_add, ← hFΛ _ hwim, Complex.exp_int_mul, hw]
    simp only [F]
    rw [exp_im_mul_I_of_exp_eq hw, hΓ1]
    congr 2
    have hnp : ((‖p - c‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (hnormpos p hp).ne'
    push_cast
    field_simp
  have hglue : HasLogOn (fun p => f (Γ (p, 1)) * (p - c) ^ (-d)) (A ∪ B) := by
    refine HasLogOn.of_eqOn_inter hA hB hφA hφB ?_ ?_ ?_
    · intro p hp
      refine hkey p hp.1 _ (exp_logUpper (hne p hp.1)) ?_
      have := im_logUpper_mem (c := c) (p := p) hp.2
      exact ⟨by linarith [this.1], this.2⟩
    · intro p hp
      refine hkey p hp.1 _ (exp_logLower (hne p hp.1)) ?_
      have := im_logLower_mem (c := c) (p := p) hp.2
      exact ⟨this.1, by linarith [this.2]⟩
    · rintro p ⟨hpA, hpB⟩
      have him : (p - c).im = 0 := le_antisymm hpB.2 hpA.2
      have hre : (p - c).re ≠ 0 := by
        intro h
        exact sub_ne_zero.2 (hne p hpA.1) (Complex.ext h him)
      simp only [φA, φB]
      rcases lt_or_gt_of_ne hre with hneg | hpos
      · rw [im_logUpper_of_neg him hneg, im_logLower_of_neg him hneg,
          logUpper_eq_logLower_add_of_neg him hneg, hd]
        push_cast
        ring
      · rw [logUpper_eq_logLower_of_pos him hpos]
  have hAB : P ⊆ A ∪ B := by
    intro p hp
    rcases le_total 0 (p - c).im with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  refine ((hglue.mono hAB).mul (hasLogOn_exp hψ.neg)).congr fun p hp => ?_
  have h1 := hψeq p hp
  simp only [hΓ0] at h1
  simp only [Pi.neg_apply]
  rw [h1, Complex.exp_neg]
  have : Complex.exp (ψ p) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- **Uniqueness of the degree.** An integer power `(p - c) ^ d` has a continuous logarithm on
a circle about `c` only if `d = 0`. -/
theorem eq_zero_of_hasLogOn_zpow_sphere {c : ℂ} {r : ℝ} (hr : 0 < r) {d : ℤ}
    (h : HasLogOn (fun p => (p - c) ^ d) (sphere c r)) : d = 0 := by
  obtain ⟨φ, hφ, hφeq⟩ := h
  let γ : ℝ → ℂ := fun θ => c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hγ : ∀ θ, γ θ ∈ sphere c r := circlePoint_mem_sphere c hr.le
  have hγc : Continuous γ := by fun_prop
  have h1 : ContinuousOn (fun θ => φ (γ θ)) (Icc (-Real.pi) Real.pi) :=
    hφ.comp hγc.continuousOn fun θ _ => hγ θ
  have h2 : ContinuousOn (fun θ : ℝ => (d : ℂ) * ((Real.log r : ℂ) + (θ : ℂ) * Complex.I))
      (Icc (-Real.pi) Real.pi) := by fun_prop
  have hexp : ∀ θ ∈ Icc (-Real.pi) Real.pi, Complex.exp (φ (γ θ))
      = Complex.exp ((d : ℂ) * ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) := by
    intro θ _
    rw [← hφeq _ (hγ θ), Complex.exp_int_mul, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log hr]
    simp [γ]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_Icc h1 h2 hexp
    (x₀ := 0) ⟨by linarith, by linarith⟩
  have hγpi : γ Real.pi = γ (-Real.pi) := by
    simp only [γ]
    rw [Complex.exp_pi_mul_I]
    have : ((-Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg_pi_mul_I]
  have e1 := hn Real.pi ⟨by linarith, le_rfl⟩
  have e2 := hn (-Real.pi) ⟨le_rfl, by linarith⟩
  rw [hγpi, e2] at e1
  have e3 : (d : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    have := sub_eq_zero.2 e1.symm
    rw [← this]
    push_cast
    ring
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (d : ℂ) = 0 := by
    rcases mul_eq_zero.1 e3 with h | h
    · exact h
    · exact absurd h h2pi
  exact_mod_cast this

end Annulus

end ContinuousLog
