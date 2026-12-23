/-
Diffeomorphisms of the disc given in polar coordinates around the centre.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.FlatDisc
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Maps of the disc in polar coordinates

A smooth bijection of the half plane of radii and angles which moves only radii away from `0` and
angles near those of one half-disc, and which keeps the radius `1`, is read in polar coordinates
around the centre as a diffeomorphism of the disc.

## Main definitions

* `DefectTQFT.FRS.capPolar b ρ φ`: the point of radius `ρ` and angle `φ`.

## Main results

* `DefectTQFT.FRS.exists_diffeomorph_capPolar`: the diffeomorphism.
-/

open Set Filter
open scoped ContDiff Manifold Real

noncomputable section

namespace DefectTQFT.FRS

open FlatDisc

/-- The point of radius `ρ` and angle `φ`, the angle from `(1, 0)` towards the pole of side `b`. -/
def capPolar (b : Bool) (ρ φ : ℝ) : ℝ × ℝ := (ρ * Real.cos φ, side b * (ρ * Real.sin φ))

/-- The square of a side is `1`. -/
private theorem side_mul_side (b : Bool) : side b * side b = 1 := by
  cases b <;> simp [side]

/-- The height of a polar point over the line of the diameter, towards the pole. -/
theorem side_mul_capPolar_snd (b : Bool) (ρ φ : ℝ) :
    side b * (capPolar b ρ φ).2 = ρ * Real.sin φ := by
  show side b * (side b * _) = _
  rw [← mul_assoc, side_mul_side, one_mul]

/-- The square of the distance of a polar point from the centre. -/
theorem capPolar_sq (b : Bool) (ρ φ : ℝ) :
    (capPolar b ρ φ).1 ^ 2 + (capPolar b ρ φ).2 ^ 2 = ρ ^ 2 := by
  show (ρ * Real.cos φ) ^ 2 + (side b * (ρ * Real.sin φ)) ^ 2 = ρ ^ 2
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq φ + ρ ^ 2 * Real.sin φ ^ 2 * side_mul_side b

/-- A polar point is in the disc when its radius is at most `1`. -/
theorem capPolar_mem_disc (b : Bool) {ρ : ℝ} (φ : ℝ) (h : ρ ∈ Icc (0 : ℝ) 1) :
    capPolar b ρ φ ∈ disc := by
  show (ρ * Real.cos φ) ^ 2 + (side b * (ρ * Real.sin φ)) ^ 2 ≤ 1
  have hs := side_mul_side b
  have hρ : ρ ^ 2 ≤ 1 := pow_le_one₀ h.1 h.2
  linear_combination hρ + ρ ^ 2 * Real.sin_sq_add_cos_sq φ + ρ ^ 2 * Real.sin φ ^ 2 * hs

/-- The sine of an angle close to those of the half turn is not much below `0`. -/
private theorem neg_lt_sin {η φ : ℝ} (hη : 0 < η) (h : φ ∈ Ioo (-η) (π + η)) : -η < Real.sin φ := by
  rcases le_total φ 0 with h0 | h0
  · have h' := (abs_le.1 ((Real.abs_sin_le_abs (x := φ)).trans_eq (abs_of_nonpos h0))).1
    linarith [h.1]
  rcases le_total φ π with hπ | hπ
  · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ]
  · have h' : |Real.sin φ| ≤ φ - π := by
      have h2 := (Real.abs_sin_le_abs (x := φ - π)).trans_eq (abs_of_nonneg (sub_nonneg.2 hπ))
      rwa [Real.sin_sub_pi, abs_neg] at h2
    linarith [(abs_le.1 h').1, h.2]

/-- A point of the plane as a complex number whose argument is its angle less a quarter turn. -/
def capVec (b : Bool) (p : ℝ × ℝ) : ℂ := ⟨side b * p.2, -p.1⟩

/-- The radius and the angle, in `(-π/2, 3π/2]`, of a point of the plane. -/
def capCoords (b : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (‖capVec b p‖, Complex.arg (capVec b p) + π / 2)

theorem contDiff_capVec (b : Bool) : ContDiff ℝ ∞ (capVec b) := by
  have h : capVec b = Complex.equivRealProdCLM.symm ∘ fun p => (side b * p.2, -p.1) := by
    funext p
    apply Complex.ext <;> simp [capVec]
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)

theorem capVec_capPolar (b : Bool) (ρ φ : ℝ) :
    capVec b (capPolar b ρ φ) = ⟨ρ * Real.sin φ, -(ρ * Real.cos φ)⟩ :=
  Complex.ext (side_mul_capPolar_snd b ρ φ) rfl

/-- Polar points recover their radii and angles. -/
theorem capCoords_capPolar (b : Bool) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioc (-(π / 2)) (3 * π / 2)) : capCoords b (capPolar b ρ φ) = (ρ, φ) := by
  have hv : capVec b (capPolar b ρ φ) =
      (ρ : ℂ) * (Complex.cos ((φ - π / 2 : ℝ) : ℂ) +
        Complex.sin ((φ - π / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [capVec_capPolar, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp [Real.cos_sub_pi_div_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · simp [Real.sin_sub_pi_div_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
  refine Prod.ext ?_ ?_
  · show ‖capVec b (capPolar b ρ φ)‖ = ρ
    rw [hv, norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  · show Complex.arg (capVec b (capPolar b ρ φ)) + π / 2 = φ
    rw [hv, Complex.arg_mul_cos_add_sin_mul_I hρ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩]
    ring

/-- A point is the polar point of its radius and angle. -/
theorem capPolar_capCoords (b : Bool) (p : ℝ × ℝ) :
    capPolar b (capCoords b p).1 (capCoords b p).2 = p := by
  show (‖capVec b p‖ * Real.cos (Complex.arg (capVec b p) + π / 2),
    side b * (‖capVec b p‖ * Real.sin (Complex.arg (capVec b p) + π / 2))) = p
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg, Complex.norm_mul_sin_arg,
    Complex.norm_mul_cos_arg]
  refine Prod.ext (neg_neg _) ?_
  show side b * (side b * p.2) = p.2
  rw [← mul_assoc, side_mul_side, one_mul]

theorem capCoords_snd_mem (b : Bool) (p : ℝ × ℝ) :
    (capCoords b p).2 ∈ Ioc (-(π / 2)) (3 * π / 2) :=
  ⟨by show _ < Complex.arg _ + _; linarith [Complex.neg_pi_lt_arg (capVec b p)],
    by show Complex.arg _ + _ ≤ _; linarith [Complex.arg_le_pi (capVec b p)]⟩

/-- Radius and angle depend smoothly on the point off the half line opposite to the pole. -/
theorem contDiffAt_capCoords (b : Bool) {p : ℝ × ℝ} (h : capVec b p ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (capCoords b) p := by
  have h0 : capVec b p ≠ 0 := Complex.slitPlane_ne_zero h
  have harg : ContDiffAt ℝ ∞ Complex.arg (capVec b p) := by
    have hl : ContDiffAt ℝ ∞ Complex.log (capVec b p) :=
      (Complex.contDiffAt_log h).restrict_scalars ℝ
    exact (Complex.imCLM.contDiff.contDiffAt.comp _ hl).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (Complex.log_im z).symm)
  exact ((contDiffAt_norm ℝ h0).comp p (contDiff_capVec b).contDiffAt).prodMk
    ((harg.comp p (contDiff_capVec b).contDiffAt).add contDiffAt_const)

/-- The map of the plane given by a map of radii and angles. -/
def polarLift (b : Bool) (P : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  capPolar b (P (capCoords b p)).1 (P (capCoords b p)).2

section Lift

variable {b : Bool} {P Q : ℝ × ℝ → ℝ × ℝ} {c η : ℝ}

theorem polarLift_of_fixed (h : ∀ q : ℝ × ℝ, q.1 ≤ c ∨ q.2 ∉ Ioo (-η) (π + η) → P q = q)
    {p : ℝ × ℝ} (hp : (capCoords b p).1 ≤ c ∨ (capCoords b p).2 ∉ Ioo (-η) (π + η)) :
    polarLift b P p = p := by
  rw [polarLift, h _ hp, capPolar_capCoords]

/-- The lift of a map which fixes small radii and the angles away from those of a half-disc is
smooth. -/
theorem contDiff_polarLift (hP : ContDiff ℝ ∞ P) (hc : 0 < c) (hη : η ∈ Ioc (0 : ℝ) (1 / 2))
    (hfix : ∀ q : ℝ × ℝ, q.1 ≤ c ∨ q.2 ∉ Ioo (-η) (π + η) → P q = q) :
    ContDiff ℝ ∞ (polarLift b P) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases h1 : (capCoords b p).1 < c
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (contDiff_capVec b).continuous.norm continuous_const).mem_nhds
      (show p ∈ {q | ‖capVec b q‖ < c} from h1)] with q hq
    exact polarLift_of_fixed hfix (Or.inl (le_of_lt hq))
  by_cases h2 : (capVec b p).re < -‖capVec b p‖ / 2
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have hopen : IsOpen {q | (capVec b q).re < -‖capVec b q‖ / 2} :=
      isOpen_lt (Complex.continuous_re.comp (contDiff_capVec b).continuous)
        ((contDiff_capVec b).continuous.norm.neg.div_const _)
    filter_upwards [hopen.mem_nhds h2] with q hq
    refine polarLift_of_fixed hfix (Or.inr fun hmem => ?_)
    have hs := neg_lt_sin hη.1 hmem
    have hq0 : capVec b q ≠ 0 := fun h0 => by simp [h0] at hq
    have hn : 0 < ‖capVec b q‖ := norm_pos_iff.2 hq0
    rw [show Real.sin (capCoords b q).2 = Real.cos (Complex.arg (capVec b q)) from
      Real.sin_add_pi_div_two _, Complex.cos_arg hq0, lt_div_iff₀ hn] at hs
    have hle : η * ‖capVec b q‖ ≤ 1 / 2 * ‖capVec b q‖ :=
      mul_le_mul_of_nonneg_right hη.2 hn.le
    have hq' : (capVec b q).re < -‖capVec b q‖ / 2 := hq
    linarith
  have hn : 0 < ‖capVec b p‖ := hc.trans_le (not_lt.1 h1)
  have hslit : capVec b p ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    rw [not_or, not_lt, not_ne_iff] at h
    apply h2
    have he : ‖capVec b p‖ = |(capVec b p).re| :=
      ((Complex.abs_re_eq_norm).2 h.2).symm
    rw [abs_of_nonpos h.1] at he
    linarith
  have hc' : ContDiff ℝ ∞ fun q : ℝ × ℝ => capPolar b q.1 q.2 :=
    (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (contDiff_const.mul (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)))
  exact hc'.contDiffAt.comp p (hP.contDiffAt.comp p (contDiffAt_capCoords b hslit))

/-- A bijection which fixes a set keeps its complement. -/
private theorem moved_of_moved (hQP : ∀ q, Q (P q) = q)
    (hfix : ∀ q : ℝ × ℝ, q.1 ≤ c ∨ q.2 ∉ Ioo (-η) (π + η) → P q = q) {q : ℝ × ℝ}
    (hq : ¬ (q.1 ≤ c ∨ q.2 ∉ Ioo (-η) (π + η))) :
    c < (P q).1 ∧ (P q).2 ∈ Ioo (-η) (π + η) := by
  by_contra h
  refine hq ?_
  have h' : (P q).1 ≤ c ∨ (P q).2 ∉ Ioo (-η) (π + η) := by
    rcases not_and_or.1 h with h | h
    · exact Or.inl (not_lt.1 h)
    · exact Or.inr h
  have := (Function.LeftInverse.injective hQP) (hfix _ h')
  rwa [this] at h'

theorem capCoords_polarLift (hc : 0 < c) (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hQP : ∀ q, Q (P q) = q)
    (hfix : ∀ q : ℝ × ℝ, q.1 ≤ c ∨ q.2 ∉ Ioo (-η) (π + η) → P q = q) (p : ℝ × ℝ) :
    capCoords b (polarLift b P p) = P (capCoords b p) := by
  by_cases h : (capCoords b p).1 ≤ c ∨ (capCoords b p).2 ∉ Ioo (-η) (π + η)
  · rw [polarLift_of_fixed hfix h, hfix _ h]
  · obtain ⟨h1, h2⟩ := moved_of_moved hQP hfix h
    have hπ := Real.two_le_pi
    exact capCoords_capPolar b (hc.trans h1)
      ⟨by linarith [h2.1, hη.2], by linarith [h2.2, hη.2]⟩

theorem polarLift_polarLift (hc : 0 < c) (hη : η ∈ Ioc (0 : ℝ) (1 / 2))
    (hQP : ∀ q, Q (P q) = q)
    (hfix : ∀ q : ℝ × ℝ, q.1 ≤ c ∨ q.2 ∉ Ioo (-η) (π + η) → P q = q) (p : ℝ × ℝ) :
    polarLift b Q (polarLift b P p) = p := by
  rw [polarLift, capCoords_polarLift hc hη hQP hfix, hQP, capPolar_capCoords]

theorem mem_disc_iff_norm_capVec (p : ℝ × ℝ) : p ∈ disc ↔ ‖capVec b p‖ ≤ 1 := by
  have h : ‖capVec b p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    show side b * p.2 * (side b * p.2) + -p.1 * -p.1 = _
    linear_combination p.2 ^ 2 * side_mul_side b
  show p.1 ^ 2 + p.2 ^ 2 ≤ 1 ↔ _
  rw [← h]
  exact pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero

/-- **Diffeomorphisms of the disc in polar coordinates.**  Mutually inverse maps of radii and
angles which fix small radii and the angles away from those of the half turn, and keep the radii
at most `1`, give a diffeomorphism of the disc. -/
theorem exists_diffeomorph_capPolar (b : Bool) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hQP : ∀ q, Q (P q) = q) (hPQ : ∀ q, P (Q q) = q) (hc : 0 < c)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2))
    (hfix : ∀ q : ℝ × ℝ, q.1 ≤ c ∨ q.2 ∉ Ioo (-η) (π + η) → P q = q)
    (hone : ∀ q : ℝ × ℝ, (P q).1 ≤ 1 ↔ q.1 ≤ 1) :
    ∃ move : Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier,
      (∀ x, side b * (flatCoord x).2 ≤ -η → move x = x) ∧
      ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ φ ∈ Ioc (-(π / 2)) (3 * π / 2),
        flatCoord (move (flatPt (capPolar b ρ φ))) = capPolar b (P (ρ, φ)).1 (P (ρ, φ)).2 := by
  have hfix' : ∀ q : ℝ × ℝ, q.1 ≤ c ∨ q.2 ∉ Ioo (-η) (π + η) → Q q = q := fun q hq =>
    calc Q q = Q (P q) := by rw [hfix q hq]
      _ = q := hQP q
  have hone' : ∀ q : ℝ × ℝ, (Q q).1 ≤ 1 ↔ q.1 ≤ 1 := fun q => by rw [← hone, hPQ]
  have hmem : ∀ {R : ℝ × ℝ → ℝ × ℝ} {R' : ℝ × ℝ → ℝ × ℝ}, (∀ q, R' (R q) = q) →
      (∀ q : ℝ × ℝ, q.1 ≤ c ∨ q.2 ∉ Ioo (-η) (π + η) → R q = q) →
      (∀ q : ℝ × ℝ, (R q).1 ≤ 1 ↔ q.1 ≤ 1) → ∀ p ∈ disc, polarLift b R p ∈ disc :=
    fun hR hRf hR1 p hp => (mem_disc_iff_norm_capVec (b := b) _).2 (by
      show (capCoords b (polarLift b _ p)).1 ≤ 1
      rw [capCoords_polarLift hc hη hR hRf]
      exact (hR1 _).2 ((mem_disc_iff_norm_capVec (b := b) p).1 hp))
  have hsm : ∀ {R : ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ (polarLift b R) →
      (∀ p ∈ disc, polarLift b R p ∈ disc) →
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x => flatPt (polarLift b R (flatCoord x)) :=
    fun hR hRd => contMDiffOn_flatPt.comp_contMDiff (hR.contMDiff.comp contMDiff_flatCoord)
      fun x => hRd _ (flatCoord_mem x)
  refine ⟨{
    toFun := fun x => flatPt (polarLift b P (flatCoord x))
    invFun := fun x => flatPt (polarLift b Q (flatCoord x))
    left_inv := fun x => by
      show flatPt (polarLift b Q (flatCoord (flatPt (polarLift b P (flatCoord x))))) = x
      rw [flatCoord_flatPt (hmem hQP hfix hone _ (flatCoord_mem x)),
        polarLift_polarLift hc hη hQP hfix, flatPt_flatCoord]
    right_inv := fun x => by
      show flatPt (polarLift b P (flatCoord (flatPt (polarLift b Q (flatCoord x))))) = x
      rw [flatCoord_flatPt (hmem hPQ hfix' hone' _ (flatCoord_mem x)),
        polarLift_polarLift hc hη hPQ hfix', flatPt_flatCoord]
    contMDiff_toFun := hsm (contDiff_polarLift hP hc hη hfix) (hmem hQP hfix hone)
    contMDiff_invFun := hsm (contDiff_polarLift hQ hc hη hfix') (hmem hPQ hfix' hone') },
    fun x hx => ?_, fun ρ hρ φ hφ => ?_⟩
  · show flatPt (polarLift b P (flatCoord x)) = x
    rw [polarLift_of_fixed hfix, flatPt_flatCoord]
    rw [or_iff_not_imp_left]
    intro hρc hmem'
    have hρc : c < (capCoords b (flatCoord x)).1 := not_le.1 hρc
    have hρ1 : (capCoords b (flatCoord x)).1 ≤ 1 :=
      (mem_disc_iff_norm_capVec (b := b) _).1 (flatCoord_mem x)
    rw [← capPolar_capCoords b (flatCoord x), side_mul_capPolar_snd] at hx
    have hs := neg_lt_sin hη.1 hmem'
    have h3 : 0 < (capCoords b (flatCoord x)).1 := hc.trans hρc
    nlinarith [mul_le_mul_of_nonneg_right hρ1 hη.1.le, mul_lt_mul_of_pos_left hs h3]
  · have hd := capPolar_mem_disc b φ ⟨hρ.1.le, hρ.2⟩
    show flatCoord (flatPt (polarLift b P (flatCoord (flatPt (capPolar b ρ φ))))) = _
    rw [flatCoord_flatPt hd, flatCoord_flatPt (hmem hQP hfix hone _ hd), polarLift,
      capCoords_capPolar b hρ.1 hφ]

end Lift

end DefectTQFT.FRS

end
