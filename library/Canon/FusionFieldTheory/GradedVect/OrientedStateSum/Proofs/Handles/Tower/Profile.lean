/-
The profile of the standard handlebody over the slabs through its holes.
-/
import Canon.Lemmas.Surface.StandardFan
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The profile over a slab

Over the slab `|x - cᵢ| ≤ a`, with `a` half the radius of the holes, the profile `P` of the
standard handlebody is non-negative only for `a < |y| ≤ 1`. For fixed `x` it has on the upper
bridge one critical point, a strict maximum with negative second derivative, bounded below
uniformly; off its zero set the profile has no small non-negative critical values.

## Main results

* `FusionFieldTheory.Handles.Tower.profile_lt_of_critical`: critical points are strict maxima.
* `FusionFieldTheory.Handles.Tower.exists_profile_bounds`: **the uniform bounds.**
-/

open Set Filter Surface.StandardModel
open scoped Topology

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ}

/-- Half the width of the slabs, half the radius of the holes. -/
def halfWidth (g : ℕ) : ℝ := radius g / 2

/-- The slabs have positive width. -/
theorem halfWidth_pos (i : Fin g) : 0 < halfWidth g := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  unfold halfWidth radius
  positivity

/-- The radius of the holes is twice the half width. -/
theorem radius_eq : radius g = 2 * halfWidth g := by
  unfold halfWidth
  ring

/-- A hole in terms of its centre and the half width. -/
theorem hole_eq_halfWidth (i : Fin g) (x y : ℝ) :
    hole g i x y = (x - centre g i) ^ 2 + y ^ 2 - (2 * halfWidth g) ^ 2 := by
  rw [← radius_eq]
  rfl

/-- Different slabs are far apart. -/
theorem lt_abs_sub_centre {i j : Fin g} (hij : i ≠ j) {x : ℝ}
    (hx : |x - centre g i| ≤ halfWidth g) : 5 * halfWidth g < |x - centre g j| := by
  have h : 3 * (2 * halfWidth g) < |centre g i - centre g j| := by
    rw [← radius_eq]
    exact three_radius_lt_abs_centre_sub hij
  have := abs_sub_le (centre g i) x (centre g j)
  rw [abs_sub_comm (centre g i) x] at this
  linarith

/-- In a slab the other holes are positive. -/
theorem hole_pos_of_slab {i j : Fin g} (hij : i ≠ j) {x : ℝ}
    (hx : |x - centre g i| ≤ halfWidth g) (y : ℝ) : 0 < hole g j x y := by
  have h := lt_abs_sub_centre hij hx
  have ha := halfWidth_pos i
  rw [hole_eq_halfWidth, ← sq_abs (x - centre g j)]
  nlinarith [sq_nonneg y]

/-- The slabs and the horizontal line `y = 3a` meet inside the disc. -/
theorem disc_pos_of_slab (i : Fin g) {x y : ℝ} (hx : |x - centre g i| ≤ halfWidth g)
    (hy : |y| ≤ 3 * halfWidth g) : 0 < 1 - x ^ 2 - y ^ 2 := by
  have ha := halfWidth_pos i
  have hc : |centre g i| + 6 * halfWidth g ≤ 1 := by
    have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
    have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have h6 : 6 * halfWidth g = 1 / g := by
      unfold halfWidth radius
      field_simp
      norm_num
    have h1 : (2 * (i : ℝ) + 1) / g + 1 / g ≤ 2 := by
      rw [← add_div, div_le_iff₀ hg]
      linarith
    have h2 : 1 / (g : ℝ) ≤ (2 * (i : ℝ) + 1) / g :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]) hg.le
    rw [h6, ← le_sub_iff_add_le, abs_le]
    unfold centre
    constructor <;> linarith
  have h : |x| + |y| < 1 := by
    have h3 : |x| ≤ |x - centre g i| + |centre g i| := by
      have := abs_add_le (x - centre g i) (centre g i)
      rwa [sub_add_cancel] at this
    linarith
  nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y,
    mul_nonneg (abs_nonneg x) (abs_nonneg y)]

/-- In a slab the profile is non-negative only on the two bridges. -/
theorem bridge_of_profile_nonneg {i : Fin g} {x y : ℝ} (hx : |x - centre g i| ≤ halfWidth g)
    (h : 0 ≤ profile g x y) : halfWidth g < |y| ∧ |y| ≤ 1 := by
  obtain ⟨hd, hh⟩ := profile_nonneg_iff.1 h
  have hi := hh i
  rw [hole_eq_halfWidth, ← sq_abs (x - centre g i), ← sq_abs y] at hi
  have ha := halfWidth_pos i
  refine ⟨?_, abs_le_one_iff_mul_self_le_one.2 (by nlinarith)⟩
  nlinarith [abs_nonneg y, abs_nonneg (x - centre g i)]

/-- On the middle line of a bridge the profile is positive. -/
theorem profile_pos_mid (i : Fin g) {x : ℝ} (hx : |x - centre g i| ≤ halfWidth g) :
    0 < profile g x (3 * halfWidth g) := by
  have ha := halfWidth_pos i
  rw [profile_eq]
  refine mul_pos (disc_pos_of_slab i hx (abs_of_nonneg (by linarith : 0 ≤ 3 * halfWidth g)).le)
    (Finset.prod_pos fun j _ => ?_)
  by_cases h : i = j
  · subst h
    rw [hole_eq_halfWidth]
    nlinarith [sq_nonneg (x - centre g i)]
  · exact hole_pos_of_slab h hx _

/-- The profile is even in `y`. -/
theorem profile_neg (g : ℕ) (x y : ℝ) : profile g x (-y) = profile g x y := by
  simp [profile]

/-- The logarithmic derivative of the profile in `y²`. -/
def logSlope (g : ℕ) (x y : ℝ) : ℝ :=
  -(1 - x ^ 2 - y ^ 2)⁻¹ + ∑ j, (hole g j x y)⁻¹

/-- The derivative of a hole in `y`. -/
theorem hasDerivAt_hole (j : Fin g) (x y : ℝ) : HasDerivAt (hole g j x) (2 * y) y :=
  (((hasDerivAt_pow 2 y).const_add ((x - centre g j) ^ 2)).sub_const
    ((1 / (3 * (g : ℝ))) ^ 2)).congr_deriv (by norm_num)

/-- The derivative of the profile in `y` where its factors do not vanish. -/
theorem hasDerivAt_profile_snd {x y : ℝ} (hA : 1 - x ^ 2 - y ^ 2 ≠ 0)
    (hh : ∀ j, hole g j x y ≠ 0) :
    HasDerivAt (profile g x) (2 * y * (profile g x y * logSlope g x y)) y := by
  have hA' : HasDerivAt (fun s => 1 - x ^ 2 - s ^ 2) (-(2 * y)) y := by
    simpa using ((hasDerivAt_id y).pow 2).const_sub (1 - x ^ 2)
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin g)),
      HasDerivAt (fun s => hole g j x s) (2 * y) y := fun j _ => hasDerivAt_hole j x y
  refine (hA'.mul (HasDerivAt.fun_finsetProd hj)).congr_deriv ?_
  have hsum : ∑ j, (∏ l ∈ Finset.univ.erase j, hole g l x y) • (2 * y) =
      2 * y * ((∏ l, hole g l x y) * ∑ j, (hole g j x y)⁻¹) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_prod_erase _ (fun l => hole g l x y) hj, smul_eq_mul]
    field_simp [hh j]
  rw [hsum, profile_eq, logSlope]
  field_simp

/-- At a point of an upper or lower bridge all factors are positive. -/
theorem factors_pos {i : Fin g} {x y : ℝ} (hx : |x - centre g i| ≤ halfWidth g)
    (h : 0 < profile g x y) : 0 < 1 - x ^ 2 - y ^ 2 ∧ ∀ j, 0 < hole g j x y := by
  obtain ⟨hd, hh⟩ := profile_nonneg_iff.1 h.le
  rw [profile_eq] at h
  refine ⟨hd.lt_of_ne fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h, fun j => ?_⟩
  by_cases hij : i = j
  · subst hij
    refine (hh i).lt_of_ne fun h0 => ?_
    rw [Finset.prod_eq_zero (f := fun l => hole g l x y) (Finset.mem_univ i) h0.symm,
      mul_zero] at h
    exact lt_irrefl _ h
  · exact hole_pos_of_slab hij hx y

/-- **Critical points on a bridge are strict maxima.** -/
theorem profile_lt_of_critical {i : Fin g} {x y y' : ℝ} (hx : |x - centre g i| ≤ halfWidth g)
    (h : 0 < profile g x y) (hd : HasDerivAt (profile g x) 0 y) (hne : y' ^ 2 ≠ y ^ 2) :
    profile g x y' < profile g x y := by
  obtain ⟨hA, hh⟩ := factors_pos hx h
  have hs : logSlope g x y = 0 := by
    have hy : halfWidth g < |y| := (bridge_of_profile_nonneg hx h.le).1
    have hy0 : y ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hy
      linarith [halfWidth_pos i]
    have e := (hasDerivAt_profile_snd hA.ne' fun j => (hh j).ne').unique hd
    simpa [hy0, h.ne'] using e
  by_cases hP : 0 ≤ profile g x y'
  swap
  · linarith
  obtain ⟨hA', hh'⟩ := profile_nonneg_iff.1 hP
  let d := y' ^ 2 - y ^ 2
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have e1 : (1 - x ^ 2 - y' ^ 2) / (1 - x ^ 2 - y ^ 2) < Real.exp (-(d / (1 - x ^ 2 - y ^ 2))) := by
    refine lt_of_eq_of_lt ?_ (Real.add_one_lt_exp (neg_ne_zero.2 (div_ne_zero hd0 hA.ne')))
    simp only [d]
    field_simp
    ring
  have e2 : ∀ j, hole g j x y' / hole g j x y ≤ Real.exp (d / hole g j x y) := fun j => by
    refine le_of_eq_of_le ?_ (Real.add_one_le_exp _)
    rw [div_add_one (hh j).ne', div_left_inj' (hh j).ne']
    simp only [d, hole]
    ring
  have hE : (1 - x ^ 2 - y' ^ 2) / (1 - x ^ 2 - y ^ 2) * ∏ j, hole g j x y' / hole g j x y < 1 := by
    refine (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos e1
      (Finset.prod_le_prod (fun j _ => div_nonneg (hh' j) (hh j).le) fun j _ => e2 j)
      (div_nonneg hA' hA.le) (Finset.prod_pos fun j _ => Real.exp_pos _)).trans_le ?_
    rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_one_iff]
    refine le_of_eq ?_
    have : d * logSlope g x y = 0 := by rw [hs, mul_zero]
    rw [logSlope, mul_add, Finset.mul_sum] at this
    simpa [div_eq_mul_inv] using this
  rw [Finset.prod_div_distrib, div_mul_div_comm, ← profile_eq, ← profile_eq,
    div_lt_one h] at hE
  exact hE

/-- At a critical point on a bridge the second derivative is negative. -/
theorem deriv_deriv_profile_neg {i : Fin g} {x y : ℝ} (hx : |x - centre g i| ≤ halfWidth g)
    (h : 0 < profile g x y) (hd : HasDerivAt (profile g x) 0 y) :
    deriv (deriv (profile g x)) y < 0 := by
  obtain ⟨hA, hh⟩ := factors_pos hx h
  have hy : halfWidth g < |y| := (bridge_of_profile_nonneg hx h.le).1
  have hy0 : y ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hy
    linarith [halfWidth_pos i]
  have hs : logSlope g x y = 0 := by
    have e := (hasDerivAt_profile_snd hA.ne' fun j => (hh j).ne').unique hd
    simpa [hy0, h.ne'] using e
  have hev : deriv (profile g x) =ᶠ[𝓝 y] fun s => 2 * s * (profile g x s * logSlope g x s) := by
    have hp : ∀ᶠ s in 𝓝 y, 0 < profile g x s :=
      continuousAt_const.eventually_lt hd.continuousAt h
    filter_upwards [hp] with s hs
    obtain ⟨hA', hh'⟩ := factors_pos hx hs
    exact (hasDerivAt_profile_snd hA'.ne' fun j => (hh' j).ne').deriv
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s => -(1 - x ^ 2 - s ^ 2)⁻¹)
      (-(2 * y / (1 - x ^ 2 - y ^ 2) ^ 2)) y := by
    have h' : HasDerivAt (fun s => 1 - x ^ 2 - s ^ 2) (-(2 * y)) y := by
      simpa using ((hasDerivAt_id y).pow 2).const_sub (1 - x ^ 2)
    refine ((h'.inv hA.ne').neg).congr_deriv ?_
    ring
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin g)),
      HasDerivAt (fun s => (hole g j x s)⁻¹) (-(2 * y) / hole g j x y ^ 2) y := fun j _ => by
    exact (hasDerivAt_hole j x y).inv (hh j).ne'
  have hL : HasDerivAt (logSlope g x)
      (-(2 * y / (1 - x ^ 2 - y ^ 2) ^ 2) + ∑ j, -(2 * y) / hole g j x y ^ 2) y :=
    h1.add (HasDerivAt.fun_sum h2)
  have hfull := ((hasDerivAt_id y).const_mul (2 : ℝ)).mul (hd.mul hL)
  refine lt_of_eq_of_lt hfull.deriv ?_
  simp only [Pi.mul_apply, id, hs, mul_zero, zero_add, mul_one]
  have hpos : 0 < 1 / (1 - x ^ 2 - y ^ 2) ^ 2 + ∑ j, 1 / hole g j x y ^ 2 :=
    add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
  have e : 2 * y * (profile g x y * (-(2 * y / (1 - x ^ 2 - y ^ 2) ^ 2) +
      ∑ j, -(2 * y) / hole g j x y ^ 2)) = -(4 * y ^ 2 * profile g x y *
        (1 / (1 - x ^ 2 - y ^ 2) ^ 2 + ∑ j, 1 / hole g j x y ^ 2)) := by
    simp only [mul_add, div_eq_mul_inv, one_mul, ← Finset.mul_sum]
    ring
  rw [e]
  have : 0 < 4 * y ^ 2 := by positivity
  exact neg_neg_of_pos (mul_pos (mul_pos this h) hpos)

/-- The profile as a function on the plane. -/
abbrev planeProfile (g : ℕ) : ℝ × ℝ → ℝ := fun p => profile g p.1 p.2

/-- The profile is smooth. -/
theorem contDiff_planeProfile {n : WithTop ℕ∞} : ContDiff ℝ n (planeProfile g) := by
  unfold planeProfile profile
  fun_prop

/-- The derivative of the profile along a line. -/
theorem hasDerivAt_planeProfile (g : ℕ) (x y u v : ℝ) :
    HasDerivAt (fun t => profile g (x + t * u) (y + t * v))
      (fderiv ℝ (planeProfile g) (x, y) (u, v)) 0 :=
  (((contDiff_planeProfile (n := 1)).differentiable one_ne_zero
    (x, y)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (f := fun t => (x + t * u, y + t * v))
    (by simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const u).const_add x).prodMk
      (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add y))) (by simp) :)

/-- **The uniform bounds.** The upper bridges have maxima at least `μ`, the derivative in `x` is
bounded by `K` there, the profile by `M`, and small non-negative values are regular. -/
theorem exists_profile_bounds (g : ℕ) :
    ∃ μ K M ε : ℝ, 0 < μ ∧ 0 < K ∧ 0 < M ∧ 0 < ε ∧
      (∀ (i : Fin g) x, |x - centre g i| ≤ halfWidth g → μ ≤ profile g x (3 * halfWidth g)) ∧
      (∀ x y, |x| ≤ 1 → |y| ≤ 1 → |fderiv ℝ (planeProfile g) (x, y) (1, 0)| ≤ K) ∧
      (∀ x y, profile g x y ≤ M ∨ profile g x y < 0) ∧
      ∀ x y, profile g x y ∈ Icc 0 ε → fderiv ℝ (planeProfile g) (x, y) ≠ 0 := by
  have hc : Continuous (planeProfile g) := (contDiff_planeProfile (n := 1)).continuous
  have hc' : Continuous (fderiv ℝ (planeProfile g)) :=
    (contDiff_planeProfile (n := 1)).continuous_fderiv one_ne_zero
  have hbox : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ x y, 0 ≤ profile g x y → (x, y) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      fun x y h => by
    have hd := (profile_nonneg_iff.1 h).1
    exact ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg y])),
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x]))⟩
  -- the middle lines
  have hμ : ∀ i : Fin g, ∃ μ > (0 : ℝ), ∀ x, |x - centre g i| ≤ halfWidth g →
      μ ≤ profile g x (3 * halfWidth g) := fun i => by
    obtain ⟨μ, hμ, h⟩ := (isCompact_Icc (a := centre g i - halfWidth g)
      (b := centre g i + halfWidth g)).exists_forall_le' (a := (0 : ℝ))
      (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun x hx => profile_pos_mid i (show |x - centre g i| ≤ halfWidth g from
        abs_sub_le_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    exact ⟨μ, hμ, fun x hx => h x ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩⟩
  choose μ hμ hμle using hμ
  -- the bounds
  obtain ⟨K, hK⟩ := hbox.exists_bound_of_continuousOn
    (hc'.clm_apply continuous_const).continuousOn (f := fun p => fderiv ℝ (planeProfile g) p (1, 0))
  obtain ⟨M, hM⟩ := hbox.exists_bound_of_continuousOn hc.continuousOn
  -- critical values
  let Z := (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ (fderiv ℝ (planeProfile g) ⁻¹' {0}) ∩
    (planeProfile g ⁻¹' Ici 0)
  have hZ : IsCompact Z :=
    (hbox.inter_right (isClosed_singleton.preimage hc')).inter_right (isClosed_Ici.preimage hc)
  obtain ⟨ε, hε, hεle⟩ := hZ.exists_forall_le' (a := (0 : ℝ)) hc.continuousOn fun p hp => by
    refine lt_of_le_of_ne (mem_Ici.1 hp.2) fun h0 => ?_
    obtain ⟨a, b, c, D, hD, hder⟩ : ∃ a b c D : ℝ, D ≠ 0 ∧
        HasDerivAt (fun t : ℝ => ((0 : ℝ) + t * c) ^ 2 - profile g (p.1 + t * a) (p.2 + t * b))
          D 0 := exists_hasDerivAt_sq_sub_profile_ne_zero (by simpa using h0)
    have hz : HasDerivAt (fun t : ℝ => ((0 : ℝ) + t * c) ^ 2) 0 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (0 : ℝ)).pow 2).congr_deriv ?_
      simp
    refine hD ?_
    rw [hder.unique (hz.sub (hasDerivAt_planeProfile g p.1 p.2 a b)), hp.1.2]
    simp
  obtain ⟨m, hm, hmle⟩ : ∃ m > (0 : ℝ), ∀ i, m ≤ μ i := by
    by_cases h : Nonempty (Fin g)
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty μ, (Finset.lt_inf'_iff _).2 fun i _ => hμ i,
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ h⟩
  refine ⟨m, |K| + 1, |M| + 1, ε / 2, hm, by positivity, by positivity, by positivity,
    fun i x hx => (hmle i).trans (hμle i x hx), fun x y hx hy => ?_, fun x y => ?_,
    fun x y h h0 => ?_⟩
  · exact (hK (x, y) ⟨abs_le.1 hx, abs_le.1 hy⟩).trans (by linarith [le_abs_self K])
  · by_cases h : 0 ≤ profile g x y
    · exact Or.inl ((le_abs_self _).trans ((hM (x, y) (hmem x y h)).trans
        (by linarith [le_abs_self M])))
    · exact Or.inr (not_le.1 h)
  · have : ε ≤ profile g x y := hεle (x, y) ⟨⟨hmem x y h.1, h0⟩, h.1⟩
    linarith [h.2]

end FusionFieldTheory.Handles.Tower
