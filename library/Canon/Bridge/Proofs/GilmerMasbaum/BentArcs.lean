/-
Smooth arcs in a strip for every planar matching.
-/
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest.NestedArcs
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RowBend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Smooth arcs in a strip

Nested caps below a row are bent about a point of the row into a strip: the points left of the
centre go to the lower side and those right of it to the upper side, and the straight parts of the
caps next to the row go to straight parts of lines.  So every planar matching is drawn in a strip
over a given interval by smooth arcs without stationary points that start and end straight.

## Main definitions

* `Canon.Skein.IsArcSystem`: smooth arcs of a matching in a strip.

## Main results

* `Canon.Skein.IsArcSystem.isPlanarTangle`: the arcs are a tangle of the matching without circles.
* `Canon.Skein.exists_isArcSystem`: every matching has such arcs.
-/

noncomputable section

open Set Function Real Sum
open Canon.PlanarMatching (rowMap rowMap_ne rowMap_involutive leftPlace leftBend)
open Canon.Skein.Encircling (capCurve capDepth capHeight)
open scoped ContDiff

namespace Canon.Skein

variable {m n : ℕ}

/-- Smooth arcs of a matching in the strip of the levels `lo` to `hi` over the interval of centre
`c` and half width `w`, one from each end, straight upright up to the time `1/6`, each the reverse
of the arc from its other end, without stationary points, and meeting only so. -/
structure IsArcSystem (x : Fin m → ℝ) (y : Fin n → ℝ) (lo hi c w : ℝ) (D : PlanarMatching m n)
    (γ : Fin m ⊕ Fin n → ℝ → ℝ × ℝ) : Prop where
  /-- The arcs are smooth. -/
  contDiff : ∀ z, ContDiff ℝ ∞ (γ z)
  /-- The arcs have no stationary point. -/
  deriv_ne_zero : ∀ z t, deriv (γ z) t ≠ 0
  /-- An arc starts at its end. -/
  apply_zero : ∀ z, γ z 0 = stripEnd x y lo hi z
  /-- An arc reversed is the arc from its other end. -/
  apply_partner : ∀ z t, γ (D.partner z) t = γ z (1 - t)
  /-- An arc is upright up to the time `1/6`. -/
  upright : ∀ z, ∀ t ≤ (1 / 6 : ℝ), (γ z t).1 = (stripEnd x y lo hi z).1
  /-- The level leaves the side monotonically while the arc is upright. -/
  strict : (∀ i, StrictMonoOn (fun t => (γ (.inl i) t).2) (Iic (1 / 6))) ∧
    ∀ j, StrictAntiOn (fun t => (γ (.inr j) t).2) (Iic (1 / 6))
  /-- The arcs stay over the interval. -/
  abs_fst_lt : ∀ z t, |(γ z t).1 - c| < w
  /-- The arcs are inside the strip between their ends. -/
  mem_strip : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, (γ z t).2 ∈ Ioo lo hi
  /-- The arcs meet only as reverses. -/
  eq_or_eq : ∀ z z' s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → γ z s = γ z' t →
    (z' = z ∧ t = s) ∨ (z' = D.partner z ∧ t = 1 - s)

namespace IsArcSystem

variable {x : Fin m → ℝ} {y : Fin n → ℝ} {lo hi c w : ℝ} {D : PlanarMatching m n}
  {γ : Fin m ⊕ Fin n → ℝ → ℝ × ℝ}

/-- The arcs are a tangle of the matching without circles. -/
theorem isPlanarTangle (h : IsArcSystem x y lo hi c w D γ) (hlh : lo ≤ hi) :
    IsPlanarTangle x y lo hi (⋃ z, γ z '' Icc 0 1) D 0 := by
  have hone : ∀ z, γ z 1 = stripEnd x y lo hi (D.partner z) := fun z => by
    have := h.apply_partner z 0
    rw [sub_zero, h.apply_zero] at this
    exact this.symm
  refine ⟨⟨fun z => γ z '' Icc 0 1, fun i => i.elim0, by simp, fun z => ?_, fun i => i.elim0,
    fun z z' h₁ h₂ => ?_, fun _ i => i.elim0, fun i => i.elim0⟩⟩
  · refine ⟨isCompact_Icc.image (h.contDiff z).continuous,
      (isConnected_Icc zero_le_one).image _ (h.contDiff z).continuous.continuousOn,
      ⟨0, left_mem_Icc.2 zero_le_one, h.apply_zero z⟩, ?_, ?_⟩
    · ext p
      simp only [mem_image, h.apply_partner]
      constructor <;> rintro ⟨t, ht, rfl⟩ <;>
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · rw [h.apply_zero]
        exact ⟨by rcases z with i | j <;> simp [stripEnd, hlh], fun _ => .inl rfl⟩
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · rw [hone]
        exact ⟨by rcases D.partner z with i | j <;> simp [stripEnd, hlh], fun _ => .inr rfl⟩
      obtain ⟨ha, hb⟩ := h.mem_strip z t ⟨h0, h1⟩
      exact ⟨⟨ha.le, hb.le⟩, fun e => absurd e (not_or.2 ⟨ha.ne', hb.ne⟩)⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    rcases h.eq_or_eq z z' s t hs ht e.symm with ⟨e', -⟩ | ⟨e', -⟩
    exacts [h₁ e', h₂ e']

end IsArcSystem

namespace Bent

/-- The part of the depth that counts for the first coordinate: none down to depth one. -/
def depth (b : ℝ) : ℝ := smoothTransition (-b - 1) * -b

/-- The half-angle slope of the direction of a point, measured from the downward direction. -/
def halfSlope (p : ℝ × ℝ) : ℝ := p.1 / (√(p.1 ^ 2 + p.2 ^ 2) - p.2)

/-- The plane bent about the origin into the strip of the levels `lo` to `hi`. -/
def bendPlane (lo hi c w : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c + w * (2 / π) * arctan (log (p.1 ^ 2 + depth p.2 ^ 2) / 2),
    (lo + hi) / 2 + (hi - lo) / 2 * halfSlope p)

/-- The points which are bent: off the origin sideways or deep below it. -/
def domain : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∨ p.2 < -1}

/-- The place on the row of an end at the position `u` of the upper side. -/
def place (c w u : ℝ) : ℝ := exp (tan (π / 2 * ((u - c) / w)))

/-- The row whose caps are bent to arcs with the ends `x` and `y`. -/
def row (c w : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) (r : Fin (m + n)) : ℝ :=
  Sum.elim (fun i => -place c w (x i)) (fun j => place c w (y j)) ((leftPlace m n).symm r)

lemma depth_of_ge {b : ℝ} (h : -1 ≤ b) : depth b = 0 := by
  rw [depth, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma depth_pos {b : ℝ} (h : b < -1) : 0 < depth b :=
  mul_pos (smoothTransition.pos_of_pos (by linarith)) (by linarith)

lemma depth_lt_depth {b b' : ℝ} (h : b' < b) (hb : b' < -1) : depth b < depth b' := by
  rcases le_or_gt (-1) b with h1 | h1
  · rw [depth_of_ge h1]; exact depth_pos hb
  · exact mul_lt_mul' (smoothTransition.monotone (by linarith)) (by linarith) (by linarith)
      (smoothTransition.pos_of_pos (by linarith))

lemma sq_add_pos {p : ℝ × ℝ} (hp : p ∈ domain) : 0 < p.1 ^ 2 + depth p.2 ^ 2 := by
  rcases hp with h | h
  · have := mul_self_pos.2 h
    nlinarith [sq_nonneg (depth p.2)]
  · nlinarith [depth_pos h, sq_nonneg p.1]

lemma denom_pos {p : ℝ × ℝ} (hp : p ∈ domain) :
    0 < √(p.1 ^ 2 + p.2 ^ 2) - p.2 ∧ 0 < p.1 ^ 2 + p.2 ^ 2 := by
  rcases hp with h | h
  · have h2 := mul_self_pos.2 h
    refine ⟨sub_pos.2 ?_, by nlinarith [sq_nonneg p.2]⟩
    refine (le_abs_self _).trans_lt ?_
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  · exact ⟨by linarith [sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2)], by nlinarith [sq_nonneg p.1]⟩

lemma contDiff_depth : ContDiff ℝ ∞ depth := by
  unfold depth
  exact (smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)

lemma contDiffAt_bend (lo hi c w : ℝ) {p : ℝ × ℝ} (hp : p ∈ domain) :
    ContDiffAt ℝ ∞ (bendPlane lo hi c w) p := by
  obtain ⟨h₁, h₂⟩ := denom_pos hp
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => depth q.2) p :=
    (contDiff_depth.comp contDiff_snd).contDiffAt
  unfold bendPlane halfSlope
  refine ContDiffAt.prodMk (contDiffAt_const.add (contDiffAt_const.mul
    (Real.contDiff_arctan.contDiffAt.comp p
      ((((contDiffAt_fst.pow 2).add (hd.pow 2)).log (sq_add_pos hp).ne').div_const 2))))
    (contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_fst).div
      ((((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt h₂.ne').sub contDiffAt_snd) h₁.ne')))

/-- Directions below the row are those of slopes at most one, with equality on the row. -/
lemma slope_mem {p : ℝ × ℝ} (hp : p ∈ domain) (hb : p.2 ≤ 0) :
    halfSlope p ∈ Icc (-1) 1 ∧ ((halfSlope p = -1 ∨ halfSlope p = 1) → p.2 = 0) := by
  obtain ⟨h₁, h₂⟩ := denom_pos hp
  have hr := sq_sqrt h₂.le
  have hr0 := sqrt_pos.2 h₂
  set r := √(p.1 ^ 2 + p.2 ^ 2)
  have he : halfSlope p * (r - p.2) = p.1 := div_mul_cancel₀ _ h₁.ne'
  have hsq : (1 - halfSlope p ^ 2) * (r - p.2) = 2 * -p.2 := by
    refine mul_right_cancel₀ h₁.ne' ?_
    linear_combination (-(halfSlope p * (r - p.2) + p.1)) * he + hr
  refine ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ?_), ?_⟩
  · have : 0 ≤ 1 - halfSlope p ^ 2 := nonneg_of_mul_nonneg_left (hsq ▸ (by linarith)) h₁
    linarith [sq (halfSlope p)]
  · rintro (e | e) <;> rw [e] at hsq <;> linarith

/-- Along a ray below the row the squared distance which counts grows. -/
lemma sq_add_lt_of_ray {u v : ℝ × ℝ} {k : ℝ} (hu : u ∈ domain) (hu₂ : u.2 ≤ 0) (hk : 1 < k)
    (e₁ : v.1 = k * u.1) (e₂ : v.2 = k * u.2) :
    u.1 ^ 2 + depth u.2 ^ 2 < v.1 ^ 2 + depth v.2 ^ 2 := by
  have hd0 : 0 ≤ depth u.2 := mul_nonneg (smoothTransition.nonneg _) (by linarith)
  have hle : v.2 ≤ u.2 := by
    rw [e₂]
    nlinarith [mul_nonneg (show 0 ≤ k - 1 by linarith) (show 0 ≤ -u.2 by linarith)]
  by_cases h0 : u.1 = 0
  · have hb : u.2 < -1 := hu.resolve_left (not_not.2 h0)
    have hlt : v.2 < u.2 := by
      rw [e₂]
      nlinarith [mul_pos (show 0 < k - 1 by linarith) (show 0 < -u.2 by linarith)]
    rw [e₁, h0, mul_zero]
    linarith [pow_lt_pow_left₀ (depth_lt_depth hlt (by linarith)) hd0 two_ne_zero]
  · have hd : depth u.2 ≤ depth v.2 :=
      mul_le_mul (smoothTransition.monotone (by linarith)) (by linarith) (by linarith)
        (smoothTransition.nonneg _)
    have hlt : u.1 ^ 2 < v.1 ^ 2 := by
      rw [e₁, mul_pow]
      exact lt_mul_of_one_lt_left (by positivity) (one_lt_pow₀ hk two_ne_zero)
    linarith [pow_le_pow_left₀ hd0 hd 2]

/-- The bending is injective below the row. -/
lemma eq_of_bend_eq {lo hi c w : ℝ} (hlh : lo < hi) (hw : 0 < w) {p q : ℝ × ℝ} (hp : p ∈ domain)
    (hq : q ∈ domain) (hp₂ : p.2 ≤ 0) (h : bendPlane lo hi c w p = bendPlane lo hi c w q) : p = q := by
  obtain ⟨h₁, h₁'⟩ := denom_pos hp
  obtain ⟨h₂, h₂'⟩ := denom_pos hq
  have hpi : w * (2 / π) ≠ 0 := by positivity
  simp only [bendPlane, Prod.mk.injEq, add_right_inj, mul_right_inj' hpi, arctan_inj,
    div_left_inj' (two_ne_zero (α := ℝ)), mul_right_inj' (show (hi - lo) / 2 ≠ 0 by linarith)] at h
  obtain ⟨hR, hL⟩ := h
  have hR' := log_injOn_pos (sq_add_pos hp) (sq_add_pos hq) hR
  -- the points lie on one ray
  set r := √(p.1 ^ 2 + p.2 ^ 2)
  set r' := √(q.1 ^ 2 + q.2 ^ 2)
  have hr : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := sq_sqrt h₁'.le
  have hr' : r' ^ 2 = q.1 ^ 2 + q.2 ^ 2 := sq_sqrt h₂'.le
  set l := (r' - q.2) / (r - p.2)
  have hl : 0 < l := div_pos h₂ h₁
  have ha : q.1 = l * p.1 := by
    have e : p.1 / (r - p.2) = q.1 / (r' - q.2) := hL
    rw [show l * p.1 = (r' - q.2) * (p.1 / (r - p.2)) by simp only [l]; ring, e,
      mul_div_cancel₀ _ h₂.ne']
  have hrb : r' - q.2 = l * (r - p.2) := (div_mul_cancel₀ _ h₁.ne').symm
  have hb : q.2 = l * p.2 := by
    have key : (r' + q.2) * (r' - q.2) = l ^ 2 * ((r + p.2) * (r - p.2)) := by
      linear_combination hr' + q.1 * ha + (l * p.1) * ha - l ^ 2 * hr
    rw [hrb] at key
    have : r' + q.2 = l * (r + p.2) := by
      refine mul_right_cancel₀ (mul_pos hl h₁).ne' ?_
      linear_combination key
    linarith
  -- and have one distance
  have hl1 : l = 1 := by
    rcases lt_trichotomy l 1 with hl' | hl' | hl'
    · have hl2 : 1 < l⁻¹ := by rwa [one_lt_inv₀ hl]
      refine absurd hR'.symm (sq_add_lt_of_ray hq ?_ hl2 ?_ ?_).ne
      · rw [hb]; nlinarith
      · rw [ha, inv_mul_cancel_left₀ hl.ne']
      · rw [hb, inv_mul_cancel_left₀ hl.ne']
    · exact hl'
    · exact absurd hR' (sq_add_lt_of_ray hp hp₂ hl' ha hb).ne
  exact Prod.ext (by rw [ha, hl1, one_mul]) (by rw [hb, hl1, one_mul])

/-- A curve through the bent points is stationary only where it was. -/
lemma deriv_bend_comp_ne_zero {lo hi c w : ℝ} (hlh : lo < hi) (hw : 0 < w) {f : ℝ → ℝ × ℝ}
    {t : ℝ} (hf : DifferentiableAt ℝ f t) (hp : f t ∈ domain) (hne : deriv f t ≠ 0) :
    deriv (fun s => bendPlane lo hi c w (f s)) t ≠ 0 := by
  intro h
  have hbd : DifferentiableAt ℝ (fun s => bendPlane lo hi c w (f s)) t :=
    ((contDiffAt_bend lo hi c w hp).differentiableAt (by simp)).comp t hf
  have hzero : HasDerivAt (fun s => bendPlane lo hi c w (f s)) 0 t := h ▸ hbd.hasDerivAt
  have ha : HasDerivAt (fun s => (f s).1) (deriv f t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
  have hb : HasDerivAt (fun s => (f s).2) (deriv f t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
  obtain ⟨h₁, h₂⟩ := denom_pos hp
  set a := (f t).1 with ea
  set b := (f t).2 with eb
  set a' := (deriv f t).1 with ea'
  set b' := (deriv f t).2 with eb'
  set r := √(a ^ 2 + b ^ 2)
  have hr : r ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt h₂.le
  have hr0 : 0 < r := sqrt_pos.2 h₂
  set χ := depth b
  set χ' := -(deriv smoothTransition (-b - 1) * -b + smoothTransition (-b - 1))
  have hχ : HasDerivAt depth χ' b := by
    refine (((((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp b
      (((hasDerivAt_id b).fun_neg).sub_const 1))).fun_mul (hasDerivAt_id b).fun_neg).congr_deriv ?_
    simp only [comp_apply, id_eq, χ']
    ring
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hzero
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hzero
  have hR := ((hasDerivAt_arctan _).comp t ((((ha.fun_pow 2).fun_add
    ((hχ.comp t hb).fun_pow 2)).log (by simpa using (sq_add_pos hp).ne')).div_const 2)).const_mul (w * (2 / π))
      |>.const_add c
  have hS := ((ha.fun_div (((((ha.fun_pow 2).fun_add (hb.fun_pow 2))).sqrt h₂.ne').fun_sub hb)
    h₁.ne').const_mul ((hi - lo) / 2)).const_add ((lo + hi) / 2)
  have e1 := hfst.unique hR
  have e2 := hsnd.unique hS
  simp only [map_zero, ← ea, ← eb, comp_apply] at e1 e2
  have e1' : a * a' + χ * χ' * b' = 0 := by
    have hpos := sq_add_pos hp
    have h0 : (a * a' + χ * χ' * b') / (a ^ 2 + χ ^ 2) = 0 := by
      have hk : w * (2 / π) * (1 / (1 + (log (a ^ 2 + χ ^ 2) / 2) ^ 2)) ≠ 0 := by positivity
      refine (mul_eq_zero.1 (Eq.trans ?_ e1.symm)).resolve_left hk
      simp only [χ]
      field_simp
      ring
    exact (div_eq_zero_iff.1 h0).resolve_right hpos.ne'
  have e2' : a * b' - a' * b = 0 := by
    have hnum : a' * (r - b) - a * (((2 : ℕ) * a ^ (2 - 1) * a' + (2 : ℕ) * b ^ (2 - 1) * b') /
        (2 * r) - b') = (r - b) * (a * b' - a' * b) / r := by
      rw [eq_div_iff hr0.ne']
      field_simp
      push_cast
      linear_combination (2 * a') * hr
    rw [hnum] at e2
    have hk : (hi - lo) / 2 ≠ 0 := by linarith
    rcases mul_eq_zero.1 e2.symm with e | e
    · exact absurd e hk
    · simp only [div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at e
      rcases e with ((e | e) | e) | e
      exacts [absurd e h₁.ne', e, absurd e hr0.ne', absurd e h₁.ne']
  have hsign : 0 ≤ χ * χ' * b := by
    rcases le_or_gt (-1) b with hb1 | hb1
    · simp [χ, depth_of_ge hb1]
    · have h0 : 0 ≤ deriv smoothTransition (-b - 1) * -b + smoothTransition (-b - 1) :=
        add_nonneg (mul_nonneg smoothTransition.monotone.deriv_nonneg (by linarith))
          (smoothTransition.nonneg _)
      nlinarith [mul_nonneg (mul_nonneg (depth_pos hb1).le h0) (show 0 ≤ -b by linarith)]
  have hdet : 0 < a ^ 2 + χ * χ' * b := by
    rcases hp with ha0 | hb1
    · nlinarith [mul_self_pos.2 ha0]
    · have h0 : 0 < deriv smoothTransition (-b - 1) * -b + smoothTransition (-b - 1) :=
        add_pos_of_nonneg_of_pos
          (mul_nonneg smoothTransition.monotone.deriv_nonneg (by linarith))
          (smoothTransition.pos_of_pos (by linarith))
      nlinarith [mul_pos (mul_pos (depth_pos hb1) h0) (show 0 < -b by linarith)]
  refine hne (Prod.ext ?_ ?_)
  · exact (mul_eq_zero.1 (show (a ^ 2 + χ * χ' * b) * a' = 0 by
      linear_combination a * e1' - χ * χ' * e2')).resolve_left hdet.ne'
  · exact (mul_eq_zero.1 (show (a ^ 2 + χ * χ' * b) * b' = 0 by
      linear_combination b * e1' + a * e2')).resolve_left hdet.ne'

lemma place_pos (c w u : ℝ) : 0 < place c w u := exp_pos _

/-- The bending puts a point of the row above its position. -/
lemma bend_place {lo hi c w u σ b : ℝ} (hu : |u - c| < w) (hσ : |σ| = 1) (hb : -1 ≤ b) :
    (bendPlane lo hi c w (σ * place c w u, b)).1 = u ∧
      (bendPlane lo hi c w (σ * place c w u, 0)).2 = (lo + hi) / 2 + (hi - lo) / 2 * σ := by
  have hw : 0 < w := (abs_nonneg _).trans_lt hu
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hP := place_pos c w u
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  have hv : π / 2 * ((u - c) / w) ∈ Ioo (-(π / 2)) (π / 2) := by
    have k1 : -1 < (u - c) / w := by rw [lt_div_iff₀ hw]; linarith
    have k2 : (u - c) / w < 1 := by rw [div_lt_one hw]; linarith
    constructor <;> nlinarith [pi_pos]
  constructor
  · simp only [bendPlane, depth_of_ge hb, mul_pow, hσ2, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, log_pow, Nat.cast_ofNat, place, log_exp,
      mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)), arctan_tan hv.1 hv.2]
    field_simp
    ring
  · simp only [bendPlane, halfSlope, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      sub_zero, sqrt_sq_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hP]
    rw [mul_div_assoc, div_self hP.ne', mul_one]

/-- The row grows. -/
lemma strictMono_row {c w : ℝ} {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) (hxc : ∀ i, |x i - c| < w) (hyc : ∀ j, |y j - c| < w) :
    StrictMono (row c w x y) := by
  have hmono : ∀ {u v}, |u - c| < w → |v - c| < w → u < v → place c w u < place c w v := by
    intro u v hu hv huv
    have hw : 0 < w := (abs_nonneg _).trans_lt hu
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    obtain ⟨h3, h4⟩ := abs_lt.1 hv
    have k1 : -1 < (u - c) / w := by rw [lt_div_iff₀ hw]; linarith
    have k2 : (v - c) / w < 1 := by rw [div_lt_one hw]; linarith
    have k3 : (u - c) / w < (v - c) / w := by gcongr
    exact exp_lt_exp.2 (tan_lt_tan_of_lt_of_lt_pi_div_two (by nlinarith [pi_pos])
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))
  intro r r' h
  obtain ⟨z, rfl⟩ := (leftPlace m n).surjective r
  obtain ⟨z', rfl⟩ := (leftPlace m n).surjective r'
  rw [Fin.lt_def] at h
  simp only [row, Equiv.symm_apply_apply]
  rcases z with i | j <;> rcases z' with i' | j' <;>
    simp only [PlanarMatching.leftPlace_inl, PlanarMatching.leftPlace_inr] at h
  · exact neg_lt_neg (hmono (hxc _) (hxc _) (hx (Fin.lt_def.2 (by omega))))
  · exact (neg_lt_zero.2 (place_pos c w _)).trans (place_pos c w _)
  · omega
  · exact hmono (hyc _) (hyc _) (hy (Fin.lt_def.2 (by omega)))

/-- A cap below a row off the origin stays among the points which are bent. -/
lemma capCurve_mem_domain {N : ℕ} {z : Fin N → ℝ} (hz : ∀ r, z r ≠ 0) (i j : Fin N) (t : ℝ) :
    capCurve z (-1) i j t ∈ domain := by
  rcases le_or_gt t (4 / 9) with h | h
  · exact .inl (by simp [capCurve, (Encircling.capTurn_spec t).2.1 h, hz])
  rcases le_or_gt (5 / 9) t with h' | h'
  · exact .inl (by simp [capCurve, (Encircling.capTurn_spec t).2.2.1 h', hz])
  · refine .inr ?_
    have := (Encircling.capHeight_mem_band (capDepth i j) h.le h'.le).1
    have hd : 0 ≤ capDepth i j := by unfold capDepth; positivity
    simp only [capCurve]
    linarith

end Bent

open Bent in
/-- **Smooth arcs for every matching.** -/
theorem exists_isArcSystem {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {lo hi c w : ℝ} (hlh : lo < hi) (hw : 0 < w) (hxc : ∀ i, |x i - c| < w)
    (hyc : ∀ j, |y j - c| < w) (D : PlanarMatching m n) :
    ∃ γ, IsArcSystem x y lo hi c w D γ := by
  set z := row c w x y
  have hz : StrictMono z := strictMono_row hx hy hxc hyc
  have hz0 : ∀ r, z r ≠ 0 := fun r => by
    obtain ⟨v, rfl⟩ := (leftPlace m n).surjective r
    rcases v with i | j <;> simp [z, row, (place_pos c w _).ne']
  set E := leftBend D
  let pre : Fin m ⊕ Fin n → ℝ → ℝ × ℝ := fun v t =>
    capCurve z (-1) (leftPlace m n v) (rowMap E (leftPlace m n v)) t
  have hE : ∀ v, rowMap E (leftPlace m n v) = leftPlace m n (D.partner v) :=
    PlanarMatching.rowMap_leftBend D
  have hdom : ∀ v t, pre v t ∈ domain := fun v t => capCurve_mem_domain hz0 _ _ t
  have hlow : ∀ v, ∀ t ∈ Icc (0 : ℝ) 1,
      (pre v t).2 ≤ 0 ∧ ((pre v t).2 = 0 → t = 0 ∨ t = 1) := by
    intro v t ht
    obtain ⟨⟨h1, -⟩, h2⟩ := Encircling.capHeight_bounds (u := 0) (by norm_num)
      (leftPlace m n v) (rowMap E (leftPlace m n v)) (t := t) (by rwa [sub_zero])
    simp only [pre, capCurve]
    refine ⟨by linarith, fun e => ?_⟩
    rcases h2 (by linarith) with e' | e'
    exacts [.inl e', .inr (by linarith)]
  have hstart : ∀ v, ∀ t ≤ (1 / 6 : ℝ), pre v t =
      (Sum.elim (fun i => -place c w (x i)) (fun j => place c w (y j)) v, -(6 * t)) := by
    intro v t ht
    simp only [pre, (Encircling.capCurve_cut z (-1) _ _ (show t ≤ 1 / 3 by linarith)).1, z, row,
      Equiv.symm_apply_apply, neg_one_mul]
  refine ⟨fun v t => bendPlane lo hi c w (pre v t), ⟨fun v => ?_, fun v t => ?_, fun v => ?_,
    fun v t => ?_, fun v t ht => ?_, ⟨fun i => ?_, fun j => ?_⟩, fun v t => ?_,
    fun v t ht => ?_, fun v v' s t hs ht e => ?_⟩⟩
  · exact contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_bend lo hi c w (hdom v t)).comp t (Encircling.contDiff_capCurve _ _ _ _).contDiffAt
  · exact deriv_bend_comp_ne_zero hlh hw
      ((Encircling.contDiff_capCurve _ _ _ _).differentiable (by simp) t) (hdom v t)
      (Encircling.deriv_capCurve_ne_zero hz.injective (by norm_num) (rowMap_ne E _).symm t)
  · simp only [hstart v 0 (by norm_num), mul_zero, neg_zero]
    rcases v with i | j
    · simp only [Sum.elim_inl, stripEnd]
      rw [neg_eq_neg_one_mul]
      obtain ⟨e1, e2⟩ := bend_place (lo := lo) (hi := hi) (hxc i) (σ := -1) (b := 0) (by simp)
        (by norm_num)
      exact Prod.ext e1 (e2.trans (by ring))
    · simp only [Sum.elim_inr, stripEnd]
      rw [← one_mul (place c w (y j))]
      obtain ⟨e1, e2⟩ := bend_place (lo := lo) (hi := hi) (hyc j) (σ := 1) (b := 0) (by simp)
        (by norm_num)
      exact Prod.ext e1 (e2.trans (by ring))
  · simp only [pre, hE, PlanarMatching.partner_partner, Encircling.capCurve_symm]
  · simp only [hstart v t ht]
    rcases v with i | j
    · simp only [Sum.elim_inl, stripEnd]
      rw [neg_eq_neg_one_mul]
      exact (bend_place (hxc i) (σ := -1) (by simp) (by linarith)).1
    · simp only [Sum.elim_inr, stripEnd]
      rw [← one_mul (place c w (y j))]
      exact (bend_place (hyc j) (σ := 1) (by simp) (by linarith)).1
  iterate 2
    intro s hs t ht hst
    simp only [hstart _ _ hs, hstart _ _ ht, Sum.elim_inl, Sum.elim_inr, bendPlane, halfSlope]
    refine add_lt_add_right (mul_lt_mul_of_pos_left ?_ (by linarith)) _
    have key : ∀ {a b b' : ℝ}, 0 < a → b < b' →
        √(a ^ 2 + b' ^ 2) - b' < √(a ^ 2 + b ^ 2) - b ∧ 0 < √(a ^ 2 + b' ^ 2) - b' := by
      intro a b b' ha hbb
      have k : |b| < √(a ^ 2 + b ^ 2) := by
        rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
      have k' : |b'| < √(a ^ 2 + b' ^ 2) := by
        rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
      refine ⟨?_, by linarith [le_abs_self b']⟩
      have e := sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
      have e' := sq_sqrt (show 0 ≤ a ^ 2 + b' ^ 2 by positivity)
      nlinarith [le_abs_self b, le_abs_self b', neg_abs_le b, neg_abs_le b',
        sqrt_nonneg (a ^ 2 + b ^ 2), sqrt_nonneg (a ^ 2 + b' ^ 2)]
    first
      | (obtain ⟨k1, k2⟩ := key (place_pos c w (x i)) (show -(6 * t) < -(6 * s) by linarith)
         rw [neg_sq, neg_div, neg_div, neg_lt_neg_iff]
         exact div_lt_div_of_pos_left (place_pos c w _) k2 k1)
      | (obtain ⟨k1, k2⟩ := key (place_pos c w (y j)) (show -(6 * t) < -(6 * s) by linarith)
         exact div_lt_div_of_pos_left (place_pos c w _) k2 k1)
  · have h2 := arctan_mem_Ioo (log ((pre v t).1 ^ 2 + depth (pre v t).2 ^ 2) / 2)
    simp only [bendPlane, add_sub_cancel_left]
    rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_pos (show 0 < 2 / π by positivity), mul_assoc]
    refine mul_lt_of_lt_one_right hw ?_
    rw [div_mul_eq_mul_div, div_lt_one pi_pos]
    linarith [abs_lt.2 h2]
  · obtain ⟨h1, h1'⟩ := hlow v t ⟨ht.1.le, ht.2.le⟩
    obtain ⟨⟨h2, h3⟩, h4⟩ := slope_mem (hdom v t) h1
    have hne : ¬(halfSlope (pre v t) = -1 ∨ halfSlope (pre v t) = 1) := fun e => by
      rcases h1' (h4 e) with e' | e' <;> linarith [ht.1, ht.2]
    push Not at hne
    have h2' := lt_of_le_of_ne h2 hne.1.symm
    have h3' := lt_of_le_of_ne h3 hne.2
    simp only [bendPlane, mem_Ioo]
    constructor <;> nlinarith
  · have e' := eq_of_bend_eq hlh hw (hdom v s) (hdom v' t) (hlow v s hs).1 e
    rcases Encircling.capCurve_inj hz (by norm_num) E e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨(leftPlace m n).injective h1, h2⟩
    · exact .inr ⟨(leftPlace m n).injective (h1.trans (hE v)), h2⟩

end Canon.Skein

end
