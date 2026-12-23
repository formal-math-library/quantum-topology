/-
Links of curves in the planes of the strands.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeAtlas
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Matched
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Rings in the planes of the strands

Short of the lines the planes of a slot near the axes are outside the cylinder through the
circles, and the polar parts are inside it, each at the height of its strand; so curves that obey
the conditions of a ring path and go forwards about the axis make a link, and families of such
curves give isotopies.

## Main results

* `GraphLink.ringPoint_eq_sweep`, `GraphLink.ringPoint_eq_windowPoint`: the two forms of a point.
* `GraphLink.exists_link_ringPoint`: the link.
* `GraphLink.isIsotopicMatching_ringPoint`: families of rings.
* `GraphLink.IsRingPath.combine`, `GraphLink.IsRingPath.comp`: changes of paths.
* `GraphLink.IsRingPath.exists_tilt`: a path that never turns back can be made to go forwards.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace Manifold3.GraphLink

open Canon.UnknotTube (V contDiff_coord)
open Canon.StrandSystem (sweep sweep_eq_sweep contDiff_sweep)
open Canon.YGraphModel (planar_inj planar_eq_succ)
open Clasper.GraphLink (axialBound axialBound_pos)

variable {N d : ℕ} {Λ : SlotLayout d N} {fw : Fin d → Bool} {k c ε : ℝ} {β : Fin d × Fin 3 → ℝ}

/-! ### The coordinate across -/

/-- The distance across is a distance on the circle of turns. -/
theorem abs_windowAcross (v : Fin d) (b : Bool) (s : ℝ) (j : Fin 3) (θ : ℝ) :
    |windowAcross v b s j θ| =
      ‖((θ - slotClock d v b s (slotTime j) : ℝ) : UnitAddCircle)‖ * |5 * d / s| := by
  rw [UnitAddCircle.norm_eq, windowAcross, mul_div_assoc, abs_mul, abs_mul, abs_mul, abs_dirSign,
    show |lineSign j| = 1 by fin_cases j <;> simp [lineSign], one_mul, mul_one]

/-- The absolute coordinate across a window is continuous in the angle. -/
theorem continuous_abs_windowAcross (v : Fin d) (b : Bool) (s : ℝ) (j : Fin 3) :
    Continuous fun θ => |windowAcross v b s j θ| := by
  simp only [abs_windowAcross]
  exact (continuous_norm.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_id.sub continuous_const))).mul continuous_const

/-- Moving the angle by `Δ` changes the absolute coordinate across a window by at most `|Δ|` times
`5 d / s`. -/
theorem abs_windowAcross_add_le (v : Fin d) (b : Bool) (s : ℝ) (j : Fin 3) (θ Δ : ℝ) :
    |windowAcross v b s j (θ + Δ)| ≤ |windowAcross v b s j θ| + |Δ| * |5 * d / s| := by
  rw [abs_windowAcross, abs_windowAcross, ← add_mul, show θ + Δ - slotClock d v b s (slotTime j) =
    (θ - slotClock d v b s (slotTime j)) + Δ by ring, AddCircle.coe_add]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) (abs_nonneg _)
  exact QuotientAddGroup.norm_mk_le_norm

/-- The coordinate across a window has period one in the angle. -/
theorem windowAcross_add_int (v : Fin d) (b : Bool) (s : ℝ) (j : Fin 3) (θ : ℝ) (n : ℤ) :
    windowAcross v b s j (θ + n) = windowAcross v b s j θ := by
  rw [windowAcross, windowAcross, show θ + n - slotClock d v b s (slotTime j) =
    θ - slotClock d v b s (slotTime j) + n by ring, round_add_intCast]
  push_cast
  ring

/-- The turn of a point of a window. -/
theorem exists_turn_eq (v : Fin d) (b : Bool) {s : ℝ} (hs : s ≠ 0) (j : Fin 3) (θ : ℝ) :
    ∃ n : ℤ, θ = slotClock d v b s (slotTime j) +
      dirSign b * lineSign j * s * windowAcross v b s j θ / (5 * d) + n := by
  refine ⟨round (θ - slotClock d v b s (slotTime j)), ?_⟩
  set z := θ - slotClock d v b s (slotTime j) with hz
  have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
  have h1 : dirSign b * lineSign j * (dirSign b * lineSign j) = 1 := by
    rw [mul_mul_mul_comm, lineSign_mul_self]; cases b <;> simp [dirSign]
  have e : dirSign b * lineSign j * s * windowAcross v b s j θ / (5 * d) = z - round z := by
    rw [windowAcross, ← hz]
    field_simp
    linear_combination (z - round z) * h1
  rw [e, hz]
  ring

/-- Near a point of a window the coordinate across is affine in the turn. -/
theorem windowAcross_eventuallyEq (v : Fin d) (b : Bool) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4)
    (j : Fin 3) {θ : ℝ} (h : |windowAcross v b s j θ| < 1) :
    windowAcross v b s j =ᶠ[𝓝 θ] fun t => (t - slotClock d v b s (slotTime j) -
      round (θ - slotClock d v b s (slotTime j))) * (dirSign b * lineSign j) * (5 * d) / s := by
  set C := slotClock d v b s (slotTime j)
  set n := round (θ - C)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast v.pos
  have hlt : |θ - C - n| < 1 / 2 := by
    have e : |windowAcross v b s j θ| = |θ - C - n| * (5 * d / s) := by
      rw [windowAcross, mul_div_assoc, abs_mul, abs_mul, abs_mul, abs_dirSign,
        show |lineSign j| = 1 by fin_cases j <;> simp [lineSign], one_mul, mul_one,
        abs_of_pos (show (0 : ℝ) < 5 * d / s by positivity)]
    rw [e, ← mul_div_assoc, div_lt_one hs] at h
    nlinarith [abs_nonneg (θ - C - n)]
  have hc : Continuous fun t => |t - C - n| := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with t ht
  obtain ⟨a, a'⟩ := abs_lt.1 ht
  have e : round (t - C) = n := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> linarith
  rw [windowAcross, e]

namespace IsChartData

variable (h : IsChartData Λ fw k c ε β)
include h

/-- The two windows of a strand are apart. -/
theorem window_unique {p : Fin N} {θ : ℝ} {b b' : Bool}
    (hb : |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 θ| < ε)
    (hb' : |windowAcross (Λ.place (p, b')).1 (fw (Λ.place (p, b')).1) c (Λ.place (p, b')).2 θ| < ε) :
    b = b' := by
  by_contra hne
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp at hne ⊢
  obtain ⟨n, hn⟩ := exists_turn_eq (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) h.speed_pos.ne'
    (Λ.place (p, b)).2 θ
  obtain ⟨m, hm⟩ := exists_turn_eq (Λ.place (p, !b)).1 (fw (Λ.place (p, !b)).1) h.speed_pos.ne'
    (Λ.place (p, !b)).2 θ
  have key : ∀ (v : Fin d) (j : Fin 3) (z : ℝ), |z| < ε →
      slotClock d v (fw v) c (slotTime j) + dirSign (fw v) * lineSign j * c * z / (5 * d) =
        slotClock d v (fw v) c (slotTime j + lineSign j * z / 5) ∧
      |c * (slotTime j + lineSign j * z / 5 - 1 / 2)| < 1 / 2 := fun v j z hz => by
    have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
    refine ⟨by simp only [slotClock]; field_simp; ring, ?_⟩
    rw [abs_mul, abs_of_pos h.speed_pos]
    have h1 : |slotTime j + lineSign j * z / 5 - 1 / 2| ≤ 3 / 2 := by
      obtain ⟨z1, z2⟩ := abs_lt.1 hz
      have := h.window_le
      rw [abs_le]
      fin_cases j <;> simp [slotTime, lineSign] <;> constructor <;> linarith
    nlinarith [h.speed_le, h.speed_pos, mul_le_mul_of_nonneg_left h1 h.speed_pos.le]
  obtain ⟨e, he⟩ := key _ (Λ.place (p, b)).2 _ hb
  obtain ⟨e', he'⟩ := key _ (Λ.place (p, !b)).2 _ hb'
  rw [e] at hn
  rw [e'] at hm
  exact Λ.fst_place_not_ne p b (eq_of_slotClock_eq (fw := fw (Λ.place (p, !b)).1)
    (fw' := fw (Λ.place (p, b)).1) (k := m - n) he' he (by push_cast; linarith)).1

/-- Near the lines a point of the plane of a strand is polar. -/
theorem ringPoint_eq_sweep (p : Fin N) (θ : ℝ) {ρ : ℝ} (hρ : -(1 / 10) ≤ ρ) :
    ringPoint Λ fw c ε p θ ρ = sweep θ (ρ, -((p : ℕ) + 1 : ℝ)) := by
  have hw : ∀ b, ρ < 0 →
      |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 θ| < ε →
      windowPoint (Λ.pos (Λ.place (p, b)).1) (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
        (Λ.place (p, b)).2 θ ρ = sweep θ (ρ, -((p : ℕ) + 1 : ℝ)) := fun b h0 hb => by
    rw [windowPoint_eq_sweep _ _ _ h.speed_pos.ne' _ hρ (by linarith)
      (by linarith [h.window_le]), Λ.pos_place]
  rw [ringPoint]
  split_ifs with h1 h2
  exacts [hw false h1.1 h1.2, hw true h2.1 h2.2, rfl]

/-- In a window a point with negative radial coordinate is in the coordinate plane. -/
theorem ringPoint_eq_windowPoint {p : Fin N} {θ ρ : ℝ} (hρ : ρ < 0) {b : Bool}
    (hb : |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 θ| < ε) :
    ringPoint Λ fw c ε p θ ρ =
      windowPoint (Λ.pos (Λ.place (p, b)).1) (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
        (Λ.place (p, b)).2 θ ρ := by
  rw [ringPoint]
  split_ifs with h1 h2
  · rw [h.window_unique h1.2 hb]
  · rw [h.window_unique h2.2 hb]
  · cases b
    exacts [absurd ⟨hρ, hb⟩ h1, absurd ⟨hρ, hb⟩ h2]

/-- Short of the line a window is outside the cylinder through the circles, and its times are in
the slot. -/
theorem window_bounds {j : Fin 3} {a b : ℝ} (ha : -3 ≤ a) (ha' : a < 7 / 3) (hb : |b| ≤ ε) :
    slotMap (slotPoint j a b 0) 1 < 0 ∧
      |c * (slotMap (slotPoint j a b 0) 2 - 1 / 2)| < 1 / 2 := by
  obtain ⟨h1, h2⟩ := h.tube j a b 0 ha hb (by simpa using (abs_nonneg b).trans hb)
  refine ⟨?_, h2 (by linarith)⟩
  rcases le_or_gt a (11 / 5) with h3 | h3
  · exact h1 h3
  · rw [slotMap_slotPoint (by norm_num) h3.le (fun _ => by linarith)
      fun _ => (le_abs_self b).trans (hb.trans (h.window_le.trans (by norm_num)))]
    have : ![1, 2, 2] j * (a - 7 / 3) < 0 :=
      mul_neg_of_pos_of_neg (by fin_cases j <;> norm_num) (by linarith)
    simpa [slotTarget] using this

/-- A smooth family of points of the planes of the strands is smooth. -/
theorem contDiff_ringPoint {p : Fin N} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T R : E → ℝ} (hT : ContDiff ℝ ∞ T) (hR : ContDiff ℝ ∞ R)
    (hw : ∀ x, R x < 0 → ∃ b,
      |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 (T x)| < ε) :
    ContDiff ℝ ∞ fun x => ringPoint Λ fw c ε p (T x) (R x) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge (-(1 / 10)) (R x) with h0 | h0
  · refine (contDiff_sweep hT (hR.prodMk (contDiff_const (c := -((p : ℕ) + 1 : ℝ))))).contDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hR.continuous.continuousAt.eventually (lt_mem_nhds h0)] with y hy
    exact h.ringPoint_eq_sweep p (T y) hy.le
  · obtain ⟨b, hb⟩ := hw x (by linarith)
    set a := Λ.place (p, b)
    set C := slotClock d a.1 (fw a.1) c (slotTime a.2)
    set A : E → ℝ := fun y =>
      (T y - C - round (T x - C)) * (dirSign (fw a.1) * lineSign a.2) * (5 * d) / c
    have hA : ContDiff ℝ ∞ A :=
      ((((hT.sub contDiff_const).sub contDiff_const).mul contDiff_const).mul
        contDiff_const).div_const _
    have hP : ContDiff ℝ ∞ fun y => frameSpace (Λ.pos a.1) d a.1 (fw a.1) c
        (slotPoint a.2 (7 / 3 + R y / ![1, 2, 2] a.2) (A y) 0) := by
      refine (contDiff_frameSpace _ _ _ _).comp (contDiff_euclidean.2 fun i => ?_)
      simp only [slotPoint, PiLp.toLp_apply]
      split_ifs
      exacts [contDiff_const.add (hR.div_const _), hA, contDiff_const]
    refine hP.contDiffAt.congr_of_eventuallyEq ?_
    have hev := (windowAcross_eventuallyEq a.1 (fw a.1) h.speed_pos h.speed_le a.2
      (hb.trans_le (h.window_le.trans (by norm_num)))).comp_tendsto
      hT.continuous.continuousAt.tendsto
    filter_upwards [hev, hR.continuous.continuousAt.eventually (gt_mem_nhds
      (show R x < 0 by linarith)), ((continuous_abs_windowAcross a.1 (fw a.1) c a.2).comp
      hT.continuous).continuousAt.eventually (gt_mem_nhds hb)] with y hy h1 h2
    rw [h.ringPoint_eq_windowPoint h1 h2, windowPoint]
    simp only [comp_apply] at hy
    rw [hy]

end IsChartData

/-- A curve with nonzero velocity keeps it under a map with invertible derivative. -/
theorem deriv_comp_ne_zero {f : V → V} {γ : ℝ → V} {s : ℝ} (hf : DifferentiableAt ℝ f (γ s))
    (hdet : (fderiv ℝ f (γ s)).toLinearMap.det ≠ 0) (hγ : DifferentiableAt ℝ γ s)
    (h : deriv γ s ≠ 0) : deriv (fun t => f (γ t)) s ≠ 0 := fun h0 => h <| by
  have e : fderiv ℝ f (γ s) (deriv γ s) = 0 :=
    (hf.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).deriv.symm.trans h0
  exact (LinearMap.equivOfDetNeZero _ hdet).injective (e.trans (map_zero _).symm)

/-- A coordinate that moves keeps a curve moving. -/
theorem deriv_ne_zero_of_coord {γ : ℝ → V} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) (i : Fin 3)
    (h : deriv (fun t => γ t i) s ≠ 0) : deriv γ s ≠ 0 := fun h0 => h <| by
  have e := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt
  rw [h0, map_zero] at e
  simpa [comp_def] using e.deriv

namespace IsRingPath

variable {p : Fin N} {θ ρ : ℝ → ℝ}

/-- The angle of a ring path gains an integer when the parameter does. -/
theorem turn_add_int (hp : IsRingPath Λ fw k c ε p θ ρ) (s : ℝ) (n : ℤ) : θ (s + n) = θ s + n := by
  have h : Periodic (fun t => θ t - t) 1 := fun t => by
    show θ (t + 1) - (t + 1) = θ t - t
    rw [hp.turn_add_one]; ring
  have e := h.int_mul n s
  simp only [mul_one] at e
  linarith

/-- Where the radial coordinate is negative the point is short of its line. -/
theorem short (hp : IsRingPath Λ fw k c ε p θ ρ) {s : ℝ} (h : ρ s < 0) {b : Bool}
    (hb : |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 (θ s)| < ε) :
    -3 ≤ 7 / 3 + ρ s / ![1, 2, 2] (Λ.place (p, b)).2 ∧
      7 / 3 + ρ s / ![1, 2, 2] (Λ.place (p, b)).2 < 7 / 3 :=
  ⟨hp.lower s b hb, add_lt_of_neg_right _ (div_neg_of_neg_of_pos h
    (by generalize (Λ.place (p, b)).2 = j; fin_cases j <;> norm_num))⟩

/-- Reparametrised paths are paths. -/
theorem comp (hp : IsRingPath Λ fw k c ε p θ ρ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ s, ψ (s + 1) = ψ s + 1) :
    IsRingPath Λ fw k c ε p (fun s => θ (ψ s)) fun s => ρ (ψ s) where
  contDiff_turn := hp.contDiff_turn.comp hψ
  contDiff_radial := hp.contDiff_radial.comp hψ
  turn_add_one s := by rw [hψ1, hp.turn_add_one]
  periodic_radial s := by show ρ (ψ (s + 1)) = ρ (ψ s); rw [hψ1, hp.periodic_radial]
  window s := hp.window (ψ s)
  lower s := hp.lower (ψ s)
  far s := hp.far (ψ s)
  tip s := hp.tip (ψ s)

/-- Between two paths with one turn the radial coordinate can move straight. -/
theorem combine (hp : IsRingPath Λ fw k c ε p θ ρ) {ρ' : ℝ → ℝ}
    (hp' : IsRingPath Λ fw k c ε p θ ρ') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsRingPath Λ fw k c ε p θ fun s => (1 - u) * ρ s + u * ρ' s := by
  have e : ∀ (j : Fin 3) (x y : ℝ), 7 / 3 + ((1 - u) * x + u * y) / ![1, 2, 2] j =
      (1 - u) * (7 / 3 + x / ![1, 2, 2] j) + u * (7 / 3 + y / ![1, 2, 2] j) := fun j x y => by
    ring
  have h1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  exact
  { contDiff_turn := hp.contDiff_turn
    contDiff_radial := (contDiff_const.mul hp.contDiff_radial).add
      (contDiff_const.mul hp'.contDiff_radial)
    turn_add_one := hp.turn_add_one
    periodic_radial := fun s => by
      show (1 - u) * ρ (s + 1) + u * ρ' (s + 1) = _
      rw [hp.periodic_radial, hp'.periodic_radial]
    window := fun s hs => by
      rcases lt_or_ge (ρ s) 0 with h | h
      · exact hp.window s h
      · refine hp'.window s (not_le.1 fun h' => ?_)
        linarith [mul_nonneg h1 h, mul_nonneg hu.1 h']
    lower := fun s b hb => by
      rw [e]
      exact convex_Ici (-3 : ℝ) (hp.lower s b hb) (hp'.lower s b hb) h1 hu.1 (sub_add_cancel 1 u)
    far := fun s b hb hb' => by
      rw [e]
      exact convex_Ioi (0 : ℝ) (hp.far s b hb hb') (hp'.far s b hb hb') h1 hu.1 (sub_add_cancel 1 u)
    tip := fun s b hb => by
      rw [e]
      exact convex_Iio (-(k * axialBound)) (hp.tip s b hb) (hp'.tip s b hb) h1 hu.1
        (sub_add_cancel 1 u) }

/-- A continuous periodic function positive on a period is bounded away from zero. -/
theorem exists_pos_le_of_periodic {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f 1)
    (h : ∀ s, 0 < f s) : ∃ η > 0, ∀ s, η ≤ f s := by
  obtain ⟨m, -, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hf.continuousOn
  refine ⟨f m, h m, fun s => ?_⟩
  obtain ⟨t, ht, e⟩ := hp.exists_mem_Ico₀ one_pos s
  exact e ▸ hm (Ico_subset_Icc_self ht)

/-- **A path that never turns back can be tilted to one that goes forwards**, if it is well
inside its windows where the radial coordinate is negative. -/
theorem exists_tilt (hd : IsChartData Λ fw k c ε β) (hp : IsRingPath Λ fw k c ε p θ ρ)
    (hmono : Monotone θ) (hwin : ∀ s, ρ s < 0 → ∃ b,
      |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 (θ s)| ≤ ε / 2) :
    ∃ δ₀ > 0, ∀ δ ∈ Icc 0 δ₀,
      IsRingPath Λ fw k c ε p (fun s => (1 - δ) * θ s + δ * (θ 0 + s)) ρ ∧
        (0 < δ → ∀ s, 0 < deriv (fun s => (1 - δ) * θ s + δ * (θ 0 + s)) s) := by
  have hm : 0 < k * axialBound := mul_pos hd.scale_pos axialBound_pos
  have hε : 0 < ε := by linarith [hd.scale_le_window, hd.scale_pos]
  let g : Bool → ℝ → ℝ := fun b s =>
    |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 (θ s)|
  let A : Bool → ℝ → ℝ := fun b s => 7 / 3 + ρ s / ![1, 2, 2] (Λ.place (p, b)).2
  have hgc : ∀ b, Continuous (g b) := fun b =>
    (continuous_abs_windowAcross _ _ _ _).comp hp.contDiff_turn.continuous
  have hgp : ∀ b, Periodic (g b) 1 := fun b s => by
    have e := windowAcross_add_int (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
      (Λ.place (p, b)).2 (θ s) 1
    simp only [g, hp.turn_add_one]
    rw [Int.cast_one] at e
    rw [e]
  have hAc : ∀ b, Continuous (A b) := fun b =>
    continuous_const.add (hp.contDiff_radial.continuous.div_const _)
  have hAp : ∀ b, Periodic (A b) 1 := fun b s => by simp [A, hp.periodic_radial s]
  choose η₁ hη₁ hf₁ using fun b => exists_pos_le_of_periodic
    (f := fun s => max (A b s) (max (k * axialBound - g b s) (g b s - ε / 2)))
    ((hAc b).max ((continuous_const.sub (hgc b)).max ((hgc b).sub continuous_const)))
    (fun s => by simp [hAp b s, hgp b s]) fun s => by
      by_contra hn
      simp only [not_lt, max_le_iff] at hn
      obtain ⟨n1, n2, n3⟩ := hn
      exact absurd (hp.far s b (show g b s < ε by linarith)
        (show k * axialBound ≤ g b s by linarith)) (not_lt.2 n1)
  choose η₂ hη₂ hf₂ using fun b => exists_pos_le_of_periodic
    (f := fun s => max (g b s) (-(k * axialBound) - A b s))
    ((hgc b).max (continuous_const.sub (hAc b))) (fun s => by simp [hAp b s, hgp b s]) fun s => by
      by_contra hn
      simp only [not_lt, max_le_iff] at hn
      exact absurd (hp.tip s b (abs_eq_zero.1 (le_antisymm hn.1 (abs_nonneg _))))
        (not_lt.2 (sub_nonpos.1 hn.2))
  have hDc : Continuous fun s => θ 0 + s - θ s :=
    (continuous_const.add continuous_id).sub hp.contDiff_turn.continuous
  have hDp : Periodic (fun s => θ 0 + s - θ s) 1 := fun s => by
    show θ 0 + (s + 1) - θ (s + 1) = θ 0 + s - θ s
    rw [hp.turn_add_one]; ring
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hDc.continuousOn
  have hBall : ∀ s, |θ 0 + s - θ s| ≤ B := fun s => by
    obtain ⟨t, ht, e⟩ := hDp.exists_mem_Ico₀ one_pos s
    simpa [e] using hB t (Ico_subset_Icc_self ht)
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast (Λ.place (p, false)).1.pos
  set L := |5 * (d : ℝ) / c|
  set η := min (ε / 2) (min (min (η₁ false) (η₁ true)) (min (η₂ false) (η₂ true)))
  have hη : 0 < η := lt_min (half_pos hε)
    (lt_min (lt_min (hη₁ _) (hη₁ _)) (lt_min (hη₂ _) (hη₂ _)))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBall 0)
  have hLB : 0 < B * L + 1 := by positivity
  refine ⟨min 1 (η / (2 * (B * L + 1))), lt_min one_pos (by positivity), fun δ hδ => ?_⟩
  have hδ1 : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
  have hmove : δ * B * L < η := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hδ.2.trans (min_le_right _ _))
    nlinarith [hδ.1]
  have hle : η ≤ ε / 2 ∧ ∀ b, η ≤ η₁ b ∧ η ≤ η₂ b := by
    refine ⟨min_le_left _ _, fun b => ?_⟩
    cases b <;> constructor <;> simp [η]
  set θ' := fun s => (1 - δ) * θ s + δ * (θ 0 + s)
  let g' : Bool → ℝ → ℝ := fun b s =>
    |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 (θ' s)|
  have hgg : ∀ b s, g' b s ≤ g b s + δ * B * L ∧ g b s ≤ g' b s + δ * B * L := fun b s => by
    set Δ := δ * (θ 0 + s - θ s)
    have hΔ : |Δ| * L ≤ δ * B * L := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg hδ.1]
      exact mul_le_mul_of_nonneg_left (hBall s) hδ.1
    have e : θ' s = θ s + Δ := by simp only [θ', Δ]; ring
    have h1 := abs_windowAcross_add_le (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
      (Λ.place (p, b)).2 (θ s) Δ
    have h2 := abs_windowAcross_add_le (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
      (Λ.place (p, b)).2 (θ s + Δ) (-Δ)
    rw [add_neg_cancel_right, abs_neg] at h2
    exact ⟨by simp only [g', g, e]; linarith, by simp only [g', g, e]; linarith⟩
  -- a negative radial coordinate keeps the window
  have hkeep : ∀ s b, ρ s < 0 → g' b s < ε → g b s ≤ ε / 2 := fun s b hs hb => by
    obtain ⟨b₀, hb₀⟩ := hwin s hs
    have : g' b₀ s < ε := by
      linarith [(hgg b₀ s).1, hle.1, show g b₀ s ≤ ε / 2 from hb₀]
    rwa [hd.window_unique hb this]
  have hA : ∀ s b, A b s < 7 / 3 → ρ s < 0 := fun s b hs => by
    by_contra hn
    have : 0 ≤ ρ s / ![1, 2, 2] (Λ.place (p, b)).2 := div_nonneg (not_lt.1 hn)
      (by generalize (Λ.place (p, b)).2 = j; fin_cases j <;> norm_num)
    simp only [A] at hs
    linarith
  refine ⟨⟨(contDiff_const.mul hp.contDiff_turn).add
    (contDiff_const.mul (contDiff_const.add contDiff_id)), hp.contDiff_radial, fun s => ?_,
    hp.periodic_radial, fun s hs => ?_, fun s b hb => ?_, fun s b hb hb' => ?_, fun s b hb => ?_⟩,
    fun hpos s => ?_⟩
  · simp only [θ', hp.turn_add_one]; ring
  · obtain ⟨b₀, hb₀⟩ := hwin s hs
    exact ⟨b₀, show g' b₀ s < ε by linarith [(hgg b₀ s).1, hle.1, show g b₀ s ≤ ε / 2 from hb₀]⟩
  · show -3 ≤ A b s
    by_contra hn
    have hg := hkeep s b (hA s b (by linarith [not_le.1 hn])) hb
    exact hn (hp.lower s b (show g b s < ε by linarith))
  · show 0 < A b s
    by_contra hn
    have hg := hkeep s b (hA s b (by linarith [not_lt.1 hn])) hb
    have h1 := (hle.2 b).1.trans (hf₁ b s)
    rcases le_max_iff.1 h1 with h2 | h2
    · linarith [not_lt.1 hn]
    rcases le_max_iff.1 h2 with h3 | h3
    · linarith [(hgg b s).1, show k * axialBound ≤ g' b s from hb']
    · linarith
  · show A b s < -(k * axialBound)
    have hg : g b s ≤ δ * B * L := by
      have := (hgg b s).2
      rwa [show g' b s = 0 by simp [g', θ', hb], zero_add] at this
    rcases le_max_iff.1 ((hle.2 b).2.trans (hf₂ b s)) with h2 | h2
    · linarith
    · linarith
  · have hd' := ((hp.contDiff_turn.differentiable (by simp) s).hasDerivAt.const_mul (1 - δ)).add
      (((hasDerivAt_id s).const_add (θ 0)).const_mul δ)
    have e : deriv θ' s = (1 - δ) * deriv θ s + δ * 1 := hd'.deriv
    show 0 < deriv θ' s
    rw [e]
    linarith [mul_nonneg (sub_nonneg.2 hδ1) (hmono.deriv_nonneg (x := s))]

end IsRingPath

section Link

variable (h : IsChartData Λ fw k c ε β)
include h

/-- A ring path going forwards has non-zero velocity. -/
theorem deriv_ringPoint_ne_zero {p : Fin N} {θ ρ : ℝ → ℝ} (hp : IsRingPath Λ fw k c ε p θ ρ)
    {s : ℝ} (hs : 0 < deriv θ s) : deriv (fun t => ringPoint Λ fw c ε p (θ t) (ρ t)) s ≠ 0 := by
  have hθ := hp.contDiff_turn.differentiable (by simp) s
  have hρ := hp.contDiff_radial.differentiable (by simp) s
  rcases lt_or_ge (-(1 / 10)) (ρ s) with h0 | h0
  · have hev : (fun t => ringPoint Λ fw c ε p (θ t) (ρ t)) =ᶠ[𝓝 s]
        fun t => sweepSpace !₂[θ t, ρ t, -((p : ℕ) + 1 : ℝ)] := by
      filter_upwards [hρ.continuousAt.eventually (lt_mem_nhds h0)] with t ht
      rw [h.ringPoint_eq_sweep p (θ t) ht.le]
      simp [sweepSpace]
    rw [hev.deriv_eq]
    have hγ : DifferentiableAt ℝ (fun t => (!₂[θ t, ρ t, -((p : ℕ) + 1 : ℝ)] : V)) s := by
      refine differentiableAt_euclidean.2 fun i => ?_
      fin_cases i <;> simp
      exacts [hθ, hρ]
    refine deriv_comp_ne_zero
      (((contDiff_sweep (contDiff_coord 0) ((contDiff_coord 1).prodMk (contDiff_coord 2))
        ).differentiable (by simp)) _)
      (by rw [det_fderiv_sweepSpace]; positivity) hγ (deriv_ne_zero_of_coord hγ 0 ?_)
    simpa using hs.ne'
  · obtain ⟨b, hb⟩ := hp.window s (by linarith)
    set a := Λ.place (p, b)
    set C := slotClock d a.1 (fw a.1) c (slotTime a.2)
    set A : ℝ → ℝ := fun t =>
      (θ t - C - round (θ s - C)) * (dirSign (fw a.1) * lineSign a.2) * (5 * d) / c
    have hev : (fun t => ringPoint Λ fw c ε p (θ t) (ρ t)) =ᶠ[𝓝 s] fun t =>
        frameSpace (Λ.pos a.1) d a.1 (fw a.1) c
          (slotPoint a.2 (7 / 3 + ρ t / ![1, 2, 2] a.2) (A t) 0) := by
      filter_upwards [(windowAcross_eventuallyEq a.1 (fw a.1) h.speed_pos h.speed_le a.2
          (hb.trans_le (h.window_le.trans (by norm_num)))).comp_tendsto hθ.continuousAt.tendsto,
        hρ.continuousAt.eventually (gt_mem_nhds (show ρ s < 0 by linarith)),
        ((continuous_abs_windowAcross a.1 (fw a.1) c a.2).continuousAt.comp
          hθ.continuousAt).eventually (gt_mem_nhds hb)] with t hy h1 h2
      rw [h.ringPoint_eq_windowPoint h1 h2, windowPoint]
      simp only [comp_apply] at hy
      rw [hy]
    rw [hev.deriv_eq]
    have hA := ((((hθ.hasDerivAt.sub_const C).sub_const (round (θ s - C) : ℝ)).mul_const
      (dirSign (fw a.1) * lineSign a.2)).mul_const (5 * (d : ℝ))).div_const c
    have hγ : DifferentiableAt ℝ
        (fun t => slotPoint a.2 (7 / 3 + ρ t / ![1, 2, 2] a.2) (A t) 0) s := by
      refine differentiableAt_euclidean.2 fun i => ?_
      simp only [slotPoint, PiLp.toLp_apply]
      split_ifs
      exacts [(hρ.div_const _).const_add _, hA.differentiableAt, differentiableAt_const _]
    refine deriv_comp_ne_zero ((contDiff_frameSpace _ _ _ _).differentiable (by simp) _)
      (fun e => ?_) hγ (deriv_ne_zero_of_coord hγ (a.2 + 1) ?_)
    · have := det_fderiv_frameSpace (Λ.mono a.1) a.1 (fw a.1) h.speed_pos
        (slotPoint a.2 (7 / 3 + ρ s / ![1, 2, 2] a.2) (A s) 0)
      rw [e, mul_zero] at this
      exact this.false
    · have e : (fun t => slotPoint a.2 (7 / 3 + ρ t / ![1, 2, 2] a.2) (A t) 0 (a.2 + 1)) = A := by
        funext t
        generalize a.2 = j
        fin_cases j <;> simp [slotPoint]
      rw [e, show deriv A s = _ from hA.deriv]
      have hd : (0 : ℝ) < d := by exact_mod_cast a.1.pos
      refine div_ne_zero (mul_ne_zero (mul_ne_zero hs.ne' (mul_ne_zero (dirSign_ne_zero _) ?_))
        (by positivity)) h.speed_pos.ne'
      generalize a.2 = j
      fin_cases j <;> simp [lineSign]

/-- Rings that go forwards meet only as one point of one ring. -/
theorem ringPoint_eq_imp {θ ρ : Fin N → ℝ → ℝ}
    (hp : ∀ p, IsRingPath Λ fw k c ε p (θ p) (ρ p)) (hmono : ∀ p, StrictMono (θ p))
    {p q : Fin N} {s t : ℝ}
    (he : ringPoint Λ fw c ε p (θ p s) (ρ p s) = ringPoint Λ fw c ε q (θ q t) (ρ q t)) :
    p = q ∧ ∃ n : ℤ, t = s + n := by
  have hout : ∀ p s, ρ p s < 0 → 1 < ‖(⟨ringPoint Λ fw c ε p (θ p s) (ρ p s) 0,
      ringPoint Λ fw c ε p (θ p s) (ρ p s) 1⟩ : ℂ)‖ := fun p s hs => by
    obtain ⟨b, hb⟩ := (hp p).window s hs
    rw [h.ringPoint_eq_windowPoint hs hb, windowPoint]
    exact one_lt_norm_frameSpace _ _ _ _
      (h.window_bounds ((hp p).short hs hb).1 ((hp p).short hs hb).2 hb.le).1
  have hin : ∀ p s, 0 ≤ ρ p s → ‖(⟨ringPoint Λ fw c ε p (θ p s) (ρ p s) 0,
      ringPoint Λ fw c ε p (θ p s) (ρ p s) 1⟩ : ℂ)‖ ≤ 1 := fun p s hs => by
    rw [h.ringPoint_eq_sweep p _ (by linarith)]
    have e : (⟨sweep (θ p s) (ρ p s, -((p : ℕ) + 1 : ℝ)) 0,
        sweep (θ p s) (ρ p s, -((p : ℕ) + 1 : ℝ)) 1⟩ : ℂ) =
        (Real.exp (-ρ p s) : ℂ) * Complex.exp ((2 * π * θ p s : ℝ) * Complex.I) := by
      rw [exp_neg_mul_cos_sin]; simp [sweep]
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith
  rcases lt_or_ge (ρ p s) 0 with hs | hs <;> rcases lt_or_ge (ρ q t) 0 with ht | ht
  · obtain ⟨b, hb⟩ := (hp p).window s hs
    obtain ⟨b', hb'⟩ := (hp q).window t ht
    have hB := h.window_bounds ((hp p).short hs hb).1 ((hp p).short hs hb).2 hb.le
      (j := (Λ.place (p, b)).2)
    have hB' := h.window_bounds ((hp q).short ht hb').1 ((hp q).short ht hb').2 hb'.le
      (j := (Λ.place (q, b')).2)
    have hfar := (hp p).far s b hb
    have hfar' := (hp q).far t b' hb'
    have htip := (hp p).tip s b
    have htip' := (hp q).tip t b'
    rw [h.ringPoint_eq_windowPoint hs hb, h.ringPoint_eq_windowPoint ht hb', windowPoint,
      windowPoint] at he
    obtain ⟨hv, hq⟩ := frameSpace_eq_frameSpace (t := Λ.pos) Λ.mono (fw := fw) h.speed_pos.ne'
      hB.2 hB'.2 he
    rw [slotPoint_zero_height, slotPoint_zero_height] at hq
    have key : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ i = j + 1 := by decide
    rcases key (Λ.place (p, b)).2 (Λ.place (q, b')).2 with e | e | e
    · have hplace : Λ.place (q, b') = Λ.place (p, b) := Prod.ext hv.symm e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Λ.place.injective hplace)
      obtain ⟨-, hy⟩ := planar_inj hq
      refine ⟨rfl, ?_⟩
      obtain ⟨n, hn⟩ := exists_turn_eq (Λ.place (q, b')).1 (fw (Λ.place (q, b')).1)
        h.speed_pos.ne' (Λ.place (q, b')).2 (θ q s)
      obtain ⟨m, hm⟩ := exists_turn_eq (Λ.place (q, b')).1 (fw (Λ.place (q, b')).1)
        h.speed_pos.ne' (Λ.place (q, b')).2 (θ q t)
      rw [← hy, show ∀ x y : ℝ, x + y + m = (x + y + n) + ((m - n : ℤ) : ℝ) from
        fun x y => by push_cast; ring, ← hn, ← (hp q).turn_add_int] at hm
      exact ⟨m - n, (hmono q).injective hm⟩
    · rw [e] at hq htip'
      obtain ⟨g1, g2, g3⟩ := planar_eq_succ hq
      have h1 := htip' g3
      rw [g1] at hfar
      have h2 : ¬(k * axialBound ≤ |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
          (Λ.place (p, b)).2 (θ p s)|) := fun hh => (hfar hh).false
      rw [g2] at h2
      exact absurd (le_abs.2 (Or.inr (by linarith))) h2
    · rw [e] at hq htip
      obtain ⟨g1, g2, g3⟩ := planar_eq_succ hq.symm
      have h1 := htip g3
      rw [g1] at hfar'
      have h2 : ¬(k * axialBound ≤ |windowAcross (Λ.place (q, b')).1 (fw (Λ.place (q, b')).1) c
          (Λ.place (q, b')).2 (θ q t)|) := fun hh => (hfar' hh).false
      rw [g2] at h2
      exact absurd (le_abs.2 (Or.inr (by linarith))) h2
  · exact absurd (he ▸ hin q t ht) (not_le.2 (hout p s hs))
  · exact absurd (he ▸ hin p s hs) (not_le.2 (he ▸ hout q t ht))
  · rw [h.ringPoint_eq_sweep p _ (by linarith), h.ringPoint_eq_sweep q _ (by linarith)] at he
    obtain ⟨e, n, hn⟩ := sweep_eq_sweep he
    simp only [Prod.mk.injEq, neg_inj, add_left_inj, Nat.cast_inj] at e
    obtain rfl := Fin.ext e.2
    rw [← (hp p).turn_add_int] at hn
    exact ⟨rfl, n, (hmono p).injective hn⟩

/-- **Rings that go forwards make a link.** -/
theorem exists_link_ringPoint {θ ρ : Fin N → ℝ → ℝ}
    (hp : ∀ p, IsRingPath Λ fw k c ε p (θ p) (ρ p)) (hθ : ∀ p s, 0 < deriv (θ p) s) :
    ∃ (M : Canon.Link) (e : Fin N ≃ Fin M.numComponents),
      ∀ p, M.curve (e p) = fun s => ringPoint Λ fw c ε p (θ p s) (ρ p s) :=
  ⟨{  numComponents := N
      curve := fun p s => ringPoint Λ fw c ε p (θ p s) (ρ p s)
      smooth := fun p =>
        h.contDiff_ringPoint (hp p).contDiff_turn (hp p).contDiff_radial (hp p).window
      periodic := fun p s => by
        show ringPoint Λ fw c ε p (θ p (s + 1)) (ρ p (s + 1)) = _
        rw [(hp p).periodic_radial, (hp p).turn_add_one]
        have e : ∀ b, windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2
            (θ p s + 1) = windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
            (Λ.place (p, b)).2 (θ p s) := fun b => by
          have e := windowAcross_add_int (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
            (Λ.place (p, b)).2 (θ p s) 1
          rwa [Int.cast_one] at e
        simp only [ringPoint, windowPoint, e,
          show ∀ v, sweep (θ p s + 1) v = sweep (θ p s) v from fun v => by
            simpa using Canon.StrandSystem.sweep_add_int (θ p s) 1 v]
      deriv_ne_zero := fun p s => deriv_ringPoint_ne_zero h (hp p) (hθ p s)
      eq_imp := fun p q s t he =>
        ringPoint_eq_imp h hp (fun p => strictMono_of_deriv_pos (hθ p)) he },
    Equiv.refl _, fun _ => rfl⟩

/-- **Families of rings give isotopic links**, the names kept, if at each stage the rings go
forwards or make a link anyway. -/
theorem isIsotopicMatching_ringPoint {θ ρ : ℝ → Fin N → ℝ → ℝ}
    (hθc : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => θ x.1 p x.2)
    (hρc : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => ρ x.1 p x.2)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, IsRingPath Λ fw k c ε p (θ u p) (ρ u p))
    (hlink : ∀ u ∈ Icc (0 : ℝ) 1, (∀ p s, 0 < deriv (θ u p) s) ∨
      ∃ (M : Canon.Link) (e : Fin N ≃ Fin M.numComponents),
        ∀ p, M.curve (e p) = fun s => ringPoint Λ fw c ε p (θ u p s) (ρ u p s))
    {La Lb : Canon.Link} (ea : Fin N ≃ Fin La.numComponents)
    (ha : ∀ p, La.curve (ea p) = fun s => ringPoint Λ fw c ε p (θ 0 p s) (ρ 0 p s))
    (eb : Fin N ≃ Fin Lb.numComponents)
    (hb : ∀ p, Lb.curve (eb p) = fun s => ringPoint Λ fw c ε p (θ 1 p s) (ρ 1 p s)) :
    La.IsIsotopicMatching Lb ea eb := by
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine Canon.Link.isIsotopicMatching_of_family
    (H := fun p u s => ringPoint Λ fw c ε p (θ (Real.smoothTransition u) p s)
      (ρ (Real.smoothTransition u) p s)) (fun p => ?_) (a := 0) (b := 1) (fun u _ => ?_)
    ea (fun p => ?_) eb (fun p => ?_)
  · have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => (Real.smoothTransition x.1, x.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact h.contDiff_ringPoint (E := ℝ × ℝ)
      (T := fun x => θ (Real.smoothTransition x.1) p x.2)
      (R := fun x => ρ (Real.smoothTransition x.1) p x.2) ((hθc p).comp hc) ((hρc p).comp hc)
      fun x => (hp _ (hσ x.1) p).window x.2
  · rcases hlink _ (hσ u) with hf | hM
    · exact exists_link_ringPoint h (hp _ (hσ u)) hf
    · exact hM
  · rw [ha]; simp [Real.smoothTransition.zero]
  · rw [hb]; simp [Real.smoothTransition.one]

end Link

end Manifold3.GraphLink
