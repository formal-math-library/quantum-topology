/-
The winding of a path of the plane round a point that it avoids.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path

/-!
# The winding of a path round a point of the plane

A path `γ` of the plane `ℂ` that avoids a point `p` has a winding round `p`, read with respect
to the half-plane to the left of `p`: lift `γ - p` through the exponential map, starting at the
logarithm of the start of `γ` that is continuous on that half-plane, and compare the end of the
lift with the same logarithm of the end of `γ`.

* `CurveDiagram.Winding.windAt p γ hγ`: the winding, a multiple of `2πi`
  (`CurveDiagram.Winding.exp_windAt`).
* `CurveDiagram.Winding.windAt_eq_zero_of_re_lt`: a path that stays to the left of `p` has
  winding `0`.
* `CurveDiagram.Winding.windAt_eq_of_homotopy_trans`: the winding does not change when the path
  is deformed, away from `p` and with fixed ends, into a path that first runs to the left of `p`,
  then follows another path, then runs to the left of `p` again.  This is the shape of the moves
  between the arcs that represent the turns of a curve diagram at a puncture.
* `CurveDiagram.Winding.windAt_eq_of_lift`: the winding of a path with a known lift.
* `CurveDiagram.Winding.windAt_eq_zero_of_mem_slitPlane`: a path that does not meet the
  half-line from `p` to the right has winding `0`; so has a path that stays below the height of
  `p`, or above it.
* `CurveDiagram.Winding.windAt_eq_of_re_gt`: a path to the right of `p` from below the height
  of `p` to above it has winding `2πi`.
* `CurveDiagram.Winding.windAt_eq_of_homotopy`, `CurveDiagram.Winding.windAt_trans`: the winding
  is unchanged by a homotopy with fixed ends away from `p`, and adds up along a concatenation.
-/

open Set

namespace CurveDiagram.Winding

/-- A path of `ℂ` that avoids `p`, moved by `-p` into `ℂ \ {0}`. -/
noncomputable def shiftPath (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p) :
    Path (⟨x - p, sub_ne_zero.2 fun h ↦ hγ 0 (γ.source.trans h)⟩ : {z : ℂ // z ≠ 0})
      ⟨y - p, sub_ne_zero.2 fun h ↦ hγ 1 (γ.target.trans h)⟩ where
  toFun t := ⟨γ t - p, sub_ne_zero.2 (hγ t)⟩
  continuous_toFun := (γ.continuous.sub continuous_const).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- Moving by `-p` commutes with concatenation. -/
theorem shiftPath_trans (p : ℂ) {x y z : ℂ} (γ : Path x y) (γ' : Path y z) (h : ∀ t, γ t ≠ p)
    (h' : ∀ t, γ' t ≠ p) (h'' : ∀ t, (γ.trans γ') t ≠ p) :
    shiftPath p (γ.trans γ') h'' = (shiftPath p γ h).trans (shiftPath p γ' h') := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change (γ.trans γ') t - p = (((shiftPath p γ h).trans (shiftPath p γ' h')) t : ℂ)
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- A logarithm of `z - p`, continuous on the half-plane `re z < re p`. -/
noncomputable def logAt (p z : ℂ) : ℂ := Complex.log (p - z) + Real.pi * Complex.I

/-- `logAt p z` is a logarithm of `z - p`. -/
theorem exp_logAt {p z : ℂ} (hz : z ≠ p) : Complex.exp (logAt p z) = z - p := by
  rw [logAt, Complex.exp_add, Complex.exp_log (sub_ne_zero.2 hz.symm), Complex.exp_pi_mul_I]
  ring

/-- A point to the left of the line `re z = re p` is not `p`. -/
theorem ne_of_re_lt {p z : ℂ} (h : z.re < p.re) : z ≠ p := fun e ↦ by
  rw [e] at h
  exact lt_irrefl _ h

/-- The end of the lift through `exp` of a path `ρ` of `ℂ \ {0}`, started at `e`. -/
noncomputable def liftEnd {a b : {z : ℂ // z ≠ 0}} (ρ : Path a b) (e : ℂ)
    (he : Complex.exp e = a) : ℂ :=
  Complex.isCoveringMap_exp.liftPath ρ e (ρ.source.trans (Subtype.ext he.symm)) 1

/-- The end of a lift lies over the end of the path. -/
theorem exp_liftEnd {a b : {z : ℂ // z ≠ 0}} (ρ : Path a b) (e : ℂ) (he : Complex.exp e = a) :
    Complex.exp (liftEnd ρ e he) = b := by
  have h := congrArg Subtype.val (congr_fun (Complex.isCoveringMap_exp.liftPath_lifts
    (ρ : C(unitInterval, {z : ℂ // z ≠ 0})) e (ρ.source.trans (Subtype.ext he.symm))) 1)
  exact h.trans (congrArg Subtype.val ρ.target)

/-- The end of a lift depends on the starting point only. -/
theorem liftEnd_congr {a b : {z : ℂ // z ≠ 0}} (ρ : Path a b) {e e' : ℂ}
    (he : Complex.exp e = a) (he' : Complex.exp e' = a) (h : e = e') :
    liftEnd ρ e he = liftEnd ρ e' he' := by
  subst h
  rfl

/-- Equal paths have lifts with the same end. -/
theorem liftEnd_congr_path {a b : {z : ℂ // z ≠ 0}} {ρ ρ' : Path a b} (h : ρ = ρ') (e : ℂ)
    (he : Complex.exp e = a) : liftEnd ρ e he = liftEnd ρ' e he := by
  subst h
  rfl

/-- The lift of a concatenation ends where the lift of the second path, started at the end of the
lift of the first, ends. -/
theorem liftEnd_trans {a b c : {z : ℂ // z ≠ 0}} (ρ : Path a b) (ρ' : Path b c) (e : ℂ)
    (he : Complex.exp e = a) :
    liftEnd (ρ.trans ρ') e he = liftEnd ρ' (liftEnd ρ e he) (exp_liftEnd ρ e he) := by
  have key := Complex.isCoveringMap_exp.liftPath_trans (e := e)
    (Subtype.ext he.symm : a = ⟨Complex.exp e, Complex.exp_ne_zero e⟩) ρ ρ'
  exact (congrArg (fun P : C(unitInterval, ℂ) ↦ P 1) key).trans (Path.target _)

/-- Starting the lift at `e + c` with `exp c = 1` moves its end by `c`. -/
theorem liftEnd_add {a b : {z : ℂ // z ≠ 0}} (ρ : Path a b) (e c : ℂ) (he : Complex.exp e = a)
    (hc : Complex.exp c = 1) (he' : Complex.exp (e + c) = a) :
    liftEnd ρ (e + c) he' = liftEnd ρ e he + c := by
  have P : (ρ : C(unitInterval, {z : ℂ // z ≠ 0})) 0 =
      ⟨Complex.exp e, Complex.exp_ne_zero _⟩ := ρ.source.trans (Subtype.ext he.symm)
  have P' : (ρ : C(unitInterval, {z : ℂ // z ≠ 0})) 0 =
      ⟨Complex.exp (e + c), Complex.exp_ne_zero _⟩ := ρ.source.trans (Subtype.ext he'.symm)
  have hl : (fun t ↦ Complex.isCoveringMap_exp.liftPath (ρ : C(unitInterval, _)) e P t + c) =
      Complex.isCoveringMap_exp.liftPath (ρ : C(unitInterval, _)) (e + c) P' := by
    rw [Complex.isCoveringMap_exp.eq_liftPath_iff]
    refine ⟨(ContinuousMap.continuous _).add continuous_const,
      funext fun t ↦ Subtype.ext ?_, ?_⟩
    · change Complex.exp (Complex.isCoveringMap_exp.liftPath (ρ : C(unitInterval, _)) e P t + c) =
        ((ρ : C(unitInterval, {z : ℂ // z ≠ 0})) t : ℂ)
      rw [Complex.exp_add, hc, mul_one]
      exact congrArg Subtype.val
        (congr_fun (Complex.isCoveringMap_exp.liftPath_lifts (ρ : C(unitInterval, _)) e P) t)
    · rw [Complex.isCoveringMap_exp.liftPath_zero]
  exact (congr_fun hl 1).symm

/-- The lift of a path is known as soon as a continuous lift with the right start is known. -/
theorem liftEnd_eq_of_lift {a b : {z : ℂ // z ≠ 0}} (ρ : Path a b) (e : ℂ)
    (he : Complex.exp e = a) (l : unitInterval → ℂ) (hl : Continuous l)
    (hexp : ∀ t, Complex.exp (l t) = ρ t) (h0 : l 0 = e) : liftEnd ρ e he = l 1 := by
  have P : (ρ : C(unitInterval, {z : ℂ // z ≠ 0})) 0 =
      ⟨Complex.exp e, Complex.exp_ne_zero _⟩ := ρ.source.trans (Subtype.ext he.symm)
  have h : l = Complex.isCoveringMap_exp.liftPath (ρ : C(unitInterval, _)) e P := by
    rw [Complex.isCoveringMap_exp.eq_liftPath_iff]
    exact ⟨hl, funext fun t ↦ Subtype.ext (hexp t), h0⟩
  exact (congr_fun h 1).symm

/-- To the left of `p` the lift of `γ - p` is `logAt p ∘ γ`. -/
theorem liftEnd_shiftPath_of_re_lt (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p)
    (hre : ∀ t, (γ t).re < p.re) (he : Complex.exp (logAt p x) = x - p) :
    liftEnd (shiftPath p γ hγ) (logAt p x) he = logAt p y := by
  rw [liftEnd_eq_of_lift (shiftPath p γ hγ) (logAt p x) he (fun t ↦ logAt p (γ t)) ?_
    (fun t ↦ exp_logAt (hγ t)) (by rw [γ.source]), γ.target]
  show Continuous fun t ↦ Complex.log (p - γ t) + Real.pi * Complex.I
  refine (Continuous.clog (continuous_const.sub γ.continuous) fun t ↦ ?_).add continuous_const
  have h1 : 0 < (p - γ t).re := by
    rw [Complex.sub_re]
    linarith [hre t]
  exact Complex.mem_slitPlane_iff.2 (Or.inl h1)

/-- Two paths with a homotopy that avoids `p` have lifts with the same end. -/
theorem liftEnd_shiftPath_eq_of_homotopy (p : ℂ) {x y : ℂ} {γ₁ γ₂ : Path x y}
    (F : Path.Homotopy γ₁ γ₂) (hF : ∀ q, F q ≠ p) (h₁ : ∀ t, γ₁ t ≠ p) (h₂ : ∀ t, γ₂ t ≠ p)
    (e : ℂ) (he : Complex.exp e = x - p) :
    liftEnd (shiftPath p γ₁ h₁) e he = liftEnd (shiftPath p γ₂ h₂) e he := by
  let G : ContinuousMap.HomotopyRel (shiftPath p γ₁ h₁ : C(unitInterval, {z : ℂ // z ≠ 0}))
      (shiftPath p γ₂ h₂) {0, 1} :=
    { toFun := fun q ↦ ⟨F q - p, sub_ne_zero.2 (hF q)⟩
      continuous_toFun := (F.continuous.sub continuous_const).subtype_mk _
      map_zero_left := fun t ↦ Subtype.ext (congrArg (· - p) (F.apply_zero t))
      map_one_left := fun t ↦ Subtype.ext (congrArg (· - p) (F.apply_one t))
      prop' := fun t s hs ↦ by
        rcases hs with rfl | rfl
        · exact Subtype.ext (congrArg (· - p) ((F.source t).trans γ₁.source.symm))
        · exact Subtype.ext (congrArg (· - p) ((F.target t).trans γ₁.target.symm)) }
  exact Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel ⟨G⟩ e _ _

/-- The winding round `p` of a path that avoids `p`: the end of the lift of `γ - p` through
`exp` from `logAt p x`, less `logAt p y`. -/
noncomputable def windAt (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p) : ℂ :=
  liftEnd (shiftPath p γ hγ) (logAt p x) (exp_logAt (by simpa using hγ 0)) - logAt p y

/-- The winding is a multiple of `2πi`: its exponential is `1`. -/
theorem exp_windAt (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p) :
    Complex.exp (windAt p γ hγ) = 1 := by
  have hy : y ≠ p := by simpa using hγ 1
  rw [windAt, Complex.exp_sub, exp_liftEnd, exp_logAt hy]
  exact div_self (sub_ne_zero.2 hy)

/-- A path that stays to the left of `p` does not wind round `p`. -/
theorem windAt_eq_zero_of_re_lt (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p)
    (hre : ∀ t, (γ t).re < p.re) : windAt p γ hγ = 0 := by
  rw [windAt, liftEnd_shiftPath_of_re_lt p γ hγ hre, sub_self]

/-- The winding does not see a change of the names of the two ends of a path. -/
theorem windAt_cast (p : ℂ) {x y x' y' : ℂ} (γ : Path x y) (hx : x' = x) (hy : y' = y)
    (hγ : ∀ t, γ t ≠ p) : windAt p (γ.cast hx hy) hγ = windAt p γ hγ := by
  subst hx hy
  rfl

/-- The winding of a path of which a lift is known: a continuous `l` with `exp (l t) = γ t - p`
that starts at `logAt p x`. -/
theorem windAt_eq_of_lift (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p)
    (l : unitInterval → ℂ) (hl : Continuous l) (hexp : ∀ t, Complex.exp (l t) = γ t - p)
    (h0 : l 0 = logAt p x) : windAt p γ hγ = l 1 - logAt p y := by
  rw [windAt, liftEnd_eq_of_lift (shiftPath p γ hγ) (logAt p x) _ l hl hexp h0]

/-- The winding round `p` is unchanged by a homotopy, away from `p`, to a path run along a tail
to the left of `p`, then another path, then a second tail to the left of `p`. -/
theorem windAt_eq_of_homotopy_trans (p : ℂ) {x₀ x₁ y₁ y₀ : ℂ} (γ : Path x₀ y₀)
    (γ' : Path x₁ y₁) (t₁ : Path x₀ x₁) (t₂ : Path y₁ y₀) (hγ : ∀ t, γ t ≠ p)
    (hγ' : ∀ t, γ' t ≠ p) (r₁ : ∀ t, (t₁ t).re < p.re) (r₂ : ∀ t, (t₂ t).re < p.re)
    (F : Path.Homotopy γ (t₁.trans (γ'.trans t₂))) (hF : ∀ q, F q ≠ p) :
    windAt p γ hγ = windAt p γ' hγ' := by
  have n₁ : ∀ t, t₁ t ≠ p := fun t ↦ ne_of_re_lt (r₁ t)
  have n₂ : ∀ t, t₂ t ≠ p := fun t ↦ ne_of_re_lt (r₂ t)
  have nQ' : ∀ t, (γ'.trans t₂) t ≠ p := fun t ↦ by
    rw [Path.trans_apply]
    split_ifs
    exacts [hγ' _, n₂ _]
  have nQ : ∀ t, (t₁.trans (γ'.trans t₂)) t ≠ p := fun t ↦ by
    rw [Path.trans_apply]
    split_ifs
    exacts [n₁ _, nQ' _]
  have hx₀ : x₀ ≠ p := by simpa using hγ 0
  have hx₁ : x₁ ≠ p := by simpa using hγ' 0
  have hy₁ : y₁ ≠ p := by simpa using hγ' 1
  have e₀ := exp_logAt hx₀
  have s1 : liftEnd (shiftPath p γ hγ) (logAt p x₀) e₀ =
      liftEnd (shiftPath p (t₁.trans (γ'.trans t₂)) nQ) (logAt p x₀) e₀ :=
    liftEnd_shiftPath_eq_of_homotopy p F hF _ _ _ e₀
  have s2 : liftEnd (shiftPath p (t₁.trans (γ'.trans t₂)) nQ) (logAt p x₀) e₀ =
      liftEnd (shiftPath p t₂ n₂) (liftEnd (shiftPath p γ' hγ')
        (liftEnd (shiftPath p t₁ n₁) (logAt p x₀) e₀) (exp_liftEnd _ _ _))
        (exp_liftEnd _ _ _) := by
    rw [liftEnd_congr_path (shiftPath_trans p t₁ _ n₁ nQ' nQ), liftEnd_trans,
      liftEnd_congr_path (shiftPath_trans p γ' t₂ hγ' n₂ nQ'), liftEnd_trans]
  have s3 : liftEnd (shiftPath p t₁ n₁) (logAt p x₀) e₀ = logAt p x₁ :=
    liftEnd_shiftPath_of_re_lt p t₁ n₁ r₁ e₀
  have s4 : liftEnd (shiftPath p γ' hγ') (liftEnd (shiftPath p t₁ n₁) (logAt p x₀) e₀)
      (exp_liftEnd _ _ _) = logAt p y₁ + windAt p γ' hγ' :=
    (liftEnd_congr (shiftPath p γ' hγ') _ (exp_logAt hx₁) s3).trans
      (add_sub_cancel (logAt p y₁) _).symm
  have hy₁' : Complex.exp (logAt p y₁ + windAt p γ' hγ') = y₁ - p := by
    rw [Complex.exp_add, exp_logAt hy₁, exp_windAt, mul_one]
  have s5 := (liftEnd_congr (shiftPath p t₂ n₂) (exp_liftEnd _ _ _) hy₁' s4).trans
    ((liftEnd_add (shiftPath p t₂ n₂) (logAt p y₁) _ (exp_logAt hy₁) (exp_windAt p γ' hγ')
      hy₁').trans (congrArg (· + windAt p γ' hγ')
        (liftEnd_shiftPath_of_re_lt p t₂ n₂ r₂ (exp_logAt hy₁))))
  change liftEnd (shiftPath p γ hγ) (logAt p x₀) e₀ - logAt p y₀ = windAt p γ' hγ'
  rw [s1, s2, s5]
  ring

/-- The winding round `p` is unchanged by a homotopy with fixed ends away from `p`. -/
theorem windAt_eq_of_homotopy (p : ℂ) {x y : ℂ} {γ₁ γ₂ : Path x y} (F : Path.Homotopy γ₁ γ₂)
    (hF : ∀ q, F q ≠ p) (h₁ : ∀ t, γ₁ t ≠ p) (h₂ : ∀ t, γ₂ t ≠ p) :
    windAt p γ₁ h₁ = windAt p γ₂ h₂ := by
  rw [windAt, windAt, liftEnd_shiftPath_eq_of_homotopy p F hF h₁ h₂]

/-- The winding of a concatenation is the sum of the windings. -/
theorem windAt_trans (p : ℂ) {x y z : ℂ} (γ : Path x y) (γ' : Path y z) (hγ : ∀ t, γ t ≠ p)
    (hγ' : ∀ t, γ' t ≠ p) (h : ∀ t, (γ.trans γ') t ≠ p) :
    windAt p (γ.trans γ') h = windAt p γ hγ + windAt p γ' hγ' := by
  have hx : x ≠ p := by simpa using hγ 0
  have hy : y ≠ p := by simpa using hγ' 0
  have e₀ := exp_logAt hx
  have s1 : liftEnd (shiftPath p (γ.trans γ') h) (logAt p x) e₀ =
      liftEnd (shiftPath p γ' hγ') (liftEnd (shiftPath p γ hγ) (logAt p x) e₀)
        (exp_liftEnd _ _ _) := by
    rw [liftEnd_congr_path (shiftPath_trans p γ γ' hγ hγ' h), liftEnd_trans]
  have s2 : liftEnd (shiftPath p γ hγ) (logAt p x) e₀ = logAt p y + windAt p γ hγ :=
    (add_sub_cancel (logAt p y) _).symm
  have hy' : Complex.exp (logAt p y + windAt p γ hγ) = y - p := by
    rw [Complex.exp_add, exp_logAt hy, exp_windAt, mul_one]
  have s3 := (liftEnd_congr (shiftPath p γ' hγ') (exp_liftEnd _ _ _) hy' s2).trans
    (liftEnd_add (shiftPath p γ' hγ') (logAt p y) _ (exp_logAt hy) (exp_windAt p γ hγ) hy')
  have s4 : windAt p γ' hγ' =
      liftEnd (shiftPath p γ' hγ') (logAt p y) (exp_logAt hy) - logAt p z := rfl
  change liftEnd (shiftPath p (γ.trans γ') h) (logAt p x) e₀ - logAt p z = _
  rw [s1, s3, s4]
  ring

/-- Off the half-line from `p` to the right the lift of `γ - p` is `logAt p ∘ γ`. -/
theorem liftEnd_shiftPath_of_mem_slitPlane (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p)
    (hs : ∀ t, p - γ t ∈ Complex.slitPlane) (he : Complex.exp (logAt p x) = x - p) :
    liftEnd (shiftPath p γ hγ) (logAt p x) he = logAt p y := by
  rw [liftEnd_eq_of_lift (shiftPath p γ hγ) (logAt p x) he (fun t ↦ logAt p (γ t)) ?_
    (fun t ↦ exp_logAt (hγ t)) (by rw [γ.source]), γ.target]
  show Continuous fun t ↦ Complex.log (p - γ t) + Real.pi * Complex.I
  exact (Continuous.clog (continuous_const.sub γ.continuous) hs).add continuous_const

/-- A path that does not meet the half-line from `p` to the right does not wind round `p`. -/
theorem windAt_eq_zero_of_mem_slitPlane (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p)
    (hs : ∀ t, p - γ t ∈ Complex.slitPlane) : windAt p γ hγ = 0 := by
  rw [windAt, liftEnd_shiftPath_of_mem_slitPlane p γ hγ hs, sub_self]

/-- A path that stays below the height of `p` does not wind round `p`. -/
theorem windAt_eq_zero_of_im_lt (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p)
    (him : ∀ t, (γ t).im < p.im) : windAt p γ hγ = 0 :=
  windAt_eq_zero_of_mem_slitPlane p γ hγ fun t ↦ Complex.mem_slitPlane_iff.2 (Or.inr (by
    rw [Complex.sub_im]
    exact (sub_pos.2 (him t)).ne'))

/-- A path that stays above the height of `p` does not wind round `p`. -/
theorem windAt_eq_zero_of_im_gt (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p)
    (him : ∀ t, p.im < (γ t).im) : windAt p γ hγ = 0 :=
  windAt_eq_zero_of_mem_slitPlane p γ hγ fun t ↦ Complex.mem_slitPlane_iff.2 (Or.inr (by
    rw [Complex.sub_im]
    exact (sub_neg.2 (him t)).ne))

/-- Below the height of `p` the logarithm `logAt p` of `z - p` is the principal one plus
`2πi`. -/
theorem logAt_of_im_lt {p z : ℂ} (h : z.im < p.im) :
    logAt p z = Complex.log (z - p) + 2 * Real.pi * Complex.I := by
  have hn : (z - p).im < 0 := by
    rw [Complex.sub_im]
    exact sub_neg.2 h
  have e : p - z = -(z - p) := (neg_sub z p).symm
  rw [logAt, e, Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hn]
  push_cast
  ring

/-- Above the height of `p` the logarithm `logAt p` of `z - p` is the principal one. -/
theorem logAt_of_im_gt {p z : ℂ} (h : p.im < z.im) : logAt p z = Complex.log (z - p) := by
  have hn : 0 < (z - p).im := by
    rw [Complex.sub_im]
    exact sub_pos.2 h
  have e : p - z = -(z - p) := (neg_sub z p).symm
  rw [logAt, e, Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hn]
  push_cast
  ring

/-- A path to the right of `p` that starts below the height of `p` and ends above it winds once
round `p`, in the positive sense. -/
theorem windAt_eq_of_re_gt (p : ℂ) {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ p)
    (hre : ∀ t, p.re < (γ t).re) (hx : x.im < p.im) (hy : p.im < y.im) :
    windAt p γ hγ = 2 * Real.pi * Complex.I := by
  rw [windAt_eq_of_lift p γ hγ (fun t ↦ Complex.log (γ t - p) + 2 * Real.pi * Complex.I) ?_
    (fun t ↦ ?_) (by rw [γ.source, logAt_of_im_lt hx]), γ.target, logAt_of_im_gt hy]
  · ring
  · refine (Continuous.clog (γ.continuous.sub continuous_const) fun t ↦ ?_).add continuous_const
    exact Complex.mem_slitPlane_iff.2 (Or.inl (by
      change 0 < (γ t - p).re
      rw [Complex.sub_re]
      exact sub_pos.2 (hre t)))
  · rw [Complex.exp_add, Complex.exp_log (sub_ne_zero.2 (hγ t)), Complex.exp_two_pi_mul_I, mul_one]

end CurveDiagram.Winding
