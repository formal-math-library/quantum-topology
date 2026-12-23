import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# The number of turns of a curve in the punctured plane

A continuous curve `γ : ℝ → ℂ` without zeros has a continuous logarithm. Between two parameters
`a` and `b` it turns about the origin by the variation of the imaginary part of that logarithm,
divided by `2π`. This number is additive in the parameters and in products of curves, is an
integer when the values at the two ends agree, and does not change under homotopies with fixed
ends. These facts tell framings of curves apart.

## Main definitions

* `CobordismLow.winding γ a b`: the number of turns of `γ` between `a` and `b`.

## Main results

* `CobordismLow.winding_add`, `CobordismLow.winding_mul`: additivity.
* `CobordismLow.winding_square`, `CobordismLow.winding_eq_of_homotopy`: homotopy invariance.
* `CobordismLow.winding_eq_intCast`: a closed curve turns an integral number of times.
-/

open Set Topology Complex
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

variable {A : Type*} [TopologicalSpace A]

/-- A continuous function without zeros on a simply connected, locally path connected space has a
continuous logarithm. -/
theorem exists_continuous_lift [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {γ : A → ℂ}
    (hγ : Continuous γ) (hne : ∀ a, γ a ≠ 0) :
    ∃ L : A → ℂ, Continuous L ∧ ∀ a, exp (L a) = γ a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨γ, hγ⟩
    (a₀ := a₀) (exp_log (hne a₀)) (fun a ↦ by simpa using hne a)
  exact ⟨L, map_continuous L, congrFun hL⟩

/-- Two continuous logarithms of the same function differ by a constant on a preconnected set. -/
theorem lift_sub_eq_of_eqOn {L L' : A → ℂ} {s : Set A} (hs : IsPreconnected s)
    (hL : ContinuousOn L s) (hL' : ContinuousOn L' s)
    (h : ∀ a ∈ s, exp (L a) = exp (L' a)) {a b : A} (ha : a ∈ s) (hb : b ∈ s) :
    L a - L' a = L b - L' b := by
  have hmaps : MapsTo (fun x ↦ L x - L' x) s
      (AddSubgroup.zmultiples (2 * π * I) : Set ℂ) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1
      (show exp (L x - L' x) = 1 by rw [exp_sub, h x hx, div_self (exp_ne_zero _)])
    exact ⟨n, by simp [hn]⟩
  exact hs.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I) : Set ℂ))
    (isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples _))
    (hL.sub hL') hmaps ha hb

open scoped Classical in
/-- The number of turns about the origin of the curve `γ` between the parameters `a` and `b`: the
variation of the imaginary part of a continuous logarithm of `γ`, divided by `2π`, and zero if
there is no such logarithm. -/
def winding (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  if h : ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, exp (L t) = γ t then
    (h.choose b - h.choose a).im / (2 * π)
  else 0

variable {γ δ : ℝ → ℂ} {a b c : ℝ}

/-- Any continuous logarithm computes the number of turns. -/
theorem winding_eq_of_lift {L : ℝ → ℂ} (hL : Continuous L) (h : ∀ t, exp (L t) = γ t) :
    winding γ a b = (L b - L a).im / (2 * π) := by
  have hex : ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, exp (L t) = γ t := ⟨L, hL, h⟩
  have := lift_sub_eq_of_eqOn isPreconnected_univ hex.choose_spec.1.continuousOn hL.continuousOn
    (fun t _ ↦ (hex.choose_spec.2 t).trans (h t).symm) (mem_univ b) (mem_univ a)
  rw [winding, dif_pos hex]
  congr 2
  linear_combination this

/-- The curve run backwards turns by the opposite amount. -/
theorem winding_swap : winding γ b a = -winding γ a b := by
  unfold winding
  split_ifs <;> simp [neg_div', neg_sub]

/-- The number of turns is additive in the parameters. -/
theorem winding_add : winding γ a b + winding γ b c = winding γ a c := by
  unfold winding
  split_ifs
  · simp only [sub_im]
    ring
  · simp

/-- The turns of a product of two curves are the sum of their turns. -/
theorem winding_mul (hγ : Continuous γ) (hγ0 : ∀ t, γ t ≠ 0) (hδ : Continuous δ)
    (hδ0 : ∀ t, δ t ≠ 0) :
    winding (fun t ↦ γ t * δ t) a b = winding γ a b + winding δ a b := by
  obtain ⟨L, hL, hLe⟩ := exists_continuous_lift hγ hγ0
  obtain ⟨L', hL', hLe'⟩ := exists_continuous_lift hδ hδ0
  rw [winding_eq_of_lift hL hLe, winding_eq_of_lift hL' hLe',
    winding_eq_of_lift (hL.add hL') fun t ↦ by rw [Pi.add_apply, exp_add, hLe, hLe']]
  simp only [Pi.add_apply, sub_im, add_im]
  ring

/-- A constant curve does not turn. -/
theorem winding_const {z : ℂ} (hz : z ≠ 0) : winding (fun _ ↦ z) a b = 0 := by
  simp [winding_eq_of_lift (L := fun _ ↦ log z) continuous_const fun _ ↦ exp_log hz]

/-- A curve and a nonzero constant multiple of it turn by the same amount. -/
theorem winding_const_mul {z : ℂ} (hz : z ≠ 0) (hγ : Continuous γ) (hγ0 : ∀ t, γ t ≠ 0) :
    winding (fun t ↦ z * γ t) a b = winding γ a b := by
  rw [winding_mul continuous_const (fun _ ↦ hz) hγ hγ0, winding_const hz, zero_add]

/-- The number of turns depends only on the values of the curve between the two parameters. -/
theorem winding_congr (hγ : Continuous γ) (hγ0 : ∀ t, γ t ≠ 0) (hδ : Continuous δ)
    (hδ0 : ∀ t, δ t ≠ 0) (h : EqOn γ δ (uIcc a b)) : winding γ a b = winding δ a b := by
  obtain ⟨L, hL, hLe⟩ := exists_continuous_lift hγ hγ0
  obtain ⟨L', hL', hLe'⟩ := exists_continuous_lift hδ hδ0
  rw [winding_eq_of_lift hL hLe, winding_eq_of_lift hL' hLe']
  have := lift_sub_eq_of_eqOn isPreconnected_uIcc hL.continuousOn hL'.continuousOn
    (fun t ht ↦ by rw [hLe, hLe', h ht]) right_mem_uIcc left_mem_uIcc
  congr 2
  linear_combination this

/-- A curve given by its modulus and a continuous angle turns by the variation of the angle. -/
theorem winding_polar {r θ : ℝ → ℝ} (hr : Continuous r) (hr0 : ∀ t, 0 < r t) (hθ : Continuous θ)
    (h : ∀ t, γ t = r t * exp (θ t * I)) : winding γ a b = (θ b - θ a) / (2 * π) := by
  rw [winding_eq_of_lift (L := fun t ↦ (Real.log (r t) : ℂ) + θ t * I)
    ((continuous_ofReal.comp (hr.log fun t ↦ (hr0 t).ne')).add
      ((continuous_ofReal.comp hθ).mul continuous_const))
    fun t ↦ by rw [h, exp_add, ← ofReal_exp, Real.exp_log (hr0 t)]]
  simp

/-- The loop that goes `n` times around the origin turns `n` times. -/
theorem winding_exp_int (n : ℤ) :
    winding (fun t : ℝ ↦ exp ((2 * π * n * t : ℝ) * I)) 0 1 = n := by
  rw [winding_polar (r := fun _ ↦ 1) (θ := fun t ↦ 2 * π * n * t) continuous_const
    (fun _ ↦ one_pos) (by fun_prop) fun t ↦ by simp]
  field_simp [Real.pi_ne_zero]
  simp

/-- A curve that avoids the negative real axis turns by the variation of its principal
argument. -/
theorem winding_eq_arg_sub (hγ : Continuous γ) (hγ0 : ∀ t, γ t ≠ 0)
    (h : ∀ t ∈ uIcc a b, γ t ∈ slitPlane) :
    winding γ a b = ((γ b).arg - (γ a).arg) / (2 * π) := by
  obtain ⟨L, hL, hLe⟩ := exists_continuous_lift hγ hγ0
  rw [winding_eq_of_lift hL hLe]
  have := lift_sub_eq_of_eqOn isPreconnected_uIcc hL.continuousOn
    (hγ.continuousOn.clog h) (fun t ht ↦ by rw [hLe, exp_log (slitPlane_ne_zero (h t ht))])
    right_mem_uIcc left_mem_uIcc
  have him := congrArg Complex.im this
  simp only [sub_im, log_im] at him
  rw [sub_im]
  congr 1
  linarith

/-- A curve in the open right half-plane with equal directions at both ends does not turn. -/
theorem winding_eq_zero_of_re_pos (hγ : Continuous γ) (hγ0 : ∀ t, γ t ≠ 0)
    (h : ∀ t ∈ uIcc a b, 0 < (γ t).re) (harg : (γ a).arg = (γ b).arg) : winding γ a b = 0 := by
  rw [winding_eq_arg_sub hγ hγ0 fun t ht ↦ Or.inl (h t ht), harg, sub_self, zero_div]

/-- A curve whose values at two parameters agree turns an integral number of times between
them. -/
theorem winding_eq_intCast (hγ : Continuous γ) (hγ0 : ∀ t, γ t ≠ 0) (h : γ a = γ b) :
    ∃ n : ℤ, winding γ a b = n := by
  obtain ⟨L, hL, hLe⟩ := exists_continuous_lift hγ hγ0
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((hLe b).trans (h.symm.trans (hLe a).symm))
  refine ⟨n, ?_⟩
  rw [winding_eq_of_lift hL hLe, hn]
  simp [Real.pi_ne_zero]

/-- Around the boundary of a square in the parameters, a continuous family of nonvanishing
vectors does not turn. -/
theorem winding_square {H : ℝ → ℝ → ℂ} (hH : Continuous fun x : ℝ × ℝ ↦ H x.1 x.2)
    (hne : ∀ τ t, H τ t ≠ 0) (τ₀ τ₁ : ℝ) :
    winding (fun τ ↦ H τ a) τ₀ τ₁ + winding (H τ₁) a b =
      winding (H τ₀) a b + winding (fun τ ↦ H τ b) τ₀ τ₁ := by
  obtain ⟨L, hL, hLe⟩ := exists_continuous_lift hH fun x ↦ hne x.1 x.2
  rw [winding_eq_of_lift (L := fun τ ↦ L (τ, a)) (by fun_prop) fun τ ↦ hLe (τ, a),
    winding_eq_of_lift (L := fun t ↦ L (τ₁, t)) (by fun_prop) fun t ↦ hLe (τ₁, t),
    winding_eq_of_lift (L := fun t ↦ L (τ₀, t)) (by fun_prop) fun t ↦ hLe (τ₀, t),
    winding_eq_of_lift (L := fun τ ↦ L (τ, b)) (by fun_prop) fun τ ↦ hLe (τ, b)]
  simp only [sub_im]
  ring

/-- Homotopic curves with the same fixed ends turn by the same amount. -/
theorem winding_eq_of_homotopy {H : ℝ → ℝ → ℂ} (hH : Continuous fun x : ℝ × ℝ ↦ H x.1 x.2)
    (hne : ∀ τ t, H τ t ≠ 0) (ha : ∀ τ, H τ a = H 0 a) (hb : ∀ τ, H τ b = H 0 b) (τ : ℝ) :
    winding (H τ) a b = winding (H 0) a b := by
  have := winding_square (a := a) (b := b) hH hne 0 τ
  simpa [ha, hb, winding_const (hne 0 a), winding_const (hne 0 b)] using this

/-- Homotopic closed curves turn by the same amount. -/
theorem winding_eq_of_homotopy_loop {H : ℝ → ℝ → ℂ} (hH : Continuous fun x : ℝ × ℝ ↦ H x.1 x.2)
    (hne : ∀ τ t, H τ t ≠ 0) (hloop : ∀ τ, H τ a = H τ b) (τ : ℝ) :
    winding (H τ) a b = winding (H 0) a b := by
  have h := winding_square (a := a) (b := b) hH hne 0 τ
  simp only [hloop] at h
  linarith

end CobordismLow
