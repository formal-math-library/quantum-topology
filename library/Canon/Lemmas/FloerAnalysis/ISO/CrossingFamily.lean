/-
Crossing numbers under a continuous family of homeomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CutFunction

/-!
# Crossing numbers and isotopies

When a cut is carried by the end of an isotopy, the crossing number of a path whose start the
isotopy fixes changes by the change of the collapse map along the track of the end of the path.

## Main results

* `FloerAnalysis.Isotopy.change_comp_family`
* `FloerAnalysis.Isotopy.change_inverse_track`
* `FloerAnalysis.Isotopy.crossing_comp_eq_self`: nothing changes when both ends are fixed.
-/

open Set Filter Topology unitInterval

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X]

/-- The change along a reversed path. -/
theorem change_symm (f : C(X, AddCircle (1 : ℝ))) {x y : X} (γ : Path x y) :
    change f γ.symm = -change f γ := by
  obtain ⟨h, hh⟩ : ∃ h : C(I, ℝ), ∀ t, (h t : AddCircle (1 : ℝ)) = f (γ t) := by
    have hp : (f.comp γ.toContinuousMap) 0 = ((realPreimage (f x) : ℝ) : AddCircle (1 : ℝ)) := by
      simp [coe_realPreimage]
    exact ⟨_, fun t => congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts
      (f.comp γ.toContinuousMap) (realPreimage (f x)) hp) t⟩
  rw [change_eq_sub f γ h hh, change_eq_sub f γ.symm (h.comp ⟨σ, continuous_symm⟩) fun t => hh _]
  simp

/-- The change along a constant path. -/
theorem change_eq_zero_of_forall_eq (f : C(X, AddCircle (1 : ℝ))) {x y : X} (γ : Path x y)
    (h : ∀ t, γ t = x) : change f γ = 0 := by
  rw [change_eq_sub f γ (ContinuousMap.const I (realPreimage (f x))) fun t => ?_]
  · simp
  · simp [h t, coe_realPreimage]

/-- A map of the square to the circle lifts to the line. -/
theorem exists_lift_square (f : C(X, AddCircle (1 : ℝ))) (K : C(I × I, X)) :
    ∃ L : C(I × I, ℝ), ∀ p, (L p : AddCircle (1 : ℝ)) = f (K p) := by
  set cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let row : C(I, AddCircle (1 : ℝ)) := f.comp (K.comp ⟨fun t => (0, t), by fun_prop⟩)
  have hp : row 0 = ((realPreimage (row 0) : ℝ) : AddCircle (1 : ℝ)) :=
    (coe_realPreimage _).symm
  have hrow : ∀ t, (f.comp K) (0, t) = ((cov.liftPath row _ hp t : ℝ) : AddCircle (1 : ℝ)) :=
    fun t => (congrFun (cov.liftPath_lifts row _ hp) t).symm
  exact ⟨cov.liftHomotopy (f.comp K) (cov.liftPath row _ hp) hrow,
    fun p => congrFun (cov.liftHomotopy_lifts (f.comp K) _ hrow) p⟩

variable {e : I → X ≃ₜ X} (he : Continuous fun p : I × X => e p.1 p.2) (he0 : ∀ z, e 0 z = z)
include he he0

/-- The change of a circle map composed with the end of an isotopy along a path whose start the
isotopy fixes: the change along the path and along the track of its end. -/
theorem change_comp_family (f : C(X, AddCircle (1 : ℝ))) {x y : X} (hx : ∀ t, e t x = x)
    (γ : Path x y) (r : Path y (e 1 y)) (hr : ∀ t, r t = e t y) :
    change (f.comp ⟨e 1, (e 1).continuous⟩) γ = change f γ + change f r := by
  let K : C(I × I, X) :=
    ⟨fun p => e p.1 (γ p.2), he.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩
  obtain ⟨L, hL⟩ := exists_lift_square f K
  let top : C(I, ℝ) := L.comp ⟨fun t => (1, t), by fun_prop⟩
  let bot : C(I, ℝ) := L.comp ⟨fun t => (0, t), by fun_prop⟩
  let right : C(I, ℝ) := L.comp ⟨fun t => (t, 1), by fun_prop⟩
  let left : C(I, ℝ) := L.comp ⟨fun t => (t, 0), by fun_prop⟩
  rw [change_eq_sub (f.comp ⟨e 1, (e 1).continuous⟩) γ top fun t => hL (1, t),
    change_eq_sub f γ bot fun t => (hL (0, t)).trans (by simp [K, he0]),
    change_eq_sub f r right fun t => (hL (t, 1)).trans (by simp [K, hr])]
  have hl := sub_eq_sub_of_coe_eq (h := left) (h' := ContinuousMap.const I (realPreimage (f x)))
    fun t => (hL (t, 0)).trans (by simp [K, hx, coe_realPreimage])
  simp only [top, bot, right, left, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, sub_self] at hl ⊢
  linarith

/-- When the inverse isotopy drags `q₀` to `y` along `τ`, the track of `y` is the reverse of `τ`
for every circle map. -/
theorem change_inverse_track (f : C(X, AddCircle (1 : ℝ))) {q₀ y : X} (τ : Path q₀ y)
    (hτ : ∀ t, e t (τ t) = q₀) (r : Path y (e 1 y)) (hr : ∀ t, r t = e t y) :
    change f r = -change f τ := by
  let K : C(I × I, X) :=
    ⟨fun p => e p.1 (τ p.2), he.comp (continuous_fst.prodMk (τ.continuous.comp continuous_snd))⟩
  obtain ⟨L, hL⟩ := exists_lift_square f K
  let bot : C(I, ℝ) := L.comp ⟨fun t => (0, t), by fun_prop⟩
  let right : C(I, ℝ) := L.comp ⟨fun t => (t, 1), by fun_prop⟩
  let diag : C(I, ℝ) := L.comp ⟨fun t => (t, t), by fun_prop⟩
  rw [change_eq_sub f τ bot fun t => (hL (0, t)).trans (by simp [K, he0]),
    change_eq_sub f r right fun t => (hL (t, 1)).trans (by simp [K, hr])]
  have hd := sub_eq_sub_of_coe_eq (h := diag) (h' := ContinuousMap.const I (realPreimage (f q₀)))
    fun t => (hL (t, t)).trans (by simp [K, hτ, coe_realPreimage])
  simp only [bot, right, diag, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, sub_self] at hd ⊢
  linarith

/-- The crossing number with the carried cut does not change when both ends of the path are
fixed by the isotopy. -/
theorem crossing_comp_eq_self {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) {x y : X}
    (hx : ∀ t, e t x = x) (hy : ∀ t, e t y = y) (γ : Path x y) :
    crossing (h.comp_homeomorph (e 1)) γ = crossing h γ := by
  have hyy : e 1 y = y := hy 1
  let r : Path y (e 1 y) := (Path.refl y).cast rfl hyy
  have hr : ∀ t, r t = e t y := fun t => by simp [r, hy t]
  have hc := change_comp_family he he0 h.circleMap hx γ r hr
  rw [change_eq_zero_of_forall_eq h.circleMap r fun t => by simp [r], add_zero] at hc
  show change (h.circleMap.comp ⟨e 1, (e 1).continuous⟩) γ - (c (e 1 y) - c (e 1 x)) = _
  rw [hc, hyy, hx 1]
  rfl

end FloerAnalysis.Isotopy
