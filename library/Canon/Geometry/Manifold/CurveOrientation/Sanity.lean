import Canon.Geometry.Manifold.CurveOrientation
import Canon.Lemmas.Geometry.Manifold.CurveOrientation.Circle
import Canon.Lemmas.Geometry.Manifold.CurveOrientation.Cross
import Canon.Lemmas.Geometry.Manifold.CurveOrientation.Line

/-!
# Tests for orientations of a curve

General facts: an orientation is determined by any orientation contained in it, its opposite is
another orientation whose opposite it is, and a subset with an orientation is a smooth curve
through each of its points, all charts running inside it.

On the real line: the open unit interval has exactly two orientations, the increasing and the
decreasing one, which are opposite to one another; two of its orientations with a common chart are
equal; the closed unit interval, which has ends, and a one-point subset have no orientation, and
the empty subset has exactly one.

In the plane: the unit circle, a loop in a surface, has exactly two orientations, the
counterclockwise and the clockwise one, which are opposite to one another; its charts all turn
counterclockwise or all turn clockwise, and two of its orientations are equal or opposite; the
map `t ↦ x e^{it}` is a chart of the counterclockwise orientation and not of the clockwise one,
the map `t ↦ e^{-it}` the other way round, and an orientation is the counterclockwise one
exactly when `t ↦ e^{it}` is one of its charts; a one-point subset of the plane has no
orientation, and neither has the cross made of the two segments of the axes from `-1` to `1` and
from `-i` to `i`, where four arcs meet at the origin.
-/

namespace Manifold.CurveOrientation

open Set Topology
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {C : Set M}

/-- An orientation all of whose charts are charts of a second orientation is equal to it: the
family of charts is maximal. -/
theorem eq_of_subset {o o' : CurveOrientation I C} (h : o.charts ⊆ o'.charts) : o = o' :=
  eq_of_charts_subset h

/-- The opposite of the opposite orientation is the orientation. -/
theorem reverse_reverse_eq (o : CurveOrientation I C) : o.reverse.reverse = o :=
  o.reverse_reverse

/-- On a nonempty curve the opposite orientation is a different orientation. -/
theorem reverse_ne (o : CurveOrientation I C) (hC : C.Nonempty) : o.reverse ≠ o :=
  o.reverse_ne_self hC

/-- A chart of an orientation, run backwards, is a chart of the opposite orientation. -/
theorem comp_neg_mem_charts_reverse (o : CurveOrientation I C) {γ : ℝ → M} (hγ : γ ∈ o.charts) :
    (fun t => γ (-t)) ∈ o.reverse.charts := by
  change (fun t => γ (- -t)) ∈ o.charts
  simp only [neg_neg]
  exact hγ

/-- A subset with an orientation is a smooth curve through each of its points. -/
theorem isCurveAt_of_mem (o : CurveOrientation I C) {x : M} (hx : x ∈ C) :
    IsCurveAt I C x (Ioo (-1) 1) :=
  o.isCurveAt hx

/-- The charts of an orientation run inside the curve. -/
theorem mem_of_mem_charts (o : CurveOrientation I C) {γ : ℝ → M} (hγ : γ ∈ o.charts) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : γ t ∈ C :=
  (o.isLocalParam γ hγ).mem ht

/-- A chart of an orientation and the same chart run backwards never belong to the same
orientation. -/
theorem comp_neg_notMem_charts (o : CurveOrientation I C) {γ : ℝ → M} (hγ : γ ∈ o.charts) :
    (fun t => γ (-t)) ∉ o.charts := fun hγ' => by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have hco := o.isCodirectedAt γ hγ _ hγ' 0 h0 0 h0 (by simp)
  refine not_isCodirectedAt_comp_neg ((o.isLocalParam γ hγ).mdifferentiableAt h0)
    ((o.isLocalParam γ hγ).velocity_ne_zero h0) ?_
  rw [neg_zero]
  exact hco

end General

section Line

open Manifold.RealLine

/-- The open unit interval of the real line has an orientation. -/
theorem nonempty_Ioo : Nonempty (CurveOrientation 𝓘(ℝ, ℝ) (Ioo (0 : ℝ) 1)) :=
  ⟨dirOrientation 1 one_ne_zero isOpen_Ioo⟩

/-- The charts of an orientation of the open unit interval take their values, on the open
interval from `-1` to `1`, in the open unit interval. -/
theorem image_subset_Ioo (o : CurveOrientation 𝓘(ℝ, ℝ) (Ioo (0 : ℝ) 1)) :
    ∀ γ ∈ o.charts, γ '' Ioo (-1) 1 ⊆ Ioo 0 1 := by
  rintro γ hγ _ ⟨t, ht, rfl⟩
  exact o.mem_of_mem_charts hγ ht

/-- In an orientation of the open unit interval the charts are all increasing or all
decreasing. -/
theorem deriv_pos_or_deriv_neg (o : CurveOrientation 𝓘(ℝ, ℝ) (Ioo (0 : ℝ) 1)) :
    (∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv γ s) ∨
      ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, deriv γ s < 0 := by
  rcases deriv_pos_or_neg_of_family isPreconnected_Ioo o.isLocalParam o.exists_mem
    o.isCodirectedAt with h | h
  · exact Or.inl fun γ hγ s hs => by simpa using h γ hγ s hs
  · exact Or.inr fun γ hγ s hs => by simpa using h γ hγ s hs

/-- Two orientations of the open unit interval with a common chart are equal. -/
theorem eq_of_inter_nonempty (o o' : CurveOrientation 𝓘(ℝ, ℝ) (Ioo (0 : ℝ) 1))
    (h : (o.charts ∩ o'.charts).Nonempty) : o = o' := by
  obtain ⟨γ, hγ, hγ'⟩ := h
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  rcases eq_dirOrientation_one_or_neg_one isOpen_Ioo isPreconnected_Ioo o with h1 | h1 <;>
    rcases eq_dirOrientation_one_or_neg_one isOpen_Ioo isPreconnected_Ioo o' with h2 | h2
  · rw [h1, h2]
  · rw [h1] at hγ
    rw [h2] at hγ'
    have := hγ.2 0 h0
    have := hγ'.2 0 h0
    linarith
  · rw [h1] at hγ
    rw [h2] at hγ'
    have := hγ.2 0 h0
    have := hγ'.2 0 h0
    linarith
  · rw [h1, h2]

/-- The open unit interval has exactly two orientations. -/
theorem exists_two_Ioo : ∃ o o' : CurveOrientation 𝓘(ℝ, ℝ) (Ioo (0 : ℝ) 1),
    o ≠ o' ∧ ∀ o'', o'' = o ∨ o'' = o' :=
  ⟨dirOrientation 1 one_ne_zero isOpen_Ioo, dirOrientation (-1) (neg_ne_zero.2 one_ne_zero)
    isOpen_Ioo, dirOrientation_ne_neg isOpen_Ioo ⟨1 / 2, by norm_num, by norm_num⟩ one_ne_zero,
    eq_dirOrientation_one_or_neg_one isOpen_Ioo isPreconnected_Ioo⟩

/-- The opposite of the increasing orientation of the open unit interval is the decreasing
one. -/
theorem reverse_dirOrientation_one :
    (dirOrientation 1 one_ne_zero (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1))).reverse =
      dirOrientation (-1) (neg_ne_zero.2 one_ne_zero) isOpen_Ioo :=
  reverse_dirOrientation isOpen_Ioo one_ne_zero

/-- The affine map `t ↦ t / 4 + 1 / 2` is a chart of the increasing orientation of the open unit
interval and not of the decreasing one. -/
theorem affine_mem_charts :
    (fun t : ℝ => 1 / 4 * t + 1 / 2) ∈
        (dirOrientation 1 one_ne_zero (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1))).charts ∧
      (fun t : ℝ => 1 / 4 * t + 1 / 2) ∉
        (dirOrientation (-1) (neg_ne_zero.2 one_ne_zero)
          (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1))).charts := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  constructor
  · refine ⟨isLocalParam_affine (by norm_num) ?_, fun s _ => ?_⟩
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact Ioo_subset_Ioo (by norm_num) (by norm_num)
    · rw [deriv_affine]
      norm_num
  · intro h
    have := h.2 0 h0
    rw [deriv_affine] at this
    norm_num at this

/-- The closed unit interval has no orientation: at its ends it is not a curve without ends. -/
theorem isEmpty_Icc : IsEmpty (CurveOrientation 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1)) :=
  ⟨fun o => not_isCurveAt_of_subset_Ici (fun _ hy => hy.1) (o.isCurveAt ⟨le_rfl, zero_le_one⟩)⟩

/-- A one-point subset of the real line has no orientation: no chart passes through the
point. -/
theorem isEmpty_singleton : IsEmpty (CurveOrientation 𝓘(ℝ, ℝ) ({0} : Set ℝ)) :=
  ⟨fun o => by
    obtain ⟨γ, hγ, -⟩ := o.exists_mem 0 rfl
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
    have h2 : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e1 : γ 0 = 0 := o.mem_of_mem_charts hγ h0
    have e2 : γ (1 / 2) = 0 := o.mem_of_mem_charts hγ h2
    have := (o.isLocalParam γ hγ).1.injOn h0 h2 (e1.trans e2.symm)
    norm_num at this⟩

/-- The empty subset of the real line has exactly one orientation, the one without charts. -/
theorem nonempty_and_subsingleton_empty :
    Nonempty (CurveOrientation 𝓘(ℝ, ℝ) (∅ : Set ℝ)) ∧
      Subsingleton (CurveOrientation 𝓘(ℝ, ℝ) (∅ : Set ℝ)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have hempty : ∀ o : CurveOrientation 𝓘(ℝ, ℝ) (∅ : Set ℝ), o.charts = ∅ := fun o =>
    eq_empty_of_forall_notMem fun γ hγ => (o.mem_of_mem_charts hγ h0).elim
  exact ⟨⟨dirOrientation 1 one_ne_zero isOpen_empty⟩,
    ⟨fun o o' => ext_charts ((hempty o).trans (hempty o').symm)⟩⟩

end Line

section Circle

/-- The unit circle of the plane has an orientation. -/
theorem nonempty_sphere : Nonempty (CurveOrientation 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1)) :=
  ⟨PlaneCircle.dirOrientation 1 one_ne_zero⟩

/-- The unit circle of the plane has exactly two orientations. -/
theorem exists_two_sphere : ∃ o o' : CurveOrientation 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1),
    o ≠ o' ∧ ∀ o'', o'' = o ∨ o'' = o' :=
  ⟨PlaneCircle.dirOrientation 1 one_ne_zero,
    PlaneCircle.dirOrientation (-1) (neg_ne_zero.2 one_ne_zero),
    PlaneCircle.dirOrientation_ne_neg one_ne_zero, PlaneCircle.eq_dirOrientation_one_or_neg_one⟩

/-- In an orientation of the unit circle the charts all turn counterclockwise or all turn
clockwise: the angular speed `γ.re * γ'.im - γ.im * γ'.re` of the charts `γ` is positive
throughout or negative throughout. -/
theorem turn_pos_or_turn_neg (o : CurveOrientation 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1)) :
    (∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1,
        0 < (γ s).re * (deriv γ s).im - (γ s).im * (deriv γ s).re) ∨
      ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1,
        (γ s).re * (deriv γ s).im - (γ s).im * (deriv γ s).re < 0 := by
  rcases PlaneCircle.eq_dirOrientation_one_or_neg_one o with rfl | rfl
  · refine Or.inl fun γ hγ s hs => ?_
    have := (PlaneCircle.mem_charts_dirOrientation.1 hγ).2 s hs
    linarith
  · refine Or.inr fun γ hγ s hs => ?_
    have := (PlaneCircle.mem_charts_dirOrientation.1 hγ).2 s hs
    linarith

/-- Two orientations of the unit circle are equal or opposite to one another. -/
theorem eq_or_eq_reverse_sphere (o o' : CurveOrientation 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1)) :
    o' = o ∨ o' = o.reverse := by
  rcases PlaneCircle.eq_dirOrientation_one_or_neg_one o with rfl | rfl <;>
    rcases PlaneCircle.eq_dirOrientation_one_or_neg_one o' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (PlaneCircle.reverse_dirOrientation one_ne_zero).symm
  · exact Or.inr PlaneCircle.reverse_dirOrientation_neg_one.symm
  · exact Or.inl rfl

/-- The opposite of the counterclockwise orientation of the unit circle is the clockwise one. -/
theorem reverse_counterclockwise :
    (PlaneCircle.dirOrientation 1 one_ne_zero).reverse =
      PlaneCircle.dirOrientation (-1) (neg_ne_zero.2 one_ne_zero) :=
  PlaneCircle.reverse_dirOrientation one_ne_zero

/-- For each point `x` of the unit circle the map `t ↦ x e^{it}`, which turns counterclockwise,
is a chart of the counterclockwise orientation of the circle and not of the clockwise one. -/
theorem mul_exp_mem_charts {x : ℂ} (hx : ‖x‖ = 1) :
    (fun t : ℝ => x * Complex.exp (t * Complex.I)) ∈
        (PlaneCircle.dirOrientation 1 one_ne_zero).charts ∧
      (fun t : ℝ => x * Complex.exp (t * Complex.I)) ∉
        (PlaneCircle.dirOrientation (-1) (neg_ne_zero.2 one_ne_zero)).charts :=
  ⟨PlaneCircle.mul_exp_mem_charts hx,
    PlaneCircle.notMem_charts_neg_one (PlaneCircle.mul_exp_mem_charts hx)⟩

/-- The map `t ↦ e^{-it}`, which turns clockwise, is a chart of the clockwise orientation of the
unit circle and not of the counterclockwise one. -/
theorem exp_neg_mem_charts :
    (fun t : ℝ => Complex.exp (-(t * Complex.I))) ∈
        (PlaneCircle.dirOrientation (-1) (neg_ne_zero.2 one_ne_zero)).charts ∧
      (fun t : ℝ => Complex.exp (-(t * Complex.I))) ∉
        (PlaneCircle.dirOrientation 1 one_ne_zero).charts := by
  have e : (fun t : ℝ => Complex.exp (-(t * Complex.I))) =
      fun t : ℝ => (fun u : ℝ => (1 : ℂ) * Complex.exp (u * Complex.I)) (-t) := by
    funext t
    simp
  have hm := comp_neg_mem_charts_reverse _ (PlaneCircle.mul_exp_mem_charts (x := 1) norm_one)
  rw [PlaneCircle.reverse_dirOrientation one_ne_zero] at hm
  rw [e]
  exact ⟨hm, fun h => PlaneCircle.notMem_charts_neg_one h hm⟩

/-- An orientation of the unit circle is the counterclockwise one exactly when the map
`t ↦ e^{it}` is one of its charts. -/
theorem exp_mem_charts_iff (o : CurveOrientation 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1)) :
    (fun t : ℝ => Complex.exp (t * Complex.I)) ∈ o.charts ↔
      o = PlaneCircle.dirOrientation 1 one_ne_zero := by
  have e : (fun t : ℝ => Complex.exp (t * Complex.I)) =
      fun t : ℝ => (1 : ℂ) * Complex.exp (t * Complex.I) := by
    funext t
    rw [one_mul]
  have hm := PlaneCircle.mul_exp_mem_charts (x := 1) norm_one
  rw [e]
  constructor
  · intro h
    rcases PlaneCircle.eq_dirOrientation_one_or_neg_one o with rfl | rfl
    · rfl
    · exact absurd h (PlaneCircle.notMem_charts_neg_one hm)
  · rintro rfl
    exact hm

/-- A one-point subset of the plane has no orientation: no chart passes through the point. -/
theorem isEmpty_singleton_plane : IsEmpty (CurveOrientation 𝓘(ℝ, ℂ) ({0} : Set ℂ)) :=
  ⟨fun o => by
    obtain ⟨γ, hγ, -⟩ := o.exists_mem 0 rfl
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
    have h2 : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e1 : γ 0 = 0 := o.mem_of_mem_charts hγ h0
    have e2 : γ (1 / 2) = 0 := o.mem_of_mem_charts hγ h2
    have := (o.isLocalParam γ hγ).1.injOn h0 h2 (e1.trans e2.symm)
    norm_num at this⟩

/-- The cross in the plane, the set of the points of the two axes at distance at most `1` from
the origin, has no orientation: four arcs of it meet at the origin, where it is not a curve. -/
theorem isEmpty_cross : IsEmpty (CurveOrientation 𝓘(ℝ, ℂ)
    {z : ℂ | (z.im = 0 ∧ |z.re| ≤ 1) ∨ (z.re = 0 ∧ |z.im| ≤ 1)}) :=
  PlaneCross.isEmpty_cross

end Circle

end Manifold.CurveOrientation
