/-
Smooth maps to the circle `ℝ / p` through local real lifts, and their regular values.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Smooth circle-valued maps and regular values

A map `ψ` from a normed space to the circle `AddCircle p = ℝ / p` is smooth near a point when it
is, near that point, the class of a smooth real function, a *local lift*.  Two local lifts differ
by a locally constant function, so they have the same differential; a point of the circle is a
regular value when this differential does not vanish on its level set.

## Main definitions

* `AddCircle.HasSmoothLiftsOn ψ s`: near every point of `s` the map `ψ` has a smooth real lift.
* `AddCircle.IsRegularValueOn ψ s c`: at the points of `s` where `ψ = c`, no smooth local lift
  of `ψ` has differential zero.

## Main results

* `AddCircle.eventually_sub_eq_of_coe_eq`: two real functions continuous at `x` whose classes
  agree near `x` differ by a constant near `x`.
* `AddCircle.fderiv_eq_of_coe_eq`, `AddCircle.fderiv_eq_of_lifts`: two such functions, and two
  smooth local lifts of one circle-valued map, have the same differential at `x`.
* `AddCircle.HasSmoothLiftsOn.continuousAt`: a smooth circle-valued map is continuous.
* `AddCircle.IsRegularValueOn.exists_lift`: at a point of the level set of a regular value some
  smooth local lift has non-zero differential.
-/

open scoped ContDiff Topology
open Set Filter

namespace AddCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}

/-- The map `ψ` to the circle `ℝ / p` is smooth on the set `s`: near every point of `s` it is the
class of a smooth real function. -/
def HasSmoothLiftsOn (ψ : E → AddCircle p) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ f : E → ℝ, ContDiffOn ℝ ∞ f U ∧
    ∀ y ∈ U, (f y : AddCircle p) = ψ y

/-- The point `c` of the circle `ℝ / p` is a regular value of `ψ` on the set `s`: at a point of
`s` where `ψ` takes the value `c`, the differential of a smooth real lift of `ψ`, defined on an
open neighbourhood of the point, is not zero. -/
def IsRegularValueOn (ψ : E → AddCircle p) (s : Set E) (c : AddCircle p) : Prop :=
  ∀ x ∈ s, ψ x = c → ∀ (U : Set E) (f : E → ℝ), IsOpen U → x ∈ U → ContDiffOn ℝ ∞ f U →
    (∀ y ∈ U, (f y : AddCircle p) = ψ y) → fderiv ℝ f x ≠ 0

/-! ### Uniqueness of local lifts -/

/-- Two real numbers with the same class modulo `p` that are closer than `|p|` are equal. -/
theorem eq_of_coe_eq_of_abs_sub_lt {a b : ℝ} (h : (a : AddCircle p) = b) (hab : |a - b| < |p|) :
    a = b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul] at hk
  rw [← hk, abs_mul] at hab
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg p)
    linarith
  rw [hk0] at hk
  have : a - b = 0 := by rw [← hk]; simp
  linarith

/-- Two real functions that are continuous at `x` and have the same class modulo `p` near `x`
differ by a constant near `x`. -/
theorem eventually_sub_eq_of_coe_eq {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, (f y : AddCircle p) = g y) :
    ∀ᶠ y in 𝓝 x, f y - g y = f x - g x := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hx : f x - g x = 0 := by
      have := h.self_of_nhds
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at this
      obtain ⟨k, hk⟩ := this
      rw [← hk]; simp
    filter_upwards [h] with y hy
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hy
    obtain ⟨k, hk⟩ := hy
    rw [hx, ← hk]; simp
  · have hd : ContinuousAt (fun y => f y - g y) x := hf.sub hg
    have hnear : ∀ᶠ y in 𝓝 x, |(f y - g y) - (f x - g x)| < |p| := by
      have := hd.eventually (Metric.ball_mem_nhds (f x - g x) (abs_pos.2 hp))
      filter_upwards [this] with y hy
      rwa [Real.dist_eq] at hy
    filter_upwards [h, hnear] with y hy hy'
    refine eq_of_coe_eq_of_abs_sub_lt (p := p) ?_ hy'
    rw [AddCircle.coe_sub, AddCircle.coe_sub, hy, h.self_of_nhds, sub_self, sub_self]

/-- Two real functions that are continuous at `x` and have the same class modulo `p` near `x`
have the same differential at `x`. -/
theorem fderiv_eq_of_coe_eq {f g : E → ℝ} {x : E} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) (h : ∀ᶠ y in 𝓝 x, (f y : AddCircle p) = g y) :
    fderiv ℝ f x = fderiv ℝ g x := by
  have h1 : f =ᶠ[𝓝 x] fun y => g y + (f x - g x) := by
    filter_upwards [eventually_sub_eq_of_coe_eq hf hg h] with y hy
    linarith
  rw [h1.fderiv_eq, fderiv_add_const]

/-- Two smooth lifts of one circle-valued map on open neighbourhoods of `x` have the same
differential at `x`. -/
theorem fderiv_eq_of_lifts {ψ : E → AddCircle p} {U V : Set E} {f g : E → ℝ} {x : E}
    (hU : IsOpen U) (hxU : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hfψ : ∀ y ∈ U, (f y : AddCircle p) = ψ y) (hV : IsOpen V) (hxV : x ∈ V)
    (hg : ContDiffOn ℝ ∞ g V) (hgψ : ∀ y ∈ V, (g y : AddCircle p) = ψ y) :
    fderiv ℝ f x = fderiv ℝ g x := by
  refine fderiv_eq_of_coe_eq (p := p) (hf.continuousOn.continuousAt (hU.mem_nhds hxU))
    (hg.continuousOn.continuousAt (hV.mem_nhds hxV)) ?_
  filter_upwards [hU.mem_nhds hxU, hV.mem_nhds hxV] with y hyU hyV
  rw [hfψ y hyU, hgψ y hyV]

/-! ### Smooth circle-valued maps -/

/-- A map that is smooth on a set is smooth on its subsets. -/
theorem HasSmoothLiftsOn.mono {ψ : E → AddCircle p} {s t : Set E} (h : HasSmoothLiftsOn ψ t)
    (hst : s ⊆ t) : HasSmoothLiftsOn ψ s := fun x hx => h x (hst hx)

/-- A smooth circle-valued map is continuous at the points where it is smooth. -/
theorem HasSmoothLiftsOn.continuousAt {ψ : E → AddCircle p} {s : Set E}
    (h : HasSmoothLiftsOn ψ s) {x : E} (hx : x ∈ s) : ContinuousAt ψ x := by
  obtain ⟨U, hU, hxU, f, hf, hfψ⟩ := h x hx
  have h1 : ContinuousAt (fun y => (f y : AddCircle p)) x :=
    (AddCircle.continuous_mk' p).continuousAt.comp
      (hf.continuousOn.continuousAt (hU.mem_nhds hxU))
  refine h1.congr ?_
  filter_upwards [hU.mem_nhds hxU] with y hy using hfψ y hy

/-! ### Regular values -/

/-- At a point of the level set of a regular value, every smooth local lift has non-zero
differential; with a smooth map this gives one such lift. -/
theorem IsRegularValueOn.exists_lift {ψ : E → AddCircle p} {s : Set E} {c : AddCircle p}
    (hc : IsRegularValueOn ψ s c) (hψ : HasSmoothLiftsOn ψ s) {x : E} (hx : x ∈ s)
    (hxc : ψ x = c) : ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ y ∈ U, (f y : AddCircle p) = ψ y) ∧ fderiv ℝ f x ≠ 0 := by
  obtain ⟨U, hU, hxU, f, hf, hfψ⟩ := hψ x hx
  exact ⟨U, f, hU, hxU, hf, hfψ, hc x hx hxc U f hU hxU hf hfψ⟩

end AddCircle
