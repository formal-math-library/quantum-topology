/-
Curves, null loops and reducibility for splittings given by regular functions.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The vocabulary of the proof of Waldhausen's theorem on the three-sphere

A splitting of a three-manifold `N` is given by a smooth function `h` without critical zero: its
surface is `h = 0` and its two sides are `0 ≤ h` and `h ≤ 0`.  A curve of the surface is carried
with an annular band about it, so that it is smooth, simple and two-sided; it is null in a side
when it bounds a singular disc there.

* `WaldhausenSphere.Band h`: an embedded annulus of the surface, with its core curve.
* `WaldhausenSphere.Band.IsEssential`, `WaldhausenSphere.Band.IsNullIn`.
* `WaldhausenSphere.IsReducible h`: an essential curve is null in both sides.
* `WaldhausenSphere.IsWeaklyReducible h`: two disjoint essential curves are null in opposite
  sides.
* `WaldhausenSphere.IsFreeSplitting h`: both sides are connected with free fundamental groups.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- An embedded annulus `1/2 < ‖z‖ < 2` of the zero set of `h`, with smooth local left inverses;
its core is the image of the unit circle. -/
structure Band (h : N → ℝ) where
  /-- The parametrisation. -/
  toFun : ℂ → N
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ toFun {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}
  injOn : InjOn toFun {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}
  exists_leftInverse : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → ∃ P : N → ℂ,
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (toFun z) ∧ ∀ᶠ v in 𝓝 z, P (toFun v) = v
  map_eq_zero : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → h (toFun z) = 0

namespace Band

variable {h : N → ℝ}

/-- The points of the unit circle lie in the annulus of a band. -/
theorem norm_mem {z : ℂ} (hz : ‖z‖ = 1) : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 := by
  rw [hz]
  norm_num

/-- The core curve of a band. -/
def core (a : Band h) : Set N := a.toFun '' sphere 0 1

/-- The core of a band lies in the surface. -/
theorem core_subset (a : Band h) : a.core ⊆ {x | h x = 0} := by
  rintro _ ⟨z, hz, rfl⟩
  exact a.map_eq_zero z (norm_mem (mem_sphere_zero_iff_norm.1 hz))

/-- The core curve as a loop of the surface. -/
def loop (a : Band h) : C(Circle, {x // h x = 0}) where
  toFun z := ⟨a.toFun z, a.map_eq_zero z (norm_mem (Circle.norm_coe z))⟩
  continuous_toFun := (a.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val
    fun z => norm_mem (Circle.norm_coe z)).subtype_mk _

/-- The core curve is not null-homotopic in the surface. -/
def IsEssential (a : Band h) : Prop := ¬ a.loop.Nullhomotopic

/-- The core curve bounds a singular disc in the set `A`. -/
def IsNullIn (a : Band h) (A : Set N) : Prop :=
  ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) A ∧
    EqOn F a.toFun (sphere 0 1)

/-- A disc in a set is one in any larger set. -/
theorem IsNullIn.mono {a : Band h} {A B : Set N} (ha : a.IsNullIn A) (hAB : A ⊆ B) :
    a.IsNullIn B :=
  let ⟨F, hF, hFA, hFa⟩ := ha
  ⟨F, hF, hFA.mono_right hAB, hFa⟩

end Band

/-- Some essential curve of the surface bounds discs in both sides. -/
def IsReducible (h : N → ℝ) : Prop :=
  ∃ a : Band h, a.IsEssential ∧ a.IsNullIn {x | 0 ≤ h x} ∧ a.IsNullIn {x | h x ≤ 0}

/-- Two disjoint essential curves of the surface bound discs in opposite sides. -/
def IsWeaklyReducible (h : N → ℝ) : Prop :=
  ∃ a b : Band h, a.IsEssential ∧ b.IsEssential ∧ a.IsNullIn {x | 0 ≤ h x} ∧
    b.IsNullIn {x | h x ≤ 0} ∧ Disjoint a.core b.core

/-- The zero set of `h` is a connected regular level, and both sides are connected with free
fundamental groups. -/
structure IsFreeSplitting (h : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  regular : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0
  isConnected_zeros : IsConnected {x | h x = 0}
  isPathConnected_nonneg : IsPathConnected {x | 0 ≤ h x}
  isPathConnected_nonpos : IsPathConnected {x | h x ≤ 0}
  isFreeGroup_nonneg : ∀ x : {x // 0 ≤ h x}, IsFreeGroup (FundamentalGroup {x // 0 ≤ h x} x)
  isFreeGroup_nonpos : ∀ x : {x // h x ≤ 0}, IsFreeGroup (FundamentalGroup {x // h x ≤ 0} x)

/-- Reversing the sign of the function exchanges the sides of a band. -/
def Band.neg {h : N → ℝ} (a : Band h) : Band (fun x => -h x) where
  toFun := a.toFun
  contMDiffOn := a.contMDiffOn
  injOn := a.injOn
  exists_leftInverse := a.exists_leftInverse
  map_eq_zero z hz := by rw [a.map_eq_zero z hz, neg_zero]

end WaldhausenSphere
