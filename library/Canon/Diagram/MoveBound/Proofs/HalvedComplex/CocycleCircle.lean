/-
Maps to the circle given by integer edge functions, and loops that they show to be trivial.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Topology.CircleValuedDegree

/-!
# The circle map of an integer cocycle

An integer function on the pairs of vertices of a finite complex that adds up around every face
gives a map of the realisation to the circle: the exponential of the weighted mean of its values
from any vertex of the face of a point.  When the fundamental group of a space is infinite cyclic,
a map to the circle that turns once on some loop detects the loops that are trivial.

## Main definitions

* `LowDimensionalTopology.cocycleAngle`.

## Main results

* `LowDimensionalTopology.continuousOn_cocycleAngle`, `LowDimensionalTopology.cocycleAngle_eq`.
* `LowDimensionalTopology.eq_one_of_circleDegreeHom`.
-/

open Set Canon

namespace LowDimensionalTopology

variable {V : Type*} [Fintype V] {S : Finset (Finset V)} {w : V → V → ℤ} {s : Finset V} {a b : V}
  {x : V → ℝ}

open Classical in
/-- The exponential of the mean of the values from a vertex of positive weight. -/
noncomputable def cocycleAngle (w : V → V → ℤ) (x : V → ℝ) : Circle :=
  if h : ∃ a, x a ≠ 0 then Circle.exp (2 * Real.pi * ∑ u, x u * w h.choose u) else 1

/-- On a face any of its vertices serves as the base. -/
theorem cocycleAngle_eq (hw : ∀ t ∈ S, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, w a c = w a b + w b c)
    (hs : s ∈ S) (hx : x ∈ closedSimplex s) (ha : a ∈ s) :
    cocycleAngle w x = Circle.exp (2 * Real.pi * ∑ u, x u * w a u) := by
  classical
  have hne : ∃ a, x a ≠ 0 := by
    by_contra h
    push Not at h
    exact zero_ne_one ((Finset.sum_eq_zero fun u _ => h u).symm.trans hx.1.2)
  have hb : hne.choose ∈ s := by_contra fun h => hne.choose_spec (hx.2 _ h)
  have hsum : ∑ u, x u * (w hne.choose u : ℝ) = (w hne.choose a : ℝ) + ∑ u, x u * w a u := by
    rw [← one_mul (w hne.choose a : ℝ), ← hx.1.2, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ s
    · rw [hw s hs _ hb a ha u hu]
      push_cast
      ring
    · simp [hx.2 u hu]
  rw [cocycleAngle, dif_pos hne, hsum, mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, one_mul]

/-- The angle is continuous on the realisation. -/
theorem continuousOn_cocycleAngle (hw : ∀ t ∈ S, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, w a c = w a b + w b c)
    (hne : ∀ t ∈ S, t.Nonempty) : ContinuousOn (cocycleAngle w) (⋃ t ∈ S, closedSimplex t) := by
  rw [← iUnion_subtype (fun t => t ∈ S) fun t => closedSimplex t.1]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun t => isClosed_closedSimplex _)
    fun t => ?_
  obtain ⟨a, ha⟩ := hne t t.2
  exact ContinuousOn.congr (f := fun x : V → ℝ => Circle.exp (2 * Real.pi * ∑ u, x u * (w a u : ℝ)))
    (by fun_prop) fun x hx => cocycleAngle_eq hw t.2 hx ha

/-- Along an edge the angle turns uniformly by the value of the edge. -/
theorem cocycleAngle_segment [DecidableEq V]
    (hw : ∀ t ∈ S, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, w a c = w a b + w b c)
    (hs : s ∈ S) (ha : a ∈ s) (hb : b ∈ s) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    cocycleAngle w ((1 - r) • Pi.single a (1 : ℝ) + r • Pi.single b 1) =
      Circle.exp (2 * Real.pi * (r * w a b)) := by
  have hmem : ∀ c ∈ s, (Pi.single c 1 : V → ℝ) ∈ closedSimplex s := fun c hc =>
    ⟨single_mem_stdSimplex ℝ c, fun u hu => Pi.single_eq_of_ne (fun h : u = c => hu (h ▸ hc)) 1⟩
  have hx : (1 - r) • Pi.single a (1 : ℝ) + r • Pi.single b (1 : ℝ) ∈ closedSimplex s :=
    ⟨convex_stdSimplex ℝ V (hmem a ha).1 (hmem b hb).1 (by linarith [hr.2]) hr.1 (by ring),
      fun u hu => by simp [(hmem a ha).2 u hu, (hmem b hb).2 u hu]⟩
  have haa : w a a = 0 := by
    have := hw s hs a ha a ha a ha
    omega
  rw [cocycleAngle_eq hw hs hx ha]
  congr 2
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, haa]

/-- A loop on which a map to the circle does not turn is trivial, if the group is infinite cyclic
and the map turns once on some loop. -/
theorem eq_one_of_circleDegreeHom {X : Type*} [TopologicalSpace X] {x : X}
    (e : FundamentalGroup X x ≃* Multiplicative ℤ) (f : C(X, Circle)) {m : FundamentalGroup X x}
    (hm : circleDegreeHom f x m = Multiplicative.ofAdd 1) {p : FundamentalGroup X x}
    (hp : circleDegreeHom f x p = 1) : p = 1 := by
  have hpow : ∀ (φ : Multiplicative ℤ →* Multiplicative ℤ) (k : Multiplicative ℤ),
      φ k = φ (Multiplicative.ofAdd 1) ^ k.toAdd := fun φ k => by
    rw [← map_zpow]
    exact congrArg φ (by simp [← ofAdd_zsmul])
  let φ := (circleDegreeHom f x).comp e.symm.toMonoidHom
  have h1 := hpow φ (e m)
  have h2 := hpow φ (e p)
  simp only [φ, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, hm, hp] at h1 h2
  set d := circleDegreeHom f x (e.symm (Multiplicative.ofAdd 1))
  have h1' := congrArg Multiplicative.toAdd h1
  have h2' := congrArg Multiplicative.toAdd h2
  simp only [toAdd_ofAdd, toAdd_zpow, toAdd_one, smul_eq_mul] at h1' h2'
  have : (e p).toAdd = 0 := (mul_eq_zero.1 h2'.symm).resolve_right fun h => by simp [h] at h1'
  exact e.injective (by rw [map_one]; exact Multiplicative.toAdd.injective this)

end LowDimensionalTopology
