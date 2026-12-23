/-
The meridian as the curve on the boundary of a neighbourhood that bounds a disc in it.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.TubeChange
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The meridian bounds a disc of the neighbourhood

Purcell calls a curve on the boundary of a neighbourhood of a link a meridian if it bounds a disc
inside the neighbourhood.  The library takes the loop that runs once around the disc of a tube.  On
the boundary torus of a tube the simple closed curves are, up to isotopy, those that wind `p` times
around the disc and `q` times along the component for coprime `p` and `q`.

* `Checks.MeridianDisc.bounds_disc_iff`: such a curve bounds a disc inside the tube exactly when it
  is the loop of the library or its inverse.  The orientation of the component chooses one of them.
-/

open Metric Set unitInterval
open scoped Manifold

namespace Checks.MeridianDisc

/-- A map of the closed disc to the circle that winds `q` times around the circle on the boundary
does not wind at all. -/
theorem eq_zero_of_winding (A : C(closedBall (0 : ℂ) 1, Circle)) {q : ℤ}
    (h : ∀ s : ℝ, A ⟨Circle.exp s, by simp⟩ = Circle.exp (q * s)) : q = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have cov : IsCoveringMap Circle.exp :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).homeomorph_comp AddCircle.homeomorphCircle'
  have h0 : Circle.exp 0 = A ⟨Circle.exp 0, by simp⟩ := by rw [h, mul_zero]
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts A _ 0 h0
  have key := cov.eq_of_comp_eq (g₁ := fun s : ℝ => F ⟨Circle.exp s, by simp⟩)
    (g₂ := fun s : ℝ => q * s) (by fun_prop) (by fun_prop)
    (funext fun s => (congrFun hF _).trans (h s)) 0 (by rw [hF0, mul_zero])
  have h1 := congrFun key (2 * Real.pi)
  have h2 : F ⟨Circle.exp (2 * Real.pi), by simp⟩ = F ⟨Circle.exp 0, by simp⟩ := by
    congr 2
    simp
  have h3 : (q : ℝ) * (2 * Real.pi) = 0 := h1.symm.trans (h2.trans hF0)
  simpa [Real.pi_ne_zero] using h3

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- **The meridians of the source.**  For coprime `p` and `q` the simple closed curve of type
`(p, q)` on the boundary torus of a tube bounds a disc inside the tube exactly when it runs once
around the disc of the tube, in one direction or the other. -/
theorem bounds_disc_iff (T : Knot.Tube L) (i : Fin n) {p q : ℤ} (hpq : IsCoprime p q) :
    (∃ D : C(closedBall (0 : ℂ) 1, M), (∀ z, D z ∈ T i '' (univ ×ˢ closedBall 0 1)) ∧
      ∀ (s : I) (z : closedBall (0 : ℂ) 1), (z : ℂ) = Circle.exp (2 * Real.pi * s) →
        D z = T.torusLoop i p q s) ↔ q = 0 ∧ (p = 1 ∨ p = -1) := by
  constructor
  · rintro ⟨D, hD, hs⟩
    have hq : q = 0 := by
      refine eq_zero_of_winding ⟨fun z => T.angleCoord i ⟨D z, ?_⟩, ?_⟩ ?_
      · obtain ⟨x, -, hx⟩ := hD z
        exact ⟨x, hx⟩
      · exact (T.continuous_angleCoord i).comp (D.continuous.subtype_mk _)
      · intro s
        set f : I := ⟨Int.fract (s / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        have hf : s = 2 * Real.pi * f + ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi) := by
          have h1 : (f : ℝ) = s / (2 * Real.pi) - ⌊s / (2 * Real.pi)⌋ := rfl
          rw [h1]
          field_simp
          ring
        have hz : Circle.exp s = Circle.exp (2 * Real.pi * f) :=
          Circle.exp_eq_exp.2 ⟨⌊s / (2 * Real.pi)⌋, hf⟩
        have hD' := hs f ⟨Circle.exp s, by simp⟩ (congrArg ((↑) : Circle → ℂ) hz)
        have h2 : T.angleCoord i (T.rangeMap i (q * (2 * Real.pi * f),
            Complex.exp (p * (2 * Real.pi * f) * Complex.I))) = Circle.exp (q * s) := by
          rw [T.angleCoord_rangeMap]
          refine Circle.exp_eq_exp.2 ⟨-(q * ⌊s / (2 * Real.pi)⌋), ?_⟩
          push_cast
          linear_combination -(q : ℝ) * hf
        exact (congrArg (T.angleCoord i) (Subtype.ext hD')).trans h2
    subst hq
    exact ⟨rfl, Int.isUnit_iff.1 (isCoprime_zero_right.1 hpq)⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · refine ⟨⟨fun z => T i (0, z), (T.continuous i).comp (by fun_prop)⟩,
        fun z => ⟨(0, z), ⟨mem_univ _, z.2⟩, rfl⟩, fun s z hz => ?_⟩
      change T i (0, (z : ℂ)) = T i (_, _)
      rw [hz, Circle.coe_exp]
      simp
    · refine ⟨⟨fun z => T i (0, starRingEnd ℂ z), (T.continuous i).comp (by fun_prop)⟩,
        fun z => ⟨(0, starRingEnd ℂ z), ⟨mem_univ _, ?_⟩, rfl⟩, fun s z hz => ?_⟩
      · exact mem_closedBall_zero_iff.2 ((Complex.norm_conj _).trans_le
          (mem_closedBall_zero_iff.1 z.2))
      change T i (0, starRingEnd ℂ (z : ℂ)) = T i (_, _)
      rw [hz, Circle.coe_exp, ← Complex.exp_conj]
      simp [Complex.conj_ofNat]

end Checks.MeridianDisc
