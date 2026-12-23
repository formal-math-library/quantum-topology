/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.CircleImmersion
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Decorated curves as immersions of the circle with a local system

A decorated curve is a smooth immersion of the circle into the torus `ℝ² / ℤ²` that misses `0`,
together with a nonzero finite-dimensional vector space over `F₂` and an automorphism of it.  The
structure `BorderedFloer.DecoratedCurve` records a lift of the curve to the plane and the matrix of
the automorphism in a basis; nothing is lost and nothing is added.

## Main results

* `BorderedFloer.DecoratedCurve.existsUnique_circleImmersion`: the immersion of a decorated curve.
* `BorderedFloer.DecoratedCurve.exists_of_circleImmersion`: every immersion with every local system
  is a decorated curve.
-/

open Set Function Manifold
open scoped Manifold ContDiff Real

noncomputable section

namespace BorderedFloer.DecoratedCurve

open PuncturedTorus

/-- The curve of a decorated curve is a smooth immersion of the circle into the punctured torus. -/
theorem existsUnique_circleImmersion (d : DecoratedCurve) :
    ∃! c : Circle → FlatTorus 2,
      (∀ t, c (Circle.exp (2 * π * t)) = FlatTorus.proj !₂[(d.curve t).1, (d.curve t).2]) ∧
        ContMDiff (𝓡 1) (𝓡 2) ∞ c ∧ ∀ z, c z ≠ 0 ∧ Injective (mfderiv (𝓡 1) (𝓡 2) c z) := by
  obtain ⟨g, hg⟩ := (isClosedCurve_iff_circleMap d.isImmersed.1.1).1 d.isImmersed.1
  refine ⟨fun z => (g z).1,
    ⟨hg, (isImmersedCurve_iff_circleMap d.isImmersed.1.1 hg).1 d.isImmersed⟩, ?_⟩
  rintro c ⟨hc, -⟩
  funext z
  obtain ⟨t, rfl⟩ := isOpenQuotientMap_circleExp.surjective z
  exact (hc t).trans (hg t).symm

/-- **Immersed curves with a local system.**  Every smooth immersion of the circle into the torus
that misses the puncture, with any nonzero finite-dimensional vector space over `F₂` and any
automorphism of it, is given by a decorated curve: its lift covers the immersion, and its local
system is isomorphic to the given one. -/
theorem exists_of_circleImmersion {c : Circle → FlatTorus 2} (hc : ContMDiff (𝓡 1) (𝓡 2) ∞ c)
    (hi : ∀ z, c z ≠ 0 ∧ Injective (mfderiv (𝓡 1) (𝓡 2) c z)) {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] [Nontrivial V] (Φ : V ≃ₗ[ZMod 2] V) :
    ∃ d : DecoratedCurve,
      (∀ t, c (Circle.exp (2 * π * t)) = FlatTorus.proj !₂[(d.curve t).1, (d.curve t).2]) ∧
        ∃ e : V ≃ₗ[ZMod 2] (Fin d.rank → ZMod 2), ∀ v, e (Φ v) = d.monodromy.val.mulVec (e v) := by
  obtain ⟨γ, hγ, h⟩ := exists_isClosedCurve_circleMap ⟨fun z => ⟨c z, (hi z).1⟩,
    hc.continuous.subtype_mk _⟩
  let b := Module.finBasis (ZMod 2) V
  let A : GL (Fin (Module.finrank (ZMod 2) V)) (ZMod 2) :=
    ⟨LinearMap.toMatrix b b Φ, LinearMap.toMatrix b b Φ.symm, by
      rw [← LinearMap.toMatrix_comp b b b]; simp, by rw [← LinearMap.toMatrix_comp b b b]; simp⟩
  refine ⟨⟨γ, _, A, Module.finrank_pos, (isImmersedCurve_iff_circleMap hγ.1 h).2 ⟨hc, hi⟩⟩, h,
    b.equivFun, fun v => ?_⟩
  exact (LinearMap.toMatrix_mulVec_repr b b Φ.toLinearMap v).symm

end BorderedFloer.DecoratedCurve
