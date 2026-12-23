/-
The state space of a surface with the opposite orientation is the complex conjugate.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.FiniteGauge.BundleIntegralLinear
import Canon.Lemmas.FiniteGauge.StateSpaceSections

/-!
# Orientation reversal conjugates the state space

The fundamental cycles of a surface with the opposite orientation are the negatives of the
fundamental cycles of the surface.  Conjugating the values of a state and negating the cycle
gives a conjugate linear bijection from the state space of a surface to the state space of the
surface with the opposite orientation, and it carries the hermitian form to its conjugate.

## Main results

* `FiniteGauge.isFundamentalCycle_reverse_iff`: the fundamental cycles of the surface with the
  opposite orientation.
* `FiniteGauge.StateSpace₃.conjReverse`: the conjugate linear bijection of the state spaces.
* `FiniteGauge.StateSpace₃.exists_conj_isInner`: it conjugates the hermitian form.
-/

open AlgebraicTopology BordismB
open scoped ComplexConjugate Manifold

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}

/-- The fundamental cycles of the surface with the opposite orientation are the negatives of the
fundamental cycles of the surface. -/
theorem isFundamentalCycle_reverse_iff (S : ClosedOrientedManifold 2)
    (y : singularChain S.carrier 2) :
    Manifold.IsFundamentalCycle S.reverse.orientation y ↔
      Manifold.IsFundamentalCycle S.orientation (-y) := by
  have hneg : -(-S.orientation) = S.orientation := by
    obtain ⟨X, o⟩ := S
    obtain ⟨f, hf⟩ := o
    show Manifold.Orientation.neg (Manifold.Orientation.neg ⟨f, hf⟩) = ⟨f, hf⟩
    unfold Manifold.Orientation.neg
    congr 1
    funext x
    exact neg_neg (f x)
  constructor
  · intro h
    have h' := Manifold.IsFundamentalCycle.neg h
    rwa [show -S.reverse.orientation = -(-S.orientation) from rfl, hneg] at h'
  · intro h
    have h' := Manifold.IsFundamentalCycle.neg h
    rwa [neg_neg] at h'

/-- The fundamental cycles of a surface are the negatives of the fundamental cycles of the
surface with the opposite orientation. -/
theorem isFundamentalCycle_iff_reverse_neg (S : ClosedOrientedManifold 2)
    (y : singularChain S.carrier 2) :
    Manifold.IsFundamentalCycle S.orientation y ↔
      Manifold.IsFundamentalCycle S.reverse.orientation (-y) := by
  rw [isFundamentalCycle_reverse_iff, neg_neg]

/-- The conjugate of the value of a circle-valued cochain on the negative of a chain is its value
on the chain. -/
theorem conj_chainPhase_neg {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : singularCochain X (Additive Circle) n) (z : singularChain X n) :
    conj (chainPhase φ (-z) : ℂ) = (chainPhase φ z : ℂ) := by
  rw [chainPhase_neg_right, Circle.coe_inv_eq_conj, Complex.conj_conj]

/-- If the fundamental cycles for the orientation `o'` of the surface `S` are the negatives of
the fundamental cycles of `S`, then conjugating the values of a state of `S` and negating the
cycle gives a state of the surface with the orientation `o'`. -/
theorem conj_neg_mem_stateSubmodule (S : ClosedOrientedManifold 2)
    (o' : Manifold.Orientation (𝓡 2) S.carrier)
    (ho : ∀ y : singularChain S.carrier 2,
      Manifold.IsFundamentalCycle o' y ↔ Manifold.IsFundamentalCycle S.orientation (-y))
    {f : PathTransport S.carrier G → singularChain S.carrier 2 → ℂ}
    (hf : f ∈ stateSubmodule₃ α S) :
    (fun τ y => conj (f τ (-y))) ∈ stateSubmodule₃ α
      ({ carrier := S.carrier, orientation := o' } : ClosedOrientedManifold 2) := by
  obtain ⟨h₀, h₁, h₂⟩ := hf
  refine ⟨fun τ y hy => ?_, fun τ h y hy => ?_, fun τ y a hy => ?_⟩
  · show conj (f τ (-y)) = 0
    rw [h₀ τ (-y) fun h => hy ((ho y).2 h), map_zero]
  · show conj (f (τ.gauge h) (-y)) = (chainPhase (τ.prism₃ α h) y : ℂ) * conj (f τ (-y))
    rw [h₁ τ h (-y) ((ho y).1 hy), map_mul, conj_chainPhase_neg]
  · show conj (f τ (-(y + singularChainBoundary S.carrier 3 a))) =
      (chainPhase (τ.cochain₃ α) a : ℂ) * conj (f τ (-y))
    rw [neg_add, ← map_neg, h₂ τ (-y) (-a) ((ho y).1 hy), map_mul, conj_chainPhase_neg]

/-- **Conjugation of states**: the conjugate linear bijection from the state space of a closed
oriented surface to the state space of the surface with the opposite orientation, which
conjugates the values of a state and negates the cycle: `(J f) τ y = conj (f τ (-y))`. -/
def StateSpace₃.conjReverse (α : G → G → G → Circle) (hα : groupCohomology.IsMulCocycle₃B α)
    (S : ClosedOrientedManifold 2) :
    StateSpace₃ α hα S ≃ₛₗ[starRingEnd ℂ] StateSpace₃ α hα S.reverse where
  toFun f := ⟨fun τ y => conj (f.1 τ (-y)),
    conj_neg_mem_stateSubmodule S (-S.orientation) (isFundamentalCycle_reverse_iff S) f.2⟩
  map_add' f g := Subtype.ext (funext fun τ => funext fun y => map_add (starRingEnd ℂ) _ _)
  map_smul' c f := Subtype.ext (funext fun τ => funext fun y => map_mul (starRingEnd ℂ) _ _)
  invFun g := ⟨fun τ y => conj (g.1 τ (-y)),
    conj_neg_mem_stateSubmodule S.reverse S.orientation
      (isFundamentalCycle_iff_reverse_neg S) g.2⟩
  left_inv f := Subtype.ext (funext fun τ => funext fun y => by
    show conj (conj (f.1 τ (- -y))) = f.1 τ y
    rw [neg_neg, Complex.conj_conj])
  right_inv g := Subtype.ext (funext fun τ => funext fun y => by
    show conj (conj (g.1 τ (- -y))) = g.1 τ y
    rw [neg_neg, Complex.conj_conj])

/-- **The state space of the surface with the opposite orientation is the complex conjugate**
of the state space: there is a conjugate linear bijection which carries the hermitian form to
its conjugate. -/
theorem StateSpace₃.exists_conj_isInner (S : ClosedOrientedManifold 2) :
    ∃ J : StateSpace₃ α hα S ≃ₛₗ[starRingEnd ℂ] StateSpace₃ α hα S.reverse,
      ∀ (B : StateSpace₃ α hα S → StateSpace₃ α hα S → ℂ)
        (B' : StateSpace₃ α hα S.reverse → StateSpace₃ α hα S.reverse → ℂ),
        StateSpace₃.IsInner B → StateSpace₃.IsInner B' →
          ∀ f g : StateSpace₃ α hα S, B' (J f) (J g) = conj (B f g) := by
  refine ⟨StateSpace₃.conjReverse α hα S, fun B B' hB hB' f g => ?_⟩
  obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
  have hy' : Manifold.IsFundamentalCycle S.reverse.orientation (-y) :=
    (isFundamentalCycle_iff_reverse_neg S y).1 hy
  rw [hB' (-y) hy' _ _, hB y hy f g, conj_bundleIntegral]
  refine congrArg (bundleIntegral ∅ Set.univ) (funext fun τ => ?_)
  show conj (conj (f.1 τ (- -y))) * conj (g.1 τ (- -y)) = conj (conj (f.1 τ y) * g.1 τ y)
  rw [neg_neg, map_mul]

end FiniteGauge
