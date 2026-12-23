/-
Filling a puncture of a surface on fundamental groups.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Filling a puncture

The statement that filling a puncture of a surface kills, in the fundamental group, exactly the
normal closure of a small circle about the puncture.
-/

universe u

namespace Export.Manifold

open FundamentalGroup

/-- Let `S` be a space in which every point has an open neighbourhood homeomorphic to the plane,
`φ` an open embedding of `ℂ` into `S` such that `S ∖ {φ 0}` is path connected, `x` a point of the
punctured surface, `w` a path there from `x` to `φ 1` and `l` the loop `t ↦ φ (exp (2π i t))`.
The kernel of `π₁(S ∖ {φ 0}, x) → π₁(S, x)` is the normal closure of the class of `w · l · w⁻¹`.
Products of classes are concatenations in the order written.

Catalogue: qt-thm-w-export-ker-map-compl-centre -/
theorem ker_map_compl_centre {S : Type u} [TopologicalSpace S]
    (hS : ∀ z : S, ∃ U : Set S, IsOpen U ∧ z ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2)))
    {φ : ℂ → S} (hφ : Topology.IsOpenEmbedding φ) [PathConnectedSpace ({φ 0}ᶜ : Set S)]
    {x b : ({φ 0}ᶜ : Set S)} (hb : (b : S) = φ 1) (w : Path x b) (l : Path b b)
    (hl : ∀ t : unitInterval,
      (l t : S) = φ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ)))) :
    (Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({φ 0}ᶜ : Set S), S))
        (rfl : (x : S) = (x : S))).ker =
      Subgroup.normalClosure {Concat.mk (w.trans (l.trans w.symm))} := sorry

end Export.Manifold
