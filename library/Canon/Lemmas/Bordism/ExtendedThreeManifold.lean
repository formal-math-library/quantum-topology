/-
Lagrangian subspaces of a surface with the opposite orientation, and bordisms from the empty
manifold.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.FiniteGauge.StateSpaceConj
import Canon.Lemmas.Manifold.SeamDiffeomorph

/-!
# Lemmas for extended 3-manifolds

* `BordismB.ClosedOrientedManifold.IsCupPairing.reverse`,
  `BordismB.ClosedOrientedManifold.IsLagrangianB.reverse`: the intersection form of a surface
  with the opposite orientation is the opposite form, with the same Lagrangian subspaces.
* `BordismB.boundary_eq_range_outEnd`: the boundary of a bordism from the empty manifold is the
  image of its outgoing end.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

variable {S : ClosedOrientedManifold 2}

/-- The opposite of an intersection form of a surface is an intersection form of the surface
with the opposite orientation. -/
theorem IsCupPairing.reverse
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (h : S.IsCupPairing (p := 1) (q := 1) ℝ β) :
    S.reverse.IsCupPairing (p := 1) (q := 1) ℝ
      (-β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) := by
  obtain ⟨z, hz, hβ⟩ := h
  refine ⟨-z, (FiniteGauge.isFundamentalCycle_iff_reverse_neg S z).1 hz, fun φ ψ => ?_⟩
  exact (congrArg Neg.neg (hβ φ ψ)).trans (map_neg _ z).symm

/-- A subspace which is Lagrangian for the intersection form of a surface is Lagrangian for the
intersection form of the surface with the opposite orientation. -/
theorem IsLagrangianB.reverse {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (h : S.IsLagrangianB L) : S.reverse.IsLagrangianB L := by
  obtain ⟨β, hβ, hiso, hmax⟩ := h
  refine ⟨_, hβ.reverse, fun a ha b hb => ?_, fun L' hL' h' => hmax L' hL' fun a ha b hb => ?_⟩
  · exact neg_eq_zero.2 (hiso a ha b hb)
  · exact neg_eq_zero.1 (h' a ha b hb)

end ClosedOrientedManifold

variable {m : ℕ}

/-- The boundary of a bordism from the empty manifold is the image of its outgoing end. -/
theorem boundary_eq_range_outEnd {N : ClosedOrientedManifold m}
    (W : BordismB (ClosedOrientedManifold.empty m) N) :
    (𝓡∂ (m + 1)).boundary W.carrier = Set.range W.outEnd := by
  rw [W.boundary_eq]
  ext x
  constructor
  · rintro (⟨p, -, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩)
    · exact isEmptyElim p.2
    · exact ⟨y, congrArg W.outCollar (Manifold.eq_halfLineMk_zero_prod ht).symm⟩
  · rintro ⟨y, rfl⟩
    exact Or.inr ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], rfl⟩

end BordismB
