/-
Enhanced homomorphisms from the fundamental group of a punctured surface to `PSL(2, ℂ)`.
-/
import Canon.FundamentalGroup.Peripheral
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Enhanced homomorphisms

Let `S` be a punctured surface.  Around each puncture lies a closed disc without its centre,
closed in `S`; the subgroups of `π₁(S, x₀)` that such discs carry, read along arbitrary paths to
the base point, are the peripheral subgroups.  An enhanced homomorphism is a homomorphism to
`PSL(2, ℂ)` together with an equivariant choice, for every peripheral subgroup, of a point of the
Riemann sphere fixed by its image.

## Main definitions

* `Hyperbolic.pslBoundary`: the action of `PSL(2, ℂ)` on `ℂ ∪ {∞}` by Möbius transformations.
* `Hyperbolic.IsPeripheralSubgroup x₀ π`: `π` is a peripheral subgroup of `π₁(S, x₀)`.
* `Hyperbolic.EnhancedHom x₀`: the enhanced homomorphisms of `π₁(S, x₀)`.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

universe u

/-- The action of `PSL(2, ℂ)` on the sphere at infinity `ℂ ∪ {∞}` of hyperbolic 3-space by Möbius
transformations: the class of a matrix acts as the matrix does. -/
def pslBoundary : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ →* Equiv.Perm (OnePoint ℂ) :=
  QuotientGroup.lift (Subgroup.center SL(2, ℂ))
    ((MulAction.toPermHom (GL (Fin 2) ℂ) (OnePoint ℂ)).comp Matrix.SpecialLinearGroup.toGL) fun g hg =>
    MonoidHom.mem_ker.2 (Equiv.ext fun z => by
      obtain ⟨r, hr, hg⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hg
      change Matrix.SpecialLinearGroup.toGL g • z = z
      rcases (sq_eq_one_iff (a := r)).1 (by simpa using hr) with rfl | rfl <;>
        cases z <;>
        simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, ← hg, neg_div_neg_eq])

variable {S : Type u} [TopologicalSpace S]

/-- The subgroup `π` of `π₁(S, x₀)` is *peripheral*: it is the image of the fundamental group of
a punctured closed disc that is closed in `S`, read at some point of the disc along some path to
`x₀`.

See more: bonahon-liu-quantum-teichmuller-representations p.29
Convention: the small annular neighbourhood of a puncture is a punctured closed disc that is closed in `S`, so `S` may be any space and the neighbourhoods need not be chosen once for all; Mathlib multiplies loop classes with the second factor run first, the order in which π₁ acts on the left. -/
def IsPeripheralSubgroup (x₀ : S) (π : Subgroup (FundamentalGroup S x₀)) : Prop :=
  ∃ f : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → S, Topology.IsClosedEmbedding f ∧
    ∃ (a : Set.range f) (γ : Path (a : S) x₀),
      π = FundamentalGroup.peripheralSubgroupB (Set.range f) a γ

/-- An *enhanced homomorphism* of `π₁(S, x₀)` in `PSL(2, ℂ)`: a group homomorphism `toHom`
together with, for every peripheral subgroup `π`, a point `point π` of `ℂ ∪ {∞}` that the image
of every element of `π` fixes, such that the point of `γ π γ⁻¹` is the image of the point of `π`
under `toHom γ`.

See more: bonahon-liu-quantum-teichmuller-representations p.30
See more: bonahon-liu-quantum-teichmuller-representations p.29
Convention: a puncture is seen in the bare space `S` as a punctured closed disc that is closed in `S`, so `S` may be any space, the source's being a connected oriented punctured surface; Mathlib multiplies loop classes with the second factor run first, the order in which π₁ acts on the left. -/
structure EnhancedHom (x₀ : S) where
  /-- The homomorphism to `PSL(2, ℂ)`. -/
  toHom : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ
  /-- The chosen point at infinity of each peripheral subgroup. -/
  point : {π : Subgroup (FundamentalGroup S x₀) // IsPeripheralSubgroup x₀ π} → OnePoint ℂ
  /-- The point of a peripheral subgroup is fixed by its image. -/
  smul_point : ∀ π : {π : Subgroup (FundamentalGroup S x₀) // IsPeripheralSubgroup x₀ π},
    ∀ γ ∈ π.1, pslBoundary (toHom γ) (point π) = point π
  /-- The assignment of points is equivariant. -/
  point_conj : ∀ (π π' : {π : Subgroup (FundamentalGroup S x₀) // IsPeripheralSubgroup x₀ π})
    (γ : FundamentalGroup S x₀), π'.1 = π.1.map (MulAut.conj γ).toMonoidHom →
      point π' = pslBoundary (toHom γ) (point π)

end Hyperbolic

end
