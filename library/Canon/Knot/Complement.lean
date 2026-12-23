/-
The complement of a link in a smooth manifold.
-/
import Canon.Knot.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Field.Periodic

/-!
# The complement of a link

For a link `L` in a Hausdorff smooth manifold `M` the image `L.carrier` is compact, hence closed,
and the complement `M − L` is an open subset of `M`.

## Main definitions

* `Knot.Link.complement`: the link complement, as an open subset of the ambient manifold.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Each component of a link is the image of one period of its parameter. -/
theorem range_eq_image_Icc (L : Link I M n) (i : Fin n) :
    Set.range (L i) = L i '' Set.Icc 0 (2 * Real.pi) := by
  have h := (L.periodic i).image_Icc Real.two_pi_pos 0
  rw [zero_add] at h
  exact h.symm

/-- The image of a link is compact. -/
theorem isCompact_carrier (L : Link I M n) : IsCompact L.carrier := by
  unfold carrier
  refine isCompact_iUnion fun i => ?_
  rw [L.range_eq_image_Icc i]
  exact isCompact_Icc.image (L.contMDiff i).continuous

/-- The image of a link in a Hausdorff manifold is closed. -/
theorem isClosed_carrier [T2Space M] (L : Link I M n) : IsClosed L.carrier :=
  L.isCompact_carrier.isClosed

/-- The complement `M − L` of a link `L` in a Hausdorff manifold `M`, as an open subset of `M`;
as a type it is an open submanifold of `M`.

See more: purcell-hyperbolic-knot-theory p.14
Convention: the ambient space is any Hausdorff smooth manifold, the source's case being the 3-sphere; the link is a parametrized smooth link with any number of components, and the complement is bundled as an open subset. -/
def complement [T2Space M] (L : Link I M n) : TopologicalSpace.Opens M :=
  ⟨L.carrierᶜ, L.isClosed_carrier.isOpen_compl⟩

/-- A point lies in the complement of a link exactly when no component passes through it. -/
theorem mem_complement [T2Space M] (L : Link I M n) (x : M) :
    x ∈ L.complement ↔ ∀ i t, L i t ≠ x := by
  change x ∈ L.carrierᶜ ↔ _
  simp [carrier]

end Link

end Knot
