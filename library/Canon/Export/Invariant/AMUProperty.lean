import Canon.QuantumRep.Basic
import Canon.QuantumRep.Colour
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The AMU property of a mapping class

A mapping class of a marked surface has the property named after Andersen, Masbaum and Ueno when
the quantum SU(2) and SO(3) representations send it to elements of infinite order at all large
enough levels.

## Main definitions

* `Export.SatisfiesAMU`: the property.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The boundary circles and the marked points can be coloured from the set `Q` so that the class
preserves the colours and the quantum representation at `A` sends it to an element of infinite
order. -/
def HasInfiniteOrderImage (o : Manifold.Orientation I S) (P : Set S) (φ : Surface.Mod o P)
    (A : ℂˣ) (Q : Finset ℕ) : Prop :=
  ∃ (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    (h : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((↑f : S ≃ₜ S) p) = d p),
    (∀ b, c b ∈ Q) ∧ (∀ p ∈ P, d p ∈ Q) ∧ ¬ IsOfFinOrder (QuantumRep.rep o P A c d φ h)

/-- The mapping class `φ` of the surface `S` with marked points `P` has the AMU property: for
every large enough level the boundary circles and marked points can be coloured, by colours that
`φ` preserves, so that the quantum SU(2) representation at that level sends `φ` to an element of
infinite order; and for every large enough odd level the same holds with even colours for the
quantum SO(3) representation.

See more: detcherry-kalfagianni-gromov-norm p.4
Convention: level `r` of SU(2) means every primitive `4r`-th root `A` and colours `0, …, r - 2`, odd level `r` of SO(3) every primitive `2r`-th root and even colours; orders are projective, by the action on operators of `QuantumRep.rep`; the property is defined for any marked surface and any class. -/
def SatisfiesAMU (o : Manifold.Orientation I S) (P : Set S) (φ : Surface.Mod o P) : Prop :=
  (∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      HasInfiniteOrderImage o P φ A (QuantumRep.colours r)) ∧
    ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      HasInfiniteOrderImage o P φ A (QuantumRep.evenColours r)

end Export

end
