import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing
import Mathlib.Topology.Connected.TotallyDisconnected

open scoped Topology

namespace GroupoidRing.GroupoidAlgebraWidening

/-- The source's standing assumption fails at `X = ℕ` with its discrete topology: `ℕ` has
infinitely many path components. Reading off the point is well defined on `π₀ ℕ`, as a path in a
discrete space has a connected range and so is constant, and it maps `π₀ ℕ` onto `ℕ`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.1, p. 30, prose.
Catalogue: qt-def-groupoid-algebra. -/
theorem not_finite_zerothHomotopy_nat : ¬ Finite (ZerothHomotopy ℕ) := by
  have hp : ∀ ⦃m n : ℕ⦄ (_ : Path m n), id m = id n := fun _ _ p =>
    (isPreconnected_range p.continuous).subsingleton ⟨0, p.source⟩ ⟨1, p.target⟩
  have hs : Function.Surjective (ZerothHomotopy.lift id hp) := fun n => ⟨.mk n, rfl⟩
  exact not_finite_iff_infinite.mpr (Infinite.of_surjective _ hs)

/-- `R_1(ℕ)` over `ℚ`: the unit of `GroupoidAlgebra ℚ ℕ` is the unit `1` of the group algebra
`ℚ[π₁(ℕ, x_c)]` at every path component `c`, which is nonzero, so the set of components where it
is nonzero is infinite: an element of the declaration at this instance that lies in no direct sum
of the group algebras.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.1, p. 30, prose.
Catalogue: qt-def-groupoid-algebra. -/
theorem support_one_nat_not_finite :
    ¬ {c : ZerothHomotopy ℕ | (1 : GroupoidAlgebra ℚ ℕ) c ≠ 0}.Finite := by
  have h : {c : ZerothHomotopy ℕ | (1 : GroupoidAlgebra ℚ ℕ) c ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun _ => one_ne_zero
  rw [h]
  exact Set.infinite_univ_iff.mpr (not_finite_iff_infinite.mp not_finite_zerothHomotopy_nat)

/-- The printed case back: for finitely many path components, every element of
`GroupoidAlgebra K X` is nonzero at finitely many components only, as in the direct sum.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.1, p. 30, prose.
Catalogue: qt-def-groupoid-algebra. -/
theorem support_finite_of_finite (K : Type*) [CommRing K] (X : Type*) [TopologicalSpace X]
    [Finite (ZerothHomotopy X)] (f : GroupoidAlgebra K X) :
    {c : ZerothHomotopy X | f c ≠ 0}.Finite :=
  Set.toFinite _

end GroupoidRing.GroupoidAlgebraWidening
