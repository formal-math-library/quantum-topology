import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Topology.Connected.TotallyDisconnected

open scoped Topology

namespace GroupoidRing.ComponentFunctionsWidening

/-- The source's standing assumption fails at `X = ℕ` with its discrete topology: `ℕ` has
infinitely many path components. Reading off the point is well defined on `π₀ ℕ`, as a path in a
discrete space has a connected range and so is constant, and it maps `π₀ ℕ` onto `ℕ`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.1, p. 30, prose.
Catalogue: qt-def-r-0-x-functions-on-the-set-of-components. -/
theorem not_finite_zerothHomotopy_nat : ¬ Finite (ZerothHomotopy ℕ) := by
  have hp : ∀ ⦃m n : ℕ⦄ (_ : Path m n), id m = id n := fun _ _ p =>
    (isPreconnected_range p.continuous).subsingleton ⟨0, p.source⟩ ⟨1, p.target⟩
  have hs : Function.Surjective (ZerothHomotopy.lift id hp) := fun n => ⟨.mk n, rfl⟩
  exact not_finite_iff_infinite.mpr (Infinite.of_surjective _ hs)

/-- `R_0(ℕ)` over `ℚ`: the unit of `ComponentFunctions ℚ ℕ`, the constant function `1`, is nonzero
at every path component of `ℕ`, so its support is infinite: an element of the declaration at this
instance that is no finitely supported function on `π₀ ℕ`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.1, p. 30, prose.
Catalogue: qt-def-r-0-x-functions-on-the-set-of-components. -/
theorem support_one_nat_not_finite :
    ¬ (Function.support (1 : ComponentFunctions ℚ ℕ)).Finite := by
  have h : Function.support (1 : ComponentFunctions ℚ ℕ) = Set.univ :=
    Set.eq_univ_of_forall fun _ => one_ne_zero
  rw [h]
  exact Set.infinite_univ_iff.mpr (not_finite_iff_infinite.mp not_finite_zerothHomotopy_nat)

/-- The printed case back: for finitely many path components, every element of
`ComponentFunctions K X` is finitely supported.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.1, p. 30, prose.
Catalogue: qt-def-r-0-x-functions-on-the-set-of-components. -/
theorem support_finite_of_finite (K : Type*) [CommRing K] (X : Type*) [TopologicalSpace X]
    [Finite (ZerothHomotopy X)] (f : ComponentFunctions K X) : (Function.support f).Finite :=
  Set.toFinite _

/-- The printed case back: for finitely many path components, `ComponentFunctions K X` is
linearly equivalent to the finitely supported `K`-valued functions on `π₀ X`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.1, p. 30, prose.
Catalogue: qt-def-r-0-x-functions-on-the-set-of-components. -/
theorem finsupp_equiv_of_finite (K : Type*) [CommRing K] (X : Type*) [TopologicalSpace X]
    [Finite (ZerothHomotopy X)] :
    Nonempty ((ZerothHomotopy X →₀ K) ≃ₗ[K] ComponentFunctions K X) :=
  ⟨Finsupp.linearEquivFunOnFinite K K _⟩

end GroupoidRing.ComponentFunctionsWidening
