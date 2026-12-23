import Canon.Geometry.Manifold.Analytic.Subanalytic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Topology.Sheaves.Skyscraper

open scoped Manifold
open TopologicalSpace CategoryTheory

namespace ConstructibleWidening

open Classical in
/-- Over any field `k`, the skyscraper sheaf on `ℝ` at `0` with value `k^(ℕ)` (finitely supported
sequences, an infinite-dimensional `k`-vector space) is not R-constructible: its stalk at `0` is
`k^(ℕ)`, whose standard basis is indexed by the infinite `ℕ`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, Definition 2.7 (p. 330).
Catalogue: rt-def-r-constructible-sheaf.
-/
theorem not_isRConstructible_skyscraper_finsupp (k : Type) [Field k] :
    ¬ TopCat.Sheaf.IsRConstructible 𝓘(ℝ, ℝ)
      (skyscraperSheaf (X := TopCat.of ℝ) (0 : ℝ) (ModuleCat.of k (ℕ →₀ k))) := by
  rintro ⟨-, hfin⟩
  have := hfin 0
  let e : (skyscraperSheaf (X := TopCat.of ℝ) (0 : ℝ)
      (ModuleCat.of k (ℕ →₀ k))).presheaf.stalk (0 : ℝ) ≃ₗ[k] (ℕ →₀ k) :=
    (skyscraperPresheafStalkOfSpecializes (X := TopCat.of ℝ) (0 : ℝ)
      (ModuleCat.of k (ℕ →₀ k)) specializes_rfl).toLinearEquiv
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv e
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ k (ℕ →₀ k))
  exact not_finite ℕ

open Classical in
/-- The witness: over the field `ZMod 2` (outside the source's `ℂ`), the skyscraper sheaf on `ℝ`
at `0` with value `(ℤ/2)^(ℕ)` is not R-constructible: the definition's stalk clause decides it.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, Definition 2.7 (p. 330).
Catalogue: rt-def-r-constructible-sheaf.
-/
theorem not_isRConstructible_skyscraper_zmod_two :
    ¬ TopCat.Sheaf.IsRConstructible 𝓘(ℝ, ℝ)
      (skyscraperSheaf (X := TopCat.of ℝ) (0 : ℝ) (ModuleCat.of (ZMod 2) (ℕ →₀ ZMod 2))) :=
  not_isRConstructible_skyscraper_finsupp (ZMod 2)

/-- The dropped assumption fails at the witness: the field `ZMod 2` is not `ℂ` (it is finite, `ℂ`
is not), so the sheaf above is not a sheaf of `ℂ`-vector spaces as in the source.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, Definition 2.7 (p. 330).
Catalogue: rt-def-r-constructible-sheaf.
-/
theorem not_nonempty_ringEquiv_zmod_two_complex : ¬ Nonempty (ZMod 2 ≃+* ℂ) := by
  rintro ⟨e⟩
  have : Infinite ℂ := Infinite.of_injective ((↑) : ℕ → ℂ) Nat.cast_injective
  have : Finite ℂ := Finite.of_equiv (ZMod 2) e.toEquiv
  exact not_finite ℂ

open Classical in
/-- The printed case back: over `ℂ`, the skyscraper sheaf on `ℝ` at `0` with value `ℂ^(ℕ)` is not
R-constructible.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, Definition 2.7 (p. 330).
Catalogue: rt-def-r-constructible-sheaf.
-/
theorem not_isRConstructible_skyscraper_complex :
    ¬ TopCat.Sheaf.IsRConstructible 𝓘(ℝ, ℝ)
      (skyscraperSheaf (X := TopCat.of ℝ) (0 : ℝ) (ModuleCat.of ℂ (ℕ →₀ ℂ))) :=
  not_isRConstructible_skyscraper_finsupp ℂ

end ConstructibleWidening
