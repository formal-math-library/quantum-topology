/-
The KZ associator at normalised nilpotent elements realises the universal KZ associator.
-/
import Canon.Associator.Drinfeld
import Canon.ChordDiagram.Horizontal
import Canon.Export.FiniteType.KZHolonomy
import Canon.KZ.Associator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Ideal.Basic

/-!
# Realisation of the KZ associator by nilpotent elements

The associator of two normalised generators in an algebra with a nilpotent ideal is the image of
the universal associator of the Drinfeld–Kohno algebra, up to the order of nilpotency.
-/

namespace Export

open ChordDiagram

/-- Let `A` be a complex algebra, `I` a two-sided ideal with `I ^ (m + 1) = 0` and `t i j`,
`i, j` among three indices, elements of `A` with `t 0 1` and `t 1 2` in `I`.  Put
`a = t 0 1 / (2 π i)` and `b = t 1 2 / (2 π i)`.  Then the renormalised holonomy `Φ(a, b)` exists,
is the only one, is the series of the associator at `(a, b)` summed up to degree `m`, and realises
the universal associator `Φ_KZ` of the Drinfeld–Kohno algebra through the family up to order `m`:
some combination `h` of words in ordered pairs of distinct
indices takes the value `Φ(a, b)` when the pair `(i, j)` is sent to `t i j`, and the element of
the Drinfeld–Kohno algebra that it gives differs from `Φ_KZ` only in degrees above `m`.

Catalogue: qt-thm-w-export-kzassociator
Convention: for an arbitrary family, which need not satisfy the Drinfeld–Kohno relations, the image of `Φ_KZ` is read through a lift to the free algebra on the ordered pairs; `Φ_KZ` is the series of the reduced equation at the two generators divided by `2 π i`. -/
theorem kzAssociator_realises {A : Type*} [Ring A] [Algebra ℂ A] (I : Ideal A) [I.IsTwoSided]
    (m : ℕ) (hI : I ^ (m + 1) = ⊥) (t : Fin 3 → Fin 3 → A) (h₀₁ : t 0 1 ∈ I)
    (h₁₂ : t 1 2 ∈ I) :
    let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    let u : (p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) → HorizontalAlgebra ℂ 3 :=
      fun p => HorizontalAlgebra.chord ℂ p.1.1 p.1.2 p.2
    let universal : PowerSeries (HorizontalAlgebra ℂ 3) :=
      Associator.eval KZ.phi (c • HorizontalAlgebra.chord ℂ (0 : Fin 3) 1 (by decide))
        (c • HorizontalAlgebra.chord ℂ (1 : Fin 3) 2 (by decide))
    ∃ Φ : A, (∀ Ψ : A, IsKZHolonomy (c • t 0 1) (c • t 1 2) Ψ ↔ Ψ = Φ) ∧
      Φ = ∑ d ∈ Finset.range (m + 1),
        PowerSeries.coeff d (Associator.eval KZ.phi (c • t 0 1) (c • t 1 2)) ∧
      ∃ h : FreeAlgebra ℂ {p : Fin 3 × Fin 3 // p.1 ≠ p.2},
        FreeAlgebra.lift ℂ (fun p => t p.1.1 p.1.2) h = Φ ∧
        FreeAlgebra.lift ℂ u h - ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff d universal ∈
          ⨆ d > m, HorizontalAlgebra.gradedPart ℂ 3 d :=
  sorry

end Export
