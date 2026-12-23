/-
Lie algebra weight systems on the combinatorial Kontsevich integral: statement.
-/
import Canon.ChordDiagram.LieWeightSystem
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Kontsevich.Combinatorial.Integral
import Canon.QuantumInvariant.KillingLinkValue
import Canon.Knot.Standard

/-!
# Lie algebra weight systems give Reshetikhin–Turaev invariants: statement

* `Kontsevich.ParenthesizedDiagram.lieWeightSeries_normalizedCombinatorialIntegral_div_eq`: for a
  simple Lie algebra over `ℂ` with a representation, the weight system of the Killing form on the
  normalised combinatorial integral, divided by its value on the zero-framed unknot, is the
  Reshetikhin–Turaev invariant divided in the same way.
-/

open scoped Manifold

namespace Kontsevich.ParenthesizedDiagram

/-- **Lie algebra weight systems on `Ẑ` give the Reshetikhin–Turaev invariants.**  Let `g` be a
simple Lie algebra over `ℂ`, `V` a non-zero representation `ρ = LieModule.toEnd ℂ g V` of finite
dimension and `b` a basis of `g` orthonormal for the Killing form.  The framed oriented link `L`
and the zero-framed unknot `O` are presented by decomposed parenthesised diagrams and have values
`x`, `y` of the invariant `τ_{g,ρ}` at `q = e^h`, that is with `R₂₁ R = 1 + h t + O(h²)` for the
tensor `t` dual to the Killing form, and Drinfeld associators exist.  For any Drinfeld associator
`φ`, even or not, with `Φ = φ(t₁₂, t₂₃)`: `Ẑ_Φ(L)` depends neither on the diagram nor on the
associator; and for all diagrams and values `W(Ẑ_Φ(O))` and `y` have the constant term `dim V`, so
that they are invertible, and `W(Ẑ_Φ(L)) / W(Ẑ_Φ(O)) = x / y` in `ℂ⟦h⟧`.

Catalogue: qt-thm-w-lie-algebra-weight-systems-on-z-give-reshetikhin
First proved or stated (we believe): Le, Murakami (1996), The universal Vassiliev-Kontsevich invariant for framed oriented links; Kassel (1995), Quantum Groups. -/
theorem lieWeightSeries_normalizedCombinatorialIntegral_div_eq
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    {V : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Nontrivial V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ g)
    (hb : ∀ i j, killingForm ℂ g (b i) (b j) = if i = j then 1 else 0)
    (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    (∃ φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), Associator.IsDrinfeldSeries φ) ∧
      (∃ D : ParenthesizedDiagram m, D.Presents L) ∧
      (∃ E : ParenthesizedDiagram 1, E.Presents ⟨Knot.unknot, fun _ => 0⟩) ∧
      (∃ x, QuantumInvariant.IsKillingLinkValue (LieModule.toEnd ℂ g V) L.toSphere x) ∧
      (∃ y, QuantumInvariant.IsKillingLinkValue (LieModule.toEnd ℂ g V)
        ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 0⟩ y) ∧
      ∀ φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), Associator.IsDrinfeldSeries φ →
        (∀ φ' : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)),
          Associator.IsDrinfeldSeries φ' →
          ∀ D D' : ParenthesizedDiagram m, D.Presents L → D'.Presents L →
            D.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ) =
              D'.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ')) ∧
        ∀ (D : ParenthesizedDiagram m) (E : ParenthesizedDiagram 1) (x y : PowerSeries ℂ),
          D.Presents L → E.Presents ⟨Knot.unknot, fun _ => 0⟩ →
          QuantumInvariant.IsKillingLinkValue (LieModule.toEnd ℂ g V) L.toSphere x →
          QuantumInvariant.IsKillingLinkValue (LieModule.toEnd ℂ g V)
              ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 0⟩ y →
            PowerSeries.constantCoeff
                (ChordDiagram.lieWeightSeries (killingForm ℂ g)
                  (LieModule.traceForm_lieInvariant ℂ g g) b hb (LieModule.toEnd ℂ g V) 1
                  (E.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ))) =
                (Module.finrank ℂ V : ℂ) ∧
              PowerSeries.constantCoeff y = (Module.finrank ℂ V : ℂ) ∧
              ChordDiagram.lieWeightSeries (killingForm ℂ g)
                    (LieModule.traceForm_lieInvariant ℂ g g) b hb (LieModule.toEnd ℂ g V) m
                    (D.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ)) *
                  (ChordDiagram.lieWeightSeries (killingForm ℂ g)
                    (LieModule.traceForm_lieInvariant ℂ g g) b hb (LieModule.toEnd ℂ g V) 1
                    (E.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ)))⁻¹ =
                x * y⁻¹ := by
  sorry

end Kontsevich.ParenthesizedDiagram
