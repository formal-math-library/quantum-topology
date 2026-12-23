/-
Products of quantum observables, read at small scales.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Scale

/-!
# Products at small scales

The product of observables on disjoint opens is carried by the flow from any small scale, and so
its value at small scales is the product of series.  This is the form in which its laws are those
of the product of series.

## Main definitions

* `BVTheory.QuantisationOf.IsSmallScaleProduct`: equality with the product of series at small
  scales, order by order and degree by degree.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- At each order and degree, `O` is the product of `O₁` and `O₂` on test kernels at all small
enough scales. -/
def QuantisationOf.IsSmallScaleProduct {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
    (O₁ O₂ O : I.Family) : Prop :=
  ∀ i m, ∃ W, IsDiagonalNhd W ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin W →
    ∀ w : Kernel T.bundle m, IsTestKernel w → O Ψ i m w = seriesMul (O₁ Ψ) (O₂ Ψ) i m w

/-- The condition may be asked for any finite set of orders and degrees with one neighbourhood. -/
theorem QuantisationOf.IsSmallScaleProduct.exists_common {S₀ : Jet T.bundle}
    {I : QuantisationOf G S₀} {O₁ O₂ O : I.Family} (h : I.IsSmallScaleProduct O₁ O₂ O)
    (s : Finset (ℕ × ℕ)) :
    ∃ W, IsDiagonalNhd W ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin W → ∀ a ∈ s,
      ∀ w : Kernel T.bundle a.2, IsTestKernel w →
        O Ψ a.1 a.2 w = seriesMul (O₁ Ψ) (O₂ Ψ) a.1 a.2 w := by
  choose W hW hO using fun a : ℕ × ℕ => h a.1 a.2
  refine ⟨⋂ a : s, W a.1, IsDiagonalNhd.iInter fun a : s => hW a.1, fun Ψ hΨ a ha => ?_⟩
  exact hO a Ψ (hΨ.trans (Set.iInter_subset (fun b : s => W b.1) ⟨a, ha⟩))

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- At each order and degree, `O` is the product of `O₁` and `O₂` on test kernels at all small
enough scales. -/
abbrev IsSmallScaleProduct (I : Quantisation G) (O₁ O₂ O : I.Family) : Prop :=
  I.toQuantisationOf.IsSmallScaleProduct O₁ O₂ O

end BVTheory.Quantisation
