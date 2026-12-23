/-
The product of quantum observables is the limit of the products at small scales.
-/
import Canon.Lemmas.FurtherTheory.BV.ObservableProduct

/-!
# The product of quantum observables as a limit

Costello and Gwilliam define the product of two observables on disjoint open sets at a scale as the
limit, over smaller and smaller scales, of the flow of the product of their values.  The definition
`BVTheory.Quantisation.IsObservableProduct` asks that these flows do not depend on the small scale.
The two agree.

## Main results

* `BVTheory.Quantisation.isObservableProduct_iff_limit`: the product is the limit.
-/

open scoped Manifold ContDiff
open FurtherTheory.BV

noncomputable section

universe u

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
  {U V : Set M} {p q : ℤ} {A B O : I.Family}

/-- **The product of observables is a limit.**  For observables `A` and `B` on disjoint open sets
`O` is their product exactly when at every scale `Φ` it is the limit, as the scale `Ψ` tends to
zero, of the flow from `Ψ` to `Φ` of the product of `A` and `B` at `Ψ`. -/
theorem isObservableProduct_iff_limit (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hA : I.IsObservable U p A) (hB : I.IsObservable V q B) :
    I.IsObservableProduct A B O ↔
      ∀ Φ i m, ∀ w : Kernel T.bundle m, IsTestKernel w → ∀ ε > 0, ∃ W, IsDiagonalNhd W ∧
        ∀ Ψ : Parametrix G, Ψ.IsWithin W →
          (∃ P R, IsPropagatorDifference Ψ Φ P ∧
            IsObservableFlow P (I.interaction Ψ) (seriesMul (A Ψ) (B Ψ)) R) ∧
          ∀ P R, IsPropagatorDifference Ψ Φ P →
            IsObservableFlow P (I.interaction Ψ) (seriesMul (A Ψ) (B Ψ)) R →
              |R i m w - O Φ i m w| < ε := by
  refine ⟨fun h Φ i m w hw ε hε => ?_, fun h Φ i m => ?_⟩
  · obtain ⟨W, hW, -, e⟩ := h Φ i m
    refine ⟨W, hW, fun Ψ hΨ => ⟨(e Ψ hΨ).1, fun P R hP hR => ?_⟩⟩
    rwa [(e Ψ hΨ).2 P hP R hR w hw, sub_self, abs_zero]
  · obtain ⟨O', -, -, h'⟩ := exists_isObservableProduct I hU hV hUV hA hB
    obtain ⟨W, hW, hex, e⟩ := h' Φ i m
    refine ⟨W, hW, hex, fun Ψ hΨ => ⟨(e Ψ hΨ).1, fun P hP R hR w hw => ?_⟩⟩
    rw [(e Ψ hΨ).2 P hP R hR w hw]
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨Z, hZ, eZ⟩ := h Φ i m w hw ε hε
    obtain ⟨Θ, hΘ⟩ := G.exists_isWithin (hW.inter hZ)
    obtain ⟨⟨P', R', hP', hR'⟩, eΘ⟩ := eZ Θ fun x hx => (hΘ hx).2
    rw [← (e Θ fun x hx => (hΘ hx).1).2 P' hP' R' hR' w hw, Real.dist_eq]
    exact (eΘ P' R' hP' hR').le

end BVTheory.Quantisation
