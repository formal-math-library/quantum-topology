/-
Characters of the classes of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FloerAnalysis.Stab.ModelClasses

/-!
# Characters and domains

A sign of the classes of two families of curves that multiplies and is one on constant domains
sees only the domain up to a constant.

## Main results

* `FarFloer.Signs.character_eq_of_isDomain`: a character sees only the domain up to a constant.
-/

open Set Metric SymmetricProductSpace HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.Stab

open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- A multiplicative sign of classes that is one on constant domains is the same on classes
whose domains differ by a constant. -/
theorem character_eq_of_isDomain {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ} {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {χ : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄,
      WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y → ℤˣ}
    (hmul : ∀ ⦃x y z : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (y : SymmetricProductSpace S d) z), χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (hconst : ∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x : SymmetricProductSpace S d) x) (F : S → ℤ) (k : ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ F →
      (∀ p ∈ offCurves (range ∘ a) (range ∘ b), F p = k) → χ (x := x) (y := x) φ = 1)
    {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    (φ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) y) (F F' : S → ℤ) (k : ℤ)
    (hF : IsDomain (range ∘ a) (range ∘ b) φ F) (hF' : IsDomain (range ∘ a) (range ∘ b) φ' F')
    (hk : ∀ q ∈ offCurves (range ∘ a) (range ∘ b), F' q = F q + k) : χ φ' = χ φ := by
  obtain ⟨η, -, -, hη, -⟩ := exists_inverse_class ha hb hab x.2 y.2 φ
  have key : ∀ (χ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) y) (G : S → ℤ) (m : ℤ),
      IsDomain (range ∘ a) (range ∘ b) χ' G →
      (∀ q ∈ offCurves (range ∘ a) (range ∘ b), G q = F q + m) →
      χ χ' * χ (x := y) (y := x) η = 1 := fun χ' G m hG hm => by
    rw [← hmul]
    exact hconst x _ _ m (isDomain_juxtapose x.2 y.2 x.2 hG (hη F hF)) fun q hq => by
      simp only [Pi.add_apply, Pi.neg_apply, hm q hq]
      ring
  exact mul_right_cancel ((key φ' F' k hF' hk).trans
    (key φ F 0 hF fun _ _ => (add_zero _).symm).symm)

end FarFloer.Signs

end
