/-
The comparison of foam homology with coloured Khovanov-Rozansky homology from its two inputs.
-/
import Canon.FoamCategories.BulletHomology.Proofs.ForwardCrossings
import Canon.Lemmas.FurtherTheory.FoamComparison.Model

/-!
# The assembly of the comparison

The foam homology of the dual of the complex of every diagram is the coloured homology once two
things are known: the foams on identity webs of `n`-labels are scalars, and for a diagram with
forward crossings the complexes without unbounded weights have a model at each large stage, a
family of scalar functors at the top weight whose homology on the complex of the diagram is the
coloured homology tensor the values on the identity, both tensor one more graded space.

* `FoamCat.exists_stage_dualFoamHomology_equiv`: **the comparison from the two inputs**.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody
  FurtherTheory.FoamComparison

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- **The comparison from its two inputs.** -/
theorem exists_stage_dualFoamHomology_equiv (hn : 2 ≤ n)
    (hs : ∀ s, HasScalarEnd k n (List.replicate s n))
    (hmodel : ∀ D : LinkDiagram n,
      (∀ p x y over q, ((p, .cross x y over, q) : LinkLayer n) ∈ D.1 →
        x.forward = true ∧ y.forward = true) →
      ∃ (s₀ : ℕ) (a b : ℤ), ∀ s, s₀ ≤ s → ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B)
        (d : B → ℤ) (G : ℤ → _ ⥤ ModuleCat.{0} k), IsColouredModel D a b s d G)
    (D : LinkDiagram n) :
    ∃ (s₀ : ℕ) (a b : ℤ), ∀ s, s₀ ≤ s →
      ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (hΦ : IsFoamation n Φ)
        (i j : ℤ),
        Nonempty (dualFoamHomology (foamComplex hΦ D) i j ≃ₗ[k]
          colouredKRHomology k D 0 (i - a) (j - b) × colouredKRHomology k D 1 (i - a) (j - b)) := by
  obtain ⟨D', hfwd, hKR, s₁, hfoam⟩ := exists_forwardCrossings_homology hn k D
  obtain ⟨s₀, a, b, hD'⟩ := hmodel D' hfwd
  refine ⟨max s₀ s₁, a, b, fun s hle Φ hΦ i j => ?_⟩
  obtain ⟨B, _, _, d, G, hG⟩ := hD' s (le_trans (le_max_left _ _) hle)
  have := hG.additive
  obtain ⟨W, _, _, w, hw⟩ := hG.homology
  obtain ⟨e⟩ := hfoam s (le_trans (le_max_right _ _) hle) Φ hΦ i j
  obtain ⟨e'⟩ := hΦ.nonempty_dualFoamHomology_of_model (by omega) D'
    (fun ⟨p, _, q⟩ hl x y over e => hfwd p x y over q (e ▸ hl)) (hs s) G hG.map_smul
    hG.map_eq_zero d hG.unit
    (fun i j => ModuleCat.of k
      (colouredKRHomology k D' 0 (i - a) (j - b) × colouredKRHomology k D' 1 (i - a) (j - b)))
    w hw i j
  exact ⟨(e.toLinearEquiv.trans e').trans
    ((hKR 0 (i - a) (j - b)).some.prodCongr (hKR 1 (i - a) (j - b)).some)⟩

end FoamCat

end
