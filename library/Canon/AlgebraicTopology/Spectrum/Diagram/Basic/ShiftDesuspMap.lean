import Canon.AlgebraicTopology.Spectrum.Diagram.Basic

open OnePoint

universe u

noncomputable section

namespace MatrixGroupSpectrum

variable (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ))

/-- The map `(F_m A)(n) → (F_m A')(n)` of a based continuous map `f : A → A'`:
`[γ, a, v] ↦ [γ, f a, v]` and `∗ ↦ ∗` (well defined: `f` carries `a₀` to `a₀'`, and the balancing
`γ(1 ⊕ B)` does not touch the `A`-coordinate).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
def shiftDesuspMap {A A' : Type u} [TopologicalSpace A] [TopologicalSpace A'] {a₀ : A}
    {a₀' : A'} (f : C(A, A')) (hf : f a₀ = a₀') (m n : ℕ) :
    shiftDesusp G a₀ m n → shiftDesusp G a₀' m n :=
  Quot.map (Sum.map (fun t => ⟨(t.1.1, f t.1.2.1, t.1.2.2), t.2⟩) id) fun x y h => by
    rcases h with ⟨hx, hy⟩ | ⟨t, B, C, hC, rfl, rfl⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rcases x with x | x
        · rcases hx with hx | hx
          · exact Or.inl ((congrArg f hx).trans hf)
          · exact Or.inr hx
        · trivial
      · rcases y with y | y
        · rcases hy with hy | hy
          · exact Or.inl ((congrArg f hy).trans hf)
          · exact Or.inr hy
        · trivial
    · exact Or.inr ⟨⟨(t.1.1, f t.1.2.1, t.1.2.2), t.2⟩, B, C, hC, rfl, rfl⟩

end MatrixGroupSpectrum
