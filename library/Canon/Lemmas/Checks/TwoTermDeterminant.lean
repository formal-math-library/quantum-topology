import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Comp
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Criterion

/-!
# The determinant of a composite of maps of two-term complexes

The relation `Matrix.IsTwoTermDet` computes the action of a quasi-isomorphism on determinant lines
with an explicit sign. With this sign the action of a composite is the product of the two actions.

## Main statements

* `Checks.TwoTermDeterminant.isTwoTermDet_comp`
-/

open DetCohomology Matrix

namespace Checks.TwoTermDeterminant

/-- If `f` and `g` are maps of two-term complexes of free modules that act on the determinant
lines by `δ` and `ε`, then `f` followed by `g` acts by `δ * ε`. -/
theorem isTwoTermDet_comp {R : Type*} [CommRing R] {n₀ n₁ m₀ m₁ l₀ l₁ : ℕ}
    {d : Matrix (Fin n₁) (Fin n₀) R} {d' : Matrix (Fin m₁) (Fin m₀) R}
    {d'' : Matrix (Fin l₁) (Fin l₀) R} {f₀ : Matrix (Fin m₀) (Fin n₀) R}
    {f₁ : Matrix (Fin m₁) (Fin n₁) R} {g₀ : Matrix (Fin l₀) (Fin m₀) R}
    {g₁ : Matrix (Fin l₁) (Fin m₁) R} {δ ε : R} (hf : IsTwoTermDet d d' f₀ f₁ δ)
    (hg : IsTwoTermDet d' d'' g₀ g₁ ε) :
    IsTwoTermDet d d'' (g₀ * f₀) (g₁ * f₁) (δ * ε) := by
  let f : TwoTerm.Hom ⟨n₀, n₁, d⟩ ⟨m₀, m₁, d'⟩ := ⟨f₀, f₁, hf.1⟩
  let g : TwoTerm.Hom ⟨m₀, m₁, d'⟩ ⟨l₀, l₁, d''⟩ := ⟨g₀, g₁, hg.1⟩
  obtain ⟨hf', hδ⟩ := f.isQuis_and_det_eq_of_isTwoTermDet hf
  obtain ⟨hg', hε⟩ := g.isQuis_and_det_eq_of_isTwoTermDet hg
  have h := hf.2.fst
  have h' := hg.2.fst
  rw [← hδ, ← hε, ← TwoTerm.Hom.det_comp hf' hg']
  exact (f.comp g).isTwoTermDet_det (hf'.comp hg') (by dsimp only; lia)

end Checks.TwoTermDeterminant
