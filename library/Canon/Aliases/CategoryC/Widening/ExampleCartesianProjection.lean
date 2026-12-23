import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

namespace Aliases.CategoryC

open CategoryTheory

/-- A cartesian arrow and a lift that is not cartesian. Over the base `0 < 1`, take the first
projection `p : Fin 2 × Fin 2 ⥤ Fin 2`. The arrow `(0, 0) ⟶ (1, 0)` over `0 ⟶ 1` is
cartesian: an arrow `ζ ⟶ (1, 0)` with `p ζ ⟶ 0` forces `ζ = (0, 0)`. The arrow
`(0, 0) ⟶ (0, 1)` over `𝟙 0` is a lift but not cartesian: the identity of `(0, 1)` lies over
`𝟙 0` and ends at `(0, 1)`, but there is no arrow `(0, 1) ⟶ (0, 0)`.
The source's definition: for every `ψ : ζ → η` and every `h : pζ → pξ` with `pφ ∘ h = pψ`, a
unique `θ : ζ → ξ` with `pθ = h` and `φ ∘ θ = ψ`.
Catalogue: qt-def-cartesian-morphism-in-a-category-over-a-base. -/
theorem isStronglyCartesian_fst_value :
    ∃ (p : Fin 2 × Fin 2 ⥤ Fin 2) (R S : Fin 2) (f : R ⟶ S) (a b a' b' : Fin 2 × Fin 2)
      (φ : a ⟶ b) (φ' : a' ⟶ b') (f' : p.obj a' ⟶ p.obj b'),
      p.IsStronglyCartesian f φ ∧ p.IsHomLift f' φ' ∧ ¬ p.IsStronglyCartesian f' φ' := by
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have thin : ∀ {x y : Fin 2 × Fin 2} (u v : x ⟶ y), u = v :=
    fun u v => Prod.ext (Subsingleton.elim u.1 v.1) (Subsingleton.elim u.2 v.2)
  have lift : ∀ {x y : Fin 2 × Fin 2} (u : x ⟶ y) (f : x.1 ⟶ y.1),
      (CategoryTheory.Prod.fst (Fin 2) (Fin 2)).IsHomLift f u :=
    fun u f => IsHomLift.of_fac _ _ _ rfl rfl (Subsingleton.elim _ _)
  let φ : ((0 : Fin 2), (0 : Fin 2)) ⟶ ((1 : Fin 2), (0 : Fin 2)) := (homOfLE h01, 𝟙 _)
  let φ' : ((0 : Fin 2), (0 : Fin 2)) ⟶ ((0 : Fin 2), (1 : Fin 2)) := (𝟙 _, homOfLE h01)
  have hφ : (CategoryTheory.Prod.fst (Fin 2) (Fin 2)).IsStronglyCartesian (homOfLE h01) φ := by
    have := lift φ (homOfLE h01)
    refine ⟨fun {a''} g ψ _ => ?_⟩
    let χ : a'' ⟶ ((0 : Fin 2), (0 : Fin 2)) := (g, ψ.2)
    exact ⟨χ, ⟨lift χ g, thin _ _⟩, fun _ _ => thin _ _⟩
  refine ⟨CategoryTheory.Prod.fst (Fin 2) (Fin 2), 0, 1, homOfLE h01, _, _, _, _, φ, φ',
    𝟙 (0 : Fin 2), hφ, lift φ' (𝟙 (0 : Fin 2)), fun hc => ?_⟩
  have := lift (𝟙 ((0 : Fin 2), (1 : Fin 2))) (𝟙 (0 : Fin 2) ≫ 𝟙 (0 : Fin 2))
  obtain ⟨χ, -, -⟩ := hc.universal_property' (a' := ((0 : Fin 2), (1 : Fin 2)))
    (𝟙 (0 : Fin 2)) (𝟙 ((0 : Fin 2), (1 : Fin 2)))
  have h10 : (1 : Fin 2) ≤ 0 := leOfHom χ.2
  exact absurd h10 (by decide)

end Aliases.CategoryC
