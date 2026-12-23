import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H] {L : C ⥤ D}

/-- A *derived natural transformation* of `α : F ⟶ F'`, for left derived functors `(LF, μ)` of
`F` and `(LF', μ')` of `F'` along the localization `L = γ : M ⥤ HoM`, is a natural
transformation `Lα : LF ⟶ LF'` such that `μ' ∘ Lαγ = α ∘ μ`, and this square is terminal among
commuting squares of the same shape. That is, for functors `K, K' : HoM ⥤ H`, transformations
`ξ : Kγ ⟶ F`, `ξ' : K'γ ⟶ F'` and `β : K ⟶ K'` with `α ∘ ξ = ξ' ∘ βγ`, the comparison maps
`σ : K ⟶ LF` (with `μ ∘ σγ = ξ`) and `σ' : K' ⟶ LF'` (with `μ' ∘ σ'γ = ξ'`) satisfy
`Lα ∘ σ = σ' ∘ β`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.1.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 3.7; Ramero, ∞-Categories and Homotopical Algebra.
Catalogue: ht-def-derived-natural-transformation. -/
structure IsLeftDerivedNatTrans {LF LF' : D ⥤ H} {F F' : C ⥤ H} (μ : L ⋙ LF ⟶ F)
    (μ' : L ⋙ LF' ⟶ F') (α : F ⟶ F') (Lα : LF ⟶ LF') : Prop where
  /-- The square `μ' ∘ Lαγ = α ∘ μ` commutes. -/
  comm : whiskerLeft L Lα ≫ μ' = μ ≫ α
  /-- The square is terminal among commuting squares over `α`. -/
  terminal (K K' : D ⥤ H) (ξ : L ⋙ K ⟶ F) (ξ' : L ⋙ K' ⟶ F') (β : K ⟶ K')
    (_ : ξ ≫ α = whiskerLeft L β ≫ ξ') (σ : K ⟶ LF) (σ' : K' ⟶ LF')
    (_ : whiskerLeft L σ ≫ μ = ξ) (_ : whiskerLeft L σ' ≫ μ' = ξ') : σ ≫ Lα = β ≫ σ'

/-- A *derived natural transformation* of `α : F ⟶ F'`, for right derived functors `(RF, ν)` of
`F` and `(RF', ν')` of `F'` along the localization `L = γ : M ⥤ HoM`, is a natural
transformation `Rα : RF ⟶ RF'` such that `Rαγ ∘ ν = ν' ∘ α`, and this square is initial among
commuting squares of the same shape. That is, for functors `P, P' : HoM ⥤ H`, transformations
`ζ : F ⟶ Pγ`, `ζ' : F' ⟶ P'γ` and `β : P ⟶ P'` with `βγ ∘ ζ = ζ' ∘ α`, the comparison maps
`ρ : RF ⟶ P` (with `ργ ∘ ν = ζ`) and `ρ' : RF' ⟶ P'` (with `ρ'γ ∘ ν' = ζ'`) satisfy
`β ∘ ρ = ρ' ∘ Rα`. This is the dual of `Functor.IsLeftDerivedNatTrans`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.1.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 3.7, dualised (remark after Definition 2.3); Ramero, ∞-Categories and Homotopical
Algebra.
Catalogue: ht-def-derived-natural-transformation. -/
structure IsRightDerivedNatTrans {RF RF' : D ⥤ H} {F F' : C ⥤ H} (ν : F ⟶ L ⋙ RF)
    (ν' : F' ⟶ L ⋙ RF') (α : F ⟶ F') (Rα : RF ⟶ RF') : Prop where
  /-- The square `Rαγ ∘ ν = ν' ∘ α` commutes. -/
  comm : ν ≫ whiskerLeft L Rα = α ≫ ν'
  /-- The square is initial among commuting squares over `α`. -/
  initial (P P' : D ⥤ H) (ζ : F ⟶ L ⋙ P) (ζ' : F' ⟶ L ⋙ P') (β : P ⟶ P')
    (_ : ζ ≫ whiskerLeft L β = α ≫ ζ') (ρ : RF ⟶ P) (ρ' : RF' ⟶ P')
    (_ : ν ≫ whiskerLeft L ρ = ζ) (_ : ν' ≫ whiskerLeft L ρ' = ζ') : ρ ≫ β = Rα ≫ ρ'

end CategoryTheory.Functor
