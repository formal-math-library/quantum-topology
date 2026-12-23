import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {C M : SSet.{u}}

/-- The relative mapping space `Map_Λ(X, Y) → Spec R` of two functors `X, Y : CAlg^cn_R → Mod_Λ`,
unstraightened as a simplicial set over `C = CAlg^cn_R`: the functor `A ↦ Map(X_A, Y_A)`, where
`X_A`, `Y_A` are the restrictions to `CAlg^cn_A = C^{A/}`. An `n`-simplex is `σ : Δⁿ → C` with a
natural transformation `X ev₁ → Y ev₁` of functors `σ^* C^{Δ¹} → M`: for each `k`-simplex
`(a, τ)` of `σ^* C^{Δ¹}` (`τ : Δᵏ × Δ¹ → C`, `τ|₀ = σ ∘ a`) a homotopy `Θ k a τ = some θ`,
`θ : Δᵏ × Δ¹ → M`, from `X ∘ τ|₁` to `Y ∘ τ|₁`, natural in `(a, τ)`; `Θ k a τ = none` off the
pullback.
See more: Lurie, Elliptic Cohomology II, Notation 3.2.8.
Catalogue: ht-con-the-relative-mapping-space-functor-map-x-y-over-spec-r. -/
abbrev relativeMappingSpace (X Y : C ⟶ M) : SSet.{u} where
  obj n := {p : (stdSimplex.obj n.unop ⟶ C) × (∀ (k : SimplexCategory) (_ : k ⟶ n.unop)
      (_ : stdSimplex.obj k ⊗ Δ[1] ⟶ C), Option (stdSimplex.obj k ⊗ Δ[1] ⟶ M)) //
    (∀ k a τ, (p.2 k a τ).isSome ↔ ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ p.1) ∧
    (∀ k j (b : j ⟶ k) a τ θ, p.2 k a τ = some θ →
      p.2 j (b ≫ a) ((SSet.stdSimplex.{u}).map b ▷ Δ[1] ≫ τ) =
        some ((SSet.stdSimplex.{u}).map b ▷ Δ[1] ≫ θ)) ∧
    ∀ k a τ θ, p.2 k a τ = some θ → ι₀ ≫ θ = ι₁ ≫ τ ≫ X ∧ ι₁ ≫ θ = ι₁ ≫ τ ≫ Y}
  map f := ↾fun p ↦ ⟨((SSet.stdSimplex.{u}).map f.unop ≫ p.1.1,
      fun k a τ ↦ p.1.2 k (a ≫ f.unop) τ),
    fun k a τ ↦ (p.2.1 k (a ≫ f.unop) τ).trans (Iff.of_eq (congrArg (ι₀ ≫ τ = ·)
      ((congrArg (· ≫ p.1.1) ((SSet.stdSimplex.{u}).map_comp a f.unop)).trans
        (Category.assoc _ _ _)))),
    fun k j b a τ θ h ↦ by simpa only [Category.assoc] using p.2.2.1 k j b (a ≫ f.unop) τ θ h,
    fun k a τ θ h ↦ p.2.2.2 k (a ≫ f.unop) τ θ h⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (· ≫ p.1.1) ((SSet.stdSimplex.{u}).map_id n.unop)).trans
        (Category.id_comp _)
    · funext k a τ
      exact congrArg (p.1.2 k · τ) (Category.comp_id a)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (· ≫ p.1.1) ((SSet.stdSimplex.{u}).map_comp g.unop f.unop)).trans
        (Category.assoc _ _ _)
    · funext k a τ
      exact congrArg (p.1.2 k · τ) (Category.assoc a g.unop f.unop).symm

/-- The structure map `Map_Λ(X, Y) → Spec R` of the relative mapping space, unstraightened: the
projection to `C = CAlg^cn_R`, `(σ, Θ) ↦ σ`.
See more: Lurie, Elliptic Cohomology II, Notation 3.2.8.
Catalogue: ht-con-the-relative-mapping-space-functor-map-x-y-over-spec-r. -/
def relativeMappingSpace.proj (X Y : C ⟶ M) : relativeMappingSpace X Y ⟶ C where
  app n := ↾fun p ↦ yonedaEquiv p.1.1
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact (yonedaEquiv_naturality f.unop p.1.1).symm

end SSet
