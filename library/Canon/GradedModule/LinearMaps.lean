import Canon.Lemmas.GradedModule.LinearMaps

/-!
# Linear maps out of a finite-dimensional graded module, as a functor

For a finite-dimensional graded module `L` over a graded algebra `A` over a field `k` and a
degree-preserving homomorphism `φ : A → Aᵒᵖ`, the `k`-linear maps out of `L` form a functor from
finite-dimensional graded modules to finite-dimensional graded `A`-modules.

## Main definitions

* `GradedModuleCatB.linearMapsFunctor`: the functor `M ↦ Hom_k(L, M)`.
-/

universe u v

open CategoryTheory MulOpposite

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {𝒜' : ℤ → Submodule k A'} [GradedAlgebra 𝒜']
  (φ : A →ₐ[k] Aᵐᵒᵖ)

/-- The functor that sends a finite-dimensional graded `A'`-module `M` to the graded `A`-module
of the `k`-linear maps `L → M`, and a morphism to composition with it: the graded
`Hom_k(L, -)` of a finite-dimensional graded module `L`, whose maps of degree `t` raise
degrees by `t`, with the action `(a • f) x = f (φ a • x)` of
`A` through `φ : A → Aᵒᵖ`.

See more: standard textbooks
Convention: left modules; a right action is read as a left one through the degree-preserving anti-homomorphism φ; A' acts on M only through the scalars of k, so that the maps are all k-linear maps. -/
noncomputable def linearMapsFunctor (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
    (L : GradedModuleCatB 𝒜) [Module.Finite k (RestrictScalars k A L)] :
    (isFiniteDimensional k 𝒜').FullSubcategory ⥤ (isFiniteDimensional k 𝒜).FullSubcategory where
  obj M := haveI : Module.Finite k (RestrictScalars k A' M.obj) := M.property
    ⟨linearMapsObj φ L M.obj hφ, isFiniteDimensional_linearMapsObj φ L M.obj hφ⟩
  map {M N} g := haveI : Module.Finite k (RestrictScalars k A' M.obj) := M.property
    haveI : Module.Finite k (RestrictScalars k A' N.obj) := N.property
    ObjectProperty.homMk (ofLinearMap
      { toFun := fun f : linearMaps k A A' L M.obj =>
          (⟨g.hom.1.toAddMonoidHom.comp f.1, fun r x => by
            change g.hom.1 (f.1 (algebraMap k A r • x)) = algebraMap k A' r • g.hom.1 (f.1 x)
            rw [f.2, map_smul]⟩ : linearMaps k A A' L N.obj)
        map_add' := fun f f' => Subtype.ext (AddMonoidHom.ext fun x => map_add g.hom.1 _ _)
        map_smul' := fun a f => rfl }
      fun t f hf j x hx => g.hom.2 _ _ (hf j x hx))
  map_id M := rfl
  map_comp f g := rfl

instance linearMapsFunctor.additive (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
    (L : GradedModuleCatB 𝒜) [Module.Finite k (RestrictScalars k A L)] :
    (linearMapsFunctor (𝒜' := 𝒜') φ hφ L).Additive where
  map_add := rfl

end GradedModuleCatB
