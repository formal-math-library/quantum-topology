import Canon.AlgebraicGeometry.Perfectoid.Diamond.Solid
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Sites.ConstantSheaf

noncomputable section
open CategoryTheory Opposite Limits ZeroObject
universe w t u u₁ v u₂ v₂

namespace SheafOfModules
variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v})
  [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- `Λ[U]` corepresents sections over `U`: `Hom(Λ[U], F) ≃ F(U)`.
Catalogue: nt-con-the-pro-tale-sheaf-j-attached-to-a-quasi-pro-tale-map. -/
theorem nonempty_freeYoneda_hom_equiv (U : C) (F : SheafOfModules.{v} R) :
    Nonempty (((freeYoneda R).obj U ⟶ F) ≃ F.val.obj (op U)) :=
  ⟨((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).trans
    PresheafOfModules.freeYonedaEquiv⟩

/-- For a pro-system with an initial index `i₀` (`j = j_{i₀}` qcqs étale), the natural map
`Λ[U_{i₀}] → j_♮Λ` is an isomorphism: `j_♮Λ = j_{i₀!}Λ`.
Catalogue: nt-con-the-pro-tale-sheaf-j-attached-to-a-quasi-pro-tale-map. -/
theorem isIso_toJSharp_of_isInitial {I : Type v} [SmallCategory I] (D : I ⥤ C) {i₀ : I}
    (h : IsInitial i₀) : IsIso (toJSharp R (coneOfDiagramInitial h D)) := by
  have := IsLimit.hom_isIso (limitOfDiagramInitial h (D ⋙ freeYoneda R)) (limit.isLimit _)
    ((limit.isLimit _).liftConeMorphism (coneOfDiagramInitial h (D ⋙ freeYoneda R)))
  exact (Cone.forget _).map_isIso
    ((limit.isLimit _).liftConeMorphism (coneOfDiagramInitial h (D ⋙ freeYoneda R)))

end SheafOfModules

namespace AlgebraicGeometry.PreAdicSpace.Perf

/-- The objects `F` for which `φ ↦ t ≫ φ` on `Hom(B, F)` is bijective are closed under
limits.
Catalogue: nt-def-solid-sheaf. -/
theorem bijective_comp_of_isLimit {𝒜 : Type u₂} [Category.{v₂} 𝒜] {A B : 𝒜} (t : A ⟶ B)
    {K : Type u₁} [Category.{v} K] {G : K ⥤ 𝒜} {c : Cone G} (hc : IsLimit c)
    (h : ∀ k, Function.Bijective fun φ : B ⟶ G.obj k => t ≫ φ) :
    Function.Bijective fun φ : B ⟶ c.pt => t ≫ φ := by
  refine ⟨fun φ φ' e => hc.hom_ext fun k => (h k).1 ?_, fun ψ => ?_⟩
  · change t ≫ φ ≫ c.π.app k = t ≫ φ' ≫ c.π.app k
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ c.π.app k) e
  · choose φ hφ using fun k => (h k).2 (ψ ≫ c.π.app k)
    simp only at hφ
    refine ⟨hc.lift { pt := B, π := { app := φ, naturality := fun k k' m => ?_ } }, ?_⟩
    · simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
      refine (h k').1 ?_
      change t ≫ φ k' = t ≫ φ k ≫ G.map m
      rw [hφ k', ← Category.assoc, hφ k, Category.assoc, c.w]
    · dsimp only
      refine hc.hom_ext fun k => ?_
      rw [Category.assoc, hc.fac]
      exact hφ k

variable {p : ℕ}

/-- A ring with a map from the zero ring is zero. -/
theorem subsingleton_of_hom {A : RingCat.{u + 1}} (f : RingCat.of PUnit ⟶ A) : Subsingleton A :=
  subsingleton_of_zero_eq_one ((map_zero f.hom).symm.trans (map_one f.hom))

end AlgebraicGeometry.PreAdicSpace.Perf
