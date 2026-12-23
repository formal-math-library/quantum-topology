import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.DG.SemifreeOperators
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.CompactGenerator
import Canon.InfinityCat.DerivedCategory
import Canon.InfinityCat.Localization
import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.InfinityCat.TensorColimits
import Canon.InfinityCat.UnitAndTensor
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Modules and base change form a symmetric monoidal family

The step of geometric Langlands that fixes the modules over animated algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

/-- Modules and base change form a symmetric monoidal family.  Let `k` be a field of
characteristic zero.  The dg algebras are a model of the animated algebras; over them the pairs
of an algebra and a module form a coCartesian family of symmetric monoidal infinity-categories,
which is therefore such a family over the animated algebras.  Along a map `φ : A → B` its
transport is the base change `B ⊗_A -`, a symmetric monoidal functor whose underlying functor is
left adjoint to restriction of scalars.  The modules over each `A` are presentable and stable,
`A` is the unit and a compact generator, and the tensor product preserves small colimits in each
variable.  The modules with homology in degree zero alone are the `H₀(A)`-modules; for `A` with
homology in degree zero alone the modules are the derived infinity-category of `H₀(A)`; for a
polynomial algebra in degree zero the fibre is the semifree complexes with their multilinear maps,
with the quasi-isomorphisms inverted.

Catalogue: qt-thm-w-gl-modules-form-a-symmetric-monoidal-family
First proved or stated (we believe): Lurie (2007), Derived Algebraic Geometry II: Noncommutative Algebra [t-structure and heart]; Lurie (2007), Derived Algebraic Geometry III: Commutative Algebra [symmetric monoidal structure and base change]. -/
theorem modules_form_symmetricMonoidalFamily (k : Type u) [Field k] [CharZero k] :
    IsEquivalence (toAnimated k) ∧
    IsCoCartesianFamily (moduleFamilyProj k) ∧
    (∃ (X : SSet.{u + 1}) (q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1})
      (j : moduleFamily k ⟶ X),
        IsCoCartesianFamily q ∧ IsEquivalence j ∧
          j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1}) ∧
    (∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      (∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h) ∧
      IsStableCategory (moduleCategory R) ∧
      (∃ h : IsSymmetricMonoidal (modProj (algebraVertex R)),
        SymmetricMonoidalInfinityCategory.IsUnitObject
          ⟨Mod (algebraVertex R), modProj (algebraVertex R), h⟩ (unitObject R)) ∧
      IsCompactGenerator.{u} (unitObject R) ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
        IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R))) ∧
      (∃ H : (InfinityCat.fullSubcomplex (moduleCategory R) (heartObjects R) : SSet.{u + 1}) ⟶
          nerve (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)), IsEquivalence H) ∧
      ((∀ i : ℤ, i ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes i) →
        ∃ E : moduleCategory R ⟶
            derivedInfinityCategory (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)),
          IsEquivalence E) ∧
      ∀ n : ℕ, R.1.obj.deg 0 = ⊤ → Nonempty (R.1.obj.carrier ≃ₐ[k] MvPolynomial (Fin n) k) →
        ∃ L : nerve (SemifreeOperators R.1) ⟶ (Mod (algebraVertex R) : SSet.{u + 1}),
          L ≫ modProj (algebraVertex R) = SemifreeOperators.toNFin R.1 ∧
            InfinityCat.IsLocalization L (SemifreeOperators.quasiIsos R.1)) ∧
    ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      (∀ (n : ℕ) (M : Fin n → SemifreeModule R.1.obj),
        IsCoCartesianEdge (moduleFamilyToAlgebra k) (baseChangeEdge φ n M)) ∧
      ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
        (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
        IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
          IsSymMonFunctor (modProj (algebraVertex R)) (modProj (algebraVertex S)) F ∧
          F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
            (underlying (modProj (algebraVertex R))).ι ≫ F ∧
          IsRestrictionOfScalars φ G ∧
          ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
            Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
              (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
                (InducedCategory.homMk G)) := sorry

end DerivedGeometry
