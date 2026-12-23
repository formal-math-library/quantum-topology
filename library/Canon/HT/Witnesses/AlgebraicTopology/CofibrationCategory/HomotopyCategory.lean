import Canon.AlgebraicTopology.CofibrationCategory.HomotopyCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.ModelCategory.Injective

universe v₁ v₂ u₁ u₂

open CategoryTheory Limits HomotopicalAlgebra
open scoped CochainComplex.Plus.modelCategoryQuillen

namespace HT.Witnesses.AlgebraicTopology.CofibrationCategory.HomotopyCategory

section Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences D] [CategoryWithCofibrations D]

/-- An equivalence of categories whose functor preserves weak equivalences and cofibrations is
exact. -/
theorem isExactFunctor_of_equivalence (e : C ≌ D)
    (hW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), weakEquivalences C f → weakEquivalences D (e.functor.map f))
    (hC : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), cofibrations C f → cofibrations D (e.functor.map f)) :
    IsExactFunctor e.functor where
  map_weakEquivalences := hW
  map_cofibrations := hC
  isInitial_obj hX := ⟨hX.isInitialObj _⟩
  isPushout_map sq _ := e.functor.map_isPushout sq

/-- An equivalence of categories whose functor preserves and reflects weak equivalences and
preserves cofibrations, with the isomorphisms of `D` weak equivalences, has the approximation
property: it is exact, and `φ : F A ⟶ Z` is `F (η_A ≫ G φ) ≫ ε_Z`. -/
theorem hasApproximationProperty_of_equivalence (e : C ≌ D)
    (hW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), weakEquivalences C f ↔ weakEquivalences D (e.functor.map f))
    (hC : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), cofibrations C f → cofibrations D (e.functor.map f))
    (hiso : MorphismProperty.isomorphisms D ≤ weakEquivalences D) :
    HasApproximationProperty e.functor where
  toIsExactFunctor := isExactFunctor_of_equivalence e (fun _ _ f hf ↦ (hW f).1 hf) hC
  weakEquivalences_iff := hW
  exists_weakEquivalence A Z _ φ :=
    ⟨e.inverse.obj Z, e.toAdjunction.homEquiv A Z φ, e.counit.app Z,
      hiso _ (inferInstanceAs (IsIso (e.counit.app Z))),
      (e.toAdjunction.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)⟩

end Equivalence

section Shift

/-- Bounded below cochain complexes of `ℤ`-modules, with Quillen's injective model structure. -/
abbrev PlusInt : Type 1 := CochainComplex.Plus (ModuleCat.{0} ℤ)

/-- The shift `K ↦ K⟦n⟧` preserves and reflects quasi-isomorphisms of bounded below complexes. -/
theorem weakEquivalences_shift_iff (n : ℤ) {X Y : PlusInt} (f : X ⟶ Y) :
    weakEquivalences PlusInt f ↔ weakEquivalences PlusInt ((shiftFunctor PlusInt n).map f) := by
  have h := (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).arrow_iso_iff
    (Arrow.isoOfNatIso ((CochainComplex.Plus.ι _).commShiftIso n) (Arrow.mk f))
  exact ((CochainComplex.quasiIso_shift_iff _ n).symm.trans h.symm :)

/-- Isomorphisms of bounded below complexes are quasi-isomorphisms. -/
theorem isomorphisms_le_weakEquivalences :
    MorphismProperty.isomorphisms PlusInt ≤ weakEquivalences PlusInt := fun _ _ f hf ↦ by
  have : IsIso f := hf
  change QuasiIso ((CochainComplex.Plus.ι _).map f)
  infer_instance

/-- The shift functor `K ↦ K⟦1⟧` on bounded below cochain complexes of `ℤ`-modules (Quillen's
injective structure: cofibrations the monomorphisms, weak equivalences the quasi-isomorphisms) is
an exact functor of cofibration categories.
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.3; The mathlib Community,
Mathlib.Algebra.Homology.ModelCategory.Injective, module docstring and instance
CochainComplex.Plus.modelCategoryQuillen; Sattler, Constructive homotopy theory of marked
semisimplicial sets, arXiv:1809.11168, 2.2; Stacks Project, Tag 011G. Catalogue:
ht-def-exact-functor-2. -/
theorem isExactFunctor_shiftPlusInt : IsExactFunctor (shiftFunctor PlusInt (1 : ℤ)) :=
  isExactFunctor_of_equivalence (shiftEquiv PlusInt (1 : ℤ))
    (fun _ _ f hf ↦ (weakEquivalences_shift_iff 1 f).1 hf)
    (fun _ _ f (_ : Mono f) ↦ show Mono _ from inferInstance)

/-- The shift functor `K ↦ K⟦1⟧` on bounded below cochain complexes of `ℤ`-modules (Quillen's
injective structure) has the approximation property: it reflects quasi-isomorphisms, and every
`φ : A⟦1⟧ ⟶ Z` is the shift of its adjunct `A ⟶ Z⟦-1⟧` followed by the isomorphism
`Z⟦-1⟧⟦1⟧ ≅ Z`.
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.4; Ullmann, Controlled Algebra for
Simplicial Rings and Algebraic K-theory, arXiv:1401.7852, Definition 8.3.1; Nguyen, Uemura, ∞-type
theories, arXiv:2205.00798; The mathlib Community, Mathlib.Algebra.Homology.ModelCategory.Injective,
module docstring and instance CochainComplex.Plus.modelCategoryQuillen. Catalogue:
ht-def-approximation-property. -/
theorem hasApproximationProperty_shiftPlusInt :
    HasApproximationProperty (shiftFunctor PlusInt (1 : ℤ)) :=
  hasApproximationProperty_of_equivalence (shiftEquiv PlusInt (1 : ℤ))
    (fun _ _ f ↦ weakEquivalences_shift_iff 1 f)
    (fun _ _ f (_ : Mono f) ↦ show Mono _ from inferInstance) isomorphisms_le_weakEquivalences

end Shift

end HT.Witnesses.AlgebraicTopology.CofibrationCategory.HomotopyCategory

