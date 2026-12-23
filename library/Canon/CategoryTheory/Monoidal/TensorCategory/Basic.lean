import Canon.CategoryTheory.Monoidal.TensorCategory.AddMonoidGradedVect
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Widesubcategory
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.TensorProduct.Finite


universe v u w

namespace CategoryTheory

open MonoidalCategory Limits

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

structure MonoidalSubcategory where
  obj : ObjectProperty C
  [isMonoidal : obj.IsMonoidal]
  hom : MorphismProperty obj.FullSubcategory
  [isMonoidalStable : hom.IsMonoidalStable]

attribute [instance] MonoidalSubcategory.isMonoidal MonoidalSubcategory.isMonoidalStable

variable {C} in
def MonoidalSubcategory.full (P : ObjectProperty C) [P.IsMonoidal] : MonoidalSubcategory C where
  obj := P
  hom := ⊤
  isMonoidalStable :=
    { id_mem _ := trivial, comp_mem _ _ _ _ := trivial, whiskerLeft _ _ _ _ _ := trivial,
      whiskerRight _ _ _ := trivial, associator_hom_mem _ _ _ := trivial,
      associator_inv_mem _ _ _ := trivial, leftUnitor_hom_mem _ := trivial,
      leftUnitor_inv_mem _ := trivial, rightUnitor_hom_mem _ := trivial,
      rightUnitor_inv_mem _ := trivial }

def MonoidalCategory.invertibleObjects : ObjectProperty C :=
  fun X => ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

instance : (invertibleObjects C).IsMonoidal where
  prop_unit := ⟨𝟙_ C, ⟨λ_ _⟩, ⟨λ_ _⟩⟩
  prop_tensor X X' := fun ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ ⟨Y', ⟨e₁'⟩, ⟨e₂'⟩⟩ =>
    ⟨Y' ⊗ Y,
      ⟨α_ X X' (Y' ⊗ Y) ≪≫ whiskerLeftIso X ((α_ X' Y' Y).symm ≪≫ whiskerRightIso e₁' Y ≪≫
        λ_ Y) ≪≫ e₁⟩,
      ⟨α_ Y' Y (X ⊗ X') ≪≫ whiskerLeftIso Y' ((α_ Y X X').symm ≪≫ whiskerRightIso e₂ X' ≪≫
        λ_ X') ≪≫ e₂'⟩⟩

abbrev MonoidalSubcategory.invertibles : MonoidalSubcategory C :=
  .full (invertibleObjects C)

/-- The type of endofunctors of `C`, to be read with composition as tensor product: an object
`mop F` stands for `F`, and `mop F ⊗ mop G` is `mop (G ⋙ F)`, the composite that applies `G` first.
Its monoidal structure is that of `CategoryTheory.endofunctorCompMonoidalCategory`, carried by a
type of its own so that it can be an instance. -/
def Endofunctors (C : Type u) [Category.{v} C] : Type (max u v) := (C ⥤ C)ᴹᵒᵖ

namespace Endofunctors
variable (C : Type u) [Category.{v} C]

instance : Category (Endofunctors C) := inferInstanceAs (Category (C ⥤ C)ᴹᵒᵖ)

instance : MonoidalCategory (Endofunctors C) :=
  letI := endofunctorMonoidalCategory C
  inferInstanceAs (MonoidalCategory (C ⥤ C)ᴹᵒᵖ)

end Endofunctors

section Plumbing
variable (k : Type u) [Field k]

instance (Z : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{w, w} ((curriedTensor (ModuleCat.{u} k)).flip.obj Z) :=
  have := (ihom.adjunction Z).leftAdjoint_preservesColimits.{w, w}
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Z)

end Plumbing


section MonoidGradedVect
variable (k : Type u) [Field k]

abbrev MonoidGradedVect (G : Type u) : Type (u + 1) := AddMonoidGradedVect k (Additive G)

def MonoidGradedVect.finiteDimensional (G : Type u) : ObjectProperty (MonoidGradedVect k G) :=
  fun V => {g | ¬ IsZero (V g)}.Finite ∧ ∀ g, FiniteDimensional k (V g)

variable (G : Type u) [Monoid G] [DecidableEq G]

instance : (MonoidGradedVect.finiteDimensional k G).IsMonoidal where
  prop_unit := by
    refine ⟨(Set.finite_singleton (0 : Additive G)).subset fun g hg => ?_, fun g => ?_⟩
    · by_contra h
      exact hg (GradedObject.Monoidal.isInitialTensorUnitApply (I := Additive G)
        (C := ModuleCat.{u} k) g h).isZero
    · by_cases h : g = 0
      · subst h
        exact Module.Finite.equiv (GradedObject.Monoidal.tensorUnit₀ (I := Additive G)
          (C := ModuleCat.{u} k)).toLinearEquiv.symm
      · have := ModuleCat.isZero_iff_subsingleton.1
          (GradedObject.Monoidal.isInitialTensorUnitApply (I := Additive G)
            (C := ModuleCat.{u} k) g h).isZero
        infer_instance
  prop_tensor V W hV hW := by
    classical
    let F (g : Additive G) (i : (fun p : Additive G × Additive G => p.1 + p.2) ⁻¹' {g}) :
        ModuleCat.{u} k := V i.1.1 ⊗ W i.1.2
    have hF : ∀ g i, IsZero (V i.1.1) ∨ IsZero (W i.1.2) → Subsingleton (F g i) := by
      rintro g i (hx | hy)
      · have := ModuleCat.isZero_iff_subsingleton.1 hx
        exact (TensorProduct.uniqueLeft (R := k) (M := V i.1.1) (N := W i.1.2)).instSubsingleton
      · have := ModuleCat.isZero_iff_subsingleton.1 hy
        exact (TensorProduct.uniqueRight (R := k) (M := V i.1.1) (N := W i.1.2)).instSubsingleton
    let e g := ModuleCat.coprodIsoDirectSum.{u} (R := k) (F g)
    refine ⟨(hV.1.image2 (· + ·) hW.1).subset fun g hg => ?_, fun g => ?_⟩
    · by_contra h
      refine hg (IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.2
        (@DFinsupp.unique _ _ _ fun i => hF g i ?_).instSubsingleton) (e g))
      by_contra h'
      rw [not_or] at h'
      exact h ⟨i.1.1, h'.1, i.1.2, h'.2, i.2⟩
    · have hS : {i : (fun p : Additive G × Additive G => p.1 + p.2) ⁻¹' {g} |
          ¬ IsZero (V i.1.1) ∧ ¬ IsZero (W i.1.2)}.Finite :=
        (hV.1.prod hW.1).preimage Subtype.val_injective.injOn
      let f : (DirectSum hS.toFinset fun i => F g i) →ₗ[k] DirectSum _ fun i => F g i :=
        DirectSum.toModule k hS.toFinset _ fun i => DirectSum.lof k _ (fun i => F g i) i
      have : ∀ i, FiniteDimensional k (F g i) := fun i => by
        have := hV.2 i.1.1
        have := hW.2 i.1.2
        exact Module.Finite.tensorProduct k (V i.1.1) (W i.1.2)
      have : FiniteDimensional k (DirectSum _ fun i => F g i) := by
        refine Module.Finite.of_surjective f fun x => ?_
        induction x using DirectSum.induction_on with
        | zero => exact ⟨0, map_zero f⟩
        | of i m =>
          by_cases hi : i ∈ hS.toFinset
          · exact ⟨DirectSum.lof k hS.toFinset (fun i => F g i) ⟨i, hi⟩ m,
              DirectSum.toModule_lof k _ _⟩
          · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and_or, not_not, not_not] at hi
            have := hF g i hi
            exact ⟨0, by rw [map_zero, Subsingleton.elim m 0, map_zero]⟩
        | add x y hx hy =>
          obtain ⟨a, rfl⟩ := hx
          obtain ⟨b, rfl⟩ := hy
          exact ⟨a + b, map_add f a b⟩
      exact Module.Finite.equiv (e g).toLinearEquiv.symm

end MonoidGradedVect

end CategoryTheory
