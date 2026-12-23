/-
The list of simple objects as a family whose weight glues.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Other.Proofs.Lemmas.Category.Fusion.GlobalDimPositive
import Canon.Other.Proofs.Lemmas.StateSum.SimpleFamily
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# A list of the simple objects of a modular category counts morphisms

For a list `V` of the simple objects of a modular category, different indices have different
objects, the dual of a member is isomorphic to a member, and the morphisms between two objects are
counted through the members.

## Main results

* `SkeinStructure.GraphBasis.exists_dual_finrank_hom`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module

namespace SkeinStructure.GraphBasis

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A list of the simple objects** has no repeated object, holds a dual of each member up to
isomorphism and satisfies the morphism formula. -/
theorem exists_dual_finrank_hom (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) {ι : Type*} [Fintype ι] {V : ι → C}
    (e : ι ≃ TensorCat.SimpleClass C) (he : ∀ i, Nonempty ((e i).out ≅ V i)) :
    Function.Injective V ∧ ∃ dual : ι → ι, (∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) ∧
      ∀ A B : C, finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B) := by
  classical
  have hF : TensorCat.IsFusion k C := hmod.1.1
  obtain ⟨ab, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (hS s.rep inferInstance)
  have : Finite (Canon.SimpleClass C) := Canon.IsMultifusionCategory.finite_simpleClass (k := k)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have hV : ∀ i, Simple (V i) := fun i => Simple.of_iso (X := V i) (Y := (e i).out) (he i).some.symm
  let f : ι ≃ Canon.SimpleClass C := e.trans TensorCat.otherSimpleClassEquiv.symm
  have hf : ∀ i, Nonempty ((f i).rep ≅ V i) := he
  refine ⟨fun i j hij => f.injective (Canon.SimpleClass.eq_of_iso
    ((hf i).some ≪≫ eqToIso hij ≪≫ (hf j).some.symm)), fun i =>
      have := hV i
      have := Canon.simple_rightDual_of_fusion (k := k) (V i)
      f.symm (Canon.SimpleClass.mk ((V i)ᘁ : C)), fun i => ?_, fun A B => ?_⟩
  · have := hV i
    have := Canon.simple_rightDual_of_fusion (k := k) (V i)
    obtain ⟨u⟩ := hf (f.symm (Canon.SimpleClass.mk ((V i)ᘁ : C)))
    rw [f.apply_symm_apply] at u
    exact ⟨(Canon.SimpleClass.rep_mk _).some.symm ≪≫ u⟩
  · rw [(Canon.isCompleteSimpleFamily_rep k (C := C)).finrank_hom A B, ← f.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(Linear.homCongr k (Iso.refl A) (hf i).some).finrank_eq,
        (Linear.homCongr k (hf i).some (Iso.refl B)).finrank_eq]

end SkeinStructure.GraphBasis

end
