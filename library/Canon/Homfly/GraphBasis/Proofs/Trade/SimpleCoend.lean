/-
The coend of a semisimple category with finitely many classes of simple objects.
-/
import Canon.Lemmas.Semisimple.Completeness
import Canon.Lemmas.TensorCat.RibbonOfSpherical
import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Category.Semisimple.Defs
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Biproduct
import Canon.TensorCat.CoendHopfPairing
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The coend of a semisimple category

If the objects are finite sums of members of a finite Hom-orthogonal family with scalar
endomorphisms, the sum of `Uᘁ ⊗ U` over the family is the coend of `Xᘁ ⊗ X`: the leg of an object
is read in any decomposition of it.

## Main results

* `SkeinStructure.GraphBasis.nonempty_decomposition`: decompositions into the chosen simples.
* `SkeinStructure.GraphBasis.exists_isRightDualCoend`: the coend.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits CategoryTheory.Semisimple Canon

namespace SkeinStructure.GraphBasis

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object is a finite direct sum of the chosen simple objects. -/
theorem nonempty_decomposition [Canon.IsSemisimpleCategory C] (A : C) :
    Nonempty (Decomposition (fun s : Canon.SimpleClass C => s.rep) A) := by
  obtain ⟨n, S, hS, b, ⟨hb⟩, ⟨e⟩⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject A
  let idx : Fin n → Canon.SimpleClass C := fun i =>
    have := hS i
    Canon.SimpleClass.mk (S i)
  have hidx : ∀ i, Nonempty ((idx i).rep ≅ S i) := fun i =>
    have := hS i
    Quotient.mk_out (s := simpleObjectSetoid C) (⟨S i, hS i⟩ : {X : C // Simple X})
  let σ : ∀ i, (idx i).rep ≅ S i := fun i => (hidx i).some
  refine ⟨{ n := n
            idx := idx
            ι := fun i => (σ i).hom ≫ b.ι i ≫ e.inv
            π := fun i => e.hom ≫ b.π i ≫ (σ i).inv
            ι_π := fun i => by simp
            ι_π_ne := fun i j h => by simp [reassoc_of% b.ι_π, dif_neg h]
            total := ?_ }⟩
  have key := congrArg (fun t => e.hom ≫ t ≫ e.inv) (IsBilimit.total hb)
  simpa [Preadditive.sum_comp, Preadditive.comp_sum] using key

variable (k : Type w) [Field k] [Linear k C]

/-- The chosen simple objects are Hom-orthogonal. -/
theorem homOrthogonal_rep [Canon.IsSemisimpleCategory C] :
    HomOrthogonal fun s : Canon.SimpleClass C => s.rep := fun s t hst => by
  refine ⟨fun f g => ?_⟩
  have h : ∀ f : s.rep ⟶ t.rep, f = 0 := fun f => by
    by_contra hf
    have hi : IsIso f := Canon.IsSemisimpleCategory.isIso_of_ne_zero inferInstance inferInstance hf
    refine hst ((Quotient.out_eq s).symm.trans ?_ |>.trans (Quotient.out_eq t))
    exact Quotient.sound ⟨@asIso _ _ _ _ f hi⟩
  rw [h f, h g]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {ι : Type*} [Fintype ι] {U : ι → C}

/-- The dual of a scalar multiple. -/
theorem mate_smul {X Y : C} (a : k) (f : X ⟶ Y) : (a • f)ᘁ = a • fᘁ := by
  simp [rightAdjointMate]

/-- **The coend.**  For a finite Hom-orthogonal family with scalar endomorphisms of which every
object is a sum, the sum of `Uᘁ ⊗ U` over the family is the coend of `Xᘁ ⊗ X`. -/
theorem exists_isRightDualCoend [HasFiniteBiproducts C] (hU : HomOrthogonal U)
    (hs : ∀ i (f : U i ⟶ U i), ∃ c : k, f = c • 𝟙 (U i))
    (hdec : ∀ A : C, Nonempty (Decomposition U A)) :
    ∃ (F : C) (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F), TensorCat.IsRightDualCoend F j := by
  classical
  let p : ι → C := fun i => ((U i)ᘁ : C) ⊗ U i
  let D : ∀ A, Decomposition U A := fun A => (hdec A).some
  let term : ∀ (A : C) (a : Fin (D A).n), (Aᘁ : C) ⊗ A ⟶ ⨁ p := fun A a =>
    (((rightAdjointMate ((D A).ι a))) ⊗ₘ (D A).π a) ≫ biproduct.ι p ((D A).idx a)
  let j : ∀ A : C, (Aᘁ : C) ⊗ A ⟶ ⨁ p := fun A => ∑ a, term A a
  -- a morphism between two summands is a scalar, zero if the indices differ
  have hmove : ∀ {i i' : ι} (f : U i ⟶ U i'),
      ((f)ᘁ ▷ U i) ≫ biproduct.ι p i = ((U i')ᘁ : C) ◁ f ≫ biproduct.ι p i' := by
    intro i i' f
    by_cases h : i = i'
    · subst h
      obtain ⟨c, rfl⟩ := hs i f
      simp [mate_smul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, p]
    · have h0 := hU.eq_zero h f
      subst h0
      simp [rightAdjointMate]
  refine ⟨⨁ p, j, ⟨fun A B g => ?_, fun Z k' hk => ?_⟩⟩
  · -- both sides are the double sum of the components of `g`
    have hsum : ∀ (a : Fin (D A).n) (b : Fin (D B).n),
        (((rightAdjointMate ((D B).ι b))) ⊗ₘ (D A).π a) ≫
            (((D A).ι a ≫ g ≫ (D B).π b)ᘁ ▷ U ((D A).idx a)) ≫ biproduct.ι p ((D A).idx a) =
          (((rightAdjointMate ((D B).ι b))) ⊗ₘ (D A).π a) ≫
            ((U ((D B).idx b))ᘁ : C) ◁ ((D A).ι a ≫ g ≫ (D B).π b) ≫
              biproduct.ι p ((D B).idx b) :=
      fun a b => by rw [hmove]
    have hl : (gᘁ) ▷ A ≫ j A = ∑ a, ∑ b, (((rightAdjointMate ((D B).ι b))) ⊗ₘ (D A).π a) ≫
        (((D A).ι a ≫ g ≫ (D B).π b)ᘁ ▷ U ((D A).idx a)) ≫ biproduct.ι p ((D A).idx a) := by
      rw [Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e : ∑ b, (rightAdjointMate ((D B).ι b)) ≫ ((D A).ι a ≫ g ≫ (D B).π b)ᘁ =
          gᘁ ≫ (rightAdjointMate ((D A).ι a)) := by
        simp only [← comp_rightAdjointMate, ← TensorCat.rightAdjointMate_sum]
        congr 1
        simp only [Category.assoc, ← Preadditive.comp_sum, (D B).total, Category.comp_id]
      show (gᘁ) ▷ A ≫ (((rightAdjointMate ((D A).ι a))) ⊗ₘ (D A).π a) ≫ _ = _
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, ← e]
      rw [sum_tensor, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have hr : (Bᘁ : C) ◁ g ≫ j B = ∑ a, ∑ b, (((rightAdjointMate ((D B).ι b))) ⊗ₘ (D A).π a) ≫
        ((U ((D B).idx b))ᘁ : C) ◁ ((D A).ι a ≫ g ≫ (D B).π b) ≫
          biproduct.ι p ((D B).idx b) := by
      rw [Finset.sum_comm, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have e : ∑ a, (D A).π a ≫ (D A).ι a ≫ g ≫ (D B).π b = g ≫ (D B).π b :=
        (D A).total_comp _
      show (Bᘁ : C) ◁ g ≫ (((rightAdjointMate ((D B).ι b))) ⊗ₘ (D B).π b) ≫ _ = _
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      conv_lhs => rw [← e, tensor_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [hl, hr]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsum a b
  · refine ⟨biproduct.desc fun i => k' (U i), fun A => ?_, fun h' hh => ?_⟩
    · rw [Preadditive.sum_comp]
      have e : ∀ a, term A a ≫ biproduct.desc (fun i => k' (U i)) =
          (Aᘁ : C) ◁ ((D A).π a ≫ (D A).ι a) ≫ k' A := fun a => by
        show ((((rightAdjointMate ((D A).ι a))) ⊗ₘ (D A).π a) ≫ biproduct.ι p _) ≫ _ = _
        rw [Category.assoc, biproduct.ι_desc, MonoidalCategory.tensorHom_def', Category.assoc,
          hk ((D A).ι a), whiskerLeft_comp, Category.assoc]
      simp only [e, ← Preadditive.sum_comp, ← whiskerLeft_sum, (D A).total, whiskerLeft_id,
        Category.id_comp]
    · refine biproduct.hom_ext' _ _ fun i => ?_
      rw [biproduct.ι_desc, ← hh (U i)]
      have e : ∀ a, term (U i) a =
          ((U i)ᘁ : C) ◁ ((D (U i)).π a ≫ (D (U i)).ι a) ≫ biproduct.ι p i := fun a => by
        show (((rightAdjointMate ((D (U i)).ι a))) ⊗ₘ (D (U i)).π a) ≫ _ = _
        rw [MonoidalCategory.tensorHom_def', Category.assoc, hmove, whiskerLeft_comp,
          Category.assoc]
      simp only [j, e, ← Preadditive.sum_comp, ← whiskerLeft_sum, (D (U i)).total,
        whiskerLeft_id, Category.id_comp]

end SkeinStructure.GraphBasis

end
