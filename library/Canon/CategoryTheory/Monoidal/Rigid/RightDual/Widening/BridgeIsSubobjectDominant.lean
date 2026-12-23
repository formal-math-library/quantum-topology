import Canon.CategoryTheory.Monoidal.Rigid.RightDual
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

namespace RightDualBridge

open CategoryTheory MonoidalCategory

universe v v' u u'

/-- For a monoidal functor `F : A ⥤ B` from a right rigid
monoidal category to a rigid monoidal category, `F` is dominant in the subobject sense (every
object of `B` has a monomorphism into some `F X`) exactly when every object of `B` has an
epimorphism from some `F X`.
Catalogue: qt-def-dominant-functor. -/
theorem isSubobjectDominant_iff_forall_exists_epi {A : Type u} [Category.{v} A]
    [MonoidalCategory A] [RightRigidCategory A] {B : Type u'} [Category.{v'} B]
    [MonoidalCategory B] [RigidCategory B] (F : A ⥤ B) [F.Monoidal] :
    F.IsSubobjectDominant ↔ ∀ Y : B, ∃ (X : A) (f : F.obj X ⟶ Y), Epi f := by
  have hEpi : ∀ {P Q : B} [HasRightDual P] [HasRightDual Q] (f : P ⟶ Q), Mono f → Epi (fᘁ) := by
    intro P Q _ _ f hf
    refine ⟨fun {W} g h hgh => ?_⟩
    have : (tensorRight W).PreservesMonomorphisms :=
      Functor.preservesMonomorphisms_of_adjunction (tensorRightAdjunction (ᘁW) W)
    have hm : Mono (f ▷ W) := (tensorRight W).map_mono f
    have e : ∀ k : Pᘁ ⟶ W, η_ P Pᘁ ≫ P ◁ k ≫ f ▷ W = η_ Q Qᘁ ≫ Q ◁ (fᘁ ≫ k) := by
      intro k
      rw [whisker_exchange, MonoidalCategory.whiskerLeft_comp,
        coevaluation_comp_rightAdjointMate_assoc]
    have h1 : η_ P Pᘁ ≫ P ◁ g = η_ P Pᘁ ≫ P ◁ h := by
      rw [← cancel_mono (f ▷ W), Category.assoc, Category.assoc, e, e, hgh]
    have h2 := congrArg (tensorLeftHomEquiv _ P Pᘁ W).symm h1
    simp only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h2
    exact (cancel_epi _).1 h2
  have hMono : ∀ {P Q : B} [HasRightDual P] [HasRightDual Q] (f : P ⟶ Q), Epi f → Mono (fᘁ) := by
    intro P Q _ _ f hf
    refine ⟨fun {W} g h hgh => ?_⟩
    have : (tensorLeft W).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction (ᘁW) W)
    have he : Epi (W ◁ f) := (tensorLeft W).map_epi f
    have e : ∀ k : W ⟶ Qᘁ, W ◁ f ≫ k ▷ Q ≫ ε_ Q Qᘁ = (k ≫ fᘁ) ▷ P ≫ ε_ P Pᘁ := by
      intro k
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
        ← whisker_exchange_assoc]
    have h1 : g ▷ Q ≫ ε_ Q Qᘁ = h ▷ Q ≫ ε_ Q Qᘁ := by
      rw [← cancel_epi (W ◁ f), e, e, hgh]
    have h2 := congrArg (tensorRightHomEquiv _ Q Qᘁ (𝟙_ B)) h1
    simp only [tensorRightHomEquiv_whiskerRight_comp_evaluation] at h2
    exact (cancel_mono _).1 h2
  have iF : ∀ X : A, F.obj Xᘁ ≅ (F.obj X)ᘁ := fun X =>
    rightDualIso (F.mapExactPairing X Xᘁ) inferInstance
  have iY : ∀ Y : B, (ᘁY)ᘁ ≅ Y := fun Y =>
    rightDualIso inferInstance (inferInstance : ExactPairing (ᘁY) Y)
  constructor
  · intro hF Y
    obtain ⟨X, m, hm⟩ := hF (ᘁY)
    have : Epi (mᘁ) := hEpi m hm
    exact ⟨Xᘁ, (iF X).hom ≫ mᘁ ≫ (iY Y).hom, epi_comp _ _⟩
  · intro hF Y
    obtain ⟨X, p, hp⟩ := hF (ᘁY)
    have : Mono (pᘁ) := hMono p hp
    exact ⟨Xᘁ, (iY Y).inv ≫ pᘁ ≫ (iF X).inv, mono_comp _ _⟩

end RightDualBridge
