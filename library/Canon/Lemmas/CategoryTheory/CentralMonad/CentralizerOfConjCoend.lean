/-
A family of conjugation coends gives a centralizer.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Centralizer
import Canon.Lemmas.CategoryTheory.CentralMonad.Unbend

/-!
# Centralizers from conjugation coends

In a monoidal category with right duals a conjugation coend of every object gives a coend of
`(X, Y) ↦ (Xᘁ ⊗ V) ⊗ Y` for every `V`, hence a centralizer.
-/

open CategoryTheory MonoidalCategory Limits Opposite

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (K : ∀ V : C, ConjCoend V)

/-- The cowedge of the universal family of a conjugation coend. -/
def unbendCowedge (V : C) : Cowedge (conjBifunctor V) :=
  Cowedge.mk (K V).T (fun Y => (α_ (Yᘁ : C) V Y).hom ≫ unbend (K V) Y) fun A B f => by
    dsimp
    rw [associator_naturality_left_assoc, associator_naturality_right_assoc,
      isDinatural_unbend (K V) f]

/-- The cowedge of a conjugation coend is universal. -/
theorem existsUnique_unbendCowedge_comp (V : C) (s : Cowedge (conjBifunctor V)) :
    ∃! h : (unbendCowedge K V).pt ⟶ s.pt, ∀ Y, (unbendCowedge K V).π Y ≫ h = s.π Y := by
  have hd : IsDinatural fun Y => (α_ (Yᘁ : C) V Y).inv ≫ s.π Y := fun A B f => by
    have h := Cowedge.condition s f
    dsimp at h
    dsimp only
    erw [associator_inv_naturality_left_assoc, associator_inv_naturality_right_assoc]
    exact congrArg _ h
  obtain ⟨h, hh, huniq⟩ := existsUnique_unbend_comp (K V) _ hd
  refine ⟨h, fun Y => ?_, fun m hm => huniq m fun Y => ?_⟩
  · change ((α_ _ _ _).hom ≫ _) ≫ h = _
    erw [Category.assoc, hh Y, Iso.hom_inv_id_assoc]
  · rw [← hm Y]
    exact ((congrArg (_ ≫ ·) (Category.assoc _ _ m)).trans (Iso.inv_hom_id_assoc _ _)).symm

/-- The cowedge of a conjugation coend is a coend. -/
noncomputable def isColimitUnbendCowedge (V : C) : IsColimit (unbendCowedge K V) :=
  Multicofork.IsColimit.mk _ (fun s => (existsUnique_unbendCowedge_comp K V s).exists.choose)
    (fun s => (existsUnique_unbendCowedge_comp K V s).exists.choose_spec)
    fun s _ hm => (existsUnique_unbendCowedge_comp K V s).unique hm
      (existsUnique_unbendCowedge_comp K V s).exists.choose_spec

/-- A centralizer from a family of conjugation coends. -/
noncomputable def centralizerOfConjCoend : Centralizer C where
  cowedge := unbendCowedge K
  isColimit := isColimitUnbendCowedge K

end CategoryTheory.CentralMonad
