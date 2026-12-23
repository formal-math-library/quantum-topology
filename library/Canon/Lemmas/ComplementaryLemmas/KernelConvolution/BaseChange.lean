import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.Universal

/-!
# Base change and the projection formula

For a formalism of sheaves the adjunctions between inverse and direct images give the base change
maps and the maps of the projection formula.  For quasi-coherent sheaves they are isomorphisms when
the morphisms are flat.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal AlgebraicGeometry Limits

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

variable {C : Type u} [Category.{v} C] (F : SheafFormalism.{v, u, v₁, u₁} C)

/-- The base change map `φ^* w_* A ⟶ w'_* φ'^* A` of a commutative square. -/
def baseChangeMap {Z' Z W' W : C} {φ' : Z' ⟶ Z} {w' : Z' ⟶ W'} {w : Z ⟶ W} {φ : W' ⟶ W}
    (h : φ' ≫ w = w' ≫ φ) (A : F.D Z) :
    (F.pull φ).obj ((F.push w).obj A) ⟶ (F.push w').obj ((F.pull φ').obj A) :=
  (F.adj w').homEquiv _ _ ((pullIso F rfl _).inv ≫ (pullIso F h _).hom ≫
    (F.pull φ').map ((F.adj w).counit.app A))

/-- The map `M ⊗ w_* A ⟶ w_* (w^* M ⊗ A)` of the projection formula. -/
def projectionMap {Z W : C} (w : Z ⟶ W) (M : F.D W) (A : F.D Z) :
    M ⊗ (F.push w).obj A ⟶ (F.push w).obj ((F.pull w).obj M ⊗ A) :=
  (F.adj w).homEquiv _ _ (δ (F.pull w) M ((F.push w).obj A) ≫ (𝟙 _ ⊗ₘ (F.adj w).counit.app A))

/-- Base change holds in cartesian squares in which one of the two morphisms lies in `P`, and the
projection formula holds. -/
structure HasBaseChange (P : MorphismProperty C) : Prop where
  /-- Base change. -/
  isIso_baseChangeMap {Z' Z W' W : C} {φ' : Z' ⟶ Z} {w' : Z' ⟶ W'} {w : Z ⟶ W} {φ : W' ⟶ W}
    (sq : IsPullback φ' w' w φ) (h : P w ∨ P φ) (A : F.D Z) : IsIso (baseChangeMap F sq.w A)
  /-- The projection formula. -/
  isIso_projectionMap {Z W : C} (w : Z ⟶ W) (M : F.D W) (A : F.D Z) : IsIso (projectionMap F w M A)

variable {F}

/-- A map is universal if its adjoint is an isomorphism. -/
lemma isUniversal_of_isIso {T W : C} {w : T ⟶ W} {B : F.D W} {A : F.D T}
    {e : (F.pull w).obj B ⟶ A} (h : IsIso ((F.adj w).homEquiv _ _ e)) : IsUniversal F w e := by
  have h₁ := (isUniversal_counit F w A).iso_comp ((F.adj w).homEquiv _ _ e)
  have h₂ := (F.adj w).homEquiv_counit _ _ ((F.adj w).homEquiv _ _ e)
  rwa [← h₂, Equiv.symm_apply_apply] at h₁

/-- The inverse image along an isomorphism is an equivalence. -/
lemma isEquivalence_pull {T W : C} (w : T ⟶ W) [IsIso w] : (F.pull w).IsEquivalence :=
  Functor.IsEquivalence.mk' (F.pull (inv w))
    ((F.pullId W).symm ≪≫ F.pullComp (IsIso.inv_hom_id w))
    ((F.pullComp (IsIso.hom_inv_id w)).symm ≪≫ F.pullId T)

/-- The direct image along an isomorphism. -/
lemma isUniversal_id {T W : C} (w : T ⟶ W) [IsIso w] (B : F.D W) :
    IsUniversal F w (𝟙 ((F.pull w).obj B)) := fun N => by
  have := isEquivalence_pull (F := F) w
  simp only [Category.comp_id]
  exact ⟨(F.pull w).map_injective, (F.pull w).map_surjective⟩

/-- The adjoint of a universal map is an isomorphism. -/
lemma IsUniversal.isIso_homEquiv {T W : C} {w : T ⟶ W} {B : F.D W} {A : F.D T}
    {e : (F.pull w).obj B ⟶ A} (he : IsUniversal F w e) : IsIso ((F.adj w).homEquiv _ _ e) := by
  obtain ⟨i, hi⟩ := he.exists_iso (isUniversal_counit F w A)
  have h : (F.adj w).homEquiv _ _ e = i.hom := by
    have h₁ := (F.adj w).homEquiv_counit _ _ i.hom
    rw [← hi, ← h₁, Equiv.apply_symm_apply]
  rw [h]
  infer_instance

/-- Base change can be checked on any universal map. -/
lemma isIso_baseChangeMap {Z' Z W' W : C} {φ' : Z' ⟶ Z} {w' : Z' ⟶ W'} {w : Z ⟶ W} {φ : W' ⟶ W}
    (h : φ' ≫ w = w' ≫ φ) {B : F.D W} {A : F.D Z} {e : (F.pull w).obj B ⟶ A}
    (he : IsUniversal F w e) (he' : IsUniversal F w' ((pullIso F rfl B).inv ≫ (pullIso F h B).hom ≫
      (F.pull φ').map e)) : IsIso (baseChangeMap F h A) := by
  obtain ⟨i, hi⟩ := (isUniversal_counit F w A).exists_iso he
  have h₁ := he'.iso_comp ((F.pull φ).map i.hom)
  have h₂ : (F.pull w').map ((F.pull φ).map i.hom) ≫ (pullIso F rfl B).inv ≫ (pullIso F h B).hom ≫
      (F.pull φ').map e = (pullIso F rfl _).inv ≫ (pullIso F h _).hom ≫
        (F.pull φ').map ((F.adj w).counit.app A) := by
    rw [Iso.eq_inv_comp, ← pullIso_naturality_assoc, Iso.hom_inv_id_assoc, pullIso_naturality_assoc,
      ← Functor.map_comp, hi]
  rw [h₂] at h₁
  exact h₁.isIso_homEquiv

/-- The projection formula can be checked on any universal map. -/
lemma isIso_projectionMap {Z W : C} {w : Z ⟶ W} {B : F.D W} {A : F.D Z} {e : (F.pull w).obj B ⟶ A}
    (he : IsUniversal F w e) {M : F.D W}
    (he' : IsUniversal F w (δ (F.pull w) M B ≫ (𝟙 ((F.pull w).obj M) ⊗ₘ e))) :
    IsIso (projectionMap F w M A) := by
  obtain ⟨i, hi⟩ := (isUniversal_counit F w A).exists_iso he
  have h₁ := he'.iso_comp (𝟙 M ⊗ₘ i.hom)
  have h₂ := δ_natural_assoc (F.pull w) (𝟙 M) i.hom (𝟙 _ ⊗ₘ e)
  rw [CategoryTheory.Functor.map_id, tensorHom_comp_tensorHom, hi, Category.comp_id] at h₂
  rw [← h₂] at h₁
  exact h₁.isIso_homEquiv

namespace HasBaseChange

variable {P : MorphismProperty C} (hF : HasBaseChange F P)

include hF

/-- The inverse image of a direct image is the direct image of the inverse image. -/
lemma isUniversal_pull {Z' Z W' W : C} {φ' : Z' ⟶ Z} {w' : Z' ⟶ W'} {w : Z ⟶ W} {φ : W' ⟶ W}
    (sq : IsPullback φ' w' w φ) (h : P w ∨ P φ) {k : Z' ⟶ W} (hk : w' ≫ φ = k) (hk' : φ' ≫ w = k)
    (A : F.D Z) : IsUniversal F w' ((pullIso F hk _).inv ≫ (pullIso F hk' _).hom ≫
      (F.pull φ').map ((F.adj w).counit.app A)) := by
  subst hk
  exact isUniversal_of_isIso (hF.isIso_baseChangeMap sq h A)

/-- The projection formula for universal maps. -/
lemma isUniversal_tensor {Z W : C} {w : Z ⟶ W} {B : F.D W} {A : F.D Z} {e : (F.pull w).obj B ⟶ A}
    (he : IsUniversal F w e) (M : F.D W) :
    IsUniversal F w (δ (F.pull w) M B ≫ (𝟙 ((F.pull w).obj M) ⊗ₘ e)) := by
  obtain ⟨i, hi⟩ := he.exists_iso (isUniversal_counit F w A)
  have h₁ := (isUniversal_of_isIso (hF.isIso_projectionMap w M A)).iso_comp (𝟙 M ⊗ₘ i.hom)
  have h₂ := δ_natural_assoc (F.pull w) (𝟙 M) i.hom (𝟙 _ ⊗ₘ (F.adj w).counit.app A)
  rw [CategoryTheory.Functor.map_id, tensorHom_comp_tensorHom, hi, Category.comp_id] at h₂
  rwa [← h₂] at h₁

end HasBaseChange

end ComplementaryLemmas.KernelConvolution
