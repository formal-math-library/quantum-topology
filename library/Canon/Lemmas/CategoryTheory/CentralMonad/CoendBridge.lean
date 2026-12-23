/-
Universal dinatural families out of `Yᘁ ⊗ V ⊗ Y` and conjugation coends.
-/
import Canon.Lemmas.Center.ConjCoend
import Canon.Lemmas.Center.InductionCoend

/-!
# From coends of `Y ↦ Yᘁ ⊗ V ⊗ Y` to conjugation coends

In a monoidal category with right duals a family `i Y : Yᘁ ⊗ V ⊗ Y ⟶ T` gives, by a coevaluation
of `Y`, a family `CentralMonad.bend i Y : V ⊗ Y ⟶ Y ⊗ T`. If `i` is dinatural, this family is
natural, and if `i` is universal among dinatural families, `(T, bend i)` is a conjugation coend:
tensoring with an object on the right preserves the universal property, because the object has a
dual.

* `CentralMonad.bend`, `CentralMonad.bend_natural`: the natural family and its naturality.
* `CentralMonad.conjCoendOfUniversal`: the conjugation coend of a universal dinatural family.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {V T W : C}

/-- A family `g Y : Yᘁ ⊗ V ⊗ Y ⟶ W` is dinatural in `Y`. -/
def IsDinatural (g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W) : Prop :=
  ∀ ⦃A B : C⦄ (f : A ⟶ B), (fᘁ : (Bᘁ : C) ⟶ (Aᘁ : C)) ▷ (V ⊗ A) ≫ g A = (Bᘁ : C) ◁ V ◁ f ≫ g B

/-- The family `V ⊗ Y ⟶ Y ⊗ W` obtained from a family `Yᘁ ⊗ V ⊗ Y ⟶ W` by a coevaluation. -/
def bend (g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W) (Y : C) : V ⊗ Y ⟶ Y ⊗ W :=
  tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) W (g Y)

/-- The bent family of a dinatural family is natural. -/
theorem bend_natural {g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W} (hg : IsDinatural g) {A B : C}
    (f : A ⟶ B) : V ◁ f ≫ bend g B = bend g A ≫ f ▷ W := by
  dsimp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (V ◁ f) ≫ η_ B (Bᘁ : C) ▷ (V ⊗ B)) ⊗≫ B ◁ g B := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ B (Bᘁ : C) ▷ (V ⊗ A) ⊗≫ B ◁ ((Bᘁ : C) ◁ V ◁ f ≫ g B) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ B (Bᘁ : C) ≫ B ◁ (fᘁ : (Bᘁ : C) ⟶ (Aᘁ : C))) ▷ (V ⊗ A) ⊗≫ B ◁ g A := by
      rw [← hg f]; monoidal
    _ = 𝟙 _ ⊗≫ η_ A (Aᘁ : C) ▷ (V ⊗ A) ⊗≫ (f ▷ ((Aᘁ : C) ⊗ V ⊗ A) ≫ B ◁ g A) := by
      rw [coevaluation_comp_rightAdjointMate]; monoidal
    _ = 𝟙 _ ⊗≫ η_ A (Aᘁ : C) ▷ (V ⊗ A) ⊗≫ (A ◁ g A ≫ f ▷ W) := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

variable (i : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ T)

/-- A composite with the bent family is the transpose of the composite with the family. -/
theorem bend_whiskerRight_comp (Y : C) {A : C} (g : T ⊗ A ⟶ W) :
    bend i Y ▷ A ≫ (α_ Y T A).hom ≫ Y ◁ g =
      tensorLeftHomEquiv ((V ⊗ Y) ⊗ A) Y (Yᘁ : C) W
        ((α_ (Yᘁ : C) (V ⊗ Y) A).inv ≫ i Y ▷ A ≫ g) := by
  dsimp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- Transposing a morphism out of `(Yᘁ ⊗ V ⊗ Y) ⊗ A` commutes with precomposition. -/
theorem tensorRightHomEquiv_whiskerRight_comp {X X' A : C} (f : X ⟶ X') (g : X' ⊗ A ⟶ W) :
    tensorRightHomEquiv X A (Aᘁ : C) W (f ▷ A ≫ g) =
      f ≫ tensorRightHomEquiv X' A (Aᘁ : C) W g := by
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ η_ A (Aᘁ : C) ≫ f ▷ (A ⊗ (Aᘁ : C))) ⊗≫ g ▷ (Aᘁ : C) := by
      monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ X' ◁ η_ A (Aᘁ : C)) ⊗≫ g ▷ (Aᘁ : C) := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- The transposes of the bent-back morphisms of a natural family are dinatural. -/
theorem isDinatural_transpose {A : C} (ν : ∀ Z, (V ⊗ Z) ⊗ A ⟶ Z ⊗ W)
    (hν : ∀ {Z Z' : C} (f : Z ⟶ Z'), (V ◁ f) ▷ A ≫ ν Z' = ν Z ≫ f ▷ W) :
    IsDinatural fun Y : C =>
      tensorRightHomEquiv _ A (Aᘁ : C) W (CenterInduction.bendComp V ν Y (Yᘁ : C)) := by
  intro Y Y' f
  rw [← tensorRightHomEquiv_whiskerRight_comp, ← tensorRightHomEquiv_whiskerRight_comp]
  congr 1
  have h := CenterInduction.bendComp_dinatural V ν hν Y (Yᘁ : C) Y' (Y'ᘁ : C) f
  dsimp only [CenterInduction.dmap] at h
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, id_whiskerRight,
    Category.id_comp] at h
  exact h

/-- A universal dinatural family `Yᘁ ⊗ V ⊗ Y ⟶ T` in a category with right duals makes `T` a
conjugation coend of `V`. -/
noncomputable def conjCoendOfUniversal (hi : IsDinatural i)
    (huniv : ∀ {W : C} (g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W), IsDinatural g →
      ∃! h : T ⟶ W, ∀ Y, i Y ≫ h = g Y) : ConjCoend V where
  T := T
  u := bend i
  u_natural f := bend_natural hi f
  hom_ext {A W} g g' h := by
    apply (tensorRightHomEquiv T A (Aᘁ : C) W).injective
    refine ExistsUnique.unique (huniv (fun Y => i Y ≫ tensorRightHomEquiv T A (Aᘁ : C) W g)
      fun Y Y' f => by simp only [← Category.assoc, hi f]) (fun Y => rfl) fun Y => ?_
    rw [← tensorRightHomEquiv_whiskerRight_comp, ← tensorRightHomEquiv_whiskerRight_comp]
    congr 1
    have h' := h Y
    rw [bend_whiskerRight_comp, bend_whiskerRight_comp] at h'
    exact ((cancel_epi _).mp ((tensorLeftHomEquiv _ _ _ _).injective h')).symm
  exists_desc {A W} ν hν := by
    obtain ⟨k, hk, -⟩ := huniv _ (isDinatural_transpose ν hν)
    refine ⟨(tensorRightHomEquiv T A (Aᘁ : C) W).symm k, fun Y => ?_⟩
    rw [bend_whiskerRight_comp, ← Equiv.eq_symm_apply, Iso.inv_comp_eq]
    apply (tensorRightHomEquiv _ A (Aᘁ : C) W).injective
    rw [tensorRightHomEquiv_whiskerRight_comp, Equiv.apply_symm_apply]
    exact hk Y

end CategoryTheory.CentralMonad
