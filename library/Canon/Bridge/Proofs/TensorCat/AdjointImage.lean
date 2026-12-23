/-
Adjoints inside the image of a monoidal functor into a unitary category.
-/
import Canon.Lemmas.Braid.GeneratorInduction
import Canon.Lemmas.BraidRep.Basic
import Canon.Other.Proofs.Lemmas.Category.Unitary.Functor

/-!
# Adjoints in the image of a functor

For a monoidal functor into a unitary category whose structure isomorphisms are unitary, the
morphisms that have an image adjoint are closed under composition,
tensor products and, for a linear functor, linear combinations; the braid groups act by
unitaries.

## Main results

* `Canon.MonoidalUnitaryStructure.HasAdjointImage`: some morphism is sent to the adjoint.
* `Canon.UnitaryStructure.isUnitaryHom_map_rep`: braids go to unitaries.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe v u v' u'

namespace Canon

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  {A : Type u'} [Category.{v'} A]

namespace MonoidalUnitaryStructure

variable (U : MonoidalUnitaryStructure C) {F : A ⥤ C}

/-- The adjoint of the image of `f` is again an image. -/
def HasAdjointImage (F : A ⥤ C) {X Y : A} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, F.map g = U.dagger (F.map f)

variable {U}

theorem HasAdjointImage.comp {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : U.HasAdjointImage F f)
    (hg : U.HasAdjointImage F g) : U.HasAdjointImage F (f ≫ g) := by
  obtain ⟨f', hf'⟩ := hf
  obtain ⟨g', hg'⟩ := hg
  exact ⟨g' ≫ f', by rw [F.map_comp, F.map_comp, hf', hg', U.dagger_comp]⟩

/-- An inverse of a unitary is its adjoint. -/
theorem IsUnitaryHom.dagger_eq {X Y : C} {f : X ⟶ Y} (hf : U.IsUnitaryHom f) {g : Y ⟶ X}
    (h : f ≫ g = 𝟙 X) : U.dagger f = g :=
  (Category.comp_id _).symm.trans <| (congrArg (U.dagger f ≫ ·) h.symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ g) hf.2).trans (Category.id_comp g)

/-- The inverse of a unitary is unitary. -/
theorem IsUnitaryHom.of_inverse {X Y : C} {f : X ⟶ Y} (hf : U.IsUnitaryHom f) {g : Y ⟶ X}
    (h : f ≫ g = 𝟙 X) : U.IsUnitaryHom g :=
  hf.dagger_eq h ▸ hf.dagger

/-- An isomorphism that goes to a unitary has an image adjoint, its inverse. -/
theorem HasAdjointImage.of_isUnitaryHom {X Y : A} (e : X ≅ Y)
    (h : U.IsUnitaryHom (F.map e.hom)) : U.HasAdjointImage F e.hom :=
  ⟨e.inv, (h.dagger_eq (by rw [← F.map_comp, e.hom_inv_id, F.map_id])).symm⟩

section Linear

variable [Preadditive A]

theorem hasAdjointImage_zero [F.Additive] (X Y : A) : U.HasAdjointImage F (0 : X ⟶ Y) :=
  ⟨0, by rw [F.map_zero, F.map_zero, U.dagger_zero']⟩

theorem HasAdjointImage.add [F.Additive] {X Y : A} {f g : X ⟶ Y} (hf : U.HasAdjointImage F f)
    (hg : U.HasAdjointImage F g) : U.HasAdjointImage F (f + g) := by
  obtain ⟨f', hf'⟩ := hf
  obtain ⟨g', hg'⟩ := hg
  exact ⟨f' + g', by rw [F.map_add, F.map_add, hf', hg', U.dagger_add]⟩

theorem HasAdjointImage.smul [Linear ℂ A] [F.Linear ℂ] {X Y : A} {f : X ⟶ Y} (hf : U.HasAdjointImage F f)
    (z : ℂ) : U.HasAdjointImage F (z • f) := by
  obtain ⟨f', hf'⟩ := hf
  exact ⟨starRingEnd ℂ z • f', by rw [F.map_smul, F.map_smul, hf', U.dagger_smul]⟩

end Linear

variable [MonoidalCategory A] [F.Monoidal]

theorem HasAdjointImage.tensor (hμ : ∀ X Y, U.IsUnitaryHom (μ F X Y)) {X Y X' Y' : A}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : U.HasAdjointImage F f) (hg : U.HasAdjointImage F g) :
    U.HasAdjointImage F (f ⊗ₘ g) := by
  obtain ⟨f', hf'⟩ := hf
  obtain ⟨g', hg'⟩ := hg
  refine ⟨f' ⊗ₘ g', ?_⟩
  have hδ : ∀ P Q, U.dagger (δ F P Q) = μ F P Q := fun P Q => by
    rw [← (hμ P Q).dagger_eq (Functor.Monoidal.μ_δ F P Q), U.dagger_dagger]
  have hμ' : ∀ P Q, U.dagger (μ F P Q) = δ F P Q := fun P Q =>
    (hμ P Q).dagger_eq (Functor.Monoidal.μ_δ F P Q)
  rw [Functor.Monoidal.map_tensor, Functor.Monoidal.map_tensor, hf', hg', U.dagger_comp,
    U.dagger_comp, U.dagger_tensorHom, hδ, hμ', Category.assoc]

end MonoidalUnitaryStructure

namespace UnitaryStructure

variable [BraidedCategory C] (U : UnitaryStructure C)

/-- The braid group acts on tensor powers by unitaries. -/
theorem isUnitaryHom_rep (X : C) (n : ℕ) (b : Braid.BraidGroup n) :
    U.IsUnitaryHom (BraidRep.rep X n b).hom := by
  have hgen : ∀ n (i : Fin n), U.IsUnitaryHom (BraidRep.gen X n i).hom := by
    intro n i
    induction n with
    | zero => exact i.elim0
    | succ n ih =>
      induction i using Fin.cases with
      | zero =>
        rw [BraidRep.gen_zero, BraidRep.braidFirst_hom]
        have hα : U.IsUnitaryHom (α_ X X (BraidRep.tensorPow X n)).hom := by
          constructor <;> simp [U.dagger_associator]
        have hβ : U.IsUnitaryHom (β_ X X).hom := by
          constructor <;> simp [U.dagger_braiding]
        exact ((hα.of_inverse (Iso.hom_inv_id _)).comp ((hβ.whiskerRight _).comp hα))
      | succ j =>
        rw [BraidRep.gen_succ]
        exact (ih j).whiskerLeft X
  induction b using Braid.BraidGroup.induction_σ with
  | one => rw [map_one]; exact MonoidalUnitaryStructure.isUnitaryHom_id _
  | gen i =>
    cases n with
    | zero => exact i.elim0
    | succ m => rw [BraidRep.rep_σ]; exact hgen m i
  | mul x y hx hy => rw [map_mul]; exact hy.comp hx
  | inv x hx => rw [map_inv]; exact hx.of_inverse (Iso.hom_inv_id _)

/-- A monoidal functor with unitary structure isomorphisms, carrying braidings to braidings,
sends braids to unitaries. -/
theorem isUnitaryHom_map_rep [MonoidalCategory A] [BraidedCategory A] (F : A ⥤ C) [F.Braided]
    (hμ : ∀ X Y, U.IsUnitaryHom (μ F X Y)) (hε : U.IsUnitaryHom (ε F)) (W : A) (n : ℕ)
    (b : Braid.BraidGroup n) : U.IsUnitaryHom (F.map (BraidRep.rep W n b).hom) := by
  have hI : ∀ n, U.IsUnitaryHom (BraidRep.tensorPowIso F W n).hom := by
    intro n
    induction n with
    | zero => exact hε
    | succ n ih => exact (ih.whiskerLeft _).comp (hμ _ _)
  have h := congrArg Iso.hom (BraidRep.mapAutTensorPow_rep F W n b)
  rw [BraidRep.mapAutTensorPow_hom] at h
  have e : F.map (BraidRep.rep W n b).hom = (BraidRep.tensorPowIso F W n).inv ≫
      (BraidRep.rep (F.obj W) n b).hom ≫ (BraidRep.tensorPowIso F W n).hom := by
    rw [← h]; simp
  rw [e]
  exact ((hI n).of_inverse (Iso.hom_inv_id _)).comp ((U.isUnitaryHom_rep _ n b).comp (hI n))

end UnitaryStructure

end Canon
