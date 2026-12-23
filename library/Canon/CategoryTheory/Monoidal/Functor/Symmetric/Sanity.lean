import Canon.CategoryTheory.Monoidal.Functor.Symmetric
import Canon.Lemmas.CategoryTheory.CodiscreteConstBraided
import Canon.Lemmas.CategoryTheory.RigCategory.SignLine
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Tests for symmetric monoidal functors

The notion is compared with the source's wording (a strict monoidal functor `F` is symmetric
monoidal exactly when `F (τ_{X,Y}) = τ'_{F X, F Y}`), its consequences on objects and arrows are
drawn, and it is evaluated on examples: identities, composites and the functor forgetting a
group action are symmetric monoidal; the identity functor of the sign lines from the trivial to
the twisted symmetry is strict monoidal and not symmetric; a constant functor which is braided
monoidal in Mathlib's sense is not a strict one.
-/

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [SymmetricCategory E]

/-- The source's wording: let `F` be a strict monoidal functor. Then `F` is a symmetric monoidal
functor exactly when `F (τ_{X,Y}) = τ'_{F X, F Y}` for all objects `X`, `Y`; the two sides are
morphisms between equal objects, whence the heterogeneous equality. -/
theorem Functor.isSymmetricMonoidal_iff_of_isStrict (F : C ⥤ D) [F.Monoidal]
    (hF : Functor.Monoidal.IsStrict F) :
    F.IsSymmetricMonoidal ↔
      ∀ X Y : C, F.map (β_ X Y).hom ≍ (β_ (F.obj X) (F.obj Y)).hom := by
  constructor
  · rintro ⟨B, hB⟩ X Y
    obtain ⟨h, hμ⟩ := hB.2 X Y
    obtain ⟨h', hμ'⟩ := hB.2 Y X
    have hb := Functor.LaxBraided.braided (F := F) X Y
    rw [hμ, hμ'] at hb
    refine (conj_eqToHom_iff_heq' _ _ h.symm h').1 ?_
    rw [← hb, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · intro hβ
    refine ⟨{ (inferInstance : F.Monoidal) with braided := fun X Y => ?_ }, hF⟩
    obtain ⟨h, hμ⟩ := hF.2 X Y
    obtain ⟨h', hμ'⟩ := hF.2 Y X
    rw [hμ, hμ', (conj_eqToHom_iff_heq' _ _ h.symm h').2 (hβ X Y), eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]

/-- A symmetric monoidal functor commutes with the unit objects and with the tensor products of
objects on the nose. -/
theorem Functor.IsSymmetricMonoidal.obj_eq {F : C ⥤ D} (hF : F.IsSymmetricMonoidal) :
    F.obj (𝟙_ C) = 𝟙_ D ∧ ∀ X Y : C, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y := by
  obtain ⟨B, ⟨h, -⟩, hμ⟩ := hF
  exact ⟨h.symm, fun X Y => (hμ X Y).choose.symm⟩

/-- A symmetric monoidal functor commutes with the tensor products of arrows:
`F (f ⊗ g) = F f ⊗ F g`. -/
theorem Functor.IsSymmetricMonoidal.map_tensorHom {F : C ⥤ D} (hF : F.IsSymmetricMonoidal)
    {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    F.map (f ⊗ₘ g) ≍ F.map f ⊗ₘ F.map g := by
  obtain ⟨B, -, hB⟩ := hF
  obtain ⟨h, hμ⟩ := hB X₁ X₂
  obtain ⟨h', hμ'⟩ := hB Y₁ Y₂
  have hn := μ_natural F f g
  rw [hμ, hμ'] at hn
  refine (conj_eqToHom_iff_heq' _ _ h.symm h').1 ?_
  rw [hn, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A symmetric monoidal functor carries the symmetry to the symmetry:
`F (τ_{X,Y}) = τ'_{F X, F Y}`. -/
theorem Functor.IsSymmetricMonoidal.map_braiding {F : C ⥤ D} (hF : F.IsSymmetricMonoidal)
    (X Y : C) : F.map (β_ X Y).hom ≍ (β_ (F.obj X) (F.obj Y)).hom := by
  obtain ⟨B, hB⟩ := hF
  exact (F.isSymmetricMonoidal_iff_of_isStrict hB).1 ⟨B, hB⟩ X Y

/-- A symmetric monoidal functor is a braided monoidal functor in Mathlib's sense. -/
theorem Functor.IsSymmetricMonoidal.nonempty_braided {F : C ⥤ D}
    (hF : F.IsSymmetricMonoidal) : Nonempty F.Braided :=
  hF.elim fun B _ => ⟨B⟩

/-- The identity functor is a symmetric monoidal functor. -/
theorem Functor.isSymmetricMonoidal_id : (𝟭 C).IsSymmetricMonoidal :=
  ⟨inferInstance, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Symmetric monoidal functors compose. -/
theorem Functor.IsSymmetricMonoidal.comp {F : C ⥤ D} {G : D ⥤ E}
    (hF : F.IsSymmetricMonoidal) (hG : G.IsSymmetricMonoidal) :
    (F ⋙ G).IsSymmetricMonoidal := by
  obtain ⟨BF, ⟨hε, hεF⟩, hμF⟩ := hF
  obtain ⟨BG, ⟨hε', hεG⟩, hμG⟩ := hG
  refine ⟨inferInstance, ⟨hε'.trans (congrArg G.obj hε), ?_⟩, fun X Y => ?_⟩
  · rw [Functor.LaxMonoidal.comp_ε, hεF, hεG, eqToHom_map, eqToHom_trans]
  · obtain ⟨h, hμ⟩ := hμF X Y
    obtain ⟨h', hμ'⟩ := hμG (F.obj X) (F.obj Y)
    refine ⟨h'.trans (congrArg G.obj h), ?_⟩
    rw [Functor.LaxMonoidal.comp_μ, hμ, hμ', eqToHom_map, eqToHom_trans]

open scoped CategoryTheory.Obj in
/-- A symmetric monoidal functor carries commutative monoids to commutative monoids. -/
theorem Functor.IsSymmetricMonoidal.exists_isCommMonObj {F : C ⥤ D}
    (hF : F.IsSymmetricMonoidal) (A : C) [MonObj A] [IsCommMonObj A] :
    ∃ _ : MonObj (F.obj A), IsCommMonObj (F.obj A) := by
  obtain ⟨B, -⟩ := hF
  exact ⟨inferInstance, inferInstance⟩

end General

section Forget

variable (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] [SymmetricCategory V]
  (G : Type u₂) [Monoid G]

/-- Example: the functor forgetting the action, from the objects of `V` with an action of `G` to
`V`, is a symmetric monoidal functor. -/
theorem Functor.isSymmetricMonoidal_forget : (Action.forget V G).IsSymmetricMonoidal :=
  ⟨inferInstance, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

end Forget

section NonExamples

/-- Non-example: for the sign lines with the product of residues modulo `4`, the identity
functor from the trivial symmetry to the twisted one is a strict monoidal functor and not a
symmetric monoidal functor: the twisted symmetry of `3 ⊗ 3` has the sign `1`. -/
theorem Functor.not_isSymmetricMonoidal_id_signLine :
    Functor.Monoidal.IsStrict (𝟭 SignLine) ∧
      ¬ @Functor.IsSymmetricMonoidal SignLine _ _ SignLine.symm SignLine _ _ SignLine.symmDeriv
        (𝟭 SignLine) := by
  refine ⟨⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨B, -, hB⟩
  obtain ⟨h, hμ⟩ := hB 3 3
  have hb := @Functor.LaxBraided.braided SignLine _ _ SignLine.symm.toBraidedCategory SignLine _ _
    SignLine.symmDeriv.toBraidedCategory (𝟭 SignLine)
    (@Functor.Braided.toLaxBraided SignLine _ _ SignLine.symm.toBraidedCategory SignLine _ _
      SignLine.symmDeriv.toBraidedCategory (𝟭 SignLine) B) 3 3
  rw [hμ] at hb
  have hs := congrArg SignLine.sign hb
  have h0 : SignLine.sign (eqToHom h) = 0 := rfl
  rw [SignLine.sign_comp, SignLine.sign_comp, h0] at hs
  revert hs
  decide

attribute [local instance] TensorCat.codiscreteZeroMonoidal TensorCat.codiscreteZeroSymmetric in
/-- Non-example: on the codiscrete category of the natural numbers, with the tensor product
constant at `0`, the constant functor at `1` is a braided monoidal functor in Mathlib's sense
and not a symmetric monoidal functor: its value at the unit object `0` is not `0`. -/
theorem Functor.not_isSymmetricMonoidal_const_codiscrete :
    Nonempty ((Functor.const (Codiscrete ℕ)).obj (Codiscrete.mk 1 : Codiscrete ℕ)).Braided ∧
      ¬ ((Functor.const (Codiscrete ℕ)).obj (Codiscrete.mk 1 : Codiscrete ℕ)).IsSymmetricMonoidal :=
  ⟨⟨TensorCat.codiscreteConstOneBraided⟩, fun ⟨_, ⟨h, _⟩, _⟩ =>
    absurd (congrArg Codiscrete.as h) (by decide)⟩

end NonExamples

end CategoryTheory
