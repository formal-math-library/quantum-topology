import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.EqToHom

namespace Aliases.CategoryB

open CategoryTheory MonoidalCategory Opposite

universe v u v₂ u₂

/-- Mathlib's `Category.opposite` has, on `op X, op Y`, the morphisms `Y ⟶ X` of `C`, composition
reversed and the same identities.
The statement checks that `Quiver.Hom.op` is a bijection `(Y ⟶ X) → (op X ⟶ op Y)`, that the
identity of `op X` is `(𝟙 X).op`, and that `g.op ≫ f.op = (f ≫ g).op`.
Catalogue: ht-def-opposite-category-2. -/
theorem opposite_agreement {C : Type u} [Category.{v} C] (X Y : C) :
    Function.Bijective (Quiver.Hom.op : (Y ⟶ X) → (op X ⟶ op Y)) ∧
      (Category.opposite (C := C)).id (op X) = (𝟙 X).op ∧
      ∀ {Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        (Category.opposite (C := C)).comp g.op f.op = (f ≫ g).op :=
  ⟨⟨Quiver.Hom.op_inj, fun g => ⟨g.unop, g.op_unop⟩⟩, rfl, fun _ _ => rfl⟩

/-- Value: in the opposite of the poset `ℕ` there is a morphism `op 1 ⟶ op 0` and none
`op 0 ⟶ op 1`, which fails if `Category.opposite` did not reverse arrows.
The statement being checked is that morphisms in the opposite category are the morphisms of
the original category with source and target swapped.
Catalogue: ht-def-opposite-category-2. -/
theorem opposite_value :
    Nonempty (@Quiver.Hom ℕᵒᵖ Category.opposite.toQuiver (op 1) (op 0)) ∧
      IsEmpty (@Quiver.Hom ℕᵒᵖ Category.opposite.toQuiver (op 0) (op 1)) :=
  ⟨⟨(homOfLE (Nat.zero_le 1)).op⟩,
    ⟨fun f => absurd (leOfHom f.unop) (show ¬ (1 : ℕ) ≤ 0 by omega)⟩⟩

section Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A half-braiding in Mathlib's convention `Z ⊗ X ≅ X ⊗ Z` is the inverse of a natural family
`γ_X : X ⊗ Z ≅ Z ⊗ X` satisfying the source's hexagon. -/
theorem nonempty_halfBraiding_iff (Z : C) :
    Nonempty (HalfBraiding Z) ↔ ∃ γ : ∀ X : C, X ⊗ Z ≅ Z ⊗ X,
      (∀ {X X' : C} (g : X ⟶ X'), (g ▷ Z) ≫ (γ X').hom = (γ X).hom ≫ (Z ◁ g)) ∧
      ∀ X Y : C, (γ (X ⊗ Y)).hom =
        (α_ X Y Z).hom ≫ X ◁ (γ Y).hom ≫ (α_ X Z Y).inv ≫ (γ X).hom ▷ Y ≫ (α_ Z X Y).hom := by
  constructor
  · rintro ⟨B⟩
    refine ⟨fun X => (B.β X).symm, fun {X X'} g => ?_, fun X Y => ?_⟩
    · dsimp only [Iso.symm_hom]
      rw [Iso.eq_inv_comp, ← reassoc_of% (B.naturality g), Iso.hom_inv_id, Category.comp_id]
    · dsimp only [Iso.symm_hom]
      apply Iso.inv_ext
      rw [B.monoidal]
      simp
  · rintro ⟨γ, hn, hh⟩
    refine ⟨{ β := fun X => (γ X).symm
              monoidal := fun U U' => ?_
              naturality := fun {U U'} f => ?_ }⟩
    · dsimp only [Iso.symm_hom]
      apply Iso.inv_ext
      rw [hh]
      simp
    · dsimp only [Iso.symm_hom]
      rw [Iso.eq_inv_comp, ← reassoc_of% (hn f), Iso.hom_inv_id, Category.comp_id]

/-- A morphism of `Center C` is a morphism `f` of `C` intertwining the source-form
half-braidings `γ_X = (β X)⁻¹`. -/
theorem center_hom_iff (A B : Center C) (f : A.1 ⟶ B.1) :
    (∃ g : A ⟶ B, g.f = f) ↔ ∀ X : C, (A.2.β X).inv ≫ (f ▷ X) = (X ◁ f) ≫ (B.2.β X).inv := by
  constructor
  · rintro ⟨g, rfl⟩ X
    rw [Iso.inv_comp_eq, ← reassoc_of% (g.comm X), Iso.hom_inv_id, Category.comp_id]
  · intro h
    refine ⟨⟨f, fun X => ?_⟩, rfl⟩
    have hX := h X
    rw [Iso.inv_comp_eq] at hX
    rw [hX]
    simp

/-- The source-form tensor half-braiding `γ̃_U = (β_U)⁻¹` on `(A ⊗ B)` is the (7.42) composite
`a⁻¹ ∘ (id ⊗ γ''_U) ∘ a ∘ (γ_U ⊗ id) ∘ a⁻¹`, written in diagrammatic order. -/
theorem center_tensor_gamma (A B : Center C) (U : C) :
    ((A ⊗ B).2.β U).inv =
      (α_ U A.1 B.1).inv ≫ (A.2.β U).inv ▷ B.1 ≫ (α_ A.1 U B.1).hom ≫
        A.1 ◁ (B.2.β U).inv ≫ (α_ A.1 B.1 U).inv := by
  simp [Center.tensor_β]

/-- Mathlib's `Center C` is the source's `Z(C)`: a `HalfBraiding Z` is a natural family
`γ_X : X ⊗ Z ≅ Z ⊗ X` (Mathlib stores `γ_X⁻¹`) with the hexagon (7.41), morphisms are the `f` with
`(f ⊗ id_X) ∘ γ_X = γ''_X ∘ (id_X ⊗ f)`, the tensor product is `(Z ⊗ Z'', γ̃)` with `γ̃` the
(7.42) composite and tensor of morphisms `f ⊗ g`, and the unit is `1` whose half-braiding
`1 ⊗ X → X ⊗ 1` is `r⁻¹ l` (so `γ_X = l⁻¹ r`).
The statement below compares this with the source's definition of the Drinfeld center: an object
`Z` admits a half-braiding exactly when it has a
natural family `γ_X` satisfying the hexagon, and the morphisms, tensor product and unit of
`Center C` match the descriptions above.
Catalogue: qt-def-drinfeld-center. -/
theorem center_agreement :
    (∀ Z : C, Nonempty (HalfBraiding Z) ↔ ∃ γ : ∀ X : C, X ⊗ Z ≅ Z ⊗ X,
      (∀ {X X' : C} (g : X ⟶ X'), (g ▷ Z) ≫ (γ X').hom = (γ X).hom ≫ (Z ◁ g)) ∧
      ∀ X Y : C, (γ (X ⊗ Y)).hom =
        (α_ X Y Z).hom ≫ X ◁ (γ Y).hom ≫ (α_ X Z Y).inv ≫ (γ X).hom ▷ Y ≫ (α_ Z X Y).hom) ∧
    (∀ (A B : Center C) (f : A.1 ⟶ B.1),
      (∃ g : A ⟶ B, g.f = f) ↔ ∀ X : C, (A.2.β X).inv ≫ (f ▷ X) = (X ◁ f) ≫ (B.2.β X).inv) ∧
    (∀ A B : Center C, (A ⊗ B).1 = A.1 ⊗ B.1 ∧ ∀ U : C, ((A ⊗ B).2.β U).inv =
      (α_ U A.1 B.1).inv ≫ (A.2.β U).inv ▷ B.1 ≫ (α_ A.1 U B.1).hom ≫
        A.1 ◁ (B.2.β U).inv ≫ (α_ A.1 B.1 U).inv) ∧
    (∀ {A A' B B' : Center C} (f : A ⟶ A') (g : B ⟶ B'), (f ⊗ₘ g).f = f.f ⊗ₘ g.f) ∧
    (𝟙_ (Center C)).1 = 𝟙_ C ∧
    ∀ X : C, ((𝟙_ (Center C)).2.β X).hom = (λ_ X).hom ≫ (ρ_ X).inv ∧
      ((𝟙_ (Center C)).2.β X).inv = (ρ_ X).hom ≫ (λ_ X).inv :=
  ⟨nonempty_halfBraiding_iff, center_hom_iff, fun A B => ⟨rfl, center_tensor_gamma A B⟩,
    fun _ _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Mathlib's `Center.forget` sends `(X, c)` to `X` and `f` to its underlying morphism, and it
is a strict tensor functor: its tensor structure maps are identities.
This matches the source's forgetful functor from the Drinfeld center: the statement checks the
object and morphism maps and that `μ` and `ε` are identities.
Catalogue: qt-con-forgetful-functor-from-the-drinfeld-center. -/
theorem forget_agreement :
    (∀ X : Center C, (Center.forget C).obj X = X.1) ∧
      (∀ {X Y : Center C} (f : X ⟶ Y), (Center.forget C).map f = f.f) ∧
      (∀ X Y : Center C, Functor.LaxMonoidal.μ (Center.forget C) X Y = 𝟙 (X.1 ⊗ Y.1)) ∧
      Functor.LaxMonoidal.ε (Center.forget C) = 𝟙 (𝟙_ C) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩

end Center

section Comon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A `ComonObj M` is a comultiplication and counit with the source's three axioms. -/
theorem nonempty_comonObj_iff (M : C) :
    Nonempty (ComonObj M) ↔ ∃ (δ : M ⟶ M ⊗ M) (ε : M ⟶ 𝟙_ C),
      δ ≫ δ ▷ M ≫ (α_ M M M).hom = δ ≫ M ◁ δ ∧
        δ ≫ ε ▷ M ≫ (λ_ M).hom = 𝟙 M ∧ δ ≫ M ◁ ε ≫ (ρ_ M).hom = 𝟙 M := by
  constructor
  · rintro ⟨P⟩
    refine ⟨P.comul, P.counit, (ComonObj.comul_assoc M).symm, ?_, ?_⟩
    · rw [← Category.assoc, ComonObj.counit_comul, Iso.inv_hom_id]
    · rw [← Category.assoc, ComonObj.comul_counit, Iso.inv_hom_id]
  · rintro ⟨δ, ε, h₁, h₂, h₃⟩
    refine ⟨{ counit := ε
              comul := δ
              counit_comul := ?_
              comul_counit := ?_
              comul_assoc := h₁.symm }⟩
    · rw [← cancel_mono (λ_ M).hom, Category.assoc, Iso.inv_hom_id]
      exact h₂
    · rw [← cancel_mono (ρ_ M).hom, Category.assoc, Iso.inv_hom_id]
      exact h₃

/-- An object `M` underlies a Mathlib `Comon C` (equivalently carries a `ComonObj M`) exactly
when it has `δ : M → M ⊗ M`, `ε : M → I` with coassociativity and the two counit laws.
This matches the source's definition of a comonoid object in a monoidal category, with the laws
written using the associator and unitors.
Catalogue: qt-def-comonoid-object-in-a-monoidal-category. -/
theorem comon_agreement (M : C) :
    ((∃ A : Comon C, A.X = M) ↔ Nonempty (ComonObj M)) ∧
      (Nonempty (ComonObj M) ↔ ∃ (δ : M ⟶ M ⊗ M) (ε : M ⟶ 𝟙_ C),
        δ ≫ δ ▷ M ≫ (α_ M M M).hom = δ ≫ M ◁ δ ∧
          δ ≫ ε ▷ M ≫ (λ_ M).hom = 𝟙 M ∧ δ ≫ M ◁ ε ≫ (ρ_ M).hom = 𝟙 M) := by
  refine ⟨⟨?_, ?_⟩, nonempty_comonObj_iff M⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A.comon⟩
  · rintro ⟨P⟩
    exact ⟨{ X := M, comon := P }, rfl⟩

end Comon

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `ExactPairing X Y` is the source's duality datum `c : 1 → X ⊗ Y`, `e : Y ⊗ X → 1` with the
two zigzag identities. -/
theorem nonempty_exactPairing_iff (X Y : C) :
    Nonempty (ExactPairing X Y) ↔ ∃ (c : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C),
      (λ_ X).inv ≫ c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e ≫ (ρ_ X).hom = 𝟙 X ∧
        (ρ_ Y).inv ≫ Y ◁ c ≫ (α_ Y X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
  constructor
  · rintro ⟨P⟩
    refine ⟨η_ X Y, ε_ X Y, ?_, ?_⟩
    · rw [ExactPairing.evaluation_coevaluation_assoc]
      simp
    · rw [ExactPairing.coevaluation_evaluation_assoc]
      simp
  · rintro ⟨c, e, h₁, h₂⟩
    exact ⟨{ coevaluation' := c
             evaluation' := e
             coevaluation_evaluation' := by
               rw [← cancel_epi (ρ_ Y).inv, ← cancel_mono (λ_ Y).hom]
               simpa using h₂
             evaluation_coevaluation' := by
               rw [← cancel_epi (λ_ X).inv, ← cancel_mono (ρ_ X).hom]
               simpa using h₁ }⟩

/-- An object has a Mathlib `HasRightDual` (resp. `HasLeftDual`) exactly when it is the `X`
(resp. the `X^∨`) of a duality datum `c : 1 → X ⊗ X^∨`, `e : X^∨ ⊗ X → 1` satisfying the
zigzag identities, and `ExactPairing X X^∨` is such a datum.
This matches the source's definition of a right dual object,
with the zigzag identities written using the associator and unitors.
Catalogue: qt-def-right-dual-object. -/
theorem dual_agreement (X : C) :
    (Nonempty (HasRightDual X) ↔ ∃ Y : C, ∃ (c : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C),
      (λ_ X).inv ≫ c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e ≫ (ρ_ X).hom = 𝟙 X ∧
        (ρ_ Y).inv ≫ Y ◁ c ≫ (α_ Y X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom = 𝟙 Y) ∧
    (Nonempty (HasLeftDual X) ↔ ∃ Y : C, ∃ (c : 𝟙_ C ⟶ Y ⊗ X) (e : X ⊗ Y ⟶ 𝟙_ C),
      (λ_ Y).inv ≫ c ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ e ≫ (ρ_ Y).hom = 𝟙 Y ∧
        (ρ_ X).inv ≫ X ◁ c ≫ (α_ X Y X).inv ≫ e ▷ X ≫ (λ_ X).hom = 𝟙 X) := by
  constructor
  · rw [← exists_congr fun Y => nonempty_exactPairing_iff X Y]
    exact ⟨fun ⟨h⟩ => ⟨h.rightDual, ⟨h.exact⟩⟩, fun ⟨Y, ⟨e⟩⟩ => ⟨⟨Y⟩⟩⟩
  · rw [← exists_congr fun Y => nonempty_exactPairing_iff Y X]
    exact ⟨fun ⟨h⟩ => ⟨h.leftDual, ⟨h.exact⟩⟩, fun ⟨Y, ⟨e⟩⟩ => ⟨⟨Y⟩⟩⟩

end Dual

section Functor

variable {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D]

/-- A Mathlib functor `Cᵒᵖ ⥤ D` with object map `obj` and morphism map `map` (up to the
identification `F (op X) = obj X`) exists exactly when `map` sends `f : X ⟶ Y` to
`obj Y ⟶ obj X` with `map 1 = 1` and `map (f ≫ g) = map g ≫ map f`.
This matches the source's definition of a contravariant functor: an assignment reversing morphisms
that preserves identities and reverses composition.
Catalogue: ht-def-contravariant-functor. -/
theorem contravariantFunctor_agreement (obj : C → D)
    (map : ∀ {X Y : C}, (X ⟶ Y) → (obj Y ⟶ obj X)) :
    (∃ F : Cᵒᵖ ⥤ D, ∃ h : ∀ X, F.obj (op X) = obj X, ∀ (X Y : C) (f : X ⟶ Y),
      F.map f.op = eqToHom (h Y) ≫ map f ≫ eqToHom (h X).symm) ↔
    (∀ X : C, map (𝟙 X) = 𝟙 (obj X)) ∧
      ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = map g ≫ map f := by
  constructor
  · rintro ⟨F, h, hm⟩
    obtain rfl : (fun X => F.obj (op X)) = obj := funext h
    have hm' : ∀ {X Y : C} (f : X ⟶ Y), map f = F.map f.op := by
      intro X Y f
      simpa using (hm X Y f).symm
    refine ⟨fun X => ?_, fun f g => ?_⟩
    · rw [hm', op_id, F.map_id]
    · rw [hm', hm', hm', op_comp, F.map_comp]
  · rintro ⟨h₁, h₂⟩
    refine ⟨{ obj := fun X => obj X.unop
              map := fun f => map f.unop
              map_id := fun X => h₁ X.unop
              map_comp := fun f g => h₂ g.unop f.unop }, fun _ => rfl, fun _ _ _ => ?_⟩
    simp

/-- Value: no functor `ℕᵒᵖ ⥤ ℕ` is the identity on objects, since `0 ⟶ 1` would need an image
`1 ⟶ 0`; a covariant reading would allow the identity.
This tests the direction-reversal in the source's definition.
Catalogue: ht-def-contravariant-functor. -/
theorem contravariantFunctor_value : ¬ ∃ F : ℕᵒᵖ ⥤ ℕ, ∀ n : ℕ, F.obj (op n) = n := by
  rintro ⟨F, h⟩
  have := leOfHom (F.map (homOfLE (Nat.zero_le 1)).op)
  rw [h, h] at this
  omega

end Functor

end Aliases.CategoryB
