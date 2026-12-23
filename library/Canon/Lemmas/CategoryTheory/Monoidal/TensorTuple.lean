import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Tensor products of tuples

The tensor product of a tuple of objects of a monoidal category, and maps between such products over
a monoidal functor.

## Main definitions and results

* `CategoryTheory.tensorTuple`: the tensor product of a tuple, with
  `CategoryTheory.tensorTupleMap`.
* `CategoryTheory.tupleMap`: the map of a tuple of maps over a monoidal functor.
* `CategoryTheory.exchange_comp`: maps over a braided functor and the exchange of the first two
  factors.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- The tensor product of a tuple of objects. -/
def tensorTuple : {n : ℕ} → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | _ + 1, X => X 0 ⊗ tensorTuple fun j => X j.succ

/-- The tensor product of a tuple of maps. -/
def tensorTupleMap : {n : ℕ} → {X Y : Fin n → C} → (∀ j, X j ⟶ Y j) →
    (tensorTuple X ⟶ tensorTuple Y)
  | 0, _, _, _ => 𝟙 _
  | _ + 1, _, _, f => f 0 ⊗ₘ tensorTupleMap fun j => f j.succ

/-- The map of tensor products of a tuple of maps over a monoidal functor. -/
def tupleMap (F : C ⥤ D) [F.LaxMonoidal] : {n : ℕ} → {W : Fin n → D} → {X : Fin n → C} →
    (∀ j, W j ⟶ F.obj (X j)) → (tensorTuple W ⟶ F.obj (tensorTuple X))
  | 0, _, _, _ => ε F
  | _ + 1, _, _, k => (k 0 ⊗ₘ tupleMap F fun j => k j.succ) ≫ μ F _ _

theorem isIso_tupleMap (F : C ⥤ D) [F.Monoidal] {n : ℕ} {W : Fin n → D} {X : Fin n → C}
    (k : ∀ j, W j ⟶ F.obj (X j)) [∀ j, IsIso (k j)] : IsIso (tupleMap F k) := by
  induction n with
  | zero => exact inferInstanceAs (IsIso (ε F))
  | succ n ih =>
    have := ih fun j => k j.succ
    exact inferInstanceAs (IsIso ((k 0 ⊗ₘ tupleMap F fun j => k j.succ) ≫ μ F _ _))

theorem tensorTupleMap_comp_tupleMap (F : C ⥤ D) [F.LaxMonoidal] {n : ℕ} {W W' : Fin n → D}
    {X X' : Fin n → C} {k : ∀ j, W j ⟶ F.obj (X j)} {k' : ∀ j, W' j ⟶ F.obj (X' j)}
    {g : ∀ j, W j ⟶ W' j} {f : ∀ j, X j ⟶ X' j} (h : ∀ j, g j ≫ k' j = k j ≫ F.map (f j)) :
    tensorTupleMap g ≫ tupleMap F k' = tupleMap F k ≫ F.map (tensorTupleMap f) := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ ε F = ε F ≫ F.map (𝟙 _)
    simp
  | succ n ih =>
    have e {A A' B B' : D} {Y Y' Z Z' : C} {a : A ⟶ A'} {b : B ⟶ B'} {u : A ⟶ F.obj Y}
        {u' : A' ⟶ F.obj Y'} {v : B ⟶ F.obj Z} {v' : B' ⟶ F.obj Z'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
        (h₁ : a ≫ u' = u ≫ F.map y) (h₂ : b ≫ v' = v ≫ F.map z) :
        (a ⊗ₘ b) ≫ (u' ⊗ₘ v') ≫ μ F Y' Z' = ((u ⊗ₘ v) ≫ μ F Y Z) ≫ F.map (y ⊗ₘ z) := by
      rw [tensorHom_comp_tensorHom_assoc, h₁, h₂, ← tensorHom_comp_tensorHom_assoc, μ_natural,
        Category.assoc]
    exact e (h 0) (ih fun j => h j.succ)

theorem tupleMap_map (F : C ⥤ D) [F.LaxMonoidal] (G : D ⥤ E) [G.LaxMonoidal] {n : ℕ}
    {W : Fin n → E} {X : Fin n → D} {Y : Fin n → C} (k : ∀ j, W j ⟶ G.obj (X j))
    (l : ∀ j, X j ⟶ F.obj (Y j)) :
    tupleMap G k ≫ G.map (tupleMap F l) = tupleMap (F ⋙ G) fun j => k j ≫ G.map (l j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h {W W' : E} {X X' : D} {Y Y' : C} (k : W ⟶ G.obj X) (k' : W' ⟶ G.obj X')
        (l : X ⟶ F.obj Y) (l' : X' ⟶ F.obj Y') : ((k ⊗ₘ k') ≫ μ G X X') ≫
          G.map ((l ⊗ₘ l') ≫ μ F Y Y') = (k ≫ G.map l ⊗ₘ k' ≫ G.map l') ≫ μ (F ⋙ G) Y Y' := by
      rw [comp_μ, ← tensorHom_comp_tensorHom, Functor.map_comp, Category.assoc, Category.assoc,
        μ_natural_assoc]
    exact (h ..).trans (congrArg (fun a => (_ ⊗ₘ a) ≫ _) (ih (fun j => k j.succ) fun j => l j.succ))

theorem tupleMap_app {F F' : C ⥤ D} [F.LaxMonoidal] [F'.LaxMonoidal] (τ : F ⟶ F')
    [NatTrans.IsMonoidal τ] {n : ℕ} {W : Fin n → D} {X : Fin n → C} (k : ∀ j, W j ⟶ F.obj (X j)) :
    tupleMap F k ≫ τ.app (tensorTuple X) = tupleMap F' fun j => k j ≫ τ.app (X j) := by
  induction n with
  | zero => exact NatTrans.IsMonoidal.unit
  | succ n ih =>
    have h {W W' : D} {X X' : C} (k : W ⟶ F.obj X) (k' : W' ⟶ F.obj X') :
        ((k ⊗ₘ k') ≫ μ F X X') ≫ τ.app (X ⊗ X') =
          (k ≫ τ.app X ⊗ₘ k' ≫ τ.app X') ≫ μ F' X X' := by
      rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, NatTrans.IsMonoidal.tensor]
    exact (h ..).trans (congrArg (fun a => (_ ⊗ₘ a) ≫ _) (ih fun j => k j.succ))

/-- Maps over a braided functor commute with the exchange of the first two factors. -/
theorem exchange_comp [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] {W W' V : D}
    {X X' Y : C} (k : W ⟶ F.obj X) (k' : W' ⟶ F.obj X') (l : V ⟶ F.obj Y) :
    ((α_ W W' V).inv ≫ (β_ W W').hom ▷ V ≫ (α_ W' W V).hom) ≫ (k' ⊗ₘ (k ⊗ₘ l) ≫ μ F X Y) ≫
        μ F X' (X ⊗ Y) = ((k ⊗ₘ (k' ⊗ₘ l) ≫ μ F X' Y) ≫ μ F X (X' ⊗ Y)) ≫
          F.map ((α_ X X' Y).inv ≫ (β_ X X').hom ▷ Y ≫ (α_ X' X Y).hom) := by
  have h₁ {X X' : C} {W W' : D} (k : W ⟶ F.obj X) (k' : W' ⟶ F.obj X') :
      ((k ⊗ₘ k') ≫ μ F X X' ⊗ₘ l) ≫ μ F (X ⊗ X') Y ≫ F.map (α_ X X' Y).hom =
        (α_ W W' V).hom ≫ (k ⊗ₘ (k' ⊗ₘ l) ≫ μ F X' Y) ≫ μ F X (X' ⊗ Y) := by
    have h₂ : (k ⊗ₘ (k' ⊗ₘ l) ≫ μ F X' Y) = (k ⊗ₘ (k' ⊗ₘ l)) ≫ F.obj X ◁ μ F X' Y := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    have h₃ : ((k ⊗ₘ k') ≫ μ F X X' ⊗ₘ l) = ((k ⊗ₘ k') ⊗ₘ l) ≫ μ F X X' ▷ F.obj Y := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [h₂, h₃, Category.assoc, Category.assoc, whiskerLeft_μ_comp_μ, ← associator_naturality_assoc,
      Iso.hom_inv_id_assoc]
  have h₂ : (β_ W W').hom ≫ (k' ⊗ₘ k) ≫ μ F X' X =
      ((k ⊗ₘ k') ≫ μ F X X') ≫ F.map (β_ X X').hom := by
    rw [Category.assoc, Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]
  rw [← (Iso.inv_comp_eq _).2 (h₁ k k'), Category.assoc, Category.assoc, ← h₁ k' k, Category.assoc,
    Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, h₂, Functor.map_comp, ← μ_natural_left_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

end CategoryTheory

end
