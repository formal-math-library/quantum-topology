/-
A reversal of morphisms and the calculus of products.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Calculus

/-!
# A reversal of morphisms and the calculus of products

Let a symmetric monoidal category have a contravariant involution of morphisms which respects
products and inverts the structural isomorphisms, as the reversal of bordisms does.  Then it
inverts every bijection of families.

## Main definitions

* `TensorReconstruction.Reversal`.

## Main results

* `TensorReconstruction.Reversal.dag_relabel`.
-/

open CategoryTheory MonoidalCategory Canon.MonoidalElbows

noncomputable section

namespace TensorReconstruction

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A reversal of morphisms that respects products and inverts the structural isomorphisms. -/
structure Reversal where
  /-- The reversed morphism. -/
  dag : ∀ {A B : C}, (A ⟶ B) → (B ⟶ A)
  dag_dag : ∀ {A B : C} (f : A ⟶ B), dag (dag f) = f
  dag_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), dag (f ≫ g) = dag g ≫ dag f
  dag_tensor : ∀ {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B'), dag (f ⊗ₘ g) = dag f ⊗ₘ dag g
  dag_associator : ∀ A B D : C, dag (α_ A B D).hom = (α_ A B D).inv
  dag_leftUnitor : ∀ A : C, dag (λ_ A).hom = (λ_ A).inv
  dag_rightUnitor : ∀ A : C, dag (ρ_ A).hom = (ρ_ A).inv
  dag_braiding : ∀ A B : C, dag (β_ A B).hom = (β_ A B).inv

namespace Reversal

variable {C} (R : Reversal C)

/-- Reversal fixes identities. -/
@[simp]
theorem dag_id (A : C) : R.dag (𝟙 A) = 𝟙 A := by
  calc R.dag (𝟙 A) = R.dag (𝟙 A) ≫ R.dag (R.dag (𝟙 A)) := by rw [R.dag_dag, Category.comp_id]
    _ = R.dag (R.dag (𝟙 A) ≫ 𝟙 A) := (R.dag_comp _ _).symm
    _ = 𝟙 A := by rw [Category.comp_id, R.dag_dag]

/-- An isomorphism which the reversal inverts. -/
def IsUnitary {A B : C} (e : A ≅ B) : Prop := R.dag e.hom = e.inv

variable {R}

/-- Reversal turns the inverse of a unitary isomorphism into its forward map. -/
theorem IsUnitary.dag_inv {A B : C} {e : A ≅ B} (h : R.IsUnitary e) : R.dag e.inv = e.hom :=
  (congrArg R.dag h.symm).trans (R.dag_dag _)

/-- The inverse of a unitary isomorphism is unitary. -/
theorem IsUnitary.symm {A B : C} {e : A ≅ B} (h : R.IsUnitary e) : R.IsUnitary e.symm := h.dag_inv

/-- A composite of unitary isomorphisms is unitary. -/
theorem IsUnitary.trans {A B D : C} {e : A ≅ B} {e' : B ≅ D} (h : R.IsUnitary e)
    (h' : R.IsUnitary e') : R.IsUnitary (e ≪≫ e') := by
  rw [IsUnitary, Iso.trans_hom, R.dag_comp, show R.dag e.hom = e.inv from h,
    show R.dag e'.hom = e'.inv from h', Iso.trans_inv]

/-- Identities are unitary. -/
theorem isUnitary_refl (A : C) : R.IsUnitary (Iso.refl A) := R.dag_id A

/-- Transports along equalities are unitary. -/
theorem isUnitary_eqToIso {A B : C} (h : A = B) : R.IsUnitary (eqToIso h) := by
  subst h
  exact R.dag_id A

/-- A tensor product of unitary isomorphisms is unitary. -/
theorem IsUnitary.tensorIso {A B A' B' : C} {e : A ≅ B} {e' : A' ≅ B'} (h : R.IsUnitary e)
    (h' : R.IsUnitary e') : R.IsUnitary (MonoidalCategory.tensorIso e e') := by
  rw [IsUnitary, tensorIso_hom, R.dag_tensor, show R.dag e.hom = e.inv from h,
    show R.dag e'.hom = e'.inv from h', tensorIso_inv]

/-- Whiskering a unitary isomorphism by an object keeps it unitary. -/
theorem IsUnitary.whiskerLeftIso (A : C) {B B' : C} {e : B ≅ B'} (h : R.IsUnitary e) :
    R.IsUnitary (MonoidalCategory.whiskerLeftIso A e) := by
  rw [IsUnitary, whiskerLeftIso_hom, ← id_tensorHom, R.dag_tensor, R.dag_id,
    show R.dag e.hom = e.inv from h, id_tensorHom, whiskerLeftIso_inv]

/-- Relabelling the nested product of a list is unitary. -/
theorem isUnitary_mapNest {O O' : Type} {obj : O → C} {obj' : O' → C} (f : O → O')
    (hf : ∀ o, obj' (f o) = obj o) : ∀ L : List O, R.IsUnitary (mapNest f hf L)
  | [] => isUnitary_refl _
  | _ :: L => (isUnitary_eqToIso _).tensorIso (isUnitary_mapNest f hf L)

/-- The isomorphism of an appended nested product is unitary. -/
theorem isUnitary_appendIso {O : Type} (obj : O → C) :
    ∀ L L' : List O, R.IsUnitary (appendIso obj L L')
  | [], _ => R.dag_leftUnitor _
  | o :: L, L' => IsUnitary.trans (R.dag_associator _ _ _)
      ((isUnitary_appendIso obj L L').whiskerLeftIso (obj o))

/-- An exchange composed with its reversal is the identity. -/
theorem comp_dag_exchange {O : Type} {obj : O → C} {L L' : List O}
    {p : nest obj L ⟶ nest obj L'} (h : IsExchange obj p) : p ≫ R.dag p = 𝟙 _ := by
  induction h with
  | id => simp
  | swap x y L =>
    rw [Canon.MonoidalElbows.swap, R.dag_comp, R.dag_comp, ← tensorHom_id, R.dag_tensor, R.dag_id,
      R.dag_associator, R.dag_braiding,
      show R.dag (α_ (obj x) (obj y) (nest obj L)).inv = (α_ _ _ _).hom from
        IsUnitary.dag_inv (R.dag_associator _ _ _)]
    simp
  | comp _ _ hp hq => rw [R.dag_comp, Category.assoc, reassoc_of% hq, hp]
  | cons x _ hp =>
    rw [← id_tensorHom, R.dag_tensor, R.dag_id, tensorHom_comp_tensorHom, hp, Category.comp_id,
      id_tensorHom_id]

/-- A coherent isomorphism of unitarily labelled objects is unitary. -/
theorem isUnitary_of_isCoh {O : Type} {obj : O → C} {A B : C} {a : Lab obj A} {b : Lab obj B}
    (ha : R.IsUnitary a.iso) (hb : R.IsUnitary b.iso) {e : A ≅ B} (h : a.IsCoh b e.hom) :
    R.IsUnitary e := by
  have hp := comp_dag_exchange (R := R) h
  have hA : e.hom ≫ R.dag e.hom = 𝟙 A := by
    rw [← cancel_epi a.iso.inv, ← cancel_mono a.iso.hom]
    rw [R.dag_comp, R.dag_comp, IsUnitary.dag_inv ha, show R.dag b.iso.hom = b.iso.inv from hb] at hp
    simpa using hp
  rw [IsUnitary, ← cancel_epi e.hom, hA, Iso.hom_inv_id]

variable {G : Type} {X : G → C} {L L' M M' : Type} [Fintype L] [Fintype L'] [Fintype M]
  [Fintype M']

/-- Standard labellings are unitary. -/
theorem isUnitary_stdLab (c : L → G) : R.IsUnitary (stdLab X c).iso := isUnitary_refl _

/-- Relabellings into another index type are unitary. -/
theorem isUnitary_labIn {N : Type} {c : L → G} {d : N → G} (f : L → N) (hf : ∀ l, d (f l) = c l) :
    R.IsUnitary (labIn (X := X) f hf).iso :=
  (isUnitary_stdLab c).trans (isUnitary_mapNest _ _ _)

variable (R)

/-- The reversal inverts relabelling. -/
@[simp]
theorem dag_relabel {c : L → G} {c' : L' → G} (σ : L ≃ L') (h : ∀ l, c' (σ l) = c l) :
    R.dag (relabel (X := X) σ h).hom = (relabel σ h).inv :=
  isUnitary_of_isCoh (isUnitary_labIn _ _) (isUnitary_stdLab _)
    (Lab.isCoh_cohIso_hom _ _ _ _)

/-- The isomorphism of the product of two labelled families is unitary. -/
theorem isUnitary_mulIso (c : L → G) (c' : L' → G) : R.IsUnitary (mulIso (X := X) c c') :=
  isUnitary_of_isCoh
    (((isUnitary_labIn _ _).tensorIso (isUnitary_labIn _ _)).trans (isUnitary_appendIso _ _ _))
    (isUnitary_stdLab _) (Lab.isCoh_cohIso_hom _ _ _ _)

/-- The isomorphism of the empty family is unitary. -/
theorem isUnitary_emptyIso [IsEmpty L] (c : L → G) : R.IsUnitary (emptyIso (X := X) c) :=
  isUnitary_of_isCoh (isUnitary_stdLab _) (isUnitary_refl _) (Lab.isCoh_cohIso_hom _ _ _ _)

end Reversal

end TensorReconstruction
