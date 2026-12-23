import Canon.Lemmas.Autonomous.ListTensor
import Mathlib.CategoryTheory.EqToHom

/-!
# List tensor products of lists with the same objects

Heterogeneous congruence for the operations of a monoidal category (whiskerings, tensor products
of morphisms, associators and unitors between equal objects), and its consequence for list tensor
products: two lists of labels with the same list of objects have the same tensor product
(`Autonomous.listObj_eq_of_map_eq`), and the comparison isomorphisms `Autonomous.appIso` of two
pairs of such lists are heterogeneously equal (`Autonomous.appIso_hom_heq`,
`Autonomous.appIso_inv_heq`).
-/

universe v u w w'

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Left whiskerings of heterogeneously equal morphisms by equal objects are heterogeneously
equal. -/
theorem whiskerLeft_heq {X X' Y Y' Z Z' : D} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (h : HEq f f') : HEq (X ◁ f) (X' ◁ f') := by
  subst hX hY hZ
  rw [eq_of_heq h]

/-- Right whiskerings of heterogeneously equal morphisms by equal objects are heterogeneously
equal. -/
theorem whiskerRight_heq {X X' Y Y' Z Z' : D} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : HEq f f') : HEq (f ▷ Z) (f' ▷ Z') := by
  subst hX hY hZ
  rw [eq_of_heq h]

/-- Tensor products of heterogeneously equal morphisms are heterogeneously equal. -/
theorem tensorHom_heq {X X' Y Y' Z Z' W W' : D} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hW : W = W') {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Z ⟶ W} {g' : Z' ⟶ W'} (hf : HEq f f')
    (hg : HEq g g') : HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst hX hY hZ hW
  rw [eq_of_heq hf, eq_of_heq hg]

/-- The associators of equal objects are heterogeneously equal. -/
theorem associator_hom_heq {X X' Y Y' Z Z' : D} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') :
    HEq (α_ X Y Z).hom (α_ X' Y' Z').hom := by
  subst hX hY hZ
  rfl

/-- The inverse associators of equal objects are heterogeneously equal. -/
theorem associator_inv_heq {X X' Y Y' Z Z' : D} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') :
    HEq (α_ X Y Z).inv (α_ X' Y' Z').inv := by
  subst hX hY hZ
  rfl

/-- The left unitors of equal objects are heterogeneously equal. -/
theorem leftUnitor_hom_heq {X X' : D} (hX : X = X') : HEq (λ_ X).hom (λ_ X').hom := by
  subst hX
  rfl

/-- The inverse left unitors of equal objects are heterogeneously equal. -/
theorem leftUnitor_inv_heq {X X' : D} (hX : X = X') : HEq (λ_ X).inv (λ_ X').inv := by
  subst hX
  rfl

end CategoryTheory.MonoidalCategory

namespace Autonomous

variable {L : Type w} {L' : Type w'} {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Two lists of labels with the same list of objects have the same tensor product. -/
theorem listObj_eq_of_map_eq {o : L → D} {o' : L' → D} {a : List L} {a' : List L'}
    (h : a.map o = a'.map o') : listObj o a = listObj o' a' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => rfl
    | cons x' a' => simp at h
  | cons x a ih =>
    cases a' with
    | nil => simp at h
    | cons x' a' =>
      simp only [List.map_cons, List.cons.injEq] at h
      change o x ⊗ listObj o a = o' x' ⊗ listObj o' a'
      rw [h.1, ih h.2]

/-- The comparison isomorphisms of two pairs of lists with the same lists of objects are
heterogeneously equal. -/
theorem appIso_hom_heq {o : L → D} {o' : L' → D} {a r : List L} {a' r' : List L'}
    (ha : a.map o = a'.map o') (hr : r.map o = r'.map o') :
    HEq (appIso o a r).hom (appIso o' a' r').hom := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => exact leftUnitor_inv_heq (listObj_eq_of_map_eq hr)
    | cons x' a' => simp at ha
  | cons x a ih =>
    cases a' with
    | nil => simp at ha
    | cons x' a' =>
      simp only [List.map_cons, List.cons.injEq] at ha
      have e₁ : listObj o a = listObj o' a' := listObj_eq_of_map_eq ha.2
      have e₂ : listObj o r = listObj o' r' := listObj_eq_of_map_eq hr
      have e₃ : listObj o (a ++ r) = listObj o' (a' ++ r') :=
        listObj_eq_of_map_eq (by rw [List.map_append, List.map_append, ha.2, hr])
      rw [appIso_cons_hom, appIso_cons_hom]
      refine heq_comp (by rw [ha.1, e₃]) (by rw [ha.1, e₁, e₂]) (by rw [ha.1, e₁, e₂]) ?_ ?_
      · exact whiskerLeft_heq ha.1 e₃ (by rw [e₁, e₂]) (ih ha.2)
      · exact associator_inv_heq ha.1 e₁ e₂

/-- The inverse comparison isomorphisms of two pairs of lists with the same lists of objects are
heterogeneously equal. -/
theorem appIso_inv_heq {o : L → D} {o' : L' → D} {a r : List L} {a' r' : List L'}
    (ha : a.map o = a'.map o') (hr : r.map o = r'.map o') :
    HEq (appIso o a r).inv (appIso o' a' r').inv := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => exact leftUnitor_hom_heq (listObj_eq_of_map_eq hr)
    | cons x' a' => simp at ha
  | cons x a ih =>
    cases a' with
    | nil => simp at ha
    | cons x' a' =>
      simp only [List.map_cons, List.cons.injEq] at ha
      have e₁ : listObj o a = listObj o' a' := listObj_eq_of_map_eq ha.2
      have e₂ : listObj o r = listObj o' r' := listObj_eq_of_map_eq hr
      have e₃ : listObj o (a ++ r) = listObj o' (a' ++ r') :=
        listObj_eq_of_map_eq (by rw [List.map_append, List.map_append, ha.2, hr])
      rw [appIso_cons_inv, appIso_cons_inv]
      refine heq_comp (by rw [ha.1, e₁, e₂]) (by rw [ha.1, e₁, e₂]) (by rw [ha.1, e₃]) ?_ ?_
      · exact associator_hom_heq ha.1 e₁ e₂
      · exact whiskerLeft_heq ha.1 (by rw [e₁, e₂]) e₃ (ih ha.2)

end Autonomous
