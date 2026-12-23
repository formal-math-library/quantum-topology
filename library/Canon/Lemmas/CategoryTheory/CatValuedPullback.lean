import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Opposites

/-!
# Pullbacks in a functor to categories

For a functor `L : Cᵒᵖ ⥤ Cat` the pullback of objects and morphisms along a morphism of `C` is
strictly functorial. This file records the rules for morphisms between pulled back objects,
`Functor.pullHom`, in which these equalities of objects are built in.
-/

universe u v w

open Opposite

namespace CategoryTheory

namespace Functor

variable {C : Type w} [Category C] (L : Cᵒᵖ ⥤ Cat.{v, u})

/-- The pullback of an object of `L` along a morphism of `C`. -/
abbrev pullObj {U V : C} (f : U ⟶ V) (A : L.obj (op V)) : L.obj (op U) :=
  (L.map f.op).toFunctor.obj A

theorem pullObj_id {U : C} (A : L.obj (op U)) : L.pullObj (𝟙 U) A = A := by
  simp [pullObj]

theorem pullObj_comp {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (A : L.obj (op W)) :
    L.pullObj (f ≫ g) A = L.pullObj f (L.pullObj g A) := by
  simp [pullObj]

theorem pullObj_congr {U V : C} {f g : U ⟶ V} (h : f = g) (A : L.obj (op V)) :
    L.pullObj f A = L.pullObj g A := by
  rw [h]

/-- The pullback of a morphism of `L` along a morphism of `C`. -/
abbrev pullMap {U V : C} (f : U ⟶ V) {A B : L.obj (op V)} (φ : A ⟶ B) :
    L.pullObj f A ⟶ L.pullObj f B :=
  (L.map f.op).toFunctor.map φ

theorem pullMap_congr {U V : C} {f g : U ⟶ V} (h : f = g) {A B : L.obj (op V)} (φ : A ⟶ B) :
    L.pullMap f φ =
      eqToHom (L.pullObj_congr h A) ≫ L.pullMap g φ ≫ eqToHom (L.pullObj_congr h B).symm := by
  subst h; simp

theorem pullMap_id {U : C} {A B : L.obj (op U)} (φ : A ⟶ B) :
    L.pullMap (𝟙 U) φ = eqToHom (L.pullObj_id A) ≫ φ ≫ eqToHom (L.pullObj_id B).symm :=
  Functor.congr_hom (congrArg Cat.Hom.toFunctor (L.map_id (op U))) φ

theorem pullMap_pullMap {U V W : C} (f : U ⟶ V) (g : V ⟶ W) {A B : L.obj (op W)} (φ : A ⟶ B) :
    L.pullMap f (L.pullMap g φ) =
      eqToHom (L.pullObj_comp f g A).symm ≫ L.pullMap (f ≫ g) φ ≫
        eqToHom (L.pullObj_comp f g B) := by
  have h := Functor.congr_hom (congrArg Cat.Hom.toFunctor (L.map_comp g.op f.op)) φ
  simp only [pullMap] at h ⊢
  change _ = _ ≫ (L.map (g.op ≫ f.op)).toFunctor.map φ ≫ _
  rw [h]
  simp

/-- A morphism between pullbacks, pulled back along `g` and read as a morphism between the
pullbacks along morphisms equal to the composites. -/
def pullHom {U V W W' : C} (g : U ⟶ V) {p : V ⟶ W} {q : V ⟶ W'} {A : L.obj (op W)}
    {B : L.obj (op W')} (φ : L.pullObj p A ⟶ L.pullObj q B) {A' B' : L.obj (op U)}
    (hA : L.pullObj (g ≫ p) A = A') (hB : L.pullObj (g ≫ q) B = B') : A' ⟶ B' :=
  eqToHom (hA.symm.trans (L.pullObj_comp g p A)) ≫ L.pullMap g φ ≫
    eqToHom ((L.pullObj_comp g q B).symm.trans hB)

theorem pullMap_of_eq_id {V : C} {g : V ⟶ V} (h : g = 𝟙 V) {A B : L.obj (op V)} (φ : A ⟶ B) :
    L.pullMap g φ = eqToHom ((L.pullObj_congr h A).trans (L.pullObj_id A)) ≫ φ ≫
      eqToHom ((L.pullObj_congr h B).trans (L.pullObj_id B)).symm := by
  subst h; exact L.pullMap_id φ

theorem pullMap_of_eq_comp {U V W : C} {k : U ⟶ W} {f : U ⟶ V} {g : V ⟶ W} (h : k = f ≫ g)
    {A B : L.obj (op W)} (φ : A ⟶ B) :
    L.pullMap k φ = eqToHom ((L.pullObj_congr h A).trans (L.pullObj_comp f g A)) ≫
      L.pullMap f (L.pullMap g φ) ≫
        eqToHom ((L.pullObj_congr h B).trans (L.pullObj_comp f g B)).symm := by
  subst h; simp [pullMap_pullMap]

/-- Pullback round two commuting squares. -/
theorem pullObj_square {T T' U U' W W' : C} {t : T ⟶ T'} {a' : T' ⟶ U'} {a : T ⟶ U}
    {c : U ⟶ U'} {e' : U' ⟶ W'} {e : U ⟶ W} {f : W ⟶ W'} (h₁ : t ≫ a' = a ≫ c)
    (h₂ : c ≫ e' = e ≫ f) (A : L.obj (op W')) :
    L.pullObj (t ≫ a' ≫ e') A = L.pullObj (a ≫ e) (L.pullObj f A) := by
  rw [← pullObj_comp, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

section pullHom

variable {T U V W W' : C} {p : V ⟶ W} {q : V ⟶ W'} {A : L.obj (op W)} {B : L.obj (op W')}

theorem pullHom_congr {g g' : U ⟶ V} (h : g = g') (φ : L.pullObj p A ⟶ L.pullObj q B)
    {A' B' : L.obj (op U)} (hA : L.pullObj (g ≫ p) A = A') (hB : L.pullObj (g ≫ q) B = B') :
    L.pullHom g φ hA hB = L.pullHom g' φ (h ▸ hA) (h ▸ hB) := by
  subst h; rfl

/-- Pulling back twice is pulling back along the composite. -/
theorem pullHom_pullHom {U' U'' : C} (t : T ⟶ U) (g : U ⟶ V)
    (φ : L.pullObj p A ⟶ L.pullObj q B) {p' : U ⟶ U'} {q' : U ⟶ U''} {A₁ : L.obj (op U')}
    {B₁ : L.obj (op U'')} (hA : L.pullObj (g ≫ p) A = L.pullObj p' A₁)
    (hB : L.pullObj (g ≫ q) B = L.pullObj q' B₁) {A' B' : L.obj (op T)}
    (hA' : L.pullObj (t ≫ p') A₁ = A') (hB' : L.pullObj (t ≫ q') B₁ = B') :
    L.pullHom t (L.pullHom g φ hA hB) hA' hB' =
      L.pullHom (t ≫ g) φ
        (by rw [Category.assoc, pullObj_comp, hA, ← pullObj_comp, hA'])
        (by rw [Category.assoc, pullObj_comp, hB, ← pullObj_comp, hB']) := by
  simp [pullHom, eqToHom_map, L.pullMap_pullMap]

variable {W'' : C} {r : V ⟶ W''} {D : L.obj (op W'')}

/-- Pulling back respects composition. -/
theorem pullHom_comp (g : U ⟶ V) (φ : L.pullObj p A ⟶ L.pullObj q B)
    (ψ : L.pullObj q B ⟶ L.pullObj r D) {A' D' : L.obj (op U)}
    (hA : L.pullObj (g ≫ p) A = A') (hD : L.pullObj (g ≫ r) D = D') :
    L.pullHom g (φ ≫ ψ) hA hD = L.pullHom g φ hA rfl ≫ L.pullHom g ψ rfl hD := by
  simp [pullHom]

/-- A composite of pulled back morphisms does not depend on how the middle object is read. -/
theorem pullHom_comp_congr {V' W₁ W₂ : C} {p' : V' ⟶ W₁} {q' : V' ⟶ W₂} {A₁ : L.obj (op W₁)}
    {B₁ : L.obj (op W₂)} (g : U ⟶ V) (φ : L.pullObj p A ⟶ L.pullObj q B) (g' : U ⟶ V')
    (ψ : L.pullObj p' A₁ ⟶ L.pullObj q' B₁) {A' M N D' : L.obj (op U)}
    (hA : L.pullObj (g ≫ p) A = A') (hM : L.pullObj (g ≫ q) B = M)
    (hM' : L.pullObj (g' ≫ p') A₁ = M) (hN : L.pullObj (g ≫ q) B = N)
    (hN' : L.pullObj (g' ≫ p') A₁ = N) (hD : L.pullObj (g' ≫ q') B₁ = D') :
    L.pullHom g φ hA hM ≫ L.pullHom g' ψ hM' hD = L.pullHom g φ hA hN ≫ L.pullHom g' ψ hN' hD := by
  subst hM hN; rfl

/-- Two readings of a morphism pulled back along equal morphisms differ by their end points. -/
theorem pullHom_eq_conj {g g' : U ⟶ V} (h : g = g') (φ : L.pullObj p A ⟶ L.pullObj q B)
    {A₁ B₁ A₂ B₂ : L.obj (op U)} (hA : L.pullObj (g ≫ p) A = A₁)
    (hB : L.pullObj (g ≫ q) B = B₁) (hA' : L.pullObj (g' ≫ p) A = A₂)
    (hB' : L.pullObj (g' ≫ q) B = B₂) :
    L.pullHom g φ hA hB =
      eqToHom (by rw [← hA, h, hA']) ≫ L.pullHom g' φ hA' hB' ≫
        eqToHom (by rw [← hB, h, hB']) := by
  subst h hA hB hA' hB'; simp

/-- Pulling back along an identity changes only the end points. -/
theorem pullHom_of_eq_id {g : V ⟶ V} (h : g = 𝟙 V) (φ : L.pullObj p A ⟶ L.pullObj q B)
    {A' B' : L.obj (op V)} (hA : L.pullObj (g ≫ p) A = A') (hB : L.pullObj (g ≫ q) B = B') :
    L.pullHom g φ hA hB =
      eqToHom (by rw [← hA, h, Category.id_comp]) ≫ φ ≫
        eqToHom (by rw [← hB, h, Category.id_comp]) := by
  subst h hA hB
  simp [pullHom, L.pullMap_id]

theorem pullMap_comp' {U V W : C} (f : U ⟶ V) (g : V ⟶ W) {A B : L.obj (op W)} (φ : A ⟶ B) :
    L.pullMap (f ≫ g) φ =
      eqToHom (L.pullObj_comp f g A) ≫ L.pullMap f (L.pullMap g φ) ≫
        eqToHom (L.pullObj_comp f g B).symm := by
  simp [pullMap_pullMap]

/-- Pulling back preserves commutation with maps of the pulled back objects. -/
theorem pullHom_natural {U' U'' : C} (g : U ⟶ V) {A₂ : L.obj (op W)} {B₂ : L.obj (op W')}
    {φ : L.pullObj p A ⟶ L.pullObj q B} {φ' : L.pullObj p A₂ ⟶ L.pullObj q B₂}
    {χ : A ⟶ A₂} {ξ : B ⟶ B₂} (h : φ ≫ L.pullMap q ξ = L.pullMap p χ ≫ φ')
    {p' : U ⟶ U'} {a : U' ⟶ W} {q' : U ⟶ U''} {b : U'' ⟶ W'}
    (hp : g ≫ p = p' ≫ a) (hq : g ≫ q = q' ≫ b) :
    L.pullHom g φ ((L.pullObj_congr hp A).trans (L.pullObj_comp p' a A))
        ((L.pullObj_congr hq B).trans (L.pullObj_comp q' b B)) ≫
      L.pullMap q' (L.pullMap b ξ) =
    L.pullMap p' (L.pullMap a χ) ≫
      L.pullHom g φ' ((L.pullObj_congr hp A₂).trans (L.pullObj_comp p' a A₂))
        ((L.pullObj_congr hq B₂).trans (L.pullObj_comp q' b B₂)) := by
  rw [L.pullMap_pullMap q', L.pullMap_pullMap p', L.pullMap_congr hq.symm,
    L.pullMap_congr hp.symm, L.pullMap_comp', L.pullMap_comp']
  simp only [pullHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp]
  rw [← CategoryTheory.Functor.map_comp_assoc, h, CategoryTheory.Functor.map_comp_assoc]

end pullHom

end Functor

end CategoryTheory
