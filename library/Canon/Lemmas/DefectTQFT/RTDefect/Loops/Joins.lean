/-
Strands that are joined to an object of a row.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.MappingCylinder
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.Ends
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.States
import Canon.Lemmas.FurtherNotions.RTDefect.RowActions

/-!
# Strands joined to a row

A strand that is joined to an object of a row visits this object and does not return.  If it passes
the objects before this one in front of the row and not behind it, it first goes around them.  A
strand can also start at the object: it comes from a cup whose right end is joined to the object.

## Main results

* `DefectTQFT.RTDefect.passAlong_eq_visit`: a strand that ends at an object.
* `DefectTQFT.RTDefect.cup_passAlong_eq_visit`: a strand that starts at an object.
-/

open CategoryTheory MonoidalCategory FurtherNotions.RTDefect

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A A' : C} {n : ℕ}

/-! ### One object -/

/-- Only the object at the place `p` matters. -/
theorem visit_congr {f g : ∀ X : C, A ⊗ X ⟶ A' ⊗ X} : ∀ {l : List C} {p : ℕ} (hp : p < l.length),
    f l[p] = g l[p] → visit f l p = visit g l p
  | X :: l, 0, _, h => congrArg (meetFirst (Anyon.chargeTensor l)) h
  | X :: l, p + 1, hp, h => congrArg (passBehind X) (visit_congr (by simpa using hp) h)

/-! ### Ways past the objects in front -/

/-- A strand of the unit goes nowhere. -/
theorem goAlong_unit (l : List C) (x : FreeGroup (Fin n)) : goAlong (𝟙_ C) l x = Iso.refl _ := by
  induction x using FreeGroup.induction_on with
  | C1 => exact goAlong_one
  | of j =>
    have h (X : C) : (roundOne (𝟙_ C) X).hom = 𝟙 _ := by simp [roundOne]
    ext
    rw [goAlong_of]
    exact (congrArg (fun f : ∀ X : C, 𝟙_ C ⊗ X ⟶ 𝟙_ C ⊗ X => visit f l j) (funext h)).trans
      (visit_id l j)
  | inv_of j hj => rw [goAlong_inv, hj, Iso.refl_symm]
  | mul x y hx hy => rw [goAlong_mul, hx, hy, Iso.refl_trans]

/-- The way of a strand to the place `p`, compared with the way behind the row: in front of the row
it leads around the objects before this place. -/
def frontWay (behind : Bool) (n p : ℕ) : FreeGroup (Fin n) :=
  if behind then 1 else (((List.finRange n).take p).map FreeGroup.of).prod

theorem frontWay_succ (n p : ℕ) : frontWay false (n + 1) (p + 1) =
    FreeGroup.of 0 * FreeGroup.map Fin.succ (frontWay false n p) := by
  simp [frontWay, List.finRange_succ, ← List.map_take, List.map_map, Function.comp_def,
    map_list_prod]

/-! ### Sides of a row -/

/-- A strand passes an object. -/
private def crossing (behind : Bool) (A X : C) : A ⊗ X ≅ X ⊗ A :=
  if behind then (β_ X A).symm else β_ A X

private theorem crossing_hom (behind : Bool) (A X : C) :
    (crossing behind A X).hom = strandCrossing behind A X := by
  cases behind <;> rfl

/-- A strand from the left passes `X` on one side, before `g` and after it. -/
private def passBy (behind : Bool) (X : C) {R R' : C} (g : A ⊗ R ⟶ A' ⊗ R') :
    A ⊗ X ⊗ R ⟶ A' ⊗ X ⊗ R' :=
  (α_ A X R).inv ≫ (crossing behind A X).hom ▷ R ≫ (α_ X A R).hom ≫ X ◁ g ≫ (α_ X A' R').inv ≫
    (crossing behind A' X).inv ▷ R' ≫ (α_ A' X R').hom

/-- A strand visits a row and passes the other objects on one side. -/
private def visitBy (behind : Bool) (f : ∀ X : C, A ⊗ X ⟶ A' ⊗ X) :
    ∀ (l : List C) (_ : ℕ), A ⊗ Anyon.chargeTensor l ⟶ A' ⊗ Anyon.chargeTensor l
  | [], _ => f (𝟙_ C)
  | X :: l, 0 => meetFirst (Anyon.chargeTensor l) (f X)
  | X :: l, p + 1 => passBy behind X (visitBy behind f l p)

private theorem passBy_false (X : C) {R R' : C} (g : A ⊗ R ⟶ A' ⊗ R') : passBy false X g =
    meetFirst R (roundOne A X).hom ≫ passBehind X g ≫ meetFirst R' (roundOne A' X).inv := by
  symm
  calc _ = 𝟙 _ ⊗≫ ((β_ A X).hom ≫ (β_ X A).hom ≫ (β_ X A).inv) ▷ R ⊗≫ X ◁ g ⊗≫
          ((β_ X A').hom ≫ (β_ X A').inv ≫ (β_ A' X).inv) ▷ R' ⊗≫ 𝟙 _ := by
        simp only [passBehind, meetFirst, roundOne, Iso.trans_hom, Iso.trans_inv]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id, Iso.hom_inv_id_assoc, passBy]
        simp only [crossing, Bool.false_eq_true, if_false]
        monoidal

private theorem visitBy_eq (behind : Bool) (f : ∀ X : C, A ⊗ X ⟶ A' ⊗ X) : ∀ (n p : ℕ)
    (l : List C) (_ : p < l.length) (_ : p < n), visitBy behind f l p =
      (goAlong A l (frontWay behind n p)).hom ≫ visit f l p ≫
        (goAlong A' l (frontWay behind n p)).inv
  | n + 1, 0, X :: l, _, _ => by
    have : frontWay behind (n + 1) 0 = 1 := by cases behind <;> simp [frontWay]
    rw [this, goAlong_one, goAlong_one]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | n + 1, p + 1, X :: l, h, hn => by
    have ih := congrArg (passBy behind X)
      (visitBy_eq behind f n p l (by simpa using h) (by omega))
    cases behind
    · have h₁ := goAlong_map_succ (A := A) X l (frontWay false n p)
      have h₂ := goAlong_map_succ (A := A') X l (frontWay false n p)⁻¹
      rw [map_inv, goAlong_inv, goAlong_inv, Iso.symm_hom, Iso.symm_hom] at h₂
      have key {R S : C} (a b : R ⟶ R) (c : R ⟶ S) (d e : S ⟶ S) :
          a ≫ (b ≫ c ≫ d) ≫ e = (a ≫ b) ≫ c ≫ d ≫ e := by simp
      rw [frontWay_succ, goAlong_mul, goAlong_mul, goAlong_of, goAlong_of]
      refine ih.trans ?_
      rw [passBy_false, passBehind_comp, passBehind_comp, ← h₁, ← h₂]
      exact key _ _ _ _ _
    · have h₁ : frontWay true n p = 1 := rfl
      have h₂ : frontWay true (n + 1) (p + 1) = 1 := rfl
      rw [h₂, goAlong_one, goAlong_one]
      rw [h₁, goAlong_one, goAlong_one] at ih
      exact ih.trans (by simp; rfl)

/-! ### Ends of strands -/

private theorem crossing_unit (behind : Bool) (X : C) :
    (crossing behind (𝟙_ C) X).hom = (λ_ X).hom ≫ (ρ_ X).inv ∧
      (crossing behind (𝟙_ C) X).inv = (ρ_ X).hom ≫ (λ_ X).inv := by
  have h : crossing behind (𝟙_ C) X = λ_ X ≪≫ (ρ_ X).symm :=
    Iso.ext ((crossing_hom behind _ X).trans (strandCrossing_unit behind X))
  rw [h]
  exact ⟨rfl, rfl⟩

private theorem passBy_end (behind : Bool) (X : C) {R : C} (g : A ⊗ R ⟶ 𝟙_ C ⊗ R) :
    passBy behind X g ≫ (λ_ _).hom = (α_ A X R).inv ≫ strandCrossing behind A X ▷ R ≫
      (α_ X A R).hom ≫ X ◁ (g ≫ (λ_ R).hom) := by
  rw [passBy, (crossing_unit behind X).2, crossing_hom]
  monoidal

private theorem cup_passOne (behind : Bool) (X : C) {R : C} (t : 𝟙_ C ⟶ A ⊗ A)
    (g : A ⊗ R ⟶ R) : t ▷ _ ≫ (α_ A A _).hom ≫ A ◁ passOne behind X g =
      passBy behind X (t ▷ R ≫ (α_ A A R).hom ≫ A ◁ g) := by
  have h₁ := strandCrossing_naturality_left behind t X
  rw [strandCrossing_tensor_left, strandCrossing_unit, ← crossing_hom, Category.assoc] at h₁
  have h₂ : t ▷ X ≫ (α_ A A X).hom ≫ A ◁ (crossing behind A X).hom = (λ_ X).hom ≫ (ρ_ X).inv ≫
      X ◁ t ≫ (α_ X A A).inv ≫ (crossing behind A X).inv ▷ A ≫ (α_ A X A).hom := by
    rw [← reassoc_of% h₁]
    simp
  calc _ = 𝟙 _ ⊗≫ (t ▷ X ≫ (α_ A A X).hom ≫ A ◁ (crossing behind A X).hom) ▷ R ⊗≫
          A ◁ X ◁ g ⊗≫ 𝟙 _ := by rw [crossing_hom]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ t ▷ R ⊗≫ ((crossing behind A X).inv ▷ (A ⊗ R) ≫ (A ⊗ X) ◁ g) ⊗≫ 𝟙 _ := by
        rw [h₂]; monoidal
    _ = _ := by
        rw [← whisker_exchange, passBy, (crossing_unit behind X).1]; monoidal

private theorem passAlong_eq_visitBy (behind : Bool) (γ : ∀ X : C, A ⊗ X ⟶ X) : ∀ {n : ℕ}
    (V : Fin n → C) (p : Fin n) {l : List C} (_ : List.ofFn V = l)
    (e : orderedTensor V = Anyon.chargeTensor l), passAlong behind V p (γ (V p)) ≫ eqToHom e =
      A ◁ eqToHom e ≫ visitBy behind (absorb γ) l p ≫ (λ_ _).hom
  | 0, _, p, _, _, _ => p.elim0
  | n + 1, V, p, l, hl, e => by
    obtain rfl := List.ofFn_succ.symm.trans hl
    have e' := MappingCylinder.orderedTensor_eq_chargeObj fun i => V i.succ
    induction p using Fin.cases with
    | zero =>
      have key {X R R' : C} (e' : R = R') (e : X ⊗ R = X ⊗ R') :
          ((α_ A X R).inv ≫ γ X ▷ R) ≫ eqToHom e =
            A ◁ eqToHom e ≫ meetFirst R' (absorb γ X) ≫ (λ_ _).hom := by
        subst e'
        simp [meetFirst, absorb]
      exact key e' e
    | succ p =>
      have key {X R R' : C} (e' : R = R') (e : X ⊗ R = X ⊗ R') {g : A ⊗ R ⟶ R}
          {f : A ⊗ R' ⟶ 𝟙_ C ⊗ R'} (h : g ≫ eqToHom e' = A ◁ eqToHom e' ≫ f ≫ (λ_ _).hom) :
          passOne behind X g ≫ eqToHom e = A ◁ eqToHom e ≫ passBy behind X f ≫ (λ_ _).hom := by
        subst e'
        have h' : g = f ≫ (λ_ _).hom := by simpa using h
        simp [h', passBy_end]
      exact key e' e (passAlong_eq_visitBy behind γ (fun i => V i.succ) p rfl e')

private theorem cup_passAlong_eq_visitBy (behind : Bool) (t : 𝟙_ C ⟶ A ⊗ A)
    (γ : ∀ X : C, A ⊗ X ⟶ X) : ∀ {n : ℕ} (V : Fin n → C) (p : Fin n) {l : List C}
    (_ : List.ofFn V = l) (e : orderedTensor V = Anyon.chargeTensor l),
    t ▷ _ ≫ (α_ A A _).hom ≫ A ◁ (passAlong behind V p (γ (V p)) ≫ eqToHom e) =
      𝟙_ C ◁ eqToHom e ≫ visitBy behind (emit t γ) l p
  | 0, _, p, _, _, _ => p.elim0
  | n + 1, V, p, l, hl, e => by
    obtain rfl := List.ofFn_succ.symm.trans hl
    have e' := MappingCylinder.orderedTensor_eq_chargeObj fun i => V i.succ
    induction p using Fin.cases with
    | zero =>
      have key {X R R' : C} (e' : R = R') (e : X ⊗ R = X ⊗ R') :
          t ▷ _ ≫ (α_ A A _).hom ≫ A ◁ (((α_ A X R).inv ≫ γ X ▷ R) ≫ eqToHom e) =
            𝟙_ C ◁ eqToHom e ≫ meetFirst R' (emit t γ X) := by
        subst e'
        simp [meetFirst, emit]
      exact key e' e
    | succ p =>
      have key {X R R' : C} (e' : R = R') (e : X ⊗ R = X ⊗ R') {g : A ⊗ R ⟶ R}
          {f : 𝟙_ C ⊗ R' ⟶ A ⊗ R'} (h : t ▷ _ ≫ (α_ A A _).hom ≫ A ◁ (g ≫ eqToHom e') =
            𝟙_ C ◁ eqToHom e' ≫ f) : t ▷ _ ≫ (α_ A A _).hom ≫ A ◁ (passOne behind X g ≫
              eqToHom e) = 𝟙_ C ◁ eqToHom e ≫ passBy behind X f := by
        subst e'
        have h' : t ▷ _ ≫ (α_ A A _).hom ≫ A ◁ g = f := by simpa using h
        rw [eqToHom_refl, Category.comp_id, cup_passOne, h']
        simp
      exact key e' e (cup_passAlong_eq_visitBy behind t γ (fun i => V i.succ) p rfl e')

/-- **A strand that is joined to an object visits the row**: it goes around the objects before this
one if it passes them in front. -/
theorem passAlong_eq_visit (behind : Bool) (γ : ∀ X : C, A ⊗ X ⟶ X) (V : Fin n → C) (p : Fin n) :
    passAlong behind V p (γ (V p)) ≫ eqToHom (MappingCylinder.orderedTensor_eq_chargeObj V) =
      A ◁ eqToHom (MappingCylinder.orderedTensor_eq_chargeObj V) ≫
        (goAlong A (List.ofFn V) (frontWay behind n p)).hom ≫
          visit (absorb γ) (List.ofFn V) p ≫ (λ_ _).hom := by
  rw [passAlong_eq_visitBy behind γ V p rfl, visitBy_eq behind _ n p _ (by simp) p.2, goAlong_unit]
  simp

/-- **A strand that starts at an object of a row**: it comes from a cup whose right end is joined to
the object. -/
theorem cup_passAlong_eq_visit (behind : Bool) (t : 𝟙_ C ⟶ A ⊗ A) (γ : ∀ X : C, A ⊗ X ⟶ X)
    (V : Fin n → C) (p : Fin n) :
    t ▷ _ ≫ (α_ A A _).hom ≫ A ◁ (passAlong behind V p (γ (V p)) ≫
        eqToHom (MappingCylinder.orderedTensor_eq_chargeObj V)) =
      𝟙_ C ◁ eqToHom (MappingCylinder.orderedTensor_eq_chargeObj V) ≫
        visit (emit t γ) (List.ofFn V) p ≫
          (goAlong A (List.ofFn V) (frontWay behind n p)).inv := by
  rw [cup_passAlong_eq_visitBy behind t γ V p rfl, visitBy_eq behind _ n p _ (by simp) p.2,
    goAlong_unit]
  simp

end DefectTQFT.RTDefect
