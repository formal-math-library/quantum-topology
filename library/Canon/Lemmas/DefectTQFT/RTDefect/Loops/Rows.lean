/-
Morphisms of the objects of a row that is visited by a strand.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.MappingCylinder
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.Ways

/-!
# Morphisms of the objects of a row

A strand visits an object of a row.  The objects can be changed before the visit or after it.

## Main definitions

* `DefectTQFT.RTDefect.rowHom T`: morphisms of the objects of a row, on the product of the row.

## Main results

* `DefectTQFT.RTDefect.visit_rowHom`: a strand that visits an object.
* `DefectTQFT.RTDefect.goAlong_rowHom`: a strand that goes around the objects.
-/

open CategoryTheory MonoidalCategory Anyon

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' : C} {n : ℕ}

/-- Morphisms of the objects of a row, on the product of the row. -/
def rowHom {n : ℕ} {V W : Fin n → C} (T : ∀ i, V i ⟶ W i) : chargeObj V ⟶ chargeObj W :=
  eqToHom (MappingCylinder.orderedTensor_eq_chargeObj V).symm ≫ orderedTensorHom T ≫
    eqToHom (MappingCylinder.orderedTensor_eq_chargeObj W)

private theorem meetFirst_tensorHom {a b R R' : C} {f : A ⊗ a ⟶ A' ⊗ a} {g : A ⊗ b ⟶ A' ⊗ b}
    {t : a ⟶ b} (h : f ≫ A' ◁ t = A ◁ t ≫ g) (k : R ⟶ R') :
    meetFirst R f ≫ A' ◁ (t ⊗ₘ k) = A ◁ (t ⊗ₘ k) ≫ meetFirst R' g := by
  calc _ = 𝟙 _ ⊗≫ (f ≫ A' ◁ t) ▷ R ⊗≫ A' ◁ b ◁ k := by
        rw [meetFirst, MonoidalCategory.tensorHom_def]; monoidal
    _ = A ◁ t ▷ R ≫ meetFirst R g ≫ A' ◁ b ◁ k := by rw [h, meetFirst]; monoidal
    _ = _ := by rw [meetFirst_whiskerLeft, MonoidalCategory.tensorHom_def]; simp

variable [BraidedCategory C]

private theorem passBehind_tensorHom {a b R R' S S' : C} {f : A ⊗ R ⟶ A' ⊗ R'}
    {g : A ⊗ S ⟶ A' ⊗ S'} {k : R ⟶ S} {k' : R' ⟶ S'} (t : a ⟶ b) (h : f ≫ A' ◁ k' = A ◁ k ≫ g) :
    passBehind a f ≫ A' ◁ (t ⊗ₘ k') = A ◁ (t ⊗ₘ k) ≫ passBehind b g := by
  have h₁ := congrArg (passBehind b) h
  rw [passBehind_comp, passBehind_comp, passBehind_whiskerLeft, passBehind_whiskerLeft] at h₁
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← reassoc_of% whiskerRight_passBehind t f, h₁]

private theorem visit_rowHom_aux : ∀ {n : ℕ} {V W : Fin n → C} (T : ∀ i, V i ⟶ W i) {l l' : List C}
    (_ : l = List.ofFn V) (_ : l' = List.ofFn W) (h : chargeTensor l = orderedTensor V)
    (h' : orderedTensor W = chargeTensor l') (p : Fin n) {f g : ∀ X : C, A ⊗ X ⟶ A' ⊗ X}
    (_ : f (V p) ≫ A' ◁ T p = A ◁ T p ≫ g (W p)),
    visit f l p ≫ A' ◁ (eqToHom h ≫ orderedTensorHom T ≫ eqToHom h') =
      A ◁ (eqToHom h ≫ orderedTensorHom T ≫ eqToHom h') ≫ visit g l' p
  | 0, _, _, _, _, _, _, _, _, _, p, _, _, _ => p.elim0
  | n + 1, V, W, T, l, l', hl, hl', h, h', p, f, g, hf => by
    obtain rfl : l = V 0 :: List.ofFn fun i => V i.succ := by rw [hl, List.ofFn_succ]
    obtain rfl : l' = W 0 :: List.ofFn fun i => W i.succ := by rw [hl', List.ofFn_succ]
    have e (V : Fin n → C) : chargeTensor (List.ofFn V) = orderedTensor V :=
      (MappingCylinder.orderedTensor_eq_chargeObj V).symm
    have key {a b R S R' S' : C} (e : R = S) (e' : S' = R') (f : a ⟶ b) (g : S ⟶ S')
        (p : a ⊗ R = a ⊗ S) (q : b ⊗ S' = b ⊗ R') :
        eqToHom p ≫ (f ⊗ₘ g) ≫ eqToHom q = f ⊗ₘ (eqToHom e ≫ g ≫ eqToHom e') := by
      subst e e'
      simp
    have hT := key (e fun i => V i.succ) (e fun i => W i.succ).symm (T 0)
      (orderedTensorHom fun i => T i.succ) h h'
    refine (congrArg (_ ≫ A' ◁ ·) hT).trans (Eq.trans ?_ (congrArg (A ◁ · ≫ _) hT.symm))
    induction p using Fin.cases with
    | zero => exact meetFirst_tensorHom hf _
    | succ p => exact passBehind_tensorHom _ (visit_rowHom_aux _ rfl rfl _ _ p hf)

/-- The objects of a row may be changed before or after a strand visits one of them. -/
theorem visit_rowHom {V W : Fin n → C} (T : ∀ i, V i ⟶ W i) (p : Fin n)
    {f g : ∀ X : C, A ⊗ X ⟶ A' ⊗ X} (h : f (V p) ≫ A' ◁ T p = A ◁ T p ≫ g (W p)) :
    visit f (List.ofFn V) p ≫ A' ◁ rowHom T = A ◁ rowHom T ≫ visit g (List.ofFn W) p :=
  visit_rowHom_aux T rfl rfl _ _ p h

/-- The objects of a row may be changed before or after a strand goes around them. -/
theorem goAlong_rowHom {V W : Fin n → C} (T : ∀ i, V i ⟶ W i) (x : FreeGroup (Fin n)) :
    (goAlong A (List.ofFn V) x).hom ≫ A ◁ rowHom T =
      A ◁ rowHom T ≫ (goAlong A (List.ofFn W) x).hom := by
  have hinv {x : FreeGroup (Fin n)} (h : (goAlong A (List.ofFn V) x).hom ≫ A ◁ rowHom T =
      A ◁ rowHom T ≫ (goAlong A (List.ofFn W) x).hom) :
      (goAlong A (List.ofFn V) x⁻¹).hom ≫ A ◁ rowHom T =
        A ◁ rowHom T ≫ (goAlong A (List.ofFn W) x⁻¹).hom := by
    rw [goAlong_inv, goAlong_inv, Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc,
      Iso.eq_comp_inv, h]
  induction x using FreeGroup.induction_on with
  | C1 => rw [goAlong_one, goAlong_one]; simp
  | of p =>
    rw [goAlong_of, goAlong_of]
    exact visit_rowHom T p (by simp [roundOne])
  | inv_of p hp => exact hinv hp
  | mul x y hx hy =>
    rw [goAlong_mul, goAlong_mul, Iso.trans_hom, Iso.trans_hom, Category.assoc, hy,
      reassoc_of% hx]

end DefectTQFT.RTDefect
