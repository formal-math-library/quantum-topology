/-
Strands that go around the objects of a row on a sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.Ways
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.PushAction

/-!
# Ways that can be contracted on a sphere

A state of a row with a strand in front is a morphism from the unit.  The strand can go around the
objects of the row.  A way around all of them can be contracted on the sphere behind them, where it
only turns the strand twice.

## Main results

* `DefectTQFT.RTDefect.whiskerRight_goAlong`: morphisms of the strand.
* `DefectTQFT.RTDefect.goAlong_prod`: the way around all objects.
* `DefectTQFT.RTDefect.comp_goAlong_of_mem_normalClosure`: ways that can be contracted.
-/

open CategoryTheory MonoidalCategory TensorCat Anyon Published3.closedBraidLongitude

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A A' : C} {n : ℕ}

/-- A strand that meets an object in a morphism of the strand alone. -/
theorem visit_whiskerRight (t : A ⟶ A') : ∀ (l : List C) (p : ℕ),
    visit (fun X => t ▷ X) l p = t ▷ chargeTensor l
  | [], _ => rfl
  | X :: l, 0 => by
    show (α_ A X (chargeTensor l)).inv ≫ t ▷ X ▷ chargeTensor l ≫ (α_ A' X (chargeTensor l)).hom =
      t ▷ (X ⊗ chargeTensor l)
    monoidal
  | X :: l, p + 1 => by
    refine (congrArg (passBehind X) (visit_whiskerRight t l p)).trans ?_
    have h : (β_ X A).inv ≫ X ◁ t ≫ (β_ X A').hom = t ▷ X := by
      rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
    show passBehind X (t ▷ chargeTensor l) = t ▷ (X ⊗ chargeTensor l)
    calc _ = 𝟙 _ ⊗≫ ((β_ X A).inv ≫ X ◁ t ≫ (β_ X A').hom) ▷ chargeTensor l ⊗≫ 𝟙 _ := by
          rw [passBehind]; monoidal
      _ = _ := by rw [h]; monoidal

/-- A strand may be changed before or after it goes along a way. -/
theorem whiskerRight_goAlong (t : A ⟶ A') (l : List C) (x : FreeGroup (Fin n)) :
    t ▷ chargeTensor l ≫ (goAlong A' l x).hom = (goAlong A l x).hom ≫ t ▷ chargeTensor l := by
  have hinv {x : FreeGroup (Fin n)} (h : t ▷ chargeTensor l ≫ (goAlong A' l x).hom =
      (goAlong A l x).hom ≫ t ▷ chargeTensor l) : t ▷ chargeTensor l ≫ (goAlong A' l x⁻¹).hom =
        (goAlong A l x⁻¹).hom ≫ t ▷ chargeTensor l := by
    rw [goAlong_inv, goAlong_inv, Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc,
      Iso.comp_inv_eq, h]
  induction x using FreeGroup.induction_on with
  | C1 => rw [goAlong_one, goAlong_one]; simp
  | of p =>
    have h (X : C) : t ▷ X ≫ (roundOne A' X).hom = (roundOne A X).hom ≫ t ▷ X := by
      simp [roundOne]
    rw [goAlong_of, goAlong_of]
    show _ ≫ visit _ l p = visit _ l p ≫ _
    rw [← visit_whiskerRight t l p, ← visit_comp, ← visit_comp, funext h]
  | inv_of p hp => exact hinv hp
  | mul x y hx hy =>
    rw [goAlong_mul, goAlong_mul, Iso.trans_hom, Iso.trans_hom, Category.assoc, ← hy,
      reassoc_of% hx]

/-- A way around the objects behind the first one. -/
theorem goAlong_map_succ (X : C) (l : List C) (x : FreeGroup (Fin n)) :
    (goAlong A (X :: l) (FreeGroup.map Fin.succ x)).hom = passBehind X (goAlong A l x).hom := by
  have hinv {x : FreeGroup (Fin n)} (h : (goAlong A (X :: l) (FreeGroup.map Fin.succ x)).hom =
      passBehind X (goAlong A l x).hom) : (goAlong A (X :: l) (FreeGroup.map Fin.succ x⁻¹)).hom =
        passBehind X (goAlong A l x⁻¹).hom := by
    have key {P : C} (e : P ≅ P) {g g' : P ⟶ P} (h : e.hom = g) (h' : g ≫ g' = 𝟙 _) :
        e.inv = g' := by
      rw [← Category.comp_id e.inv, ← h', ← h, Iso.inv_hom_id_assoc]
    rw [map_inv, goAlong_inv, goAlong_inv]
    exact key _ h ((passBehind_comp _ _ _).symm.trans
      ((congrArg (passBehind X) (Iso.hom_inv_id _)).trans (passBehind_id _ _)))
  induction x using FreeGroup.induction_on with
  | C1 =>
    rw [map_one, goAlong_one, goAlong_one]
    exact (passBehind_id _ _).symm
  | of p =>
    rw [FreeGroup.map.of, goAlong_of, goAlong_of]
    rfl
  | inv_of p hp => exact hinv hp
  | mul x y hx hy =>
    rw [map_mul, goAlong_mul, goAlong_mul, Iso.trans_hom, Iso.trans_hom, passBehind_comp, hx, hy]
    rfl

/-- A strand that goes around every object of a row goes around the row. -/
theorem goAlong_prod : ∀ {n : ℕ} {l : List C} (_ : l.length = n),
    (goAlong A l ((List.finRange n).map FreeGroup.of).prod).hom = (roundOne A (chargeTensor l)).hom
  | 0, [], _ => by
    rw [List.finRange_zero, List.map_nil, List.prod_nil, goAlong_one]
    show 𝟙 (A ⊗ 𝟙_ C) = (β_ A (𝟙_ C)).hom ≫ (β_ (𝟙_ C) A).hom
    simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
  | n + 1, X :: l, hl => by
    have h : ((List.finRange (n + 1)).map FreeGroup.of).prod =
      FreeGroup.of 0 * FreeGroup.map Fin.succ ((List.finRange n).map FreeGroup.of).prod := by
      rw [List.finRange_succ, map_list_prod]
      simp [Function.comp_def]
    rw [h, goAlong_mul, goAlong_of, Iso.trans_hom, goAlong_map_succ,
      goAlong_prod (by simpa using hl)]
    show meetFirst (chargeTensor l) (roundOne A X).hom ≫
      passBehind X (roundOne A (chargeTensor l)).hom = (roundOne A (X ⊗ chargeTensor l)).hom
    calc _ = 𝟙 _ ⊗≫ ((β_ A X).hom ≫ (β_ X A).hom ≫ (β_ X A).inv) ▷ chargeTensor l ⊗≫
          X ◁ ((β_ A (chargeTensor l)).hom ≫ (β_ (chargeTensor l) A).hom) ⊗≫
            (β_ X A).hom ▷ chargeTensor l ⊗≫ 𝟙 _ := by
          simp only [roundOne, meetFirst, passBehind, Iso.trans_hom]; monoidal
      _ = _ := by
          simp only [Iso.hom_inv_id, Category.comp_id, roundOne, Iso.trans_hom,
            BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
          monoidal
  | 0, X :: l, h => absurd h (by simp)
  | n + 1, [], h => absurd h (by simp)

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- On a state of a row with a strand `A` in front, a way that can be contracted on the sphere only
turns this strand. -/
theorem comp_goAlong_of_mem_normalClosure (hθ : IsRibbon θ) {l : List C} (hl : l.length = n)
    {x : FreeGroup (Fin n)}
    (hx : x ∈ Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod}) :
    ∃ s : ℤ, (∀ j, exponent j x = Multiplicative.ofAdd s) ∧
      ∀ v : 𝟙_ C ⟶ A ⊗ chargeTensor l, v ≫ (goAlong A l x).hom =
        v ≫ (fullTurns θ (-2 * s) A).hom ▷ chargeTensor l := by
  let N : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {x | ∃ s : ℤ, (∀ j, exponent j x = Multiplicative.ofAdd s) ∧
        ∀ v : 𝟙_ C ⟶ A ⊗ chargeTensor l, v ≫ (goAlong A l x).hom =
          v ≫ (fullTurns θ (-2 * s) A).hom ▷ chargeTensor l}
      one_mem' := ⟨0, fun j => map_one _, fun v => by
        rw [goAlong_one, mul_zero, fullTurns_zero]
        simp⟩
      mul_mem' := by
        rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
        refine ⟨s + t, fun j => by rw [map_mul, hs, ht, ofAdd_add], fun v => ?_⟩
        rw [goAlong_mul, Iso.trans_hom, ← Category.assoc, hy, hx, mul_add, fullTurns_add,
          Iso.trans_hom, comp_whiskerRight, Category.assoc]
      inv_mem' := by
        rintro x ⟨s, hs, hx⟩
        refine ⟨-s, fun j => by rw [map_inv, hs, ofAdd_neg], fun v => ?_⟩
        rw [goAlong_inv, Iso.symm_hom, Iso.comp_inv_eq, hx, Category.assoc, ← comp_whiskerRight,
          ← Iso.trans_hom, ← fullTurns_add]
        simp }
  have hN : N.Normal := ⟨by
    rintro x ⟨s, hs, hx⟩ g
    refine ⟨s, fun j => by rw [map_mul, map_mul, map_inv, hs, mul_inv_cancel_comm], fun v => ?_⟩
    rw [goAlong_mul, goAlong_mul, goAlong_inv, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, ← Category.assoc, ← Category.assoc, hx, Iso.comp_inv_eq, Category.assoc,
      Category.assoc, whiskerRight_goAlong]⟩
  refine Subgroup.normalClosure_le_normal (N := N) (Set.singleton_subset_iff.2 ⟨1, fun j => ?_,
    fun v => ?_⟩) hx
  · rw [← ascRun_letter, exponent_ascRun, if_pos ⟨Nat.zero_le _, by omega⟩]
  · have key (w : 𝟙_ C ⟶ A ⊗ chargeTensor l) (t : A ⟶ A) (t' : chargeTensor l ⟶ chargeTensor l)
        (e : A ≅ A) (he : e.hom = t ≫ t) (h : w ≫ (t ⊗ₘ t') = v)
        (h' : (w ≫ t ▷ _) ≫ t ▷ _ = (w ≫ t ▷ _) ≫ A ◁ t') : w = v ≫ e.inv ▷ chargeTensor l := by
      rw [← whiskerRightIso_inv, Iso.eq_comp_inv, whiskerRightIso_hom, he, comp_whiskerRight,
        ← Category.assoc, h', Category.assoc, ← MonoidalCategory.tensorHom_def, h]
    have h₁ : v ≫ θ.hom.app (A ⊗ chargeTensor l) = v :=
      (θ.hom.naturality v).trans (by rw [hθ.1.app_unit]; exact Category.id_comp v)
    rw [hθ.1] at h₁
    rw [goAlong_prod hl, mul_one, fullTurns_neg, Iso.symm_hom]
    refine key _ (θ.hom.app A) (θ.hom.app _) _ ?_ ?_ (comp_whiskerRight_of_isRibbon hθ _)
    · rw [← one_add_one_eq_two, fullTurns_add, fullTurns_one]
      rfl
    · simpa [roundOne] using h₁

end DefectTQFT.RTDefect
