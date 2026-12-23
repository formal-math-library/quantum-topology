/-
Coloured closures as traces of braids on slots.
-/
import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotBraid
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotTrace

/-!
# Coloured closures through slots

On one object at all slots the braid of a word is the representation of the braid group, so the
trace of the braid on slots with identity beads is the invariant of the coloured closed braid.

## Main results

* `FieldTheoryResults.Orbifold.slotBraid_const`: the representation.
* `FieldTheoryResults.Orbifold.slotTrace_slotBraid_eq_cutTrace`: the coloured closure.
-/

open CategoryTheory MonoidalCategory BraidRep
open Braid (strandPerm)
open ReshetikhinTuraev (Component cutTrace)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- One object at all slots gives its power. -/
theorem slotsObj_const (Z : C) : ∀ n, slotsObj (fun _ : Fin n => Z) = tensorPow Z n
  | 0 => rfl
  | n + 1 => congrArg (Z ⊗ ·) (slotsObj_const Z n)

/-- A product at one object is a product of the power. -/
theorem slotsMap_const {Y Z : C} : ∀ (n : ℕ) (f : Fin n → (Y ⟶ Z)),
    slotsMap (a := fun _ => Y) (b := fun _ => Z) f ≫ eqToHom (slotsObj_const Z n) =
      eqToHom (slotsObj_const Y n) ≫ ReshetikhinTuraev.braidClosureValue.tensorPowMap n f
  | 0, _ => (Category.id_comp _).trans (Category.id_comp _).symm
  | n + 1, f => by
    have h := slotsMap_const n fun j => f j.succ
    have e : ∀ {A B : C} (r : A = B) (X : C),
        eqToHom (congrArg (X ⊗ ·) r) = 𝟙 X ⊗ₘ eqToHom r := by
      intro A B r X
      subst r
      exact (id_tensorHom_id _ _).symm
    change (f 0 ⊗ₘ slotsMap (a := fun _ : Fin n => Y) (b := fun _ => Z) fun j => f j.succ) ≫
        eqToHom (congrArg (Z ⊗ ·) (slotsObj_const Z n)) =
      eqToHom (congrArg (Y ⊗ ·) (slotsObj_const Y n)) ≫
        (f 0 ⊗ₘ ReshetikhinTuraev.braidClosureValue.tensorPowMap n fun j => f j.succ)
    rw [e (slotsObj_const Z n), e (slotsObj_const Y n), tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, h, Category.comp_id, Category.id_comp]

variable [BraidedCategory C]

/-- A crossing at one object is a generator. -/
theorem slotCross_const (Z : C) : ∀ {n : ℕ} (i : Fin n) (e : Bool)
    (h : ∀ _ : Fin (n + 1), Z = Z),
    slotCross (n := n + 1) i e (a := fun _ => Z) (b := fun _ => Z) h ≫
        eqToHom (slotsObj_const Z (n + 1)) =
      eqToHom (slotsObj_const Z (n + 1)) ≫ bif e then (gen Z n i).hom else (gen Z n i).inv
  | 0, i, _, _ => i.elim0
  | n + 1, ⟨0, _⟩, e, h => by
    have hr : ∀ {A B : C} (r : A = B),
        headCross e Z Z A ≫ eqToHom (congrArg (fun T => Z ⊗ (Z ⊗ T)) r) =
          eqToHom (congrArg (fun T => Z ⊗ (Z ⊗ T)) r) ≫
            bif e then (braidFirst Z B).hom else (braidFirst Z B).inv := by
      intro A B r
      subst r
      cases e <;> simp [headCross, cross, braidFirst]
    simp only [slotCross, eqToHom_refl, slotsMap_id, id_tensorHom_id, Category.id_comp]
    exact hr (slotsObj_const Z n)
  | n + 1, ⟨i + 1, hi⟩, e, h => by
    have e' : ∀ {A B : C} (r : A = B), eqToHom (congrArg (Z ⊗ ·) r) = 𝟙 Z ⊗ₘ eqToHom r := by
      intro A B r
      subst r
      exact (id_tensorHom_id _ _).symm
    simp only [slotCross, eqToHom_refl]
    change (𝟙 Z ⊗ₘ _) ≫ eqToHom (congrArg (Z ⊗ ·) (slotsObj_const Z (n + 1))) =
      eqToHom (congrArg (Z ⊗ ·) (slotsObj_const Z (n + 1))) ≫
        bif e then Z ◁ (gen Z n ⟨i, by omega⟩).hom else Z ◁ (gen Z n ⟨i, by omega⟩).inv
    rw [e' (slotsObj_const Z (n + 1)), tensorHom_comp_tensorHom,
      slotCross_const Z (n := n) ⟨i, by omega⟩ e fun _ => rfl, Category.comp_id]
    cases e <;> simp [← id_tensorHom, tensorHom_comp_tensorHom]

/-- **At one object the braid of a word is its representation.** -/
theorem slotBraid_const (Z : C) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    slotBraid w (fun _ => Z) ≫ eqToHom (slotsObj_const Z n) =
      eqToHom (slotsObj_const Z n) ≫
        (rep Z n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom := by
  induction w with
  | nil =>
    rw [show FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 from rfl, map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | cons x w ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := x.1.isLt; omega⟩
    obtain ⟨i, e⟩ := x
    have hgen : (rep Z (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk [(i, e)]))).hom =
        bif e then (gen Z m i).hom else (gen Z m i).inv := by
      cases e
      · have : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
          rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
        rw [this, map_inv, map_inv]
        exact congrArg Iso.inv (rep_σ Z m i)
      · exact congrArg Iso.hom (rep_σ Z m i)
    rw [show FreeGroup.mk ((i, e) :: w) = FreeGroup.mk [(i, e)] * FreeGroup.mk w from
      (FreeGroup.mul_mk (L₁ := [(i, e)]) (L₂ := w)).symm, map_mul, map_mul]
    change (slotBraid w (fun _ => Z) ≫ slotCross i e fun _ => rfl) ≫ _ =
      _ ≫ (rep Z _ _).hom ≫ (rep Z _ _).hom
    rw [hgen, Category.assoc, slotCross_const Z i e fun _ => rfl, ← Category.assoc,
      ih, Category.assoc]
    rfl

variable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- **The trace of a braid on slots with identity beads is the coloured closure**: retracts of
one object at the components give the cut trace. -/
theorem slotTrace_slotBraid_eq_cutTrace {n m : ℕ} (w : List (Fin (n - 1) × Bool))
    (ec : Component w ≃ Fin m) (base : Fin m → Fin n)
    (hπ : ∀ s, ec (Component.mk w ((strandPerm w).symm s)) = ec (Component.mk w s))
    (x : Fin m → C) {Z : C} (ι : ∀ j, x j ⟶ Z) (ρ : ∀ j, Z ⟶ x j) (h : ∀ j, ι j ≫ ρ j = 𝟙 _) :
    slotTrace (strandPerm w).symm (slotsFunctor n) (slotBraid w)
        (fun _ f => TensorCat.ribbonTrace θ f) (fun s => ec (Component.mk w s)) base hπ
        (fun j => ⟨x j, 𝟙 (x j)⟩) =
      cutTrace θ w fun c => ρ (ec c) ≫ ι (ec c) := by
  let W : Fin n → C := fun s => x (ec (Component.mk w s))
  let down : ∀ s : Fin n, Z ⟶ W s := fun s => ρ _
  let up : ∀ s : Fin n, W s ⟶ Z := fun s => ι _
  have hk : ∀ s, up s ≫ down ((strandPerm w).symm s) =
      slotBeads (strandPerm w).symm (fun s => ec (Component.mk w s)) base hπ
        (fun j => (⟨x j, 𝟙 (x j)⟩ : Σ A : C, A ⟶ A)) s := fun s => by
    have hc : ∀ {i j : Fin m} (r : i = j), ι i ≫ ρ j = eqToHom (congrArg x r) := by
      rintro i _ rfl
      exact h i
    simp only [slotBeads, ite_self, Category.id_comp, up, down]
    exact hc (hπ s).symm
  have hfree : slotTrace (strandPerm w).symm (slotsFunctor n) (slotBraid w)
      (fun _ f => TensorCat.ribbonTrace θ f) (fun s => ec (Component.mk w s)) base hπ
      (fun j => ⟨x j, 𝟙 (x j)⟩) =
      TensorCat.ribbonTrace θ (slotsMap (a := fun _ => Z) (b := fun _ => Z)
        (fun s => down s ≫ up s) ≫ slotBraid w fun _ => Z) := by
    change TensorCat.ribbonTrace θ (slotsMap _ ≫ slotBraid w W) = _
    calc
      _ = TensorCat.ribbonTrace θ ((slotsMap up ≫ slotsMap fun s => down ((strandPerm w).symm s)) ≫
            slotBraid w W) := congrArg (fun g => TensorCat.ribbonTrace θ (g ≫ slotBraid w W))
          ((slotsMap_comp _ _).trans (congrArg slotsMap (funext hk))).symm
      _ = TensorCat.ribbonTrace θ (slotsMap up ≫ slotBraid w (fun _ => Z) ≫ slotsMap down) := by
          rw [Category.assoc]
          exact congrArg (fun g => TensorCat.ribbonTrace θ (slotsMap up ≫ g))
            (slotBraid_naturality w down).symm
      _ = TensorCat.ribbonTrace θ ((slotsMap down ≫ slotsMap up) ≫ slotBraid w fun _ => Z) := by
          rw [← Category.assoc, TensorCat.ribbonTrace_comm, Category.assoc]
      _ = _ := by rw [slotsMap_comp]
  rw [hfree, cutTrace, ← TensorCat.ribbonTrace_conj θ (eqToIso (slotsObj_const Z n))]
  refine congrArg (TensorCat.ribbonTrace θ) ?_
  simp only [eqToIso.hom, eqToIso.inv, Category.assoc]
  refine (congrArg (fun g => eqToHom (slotsObj_const Z n).symm ≫ _ ≫ g)
    (slotBraid_const Z w)).trans ?_
  rw [reassoc_of% slotsMap_const n fun s => down s ≫ up s, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

end FieldTheoryResults.Orbifold

end
