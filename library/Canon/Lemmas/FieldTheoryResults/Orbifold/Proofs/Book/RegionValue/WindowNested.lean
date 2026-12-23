/-
Windows of slots inside windows.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SlotWindow

/-!
# Windows inside windows

An operator on a window inside a window of slots is the operator on the inner window.  So an
operator on a window that leaves its two outer slots alone is an operator on the slots between.

## Main results

* `FieldTheoryResults.Orbifold.exists_slotsSplit_assoc`: splitting twice.
* `FieldTheoryResults.Orbifold.windowOp_windowOp`: a window in a window.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The split of one more slot. -/
theorem slotsSplit_succ {g m n : ℕ} (h : m + (g + 1) = n + 1) (W : Fin (n + 1) → C) :
    (slotsSplit (g + 1) m h W).hom =
      W 0 ◁ (slotsSplit g m (Nat.succ.inj h) fun s => W s.succ).hom ≫ (α_ _ _ _).inv := by
  obtain rfl : n = m + g := by omega
  rfl

/-- An operator on the first slots. -/
theorem windowOp_zero {g m n : ℕ} (h : m + g + 0 = n) (W : Fin n → C)
    (f : slotsObj (fun j : Fin g => W ⟨j + 0, by omega⟩) ⟶
      slotsObj (fun j : Fin g => W ⟨j + 0, by omega⟩)) :
    windowOp 0 g m h W f = (slotsSplit g m h W).hom ≫ f ▷ _ ≫ (slotsSplit g m h W).inv := by
  subst h
  rfl

/-- An operator behind one more slot. -/
theorem windowOp_succ {a g m n : ℕ} (h : m + g + (a + 1) = n + 1) (W : Fin (n + 1) → C)
    (f : slotsObj (fun j : Fin g => W ⟨j + (a + 1), by omega⟩) ⟶
      slotsObj (fun j : Fin g => W ⟨j + (a + 1), by omega⟩)) :
    windowOp (a + 1) g m h W f =
      W 0 ◁ windowOp a g m (Nat.succ.inj h) (fun s => W s.succ) f := by
  obtain rfl : n = m + g + a := by omega
  rfl

/-- **Splitting twice** is splitting once, and the rest again. -/
theorem exists_slotsSplit_assoc : ∀ (g c m : ℕ) {N n : ℕ} (hN : c + g = N) (h : m + N = n)
    (W : Fin n → C),
    ∃ R : slotsObj (fun j : Fin (m + c) => W ⟨j + g, by omega⟩) ≅
        slotsObj (fun j : Fin c => W ⟨j + g, by omega⟩) ⊗
          slotsObj (fun j : Fin m => W ⟨j + N, by omega⟩),
      (slotsSplit N m h W).hom ≫
          (slotsSplit g c hN fun j : Fin N => W ⟨j, by omega⟩).hom ▷ _ ≫ (α_ _ _ _).hom =
        (slotsSplit g (m + c) (by omega) W).hom ≫ _ ◁ R.hom
  | 0, c, m, N, n, hN, h, W => by
    subst hN h
    refine ⟨slotsSplit c m rfl W, ?_⟩
    change (slotsSplit c m rfl W).hom ≫ (λ_ _).inv ▷ _ ≫ (α_ _ _ _).hom =
      (λ_ _).inv ≫ 𝟙_ C ◁ (slotsSplit c m rfl W).hom
    rw [← leftUnitor_inv_naturality]
    monoidal
  | g + 1, c, m, N, n, hN, h, W => by
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨c + g, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨m + N, by omega⟩
    have hN' : c + g = N := Nat.succ.inj hN
    obtain ⟨R, hR⟩ := exists_slotsSplit_assoc g c m hN' (Nat.succ.inj h) fun s => W s.succ
    refine ⟨R, ?_⟩
    rw [slotsSplit_succ h, slotsSplit_succ hN, slotsSplit_succ (show m + c + (g + 1) = n + 1 by
      omega)]
    let X₁ := (slotsSplit N m (Nat.succ.inj h) fun s => W s.succ).hom
    let X₂ := (slotsSplit g c hN' fun j : Fin N => W (Fin.succ ⟨j, by omega⟩)).hom
    let X₃ := (slotsSplit g (m + c) (by omega) fun s => W s.succ).hom
    show (W 0 ◁ X₁ ≫ (α_ _ _ _).inv) ≫ (W 0 ◁ X₂ ≫ (α_ _ _ _).inv) ▷ _ ≫ (α_ _ _ _).hom =
      (W 0 ◁ X₃ ≫ (α_ _ _ _).inv) ≫ (W 0 ⊗ _) ◁ R.hom
    calc
      _ = W 0 ◁ (X₁ ≫ X₂ ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by monoidal
      _ = W 0 ◁ (X₃ ≫ _ ◁ R.hom) ≫ (α_ _ _ _).inv :=
        congrArg (fun z => W 0 ◁ z ≫ (α_ _ _ _).inv) hR
      _ = _ := by monoidal

/-- **A window inside a window is the inner window.** -/
theorem windowOp_windowOp : ∀ (a b g c m : ℕ) {N n : ℕ} (hN : c + g + b = N)
    (h : m + N + a = n) (W : Fin n → C)
    (f : slotsObj (fun j : Fin g => W ⟨j + (b + a), by omega⟩) ⟶
      slotsObj (fun j : Fin g => W ⟨j + (b + a), by omega⟩)),
    windowOp a N m h W (windowOp b g c hN (fun j : Fin N => W ⟨j + a, by omega⟩)
        (eqToHom (congrArg slotsObj (funext fun j => congrArg W (Fin.ext (by simp; omega)))) ≫ f ≫
          eqToHom (congrArg slotsObj (funext fun j => congrArg W (Fin.ext (by simp; omega)))))) =
      windowOp (b + a) g (m + c) (by omega) W f
  | 0, 0, g, c, m, N, n, hN, h, W, f => by
    obtain ⟨R, hR⟩ := exists_slotsSplit_assoc g c m (show c + g = N from hN)
      (show m + N = n from h) W
    rw [windowOp_zero, windowOp_zero, windowOp_zero (show m + c + g + 0 = n by omega)]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    let Q := slotsSplit g c (show c + g = N from hN) fun j : Fin N => W ⟨j, by omega⟩
    let P := slotsSplit N m (show m + N = n from h) W
    let S := slotsSplit g (m + c) (show m + c + g = n by omega) W
    show P.hom ≫ (Q.hom ≫ f ▷ _ ≫ Q.inv) ▷ _ ≫ P.inv = S.hom ≫ f ▷ _ ≫ S.inv
    let s := P ≪≫ whiskerRightIso Q _ ≪≫ α_ _ _ _
    have hs : s = S ≪≫ whiskerLeftIso _ R := Iso.ext hR
    calc
      _ = s.hom ≫ f ▷ _ ≫ s.inv := by
        simp only [s, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv]
        monoidal
      _ = _ := by
        rw [hs]
        simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
          Category.assoc]
        erw [whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]
  | 0, b + 1, g, c, m, N, n, hN, h, W, f => by
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨c + g + b, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨m + N, by omega⟩
    have hN' : c + g + b = N := Nat.succ.inj hN
    have h' : m + N + 0 = n := Nat.succ.inj h
    have ih := windowOp_windowOp 0 b g c m hN' h' (fun s => W s.succ) f
    rw [windowOp_zero, windowOp_succ hN]
    rw [windowOp_zero] at ih
    refine Eq.trans ?_ ((congrArg (W 0 ◁ ·) ih).trans
      (windowOp_succ (show m + c + g + (b + 1) = n + 1 by omega) W f).symm)
    let P := slotsSplit N m h' fun s => W s.succ
    have hP : slotsSplit (N + 1) m (show m + (N + 1) = n + 1 from h) W =
        whiskerLeftIso (W 0) P ≪≫ (α_ _ _ _).symm := Iso.ext (slotsSplit_succ _ W)
    rw [show slotsSplit (N + 1) m _ W = _ from hP]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
      Iso.symm_inv, P]
    monoidal
  | a + 1, b, g, c, m, N, n, hN, h, W, f => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨m + N + a, by omega⟩
    have ih := windowOp_windowOp a b g c m hN (Nat.succ.inj h) (fun s => W s.succ) f
    rw [windowOp_succ h]
    exact (congrArg (W 0 ◁ ·) ih).trans
      (windowOp_succ (show m + c + g + (b + a + 1) = n + 1 by omega) W f).symm

end FieldTheoryResults.Orbifold

end
