/-
Maps of pure braids that rename or double the strands of leaves.
-/
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidDoubling
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CableDoubling
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetStrands
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TreeBraids

/-!
# Maps of pure braids that rename or double strands

An injection of strands is followed by straight strands and a conjugation, and the doubling of a
strand, with the copy moved to the last place, by the doubled braid. Their maps in degree zero
are the renaming and the cabling of the Drinfeld–Kohno Lie algebras.

## Main definitions

* `FiniteTypeFoundations.PureBraid.renameAlong`: straight strands and a conjugation.
* `FiniteTypeFoundations.PureBraid.doubleLast`: doubling with the copy moved to the last place.

## Main results

* `FiniteTypeFoundations.PureBraid.exists_toPerm_extend`: a braid extending an injection.
* `FiniteTypeFoundations.PureBraid.infinitesimalClass_renameAlong`,
  `FiniteTypeFoundations.PureBraid.infinitesimalClass_doubleLast`: the maps in degree zero.
-/

noncomputable section

open Braid Braid.BraidGroup Braid.Combing
open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open FiniteTypeFoundations.ChordRoot FiniteTypeFoundations.DeepBraid

namespace FiniteTypeFoundations.PureBraid

variable {F : Type*} [Field F] [CharZero F] {n m : ℕ}

/-- A braid whose permutation extends an injection of the strands. -/
theorem exists_toPerm_extend {f : Fin n → Fin m} (hf : Function.Injective f) :
    ∃ (h : n ≤ m) (β : BraidGroup m), ∀ a, toPerm m β (Fin.castLE h a) = f a := by
  have h : n ≤ m := by simpa using Fintype.card_le_of_injective f hf
  classical
  let e : {x : Fin m // x ∈ Set.range (Fin.castLE h)} ≃ {x : Fin m // x ∈ Set.range f} :=
    (Equiv.ofInjective _ (Fin.castLE_injective h)).symm.trans (Equiv.ofInjective f hf)
  obtain ⟨β, hβ⟩ := Braid.BraidGroup.toPerm_surjective m e.extendSubtype
  refine ⟨h, β, fun a => ?_⟩
  rw [hβ, Equiv.extendSubtype_apply_of_mem _ _ ⟨a, rfl⟩]
  simp [e, Equiv.ofInjective_symm_apply]

/-- Straight strands after the first ones and a conjugation. -/
def renameAlong (h : n ≤ m) (β : BraidGroup m) :
    ↥(PureBraidGroup n) →* ↥(PureBraidGroup m) :=
  (MulAut.conjNormal β).toMonoidHom.comp (PureBraidGroup.inclLE h)

/-- **Renaming in degree zero.** -/
theorem infinitesimalClass_renameAlong {f : Fin n → Fin m} {h : n ≤ m} {β : BraidGroup m}
    (hβ : ∀ a, toPerm m β (Fin.castLE h a) = f a) {s t : Fin n} (hst : s ≠ t) :
    infinitesimalClass F 0 (renameAlong h β (pureA s t)) = genFamily F (f s) (f t) := by
  obtain ⟨φ, hφ, -⟩ := exists_rename (R := F) (toPerm m β).injective
  rw [renameAlong, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    infinitesimalClass_conjNormal β φ hφ (Subgroup.mem_top _),
    show PureBraidGroup.inclLE h (pureA s t) = pureA (Fin.castLE h s) (Fin.castLE h t) from
      PureBraidGroup.inclLE_mk_A h s t,
    infinitesimalClass_pureA ((Fin.castLE_injective h).ne hst),
    ← genFamily_of_ne F ((Fin.castLE_injective h).ne hst), hφ, hβ, hβ]

/-- The class in degree zero of a conjugate of a twist. -/
theorem infinitesimalClass_conj_pureA (β : BraidGroup n) {s t : Fin n} (hst : s ≠ t) :
    infinitesimalClass F 0 (MulAut.conjNormal β (pureA s t)) =
      genFamily F (toPerm n β s) (toPerm n β t) := by
  obtain ⟨φ, hφ, -⟩ := exists_rename (R := F) (toPerm n β).injective
  rw [infinitesimalClass_conjNormal β φ hφ (Subgroup.mem_top _), infinitesimalClass_pureA hst,
    ← genFamily_of_ne F hst, hφ]

/-- A doubled twist of the first two strands is the sum over the strands over them. -/
private theorem infinitesimalClass_doubleAt_zero_one (p : Fin (n + 2)) :
    infinitesimalClass F 0 (doubleAt p (pureA 0 1)) =
      ∑ a ∈ strandsOver p.predAbove 0, ∑ b ∈ strandsOver p.predAbove 1, genFamily F a b := by
  have hA : ∀ (m k : ℕ) (h : k + 1 < m),
      PureBraidGroup.A (⟨k, by omega⟩ : Fin m) ⟨k + 1, h⟩ = Combing.gen m k * Combing.gen m k :=
    fun m k h => (gen_mul_gen k h).symm
  have e : ((pureA (0 : Fin (n + 2)) 1 : ↥(PureBraidGroup (n + 2))) : BraidGroup (n + 2)) =
      Combing.gen (n + 2) 0 * Combing.gen (n + 2) 0 := hA (n + 2) 0 (by omega)
  have hs : (toPerm (n + 2) (Combing.gen (n + 2) 0)).symm p = toPerm (n + 2) (Combing.gen (n + 2) 0) p := by
    rw [toPerm_gen (by omega), Equiv.symm_swap]
  have hd : ((doubleAt p (pureA (0 : Fin (n + 2)) 1) : ↥(PureBraidGroup (n + 3))) :
        BraidGroup (n + 3)) =
      doubledGen (n + 2) 0 p * doubledGen (n + 2) 0 (natSwap 0 p) := by
    rw [coe_doubleAt, e, doubled_mul, doubled_gen (k := 0) (by omega), doubled_gen (k := 0) (by omega), hs,
      toPerm_gen (by omega), val_swap_apply]
    rfl
  have hfib : ∀ (u : Fin (n + 2)) (x : Fin (n + 2 + 1)), x ∈ strandsOver p.predAbove u ↔
      (if (p : ℕ) < x then (x : ℕ) - 1 else x) = u := fun u x => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.predAbove, Fin.lt_def,
      Fin.val_castSucc]
    split_ifs <;> simp [Fin.ext_iff]
  have v1 : ((1 : Fin (n + 2 + 1)) : ℕ) = 1 :=
    Nat.mod_eq_of_lt (show 1 < n + 2 + 1 by omega)
  have v2 : ((2 : Fin (n + 2 + 1)) : ℕ) = 2 :=
    Nat.mod_eq_of_lt (show 2 < n + 2 + 1 by omega)
  have n12 : (1 : Fin (n + 2 + 1)) ≠ 2 := fun h => by
    have := congrArg Fin.val h; omega
  rcases (by omega : (p : ℕ) = 0 ∨ (p : ℕ) = 1 ∨ 2 ≤ (p : ℕ)) with hp | hp | hp
  · have h0 : strandsOver p.predAbove (0 : Fin (n + 2)) = {0, 1} := by
      ext x
      rw [hfib]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, v1]
      split_ifs <;> omega
    have h1 : strandsOver p.predAbove (1 : Fin (n + 2)) = {2} := by
      ext x
      rw [hfib]
      simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_one, v2]
      split_ifs <;> omega
    have e' : doubleAt p (pureA (0 : Fin (n + 2)) 1) =
        MulAut.conjNormal (Combing.gen (n + 3) 1) (pureA (0 : Fin (n + 3)) 1) * pureA 1 2 := by
      refine Subtype.ext (hd.trans ?_)
      rw [hp, show natSwap 0 0 = 0 + 1 from rfl, doubledGen_left, doubledGen_right,
        Subgroup.coe_mul, MulAut.conjNormal_apply]
      change _ = Combing.gen (n + 3) 1 * PureBraidGroup.A (0 : Fin (n + 3)) 1 * (Combing.gen (n + 3) 1)⁻¹ *
        PureBraidGroup.A (1 : Fin (n + 3)) 2
      rw [show PureBraidGroup.A (0 : Fin (n + 3)) 1 = _ from hA (n + 3) 0 (by omega),
        show PureBraidGroup.A (1 : Fin (n + 3)) 2 = _ from hA (n + 3) 1 (by omega)]
      group
    rw [e', infinitesimalClass_mul (Subgroup.mem_top _) (Subgroup.mem_top _),
      infinitesimalClass_conj_pureA _ (by simp), infinitesimalClass_pureA n12,
      ← genFamily_of_ne F, h0, h1, Finset.sum_pair (by simp), Finset.sum_singleton,
      Finset.sum_singleton, toPerm_gen (n := n + 2 + 1) (i := 1) (by omega)]
    congr 2
  · have h0 : strandsOver p.predAbove (0 : Fin (n + 2)) = {0} := by
      ext x
      rw [hfib]
      simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> omega
    have h1 : strandsOver p.predAbove (1 : Fin (n + 2)) = {1, 2} := by
      ext x
      rw [hfib]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_one, v2]
      split_ifs <;> omega
    have e' : doubleAt p (pureA (0 : Fin (n + 2)) 1) =
        MulAut.conjNormal (Combing.gen (n + 3) 0) (pureA (1 : Fin (n + 3)) 2) * pureA 0 1 := by
      refine Subtype.ext (hd.trans ?_)
      rw [hp, show natSwap 0 1 = 0 from rfl, doubledGen_left, doubledGen_right 0,
        Subgroup.coe_mul, MulAut.conjNormal_apply]
      change _ = Combing.gen (n + 3) 0 * PureBraidGroup.A (1 : Fin (n + 3)) 2 * (Combing.gen (n + 3) 0)⁻¹ *
        PureBraidGroup.A (0 : Fin (n + 3)) 1
      rw [show PureBraidGroup.A (0 : Fin (n + 3)) 1 = _ from hA (n + 3) 0 (by omega),
        show PureBraidGroup.A (1 : Fin (n + 3)) 2 = _ from hA (n + 3) 1 (by omega)]
      group
    rw [e', infinitesimalClass_mul (Subgroup.mem_top _) (Subgroup.mem_top _),
      infinitesimalClass_conj_pureA _ n12,
      infinitesimalClass_pureA (by simp), ← genFamily_of_ne F, h0, h1, Finset.sum_singleton,
      Finset.sum_pair n12, toPerm_gen (n := n + 2 + 1) (i := 0) (by omega)]
    rw [add_comm (genFamily F (0 : Fin (n + 2 + 1)) 1)]
    congr 2
  · have h0 : strandsOver p.predAbove (0 : Fin (n + 2)) = {0} := by
      ext x
      rw [hfib]
      simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> omega
    have h1 : strandsOver p.predAbove (1 : Fin (n + 2)) = {1} := by
      ext x
      rw [hfib]
      simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_one]
      split_ifs <;> omega
    have e' : doubleAt p (pureA (0 : Fin (n + 2)) 1) = pureA (0 : Fin (n + 3)) 1 := by
      refine Subtype.ext (hd.trans ?_)
      rw [natSwap_of_ne (by omega) (by omega), doubledGen_of_gt (by omega)]
      exact (hA (n + 3) 0 (by omega)).symm
    rw [e', infinitesimalClass_pureA (by simp), ← genFamily_of_ne F, h0, h1,
      Finset.sum_singleton, Finset.sum_singleton]

/-- **Doubling in degree zero.** -/
theorem infinitesimalClass_doubleAt (p : Fin n) {s t : Fin n} (hst : s ≠ t) :
    infinitesimalClass F 0 (doubleAt p (pureA s t)) =
      ∑ a ∈ strandsOver p.predAbove s, ∑ b ∈ strandsOver p.predAbove t, genFamily F a b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := by
    refine ⟨n - 2, ?_⟩
    have := s.isLt; have := t.isLt
    have : (s : ℕ) ≠ t := fun e => hst (Fin.ext e)
    omega
  let f : Fin 2 → Fin (k + 2) := ![s, t]
  have hf : Function.Injective f := fun a b => by fin_cases a <;> fin_cases b <;> simp [f, hst, hst.symm]
  obtain ⟨h, β, hβ⟩ := exists_toPerm_extend hf
  have hs : toPerm (k + 2) β 0 = s := hβ 0
  have ht : toPerm (k + 2) β 1 = t := hβ 1
  obtain ⟨q, hq, e⟩ := exists_conj_A β (0 : Fin (k + 2)) 1
  rw [hs, ht] at e
  have e₁ : MulAut.conjNormal β (pureA (0 : Fin (k + 2)) 1) =
      ⟨q, hq⟩ * pureA s t * (⟨q, hq⟩ : ↥(PureBraidGroup (k + 2)))⁻¹ :=
    Subtype.ext ((MulAut.conjNormal_apply β _).trans e)
  have e₂ : infinitesimalClass F 0 (doubleAt p (MulAut.conjNormal β (pureA 0 1))) =
      infinitesimalClass F 0 (doubleAt p (pureA s t)) := by
    rw [e₁, map_mul, map_mul, map_inv, infinitesimalClass_conj (Subgroup.mem_top _)]
  set p' := (toPerm (k + 2) β).symm p with hp'
  have e₃ : doubleAt p (MulAut.conjNormal β (pureA 0 1)) =
      MulAut.conjNormal (doubled p β) (doubleAt p' (pureA 0 1)) := Subtype.ext (by
    rw [coe_doubleAt, MulAut.conjNormal_apply, MulAut.conjNormal_apply, coe_doubleAt,
      doubled_mul, doubled_mul, doubled_inv]
    have hA : toPerm (k + 2) ↑(pureA (0 : Fin (k + 2)) 1) = 1 := (pureA (0 : Fin (k + 2)) 1).2
    rw [map_mul, hA, mul_one, Equiv.apply_symm_apply])
  obtain ⟨φ, hφ, -⟩ := exists_rename (R := F) (toPerm (k + 3) (doubled p β)).injective
  obtain ⟨-, -, h3⟩ := predAbove_toPerm_doubled β p
  rw [← hp'] at h3
  rw [← e₂, e₃, infinitesimalClass_conjNormal _ φ hφ (Subgroup.mem_top _),
    infinitesimalClass_doubleAt_zero_one, map_sum]
  have hmem : ∀ (u : Fin (k + 2)) (x : Fin (k + 3)), x ∈ strandsOver p'.predAbove u ↔
      toPerm (k + 3) (doubled p β) x ∈ strandsOver p.predAbove (toPerm (k + 2) β u) := fun u x => by
    simp [strandsOver, h3 x]
  rw [← hs, ← ht]
  refine Finset.sum_equiv (toPerm (k + 3) (doubled p β)) (hmem 0) fun a _ => ?_
  rw [map_sum]
  exact Finset.sum_equiv (toPerm (k + 3) (doubled p β)) (hmem 1) fun b _ => hφ a b

/-- The places after a doubling with the copy moved to the last place. -/
def copyLast (i : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' i.succ).symm

theorem predAbove_copyLast (i : Fin n) (x : Fin (n + 1)) :
    i.predAbove (copyLast i x) = doubling i x := by
  cases x using Fin.lastCases with
  | last => simp [copyLast, doubling, finSuccEquiv'_at]
  | cast a =>
    rw [copyLast, Equiv.trans_apply, finSuccEquiv'_below (Fin.castSucc_lt_last a),
      finSuccEquiv'_symm_some]
    refine Fin.ext ?_
    have := Fin.val_castSucc a
    have := Fin.val_succ a
    simp only [doubling, Fin.lastCases_castSucc, Fin.predAbove, Fin.succAbove, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp only [Fin.coe_castPred, Fin.val_pred] <;> omega

/-- Doubling, with the copy moved to the last place. -/
def doubleLast (i : Fin n) : ↥(PureBraidGroup n) →* ↥(PureBraidGroup (n + 1)) :=
  (MulAut.conjNormal (Braid.BraidGroup.toPerm_surjective (n + 1) (copyLast i)).choose⁻¹).toMonoidHom.comp
    (doubleAt i)

/-- **Doubling with the copy last, in degree zero.** -/
theorem infinitesimalClass_doubleLast (i : Fin n) {s t : Fin n} (hst : s ≠ t) :
    infinitesimalClass F 0 (doubleLast i (pureA s t)) =
      ∑ a ∈ strandsOver (doubling i) s, ∑ b ∈ strandsOver (doubling i) t, genFamily F a b := by
  set β := (Braid.BraidGroup.toPerm_surjective (n + 1) (copyLast i)).choose⁻¹
  have hβ : toPerm (n + 1) β = (copyLast i).symm := by
    rw [map_inv, (Braid.BraidGroup.toPerm_surjective (n + 1) (copyLast i)).choose_spec]
    rfl
  obtain ⟨φ, hφ, -⟩ := exists_rename (R := F) (toPerm (n + 1) β).injective
  rw [doubleLast, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    infinitesimalClass_conjNormal _ φ hφ (Subgroup.mem_top _), infinitesimalClass_doubleAt i hst,
    map_sum]
  have hmem : ∀ (u : Fin n) (x : Fin (n + 1)), x ∈ strandsOver i.predAbove u ↔
      (copyLast i).symm x ∈ strandsOver (doubling i) u := fun u x => by
    simp [strandsOver, ← predAbove_copyLast]
  refine Finset.sum_equiv (copyLast i).symm (hmem s) fun a _ => ?_
  rw [map_sum]
  exact Finset.sum_equiv (copyLast i).symm (hmem t) fun b _ => (hφ a b).trans (by rw [hβ])

end FiniteTypeFoundations.PureBraid

end
