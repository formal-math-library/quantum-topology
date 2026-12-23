import Canon.Bridge.Proofs.KhovanovRozansky.MarkedSigns
import Canon.Lemmas.KhovanovRozansky.ReplaceGen

/-!
# Exchanges of basis elements in the translated marked cube

An exchange of two basis elements in the factor of an arc is putting in or taking out its row, or
a projection; in the factor of a crossing it is the product of three such maps, one for the wide
edge and one for each of the two rows, up to a sign of the two states.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.crossingUnit`: the product of the three maps of a crossing.

## Main results

* `Canon.Bridge.KhovanovRozansky.chainEquiv_replaceGen_arc`,
  `Canon.Bridge.KhovanovRozansky.chainEquiv_replaceGen_crossing`: the exchanges of basis elements.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight)
open Canon.LinkHomology.KhovanovRozansky (koszulSign)
open MatrixFactorization (paritySign)

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- A state as a parity. -/
def bit (x : Bool) : ZMod 2 := if x then 1 else 0

/-- The sign of a row is not changed by that of a row that does not come after it. -/
theorem koszulSign_setMem {R : Type*} [CommRing R] {N : ℕ} {i r : Fin N} (h : ¬ i < r) (x : Bool)
    (S : Finset (Fin N)) : (koszulSign (setMem S r x) i : R) = koszulSign S i := by
  unfold koszulSign
  congr 2
  ext q
  by_cases hq : q = r <;> simp [mem_setMem, hq, h]

theorem ite_paritySign {R : Type*} [CommRing R] (x y : Bool) (A : ZMod 2) :
    (if x = y then 1 else (paritySign A : R)) = (paritySign ((bit x + bit y) * A) : R) := by
  cases x <;> cases y <;> simp [bit, paritySign, show (1 : ZMod 2) + 1 = 0 from rfl]

open Classical in
theorem chainState_update_arc (γ : m.Index n) (a : Fin m.linkArcs.length) (x : Fin 2) :
    chainState m n (Function.update γ (.inr (.inl a)) x) =
      ((chainState m n γ).1,
        setMem (chainState m n γ).2 (markedArcRow m a) (decide (x = 1))) := by
  refine Prod.ext (Finset.ext fun c => ?_) (Finset.ext fun r => ?_)
  · simp [mem_chainState_fst, crossingState]
  · rcases markedRow_cases m r with ⟨c, t, rfl⟩ | ⟨a', rfl⟩
    · have hne : markedRow m c t ≠ markedArcRow m a := (markedRow_lt_markedArcRow m c t a).ne
      simp [markedRow_mem_chainState, mem_setMem, hne, crossingState]
    · by_cases h : a' = a
      · subst h
        simp [markedArcRow_mem_chainState, mem_setMem, arcState]
      · have hne : markedArcRow m a' ≠ markedArcRow m a := fun e =>
          h ((arcEquiv m).injective (Fin.natAdd_injective _ _ e))
        simp [markedArcRow_mem_chainState, mem_setMem, hne, arcState, h]

theorem markedRow_injective {c c' : X.1.Crossing} {t t' : Fin 2}
    (h : markedRow m c t = markedRow m c' t') : c = c' ∧ t = t' :=
  Prod.ext_iff.1 (finProdFinEquiv.injective (Fin.castAdd_injective _ _ h))

/-- The two rows of a crossing set to the states of a basis element. -/
def crossingRowsSet (c : X.1.Crossing) (g : Fin 2 ⊕ Fin 2)
    (S : Finset (Fin (toLinkMarking X.2 m).numRows)) :
    Finset (Fin (toLinkMarking X.2 m).numRows) :=
  setMem (setMem S (markedRow m c 0) (decide (0 ∈ crossingGen g))) (markedRow m c 1)
    (decide (1 ∈ crossingGen g))

open Classical in
theorem chainState_update_crossing (γ : m.Index n) (c : X.1.Crossing)
    (x : Bool × (Fin 2 ⊕ Fin 2)) :
    chainState m n (Function.update γ (.inl c) x) =
      (setMem (chainState m n γ).1 c x.1, crossingRowsSet m c x.2 (chainState m n γ).2) := by
  refine Prod.ext (Finset.ext fun c' => ?_) (Finset.ext fun r => ?_)
  · by_cases h : c' = c
    · subst h
      simp [mem_chainState_fst, mem_setMem, crossingState]
    · simp [mem_chainState_fst, mem_setMem, crossingState, h]
  · rcases markedRow_cases m r with ⟨c', t, rfl⟩ | ⟨a, rfl⟩
    · by_cases h : c' = c
      · subst h
        have h01 : markedRow m c' 0 ≠ markedRow m c' 1 := fun e =>
          absurd (markedRow_injective m e).2 (by decide)
        fin_cases t <;>
          simp [markedRow_mem_chainState, crossingRowsSet, mem_setMem, crossingState, h01]
      · have hne : ∀ u, markedRow m c' t ≠ markedRow m c u := fun u e =>
          h (markedRow_injective m e).1
        simp [markedRow_mem_chainState, crossingRowsSet, mem_setMem, crossingState, h, hne]
    · have hne : ∀ u, markedArcRow m a ≠ markedRow m c u := fun u =>
        (markedRow_lt_markedArcRow m c u a).ne'
      simp [markedArcRow_mem_chainState, crossingRowsSet, mem_setMem, hne, arcState]

/-- An exchange in the factor of an arc is the map of its row. -/
theorem chainEquiv_replaceGen_arc (h : AllLoopsMarked m) (a : Fin m.linkArcs.length)
    (x y : Fin 2) (v : m.Chain n) :
    chainEquiv m n h (m.replaceGen n (.inr (.inl a)) x y v) =
      rowUnit (toLinkMarking X.2 m) (markedArcRow m a) (decide (x = 1)) (decide (y = 1))
        (chainEquiv m n h v) := by
  classical
  refine chainEquiv_ext m n h fun γ => ?_
  rw [chainEquiv_apply, _root_.KhovanovRozansky.LinkMarking.replaceGen_apply]
  refine Eq.trans ?_ (rowUnit_apply (toLinkMarking X.2 m) _ _ _ _ _ _).symm
  have hstate : decide (markedArcRow m a ∈ (chainState m n γ).2) = decide (y = 1) ↔
      γ (.inr (.inl a)) = y := by
    rw [decide_eq_decide, markedArcRow_mem_chainState]
    exact (show ∀ g y : Fin 2, (g = 1 ↔ y = 1) ↔ g = y by decide) (arcState m n γ a) y
  by_cases hy : γ (.inr (.inl a)) = y
  · subst hy
    have hs := chainState_update_arc m n γ a x
    have hT := chainEquiv_apply m n h v (Function.update γ (.inr (.inl a)) x)
    rw [hs] at hT
    rw [if_pos rfl, if_pos (hstate.2 rfl), hT, rowUnitSign, koszulSign_markedArcRow m n h γ a,
      ite_paritySign, map_zsmul, smul_smul, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc,
      ← Int.cast_mul, passSign_mul_orderSign]
    congr 3
    have hp : ∀ g : Fin 2, ((g : ℕ) : ZMod 2) = bit (decide (g = 1)) := by decide
    simp only [genHeight, genParity, Int.cast_zero, add_zero, zero_mul]
    erw [hp, hp]
  · rw [if_neg hy, if_neg fun e => hy (hstate.1 e), map_zero, smul_zero]

/-- The product of the maps of the wide edge and the two rows of a crossing that send one basis
element to another. -/
def crossingUnit (c : X.1.Crossing) (a b : Bool × (Fin 2 ⊕ Fin 2)) :
    (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking X.2 m).Chain :=
  paritySign ((bit (decide (0 ∈ crossingGen a.2)) + bit (decide (0 ∈ crossingGen b.2))) *
      bit (decide (1 ∈ crossingGen b.2))) •
    (wideUnit (toLinkMarking X.2 m) c a.1 b.1 ∘ₗ
      rowUnit (toLinkMarking X.2 m) (markedRow m c 0) (decide (0 ∈ crossingGen a.2))
          (decide (0 ∈ crossingGen b.2)) ∘ₗ
      rowUnit (toLinkMarking X.2 m) (markedRow m c 1) (decide (1 ∈ crossingGen a.2))
          (decide (1 ∈ crossingGen b.2)))

/-- An exchange in the factor of a crossing is the product of the maps of its wide edge and its
rows. -/
theorem chainEquiv_replaceGen_crossing (h : AllLoopsMarked m) (c : X.1.Crossing)
    (a b : Bool × (Fin 2 ⊕ Fin 2)) (v : m.Chain n) :
    chainEquiv m n h (m.replaceGen n (.inl c) a b v) =
      crossingUnit m c a b (chainEquiv m n h v) := by
  classical
  refine chainEquiv_ext m n h fun γ => ?_
  have h10 : ¬ markedRow m c 1 < markedRow m c 0 := by
    rw [markedRow_lt_markedRow]
    simp
  have hne : markedRow m c 1 ≠ markedRow m c 0 := fun e =>
    absurd (markedRow_injective m e).2 (by decide)
  have hW : decide (c ∈ (chainState m n γ).1) = (crossingState m n γ c).1 := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact mem_chainState_fst m n
  have hS : ∀ t, decide (markedRow m c t ∈ (chainState m n γ).2) =
      decide (t ∈ crossingGen (crossingState m n γ c).2) := fun t =>
    decide_eq_decide.2 (markedRow_mem_chainState m n)
  rw [chainEquiv_apply, _root_.KhovanovRozansky.LinkMarking.replaceGen_apply, crossingUnit]
  refine Eq.trans ?_ (congrArg (paritySign ((bit (decide (0 ∈ crossingGen a.2)) +
      bit (decide (0 ∈ crossingGen b.2))) * bit (decide (1 ∈ crossingGen b.2))) • ·)
    (unitTriple_apply (toLinkMarking X.2 m) c hne _ _ _ _ _ _ _ _ _)).symm
  by_cases hb : γ (.inl c) = b
  · subst hb
    have hT := chainEquiv_apply m n h v (Function.update γ (.inl c) a)
    rw [chainState_update_crossing m n γ c a, crossingRowsSet] at hT
    erw [if_pos rfl, if_pos ⟨hW, hS 0, hS 1⟩, hT]
    rw [map_zsmul, smul_smul, passSign_mul_orderSign]
    unfold rowUnitSign wideUnitSign
    rw [koszulSign_setMem h10]
    erw [koszulSign_wide m n h γ c, koszulSign_markedRow m n h γ c 0,
      koszulSign_markedRow m n h γ c 1]
    rw [ite_paritySign, ite_paritySign, ite_paritySign]
    simp only [zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, ← paritySign_mul]
    congr 3
    have hp : ∀ g : Fin 2 ⊕ Fin 2, Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g =
        bit (decide ((0 : Fin 2) ∈ crossingGen g)) +
          bit (decide ((1 : Fin 2) ∈ crossingGen g)) := by decide
    have hh : ∀ s x : Bool, ((_root_.KhovanovRozansky.crossingHeight s x : ℤ) : ZMod 2) =
        bit x := by decide
    have h1 : (if (1 : Fin 2) ∈ crossingGen (crossingState m n γ c).2 then (1 : ZMod 2) else 0) =
        bit (decide ((1 : Fin 2) ∈ crossingGen (crossingState m n γ c).2)) := by
      simp [bit]
    simp only [genParity, genHeight, hp, hh, h1, true_and, show ((1 : Fin 2) = 0) = False by simp,
      false_and, if_false, add_zero]
    congr 1
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination (-((bit (decide (0 ∈ crossingGen a.2)) +
      bit (decide (0 ∈ crossingGen (crossingState m n γ c).2))) *
      bit (decide (1 ∈ crossingGen (crossingState m n γ c).2)))) * h2
  · rw [if_neg hb, map_zero, smul_zero]
    refine (Eq.trans (congrArg _ (if_neg ?_)) (smul_zero _)).symm
    rintro ⟨e, e0, e1⟩
    refine hb (Prod.ext (hW.symm.trans e) (crossingGen.injective (Finset.ext fun t => ?_)))
    fin_cases t
    · exact decide_eq_decide.1 ((hS 0).symm.trans e0)
    · exact decide_eq_decide.1 ((hS 1).symm.trans e1)

end Canon.Bridge.KhovanovRozansky
