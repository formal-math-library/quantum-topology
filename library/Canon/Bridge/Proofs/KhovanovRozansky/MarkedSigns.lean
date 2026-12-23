import Canon.Bridge.Proofs.KhovanovRozansky.MarkedChains
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedUnits

/-!
# The signs of exchanging basis elements in a marked diagram

Changing the basis element of one factor changes the sign of a choice by the parities of the
factors before it in the code and after it in the translated code, so that the sign of the factor
counted from the left becomes that of the row counted from the right.

## Main results

* `Canon.Bridge.KhovanovRozansky.passSign_mul_orderSign`: the change of the sign of a choice.
* `Canon.Bridge.KhovanovRozansky.koszulSign_markedRow`,
  `Canon.Bridge.KhovanovRozansky.koszulSign_markedArcRow`,
  `Canon.Bridge.KhovanovRozansky.koszulSign_wide`: the signs of the translated code.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking crossingHeight)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight)
open Canon.LinkHomology.KhovanovRozansky (koszulSign)
open MatrixFactorization (paritySign)

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- The signs of two parities multiply. -/
theorem paritySign_mul (p q : ZMod 2) : paritySign (p + q) = paritySign p * paritySign q := by
  fin_cases p <;> fin_cases q <;> decide

/-- The sign of an integer is that of its parity. -/
theorem negOnePow_eq_paritySign (a : ℤ) : (a.negOnePow : ℤ) = paritySign (a : ZMod 2) := by
  rcases Int.even_or_odd a with h | h
  · rw [Int.negOnePow_even a h]
    obtain ⟨k, rfl⟩ := h
    rw [Int.cast_add, CharTwo.add_self_eq_zero]
    rfl
  · rw [Int.negOnePow_odd a h]
    obtain ⟨k, rfl⟩ := h
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul,
      zero_add, Int.cast_one]
    rfl

/-- The sign of a row is that of the parity of the rows after it. -/
theorem koszulSign_eq_paritySign {R : Type*} [CommRing R] {N : ℕ} (S : Finset (Fin N))
    (r : Fin N) :
    (koszulSign S r : R) =
      (paritySign (∑ q, if r < q ∧ q ∈ S then (1 : ZMod 2) else 0) : R) := by
  rw [Finset.sum_boole, show (Finset.univ.filter fun q => r < q ∧ q ∈ S) =
    S.filter fun q => r < q by ext; simp [and_comm], koszulSign]
  generalize (S.filter fun q => r < q).card = k
  induction k with
  | zero => simp [paritySign]
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, MatrixFactorization.paritySign_add_one]
    simp

theorem translatedPlace_injective : Function.Injective (translatedPlace m) := by
  have ha := fun a => (arcEquiv m a).isLt
  have hc : ∀ c : X.1.Crossing, c.val < X.1.numCrossings := fun c => c.isLt
  rintro (c | a | q) (c' | a' | q') e <;> simp only [translatedPlace] at e
  · exact congrArg Sum.inl (Fin.ext e)
  · have := hc c; omega
  · have := hc c; omega
  · have := hc c'; omega
  · exact congrArg (Sum.inr ∘ Sum.inl) ((arcEquiv m).injective (Fin.ext (by omega)))
  · have := ha a; omega
  · have := hc c'; omega
  · have := ha a'; omega
  · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

theorem translatedPlace_lt_crossing {c c' : X.1.Crossing} :
    translatedPlace m (.inl c) < translatedPlace m (.inl c') ↔ c.val < c'.val :=
  Iff.rfl

theorem translatedPlace_lt_arc {a a' : Fin m.linkArcs.length} :
    translatedPlace m (.inr (.inl a)) < translatedPlace m (.inr (.inl a')) ↔
      (arcEquiv m a).val < (arcEquiv m a').val :=
  Nat.add_lt_add_iff_left

theorem translatedPlace_crossing_lt_arc (c : X.1.Crossing) (a : Fin m.linkArcs.length) :
    translatedPlace m (.inl c) < translatedPlace m (.inr (.inl a)) :=
  Nat.lt_add_right _ c.isLt

/-- The sum over the factors before one in the code. -/
def beforeSum (q : m.Position → ZMod 2) (r : m.Position) : ZMod 2 :=
  ∑ s, if m.positionEquiv s < m.positionEquiv r then q s else 0

/-- The sum over the factors after one in the translated code. -/
def afterSum (q : m.Position → ZMod 2) (r : m.Position) : ZMod 2 :=
  ∑ s, if translatedPlace m r < translatedPlace m s then q s else 0

theorem pairSum_update (q : m.Position → ZMod 2) (r : m.Position) (x : ZMod 2) :
    pairSum m (Function.update q r x) =
      pairSum m q + (q r + x) * (beforeSum m q r + afterSum m q r) := by
  classical
  let d := q r + x
  let e : m.Position → ZMod 2 := fun s => if s = r then d else 0
  let K : m.Position → m.Position → ZMod 2 := fun s t =>
    if m.positionEquiv s < m.positionEquiv t ∧ translatedPlace m s < translatedPlace m t then 1
    else 0
  have hu : Function.update q r x = fun s => q s + e s := by
    funext s
    by_cases h : s = r
    · subst h
      simp only [Function.update_self, e, d, if_true]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · simp [e, h]
  have hK : ∀ q, pairSum m q = ∑ s, ∑ t, K s t * (q s * q t) := by
    intro q
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp [K]
  have hrr : K r r = 0 := by simp [K]
  have hsum : ∀ t, K r t + K t r =
      (if m.positionEquiv t < m.positionEquiv r then 1 else 0) +
        (if translatedPlace m r < translatedPlace m t then 1 else 0) := by
    intro t
    by_cases ht : t = r
    · subst ht; simp [K]
    have h₁ : m.positionEquiv t ≠ m.positionEquiv r := fun e => ht (m.positionEquiv.injective e)
    have h₂ : translatedPlace m t ≠ translatedPlace m r :=
      fun e => ht (translatedPlace_injective m e)
    rcases lt_or_gt_of_ne h₁ with a | a <;> rcases lt_or_gt_of_ne h₂ with b | b <;>
      simp [K, a, b, a.not_gt, b.not_gt]; decide
  have ha : d * (beforeSum m q r + afterSum m q r) = ∑ t, d * ((K r t + K t r) * q t) := by
    rw [beforeSum, afterSum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hsum, add_mul, ite_mul, one_mul, zero_mul]
  rw [hu, hK, hK, ha]
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  simp only [e, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, hrr, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem beforeSum_update (q : m.Position → ZMod 2) (r : m.Position) (x : ZMod 2) :
    beforeSum m (Function.update q r x) r = beforeSum m q r := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s = r
  · subst h; simp
  · rw [Function.update_of_ne h]

theorem parities_update (γ : m.Index n) (r : m.Position) (a : FactorGen n (m.kind r)) :
    parities m n (Function.update γ r a) =
      Function.update (parities m n γ) r (genParity n (m.kind r) a) := by
  funext s
  by_cases h : s = r
  · subst h; simp [parities]
  · simp [parities, h]

theorem heights_update (γ : m.Index n) (r : m.Position) (a : FactorGen n (m.kind r)) :
    heights m n (Function.update γ r a) =
      Function.update (heights m n γ) r ((genHeight n (m.kind r) a : ℤ) : ZMod 2) := by
  funext s
  by_cases h : s = r
  · subst h; simp [heights]
  · simp [heights, h]

theorem passSign_eq (r : m.Position) (γ : m.Index n) (p : ZMod 2) (h : ℤ) :
    m.passSign n r γ p h = paritySign
      (p * beforeSum m (parities m n γ) r + (h : ZMod 2) * beforeSum m (heights m n γ) r) := by
  rw [_root_.KhovanovRozansky.LinkMarking.passSign, negOnePow_eq_paritySign, ← paritySign_mul]
  simp only [Int.cast_mul, Int.cast_sum, beforeSum, parities, heights, apply_ite (Int.cast : ℤ → ZMod 2),
    Int.cast_zero]

/-- Changing one basis element, the sign from the left becomes the sign from the right. -/
theorem passSign_mul_orderSign (r : m.Position) (γ : m.Index n) (a : FactorGen n (m.kind r)) :
    orderSign m n γ * m.passSign n r γ (genParity n (m.kind r) a + genParity n (m.kind r) (γ r))
        (genHeight n (m.kind r) (γ r) - genHeight n (m.kind r) a) =
      paritySign ((genParity n (m.kind r) a + genParity n (m.kind r) (γ r)) *
          afterSum m (parities m n γ) r +
        ((genHeight n (m.kind r) (γ r) : ZMod 2) + (genHeight n (m.kind r) a : ZMod 2)) *
          afterSum m (heights m n γ) r) * orderSign m n (Function.update γ r a) := by
  simp only [passSign_eq, orderSign, ← paritySign_mul, parities_update, heights_update,
    pairSum_update, Int.cast_sub, CharTwo.sub_eq_add]
  refine congrArg _ ?_
  generalize beforeSum m (parities m n γ) r = B
  generalize beforeSum m (heights m n γ) r = B'
  generalize afterSum m (parities m n γ) r = A
  generalize afterSum m (heights m n γ) r = A'
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [parities, heights]
  linear_combination (-(genParity n (m.kind r) a + genParity n (m.kind r) (γ r)) * A
    - ((genHeight n (m.kind r) (γ r) : ZMod 2) + (genHeight n (m.kind r) a : ZMod 2)) * A') * h2

/-- The rows, split by crossings and arcs. -/
theorem sum_markedRows {A : Type*} [AddCommMonoid A]
    (F : Fin (toLinkMarking X.2 m).numRows → A) :
    ∑ q, F q = (∑ c, (F (markedRow m c 0) + F (markedRow m c 1))) + ∑ a, F (markedArcRow m a) := by
  refine (Fin.sum_univ_add F).trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => Fin.sum_univ_two _
  · exact ((arcEquiv m).sum_comp fun j => F (Fin.natAdd _ j)).symm

/-- The factors, split by kind, when every component without crossings is marked. -/
theorem sum_positions (h : AllLoopsMarked m) {A : Type*} [AddCommMonoid A] (F : m.Position → A) :
    ∑ s, F s = (∑ c, F (.inl c)) + ∑ a, F (.inr (.inl a)) := by
  have := isEmpty_marklessLoops h
  simp [Fintype.sum_sum_type]

theorem markedRow_lt_markedRow {c c' : X.1.Crossing} {t t' : Fin 2} :
    markedRow m c t < markedRow m c' t' ↔ c.val < c'.val ∨ c.val = c'.val ∧ t < t' := by
  have ht := t.isLt
  have ht' := t'.isLt
  show (finProdFinEquiv (c, t)).val < (finProdFinEquiv (c', t')).val ↔ _
  simp only [finProdFinEquiv_apply_val, Fin.lt_def]
  omega

theorem markedRow_lt_markedArcRow (c : X.1.Crossing) (t : Fin 2) (a : Fin m.linkArcs.length) :
    markedRow m c t < markedArcRow m a := by
  simp only [markedRow, markedArcRow, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  have := (finProdFinEquiv (c, t)).isLt
  omega

theorem markedArcRow_lt_markedArcRow {a a' : Fin m.linkArcs.length} :
    markedArcRow m a < markedArcRow m a' ↔ (arcEquiv m a).val < (arcEquiv m a').val := by
  simp only [markedArcRow, Fin.lt_def, Fin.val_natAdd]
  omega

theorem crossing_parity_eq : ∀ g : Fin 2 ⊕ Fin 2,
    Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g =
      (if (0 : Fin 2) ∈ crossingGen g then 1 else 0) +
        (if (1 : Fin 2) ∈ crossingGen g then 1 else 0) := by
  decide

theorem parities_arc (γ : m.Index n) (a : Fin m.linkArcs.length) :
    parities m n γ (.inr (.inl a)) = if arcState m n γ a = 1 then 1 else 0 :=
  (show ∀ g : Fin 2, ((g : ℕ) : ZMod 2) = if g = 1 then 1 else 0 by decide) (arcState m n γ a)

theorem heights_crossing (γ : m.Index n) (c : X.1.Crossing) :
    heights m n γ (.inl c) = if (crossingState m n γ c).1 = true then 1 else 0 :=
  (show ∀ s b : Bool, ((crossingHeight s b : ℤ) : ZMod 2) = if b = true then 1 else 0 by decide)
    _ (crossingState m n γ c).1

/-- The sign of the row of an arc. -/
theorem koszulSign_markedArcRow (h : AllLoopsMarked m) (γ : m.Index n)
    (a : Fin m.linkArcs.length) :
    (koszulSign (chainState m n γ).2 (markedArcRow m a) : (toLinkMarking X.2 m).Ring) =
      (paritySign (afterSum m (parities m n γ) (.inr (.inl a))) :
        (toLinkMarking X.2 m).Ring) := by
  rw [koszulSign_eq_paritySign, sum_markedRows, afterSum, sum_positions m h]
  refine congrArg (fun x => ((paritySign x : ℤ) : (toLinkMarking X.2 m).Ring)) ?_
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b _ => ?_)
  · refine (Finset.sum_eq_zero fun c _ => ?_).trans (Finset.sum_eq_zero fun c _ => ?_).symm
    · simp [(markedRow_lt_markedArcRow m c _ a).not_gt]
    · exact if_neg (translatedPlace_crossing_lt_arc m c a).not_gt
  · rw [parities_arc]
    simp only [markedArcRow_lt_markedArcRow, markedArcRow_mem_chainState, ite_and]
    exact if_congr (translatedPlace_lt_arc m).symm rfl rfl

/-- The sign of a row of a crossing. -/
theorem koszulSign_markedRow (h : AllLoopsMarked m) (γ : m.Index n) (c : X.1.Crossing)
    (t : Fin 2) :
    (koszulSign (chainState m n γ).2 (markedRow m c t) : (toLinkMarking X.2 m).Ring) =
      (paritySign (afterSum m (parities m n γ) (.inl c) +
        if t = 0 ∧ 1 ∈ crossingGen (crossingState m n γ c).2 then 1 else 0) :
        (toLinkMarking X.2 m).Ring) := by
  classical
  rw [koszulSign_eq_paritySign, sum_markedRows, afterSum, sum_positions m h]
  refine congrArg (fun x => ((paritySign x : ℤ) : (toLinkMarking X.2 m).Ring)) ?_
  rw [add_right_comm]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b _ => ?_)
  · have e : ∀ c' : X.1.Crossing,
        ((if markedRow m c t < markedRow m c' 0 ∧ markedRow m c' 0 ∈ (chainState m n γ).2
          then (1 : ZMod 2) else 0) +
        if markedRow m c t < markedRow m c' 1 ∧ markedRow m c' 1 ∈ (chainState m n γ).2
          then 1 else 0) =
        (if translatedPlace m (.inl c) < translatedPlace m (.inl c') then
          parities m n γ (.inl c') else 0) +
        if c' = c then (if t = 0 ∧ 1 ∈ crossingGen (crossingState m n γ c).2 then 1 else 0)
        else 0 := by
      intro c'
      simp only [markedRow_lt_markedRow, markedRow_mem_chainState]
      rcases lt_trichotomy c.val c'.val with l | l | l
      · have hne : c' ≠ c := fun e => l.ne' (congrArg Fin.val e)
        rw [if_neg hne, add_zero, if_pos ((translatedPlace_lt_crossing m).2 l), show parities m n γ (.inl c') =
          Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) (crossingState m n γ c').2 from rfl,
          crossing_parity_eq]
        simp [l]
      · obtain rfl : c = c' := Fin.ext l
        fin_cases t <;> simp
      · have hne : c' ≠ c := fun e => l.ne (congrArg Fin.val e)
        rw [if_neg hne, if_neg fun e => l.not_gt ((translatedPlace_lt_crossing m).1 e)]
        simp [l.not_gt, l.ne']
    rw [Finset.sum_congr rfl fun c' _ => e c', Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ c)]
  · have hlt := translatedPlace_crossing_lt_arc m c b
    rw [parities_arc, if_pos hlt]
    simp [markedRow_lt_markedArcRow, markedArcRow_mem_chainState]

/-- The sign of making a crossing wide. -/
theorem koszulSign_wide (h : AllLoopsMarked m) (γ : m.Index n) (c : X.1.Crossing) :
    (koszulSign (chainState m n γ).1 c : (toLinkMarking X.2 m).Ring) =
      (paritySign (afterSum m (heights m n γ) (.inl c)) : (toLinkMarking X.2 m).Ring) := by
  rw [koszulSign_eq_paritySign, afterSum, sum_positions m h]
  refine congrArg (fun x => ((paritySign x : ℤ) : (toLinkMarking X.2 m).Ring)) ?_
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m.linkArcs.length)))
    (fun a _ => by simp [heights, genHeight]), add_zero]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [heights_crossing]
  simp only [mem_chainState_fst, ite_and, Fin.lt_def]
  exact if_congr (translatedPlace_lt_crossing m).symm rfl rfl

end Canon.Bridge.KhovanovRozansky
