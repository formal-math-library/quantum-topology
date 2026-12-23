import Canon.Bridge.Proofs.KhovanovRozansky.MarkedSigns
import Canon.Lemmas.KhovanovRozansky.DifferentialEntries
import Canon.Lemmas.KhovanovRozansky.ReplaceGen

/-!
# The algebra of exchanges of basis elements

Exchanges in one factor compose as matrix units; exchanges in two factors commute up to the sign
of their parities and cohomological degrees; the differential of the factorizations is their
combination with the matrices of the factors.

## Main results

* `Canon.Bridge.KhovanovRozansky.replaceGen_replaceGen_self`,
  `Canon.Bridge.KhovanovRozansky.replaceGen_replaceGen_comm`: the relations of exchanges.
* `Canon.Bridge.KhovanovRozansky.factorDifferential_eq_sum_replaceGen`: the differential.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight genFinset)
open MatrixFactorization (paritySign)

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- The sign of an exchange from one basis element to another in the factor `r`. -/
def exchangeSign (r : m.Position) (a b : FactorGen n (m.kind r)) (γ : m.Index n) : ZMod 2 :=
  (genParity n (m.kind r) a + genParity n (m.kind r) b) * beforeSum m (parities m n γ) r +
    ((genHeight n (m.kind r) a : ZMod 2) + (genHeight n (m.kind r) b : ZMod 2)) *
      beforeSum m (heights m n γ) r

open Classical in
/-- The coefficient of a choice in an exchanged chain. -/
theorem replaceGen_apply' (r : m.Position) (a b : FactorGen n (m.kind r)) (v : m.Chain n)
    (γ : m.Index n) :
    m.replaceGen n r a b v γ = if γ r = b then
      paritySign (exchangeSign m n r a b γ) • v (Function.update γ r a) else 0 := by
  rw [_root_.KhovanovRozansky.LinkMarking.replaceGen_apply, passSign_eq, Int.cast_sub,
    CharTwo.sub_eq_add, exchangeSign, add_comm (genHeight n (m.kind r) b : ZMod 2)]

theorem beforeSum_update_other (q : m.Position → ZMod 2) {r c : m.Position} (x : ZMod 2) :
    beforeSum m (open Classical in Function.update q r x) c =
      beforeSum m q c + if m.positionEquiv r < m.positionEquiv c then q r + x else 0 := by
  classical
  rw [beforeSum, beforeSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase (f := fun s => if m.positionEquiv s < m.positionEquiv c then q s else 0)
      _ (Finset.mem_univ r),
    Finset.sum_congr (g := fun s => if m.positionEquiv s < m.positionEquiv c then q s else 0) rfl
      fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)],
    Function.update_self]
  split_ifs
  · have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination (-(q r)) * h2
  · ring

open Classical in
theorem exchangeSign_update_other {r c : m.Position} (γ : m.Index n) (x : FactorGen n (m.kind r))
    (a b : FactorGen n (m.kind c)) :
    exchangeSign m n c a b (Function.update γ r x) =
      exchangeSign m n c a b γ + if m.positionEquiv r < m.positionEquiv c then
        (genParity n (m.kind c) a + genParity n (m.kind c) b) *
            (genParity n (m.kind r) x + genParity n (m.kind r) (γ r)) +
          ((genHeight n (m.kind c) a : ZMod 2) + (genHeight n (m.kind c) b : ZMod 2)) *
            ((genHeight n (m.kind r) x : ZMod 2) + (genHeight n (m.kind r) (γ r) : ZMod 2))
      else 0 := by
  rw [exchangeSign, exchangeSign, parities_update, heights_update, beforeSum_update_other,
    beforeSum_update_other]
  simp only [parities, heights]
  split_ifs <;> ring

open Classical in
/-- Exchanges in one factor compose as matrix units. -/
theorem replaceGen_replaceGen_self (r : m.Position) (a b b' d : FactorGen n (m.kind r))
    (v : m.Chain n) :
    m.replaceGen n r b' d (m.replaceGen n r a b v) =
      if b' = b then m.replaceGen n r a d v else 0 := by
  ext1 γ
  rw [replaceGen_apply', replaceGen_apply']
  by_cases hγ : γ r = d
  · rw [if_pos hγ]
    by_cases hb : b' = b
    · rw [if_pos hb, Function.update_self, if_pos hb, Function.update_idem, replaceGen_apply',
        if_pos hγ, smul_smul, ← paritySign_mul]
      subst hb
      congr 2
      simp only [exchangeSign, parities_update, heights_update, beforeSum_update]
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination (genParity n (m.kind r) b' * beforeSum m (parities m n γ) r +
        (genHeight n (m.kind r) b' : ZMod 2) * beforeSum m (heights m n γ) r) * h2
    · rw [if_neg hb, Function.update_self, if_neg hb, smul_zero, Finsupp.zero_apply]
  · rw [if_neg hγ]
    split_ifs with hb
    · rw [replaceGen_apply', if_neg hγ]
    · rfl

open Classical in
/-- Exchanges in two factors commute up to sign. -/
theorem replaceGen_replaceGen_comm {r c : m.Position} (hrc : r ≠ c)
    (a b : FactorGen n (m.kind r)) (a' b' : FactorGen n (m.kind c)) (v : m.Chain n) :
    m.replaceGen n r a b (m.replaceGen n c a' b' v) =
      paritySign ((genParity n (m.kind r) a + genParity n (m.kind r) b) *
          (genParity n (m.kind c) a' + genParity n (m.kind c) b') +
        ((genHeight n (m.kind r) a : ZMod 2) + (genHeight n (m.kind r) b : ZMod 2)) *
          ((genHeight n (m.kind c) a' : ZMod 2) + (genHeight n (m.kind c) b' : ZMod 2))) •
        m.replaceGen n c a' b' (m.replaceGen n r a b v) := by
  ext1 γ
  simp only [Finsupp.smul_apply, replaceGen_apply', Function.update_of_ne hrc,
    Function.update_of_ne hrc.symm]
  by_cases h₁ : γ r = b <;> by_cases h₂ : γ c = b'
  · subst h₁ h₂
    simp only [if_true]
    rw [smul_smul, smul_smul, smul_smul, ← paritySign_mul, ← paritySign_mul, ← paritySign_mul,
      Function.update_comm hrc, exchangeSign_update_other, exchangeSign_update_other]
    congr 2
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hne : m.positionEquiv r ≠ m.positionEquiv c := fun e => hrc (m.positionEquiv.injective e)
    let K : ZMod 2 := (genParity n (m.kind r) a + genParity n (m.kind r) (γ r)) *
          (genParity n (m.kind c) a' + genParity n (m.kind c) (γ c)) +
        ((genHeight n (m.kind r) a : ZMod 2) + (genHeight n (m.kind r) (γ r) : ZMod 2)) *
          ((genHeight n (m.kind c) a' : ZMod 2) + (genHeight n (m.kind c) (γ c) : ZMod 2))
    rcases lt_or_gt_of_ne hne with e | e
    · rw [if_pos e, if_neg e.not_gt]
      ring
    · rw [if_neg e.not_gt, if_pos e]
      linear_combination -K * h2
  all_goals simp [h₁, h₂]

/-- An entry of the matrix of a factorization changes the parity and keeps the degree. -/
theorem dEntry_ne_zero : ∀ (r : m.Position) (b a : FactorGen n (m.kind r)), m.dEntry n r b a ≠ 0 →
    genParity n (m.kind r) a + genParity n (m.kind r) b = 1 ∧
      (genHeight n (m.kind r) a : ZMod 2) + (genHeight n (m.kind r) b : ZMod 2) = 0
  | .inl c, b, a, h => by
    obtain ⟨bb, zb⟩ := b
    obtain ⟨ba, za⟩ := a
    by_cases e : bb = ba
    · subst e
      refine ⟨?_, CharTwo.add_self_eq_zero _⟩
      have hne : _root_.KhovanovRozansky.resolutionBlocks n bb _ _ _ _ zb za ≠ 0 := fun e0 =>
        h (show (if _ then _ else _) = _ from (if_pos rfl).trans e0)
      rcases za with x | x <;> rcases zb with y | y
      · cases bb <;> exact absurd rfl hne
      · show (0 : ZMod 2) + 1 = 1
        rfl
      · show (1 : ZMod 2) + 0 = 1
        rfl
      · cases bb <;> exact absurd rfl hne
    · exact absurd (show (if _ then _ else _) = (0 : MvPolynomial m.MarkVar ℚ) from if_neg e) h
  | .inr (.inl a'), b, a, h => by
    refine ⟨?_, by simp [genHeight]⟩
    obtain ⟨b, hb⟩ : ∃ y : Fin 2, y = b := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ y : Fin 2, y = a := ⟨_, rfl⟩
    subst hb ha
    show ((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2) = 1
    rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl <;>
      rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) b with rfl | rfl <;>
        first
          | decide
          | exact absurd rfl h
  | .inr (.inr _), _, _, h => absurd rfl h

open Classical in
/-- The differential of the factorizations as a combination of exchanges. -/
theorem factorDifferential_eq_sum_replaceGen (v : m.Chain n) :
    m.factorDifferential n v = ∑ r, ∑ a ∈ genFinset n (m.kind r), ∑ b ∈ genFinset n (m.kind r),
      m.dEntry n r b a • m.replaceGen n r a b v := by
  ext1 γ
  rw [m.factorDifferential_apply n v γ, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.finsetSum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (γ r)]
  · rw [Finsupp.smul_apply, replaceGen_apply', if_pos rfl]
    by_cases h0 : m.dEntry n r (γ r) a = 0
    · simp [h0]
    · obtain ⟨hp, hh⟩ := dEntry_ne_zero m n r _ _ h0
      rw [exchangeSign, hp, hh, one_mul, zero_mul, add_zero, smul_eq_mul, mul_smul_comm]
      rfl
  · intro b _ hb
    rw [Finsupp.smul_apply, replaceGen_apply', if_neg (Ne.symm hb), smul_zero]
  · exact fun h => absurd (_root_.KhovanovRozansky.LinkMarking.mem_genFinset n _) h

end Canon.Bridge.KhovanovRozansky
