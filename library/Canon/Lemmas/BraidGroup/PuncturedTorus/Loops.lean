/-
Values of the monodromy homomorphism on the standard loops of the torus, closed or punctured.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Configuration
import Canon.Lemmas.BraidGroup.PuncturedTorus.Generators

/-!
# Values on the standard loops

`MoveRel.braidHom` sends the exchange of two neighbouring points to the inverse of their move, the
horizontal translation of the last point to the inverse of its crossing of the bottom, and the
vertical translation to `D⁻¹ P`, with `D` the product of the inverse moves in ascending order.
Consequently three families of elements with the relations `GenRel` define a homomorphism out of
the braid group of the punctured torus (`GenRel.exists_braidHom`).
-/

open Filter Topology unitInterval Garside.Perm EllipticBraidRelations Finset

namespace PuncturedTorusBraid

variable {m : ℕ}

/-- Keys in increasing order have the identity as their rank. -/
theorem rank_of_strictMono {n : ℕ} {α : Type*} [LinearOrder α] {κ : Fin n → α}
    (h : StrictMono κ) : rank κ = 1 := by
  rw [rank, show Tuple.sort κ = 1 from (Tuple.sort_eq_refl_iff_monotone).2 h.monotone, inv_one]

/-- Keys that are in increasing order after a renumbering have the inverse renumbering as their
rank. -/
theorem rank_of_strictMono_comp {n : ℕ} {α : Type*} [LinearOrder α] {κ : Fin n → α}
    {τ : Equiv.Perm (Fin n)} (h : StrictMono (κ ∘ τ)) : rank κ = τ⁻¹ := by
  have hκ : Function.Injective κ := fun a b e => by
    have := h.injective (a₁ := τ.symm a) (a₂ := τ.symm b) (by simpa using e)
    exact τ.symm.injective this
  have := rank_comp hκ τ
  rw [rank_of_strictMono h] at this
  exact eq_inv_of_mul_eq_one_left this.symm

/-- The position of the points of the base configuration on the diagonal. -/
noncomputable def basePos (m : ℕ) (j : ℕ) : ℝ :=
  (2 * j + 2) * EllipticBraid.step (m + 1)

/-- The base positions increase. -/
theorem basePos_lt {i j : ℕ} (h : i < j) : basePos m i < basePos m j := by
  have hs := EllipticBraid.step_pos (m + 1)
  have : (i : ℝ) < j := by exact_mod_cast h
  unfold basePos; nlinarith

/-- The base positions lie strictly inside the square. -/
theorem basePos_mem {j : ℕ} (h : j ≤ m) : 0 < basePos m j ∧ basePos m j < 1 := by
  have hs := EllipticBraid.step_pos (m + 1)
  have he := EllipticBraid.step_mul (m + 1)
  have : (j : ℝ) ≤ m := by exact_mod_cast h
  push_cast at he
  unfold basePos; constructor <;> nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- The coordinates of the base points. -/
theorem basePoints_eq (j : Fin (m + 1)) :
    EllipticBraid.basePoints (m + 1) j = (1 - basePos m j, basePos m j) :=
  rfl

/-- The fractional part of a number shifted down by one. -/
theorem fract_sub_one' (r : ℝ) (h : 0 ≤ r ∧ r < 1) : Int.fract (r - 1) = r := by
  rw [Int.fract_sub_one, Int.fract_eq_self.2 h]

namespace MoveRel

variable {G : Type*} [Group G] {hole : Prop} {T : Fin m → G} {P : G} {H : Fin (m + 1) → G}
  (hM : MoveRel hole T P H)
include hM

/-- The product of moves of a motion without crossings. -/
theorem motion_eq_permBraid {a b : Fin (m + 1) → ℝ × ℝ} (hb1 : ∀ i, 0 ≤ (b i).1)
    (hb2 : ∀ i, 0 ≤ (b i).2) :
    hM.motion a b = permBraid T (rank (fun i => toLex (a i)) * (rank (nearKey b))⁻¹) := by
  have h1 : crossedLeft b = ∅ := Finset.filter_eq_empty_iff.2 fun i _ => not_lt.2 (hb1 i)
  have h2 : crossedBottom b = ∅ := Finset.filter_eq_empty_iff.2 fun i _ => not_lt.2 (hb2 i)
  simp [motion, moveWord, h1, h2]

/-- The value on the horizontal translation of the last point. -/
theorem braidHom_horizontalLoop :
    hM.braidHom (EllipticBraid.horizontalLoop hole (Fin.last m)) = (H (Fin.last m))⁻¹ := by
  classical
  obtain ⟨hT0, hT1⟩ := basePos_mem (m := m) le_rfl
  let h : I → G := fun t => if (t : ℝ) ≤ basePos m m then 1 else H (Fin.last m)
  have hval : (h 1)⁻¹ * h 0 = (H (Fin.last m))⁻¹ := by
    simp only [h, Set.Icc.coe_one, Set.Icc.coe_zero]
    rw [if_neg (not_le.2 hT1), if_pos hT0.le, mul_one]
  rw [EllipticBraid.horizontalLoop, hM.braidHom_loopOfFamily _ _ _ _ _ _ h ?_, hval]
  intro t
  let r : ℝ := Int.fract (basePos m m - (t : ℝ))
  have hmem : ∀ j : Fin (m + 1), 0 < basePos m j ∧ basePos m j < 1 := fun j =>
    basePos_mem (by omega)
  have hy : ∀ u : I, ∀ j : Fin (m + 1),
      ((EllipticBraid.translatePoints (Fin.last m) (1, 0) u j).2,
        -(EllipticBraid.translatePoints (Fin.last m) (1, 0) u j).1) =
      (basePos m j, basePos m j - 1 - if j = Fin.last m then (u : ℝ) else 0) := by
    intro u j
    unfold EllipticBraid.translatePoints
    split_ifs <;> simp [basePoints_eq]
    ring
  have hwrap : ∀ j : Fin (m + 1), wrap (fun i =>
      ((EllipticBraid.translatePoints (Fin.last m) (1, 0) t i).2,
      -(EllipticBraid.translatePoints (Fin.last m) (1, 0) t i).1)) j =
      (basePos m j, if j = Fin.last m then r else basePos m j) := by
    intro j
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hy t j)
    simp only at e1 e2
    simp only [wrap, e1, e2]
    refine Prod.ext (Int.fract_eq_self.2 ⟨(hmem j).1.le, (hmem j).2⟩) ?_
    split_ifs with hj
    · simp only [r, hj, Fin.val_last]
      rw [show basePos m m - 1 - (t : ℝ) = basePos m m - (t : ℝ) - 1 by ring, Int.fract_sub_one]
    · simp only [sub_zero]
      exact fract_sub_one' _ ⟨(hmem j).1.le, (hmem j).2⟩
  have hb : ∀ s : I, (fun i => wrap (fun i =>
        ((EllipticBraid.translatePoints (Fin.last m) (1, 0) t i).2,
        -(EllipticBraid.translatePoints (Fin.last m) (1, 0) t i).1)) i +
        (((EllipticBraid.translatePoints (Fin.last m) (1, 0) s i).2,
          -(EllipticBraid.translatePoints (Fin.last m) (1, 0) s i).1) -
        ((EllipticBraid.translatePoints (Fin.last m) (1, 0) t i).2,
          -(EllipticBraid.translatePoints (Fin.last m) (1, 0) t i).1))) =
      fun j : Fin (m + 1) =>
        (basePos m j, if j = Fin.last m then r - ((s : ℝ) - t) else basePos m j) := by
    intro s
    funext j
    rw [hwrap, hy, hy]
    split_ifs with hj <;> refine Prod.ext ?_ ?_ <;> simp
    ring
  have hmotion : ∀ s : I, hM.motion (wrap fun i =>
        ((EllipticBraid.translatePoints (Fin.last m) (1, 0) t i).2,
        -(EllipticBraid.translatePoints (Fin.last m) (1, 0) t i).1))
      (fun j : Fin (m + 1) =>
        (basePos m j, if j = Fin.last m then r - ((s : ℝ) - t) else basePos m j)) =
      if r - ((s : ℝ) - t) < 0 then H (Fin.last m) else 1 := by
    intro s
    have hA : rank (fun i => toLex (wrap (fun i =>
        ((EllipticBraid.translatePoints (Fin.last m) (1, 0) t i).2,
        -(EllipticBraid.translatePoints (Fin.last m) (1, 0) t i).1)) i)) = 1 := by
      refine rank_of_strictMono fun i j hij => ?_
      simp only [hwrap]
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (basePos_lt hij))
    have hB : rank (nearKey fun j : Fin (m + 1) =>
        (basePos m j, if j = Fin.last m then r - ((s : ℝ) - t) else basePos m j)) = 1 :=
      rank_of_strictMono fun i j hij => Prod.Lex.toLex_lt_toLex.2 (Or.inl (basePos_lt hij))
    have hL : crossedLeft (fun j : Fin (m + 1) =>
        (basePos m j, if j = Fin.last m then r - ((s : ℝ) - t) else basePos m j)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ => not_lt.2 (hmem i).1.le
    have hJ : crossedBottom (fun j : Fin (m + 1) =>
        (basePos m j, if j = Fin.last m then r - ((s : ℝ) - t) else basePos m j)) =
        if r - ((s : ℝ) - t) < 0 then {Fin.last m} else ∅ := by
      ext i
      by_cases hi : i = Fin.last m
      · subst hi
        split_ifs with h0 <;> simp [crossedBottom, h0]
      · have := (hmem i).1.le
        split_ifs <;> simp [crossedBottom, hi, not_lt.2 this]
    rw [motion, hA, hB, hL, hJ, inv_one, mul_one, moveWord, permBraid_one hM.braid]
    split_ifs with h0
    · simp
    · simp
  simp only [hb, hmotion]
  rcases lt_trichotomy (t : ℝ) (basePos m m) with ht | ht | ht
  · have hr : r = basePos m m - t :=
      Int.fract_eq_self.2 ⟨by linarith, by linarith [t.2.1]⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually_lt continuousAt_const ht]
      with s hs
    rw [if_neg (by rw [hr]; linarith), mul_one]
    simp only [h, if_pos hs.le, if_pos ht.le]
  · have hr : r = 0 := by simp only [r, ht, sub_self, Int.fract_zero]
    refine Eventually.of_forall fun s => ?_
    simp only [h, if_pos ht.le, hr, one_mul]
    by_cases hs : (s : ℝ) ≤ basePos m m
    · rw [if_pos hs, if_neg (by linarith)]
    · rw [if_neg hs, if_pos (by push Not at hs; linarith)]
  · have hr : r = basePos m m - t + 1 :=
      Int.fract_eq_iff.2 ⟨by linarith [t.2.2], by linarith, -1, by simp⟩
    filter_upwards [continuousAt_const.eventually_lt continuous_subtype_val.continuousAt ht]
      with s hs
    rw [if_neg (by rw [hr]; linarith [s.2.2]), mul_one]
    simp only [h, if_neg (not_le.2 hs), if_neg (not_le.2 ht)]

end MoveRel

/-- The second turned coordinate of the turning pair is positive before a quarter of the half
turn and negative after it. -/
theorem turn_snd_sign (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (t < 1 / 4 → 0 < (EllipticBraid.turn n t).2) ∧
      (1 / 4 < t → (EllipticBraid.turn n t).2 < 0) ∧
      (t = 1 / 4 → (EllipticBraid.turn n t).2 = 0 ∧ (EllipticBraid.turn n t).1 < 0) := by
  have hs := EllipticBraid.step_pos n
  have hπ := Real.pi_pos
  have hr : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key : Real.cos (Real.pi * t) - Real.sin (Real.pi * t) =
      Real.sqrt 2 * Real.cos (Real.pi * t + Real.pi / 4) := by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination (-(Real.cos (Real.pi * t)) / 2 + Real.sin (Real.pi * t) / 2) * hsq
  simp only [EllipticBraid.turn]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [key]
    exact mul_pos hs (mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩))
  · rw [key]
    exact mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hr
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)))
  · subst h
    rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
    constructor
    · ring
    · nlinarith

namespace MoveRel

variable {G : Type*} [Group G] {hole : Prop} {T : Fin m → G} {P : G} {H : Fin (m + 1) → G}
  (hM : MoveRel hole T P H)
include hM

/-- The value on the exchange of two neighbouring points. -/
theorem braidHom_exchange (i : Fin (m + 1 - 1)) :
    hM.braidHom (EllipticBraid.exchange hole i) = (T ⟨i, i.isLt⟩)⁻¹ := by
  classical
  set i' : Fin m := ⟨i, i.isLt⟩ with hi'
  have hin : (i : ℕ) + 1 < m + 1 := by omega
  let R : I → Equiv.Perm (Fin (m + 1)) := fun t => if (t : ℝ) ≤ 1 / 4 then 1 else adjSwap i'
  let h : I → G := fun t => permBraid T (R t)
  have hval : (h 1)⁻¹ * h 0 = (T i')⁻¹ := by
    simp only [h, R, Set.Icc.coe_one, Set.Icc.coe_zero]
    rw [if_neg (by norm_num), if_pos (by norm_num), permBraid_one hM.braid,
      permBraid_adjSwap hM.braid, mul_one]
  rw [EllipticBraid.exchange, hM.braidHom_loopOfFamily _ _ _ _ _ _ h ?_, hval]
  intro t
  have hmem : ∀ u : I, ∀ j, 0 < (EllipticBraid.exchangePoints (m + 1) i u j).1 ∧
      (EllipticBraid.exchangePoints (m + 1) i u j).1 < 1 ∧
      0 < (EllipticBraid.exchangePoints (m + 1) i u j).2 ∧
      (EllipticBraid.exchangePoints (m + 1) i u j).2 < 1 := fun u j => by
    obtain ⟨⟨a, b⟩, c, d⟩ := EllipticBraid.exchangePoints_mem (n := m + 1) hin u j
    exact ⟨a, b, c, d⟩
  have hwrap : wrap (fun j => ((EllipticBraid.exchangePoints (m + 1) i t j).2,
      -(EllipticBraid.exchangePoints (m + 1) i t j).1)) =
      fun j => ((EllipticBraid.exchangePoints (m + 1) i t j).2,
        1 - (EllipticBraid.exchangePoints (m + 1) i t j).1) := by
    funext j
    obtain ⟨a, b, c, d⟩ := hmem t j
    refine Prod.ext (Int.fract_eq_self.2 ⟨c.le, d⟩) ?_
    exact Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by push_cast; ring⟩
  have hb : ∀ s : I, (fun j => wrap (fun j => ((EllipticBraid.exchangePoints (m + 1) i t j).2,
        -(EllipticBraid.exchangePoints (m + 1) i t j).1)) j +
        (((EllipticBraid.exchangePoints (m + 1) i s j).2,
          -(EllipticBraid.exchangePoints (m + 1) i s j).1) -
        ((EllipticBraid.exchangePoints (m + 1) i t j).2,
          -(EllipticBraid.exchangePoints (m + 1) i t j).1))) =
      fun j => ((EllipticBraid.exchangePoints (m + 1) i s j).2,
        1 - (EllipticBraid.exchangePoints (m + 1) i s j).1) := by
    intro s
    rw [hwrap]
    funext j
    refine Prod.ext ?_ ?_ <;> simp
    ring
  have hrank : ∀ u : I, rank (fun j => toLex ((EllipticBraid.exchangePoints (m + 1) i u j).2,
      1 - (EllipticBraid.exchangePoints (m + 1) i u j).1)) = R u := by
    intro u
    set κ : Fin (m + 1) → ℝ ×ₗ ℝ := fun j =>
      toLex ((EllipticBraid.exchangePoints (m + 1) i u j).2,
        1 - (EllipticBraid.exchangePoints (m + 1) i u j).1) with hκ
    have hs := EllipticBraid.step_pos (m + 1)
    obtain ⟨-, hT2⟩ := EllipticBraid.abs_turn (m + 1) u
    rw [abs_le] at hT2
    obtain ⟨hsgn1, hsgn2, hsgn3⟩ := turn_snd_sign (m + 1) u.2.1 u.2.2
    have hA : κ i'.castSucc = toLex
        ((2 * (i : ℕ) + 3 : ℝ) * EllipticBraid.step (m + 1) - (EllipticBraid.turn (m + 1) u).2,
          (2 * (i : ℕ) + 3 : ℝ) * EllipticBraid.step (m + 1) +
            (EllipticBraid.turn (m + 1) u).1) := by
      simp only [hκ, EllipticBraid.exchangePoints, Fin.val_castSucc, hi', if_pos]
      congr 2; ring
    have hB : κ i'.succ = toLex
        ((2 * (i : ℕ) + 3 : ℝ) * EllipticBraid.step (m + 1) + (EllipticBraid.turn (m + 1) u).2,
          (2 * (i : ℕ) + 3 : ℝ) * EllipticBraid.step (m + 1) -
            (EllipticBraid.turn (m + 1) u).1) := by
      simp only [hκ, EllipticBraid.exchangePoints, Fin.val_succ, hi', if_neg (Nat.succ_ne_self _),
        if_pos]
      congr 2; ring
    have hO : ∀ j : Fin (m + 1), (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 →
        κ j = toLex (basePos m j, basePos m j) := by
      intro j h1 h2
      simp only [hκ, EllipticBraid.exchangePoints, if_neg h1, if_neg h2, basePoints_eq]
      congr 2; ring
    have hout : ∀ a b : Fin (m + 1), (a : ℕ) < b →
        ¬ ((a : ℕ) = i ∧ (b : ℕ) = (i : ℕ) + 1) → κ a < κ b := by
      intro a b hab hne
      by_cases ha1 : (a : ℕ) = i
      · have hb : (i : ℕ) + 2 ≤ b := by omega
        rw [show a = i'.castSucc from Fin.ext ha1, hA, hO b (by omega) (by omega)]
        have hb' : ((i : ℕ) : ℝ) + 2 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hb
        refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
        simp only [basePos]
        nlinarith
      by_cases ha2 : (a : ℕ) = (i : ℕ) + 1
      · have hb : (i : ℕ) + 2 ≤ b := by omega
        rw [show a = i'.succ from Fin.ext (by simp [ha2, hi']), hB, hO b (by omega) (by omega)]
        have hb' : ((i : ℕ) : ℝ) + 2 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hb
        refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
        simp only [basePos]
        nlinarith
      rw [hO a ha1 ha2]
      by_cases hb1 : (b : ℕ) = i
      · rw [show b = i'.castSucc from Fin.ext hb1, hA]
        have ha' : ((a : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (a : ℕ) + 1 ≤ i)
        refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
        simp only [basePos]
        nlinarith
      by_cases hb2 : (b : ℕ) = (i : ℕ) + 1
      · rw [show b = i'.succ from Fin.ext (by simp [hb2, hi']), hB]
        have ha' : ((a : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (a : ℕ) + 1 ≤ i)
        refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
        simp only [basePos]
        nlinarith
      rw [hO b hb1 hb2]
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (basePos_lt hab))
    simp only [R]
    split_ifs with hu
    · refine rank_of_strictMono fun a b hab => ?_
      by_cases hpair : (a : ℕ) = i ∧ (b : ℕ) = (i : ℕ) + 1
      · rw [show a = i'.castSucc from Fin.ext hpair.1,
          show b = i'.succ from Fin.ext (by simp [hpair.2, hi']), hA, hB]
        rcases hu.lt_or_eq with hu' | hu'
        · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by linarith [hsgn1 hu']))
        · obtain ⟨e1, e2⟩ := hsgn3 hu'
          exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by simp [e1], by linarith⟩)
      · exact hout a b hab hpair
    · rw [← adjSwap_inv i']
      refine rank_of_strictMono_comp fun a b hab => ?_
      by_cases hpair : a = i'.castSucc ∧ b = i'.succ
      · simp only [Function.comp_apply, hpair.1, hpair.2, adjSwap_castSucc, adjSwap_succ, hA, hB]
        exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by linarith [hsgn2 (not_le.1 hu)]))
      · refine hout _ _ (adjSwap_lt_adjSwap hab hpair) ?_
        rintro ⟨e1, e2⟩
        have ea : adjSwap i' a = i'.castSucc := Fin.ext e1
        have eb : adjSwap i' b = i'.succ := Fin.ext (e2.trans (Fin.val_succ i').symm)
        have ea' := congrArg (adjSwap i') ea
        have eb' := congrArg (adjSwap i') eb
        rw [adjSwap_adjSwap, adjSwap_castSucc] at ea'
        rw [adjSwap_adjSwap, adjSwap_succ] at eb'
        rw [ea', eb', Fin.lt_def] at hab
        simp at hab
  have hev : ∀ᶠ s : I in 𝓝 t, (1 / 4 < (t : ℝ) → 1 / 4 < (s : ℝ)) := by
    by_cases ht : 1 / 4 < (t : ℝ)
    · exact (continuousAt_const.eventually_lt continuous_subtype_val.continuousAt ht).mono
        fun s hs _ => hs
    · exact Eventually.of_forall fun s hs => absurd hs ht
  filter_upwards [hev] with s hs
  rw [hb, hwrap, hM.motion_eq_permBraid (fun j => (hmem s j).2.2.1.le)
    (fun j => by show (0 : ℝ) ≤ 1 - _; linarith [(hmem s j).2.1])]
  have hk : nearKey (fun j => ((EllipticBraid.exchangePoints (m + 1) i s j).2,
      1 - (EllipticBraid.exchangePoints (m + 1) i s j).1)) =
      fun j => toLex ((EllipticBraid.exchangePoints (m + 1) i s j).2,
        1 - (EllipticBraid.exchangePoints (m + 1) i s j).1) := by
    funext j
    rw [nearKey, Int.fract_eq_self.2 ⟨by linarith [(hmem s j).2.1], by linarith [(hmem s j).1]⟩]
  rw [hk, hrank, hrank]
  simp only [h, R]
  split_ifs with h1 h2 h2
  · simp [permBraid_one hM.braid]
  · exact absurd h1 (not_le.2 (hs (not_le.1 h2)))
  · simp [permBraid_one hM.braid]
  · simp [permBraid_one hM.braid]

end MoveRel

/-- The keys when the last point stands at `(r, T)`, with `T` its base position, and the others
at their base positions. -/
noncomputable def movedKey (m : ℕ) (r : ℝ) (j : Fin (m + 1)) : ℝ ×ₗ ℝ :=
  toLex (if j = Fin.last m then r else basePos m j, basePos m j)

/-- The number of base positions, other than the last, at most `r`. -/
noncomputable def numPassed (m : ℕ) (r : ℝ) : ℕ :=
  Finset.card (Finset.univ.filter fun j : Fin m => basePos m j ≤ r)

/-- The moved keys are distinct. -/
theorem movedKey_injective (r : ℝ) : Function.Injective (movedKey m r) := fun i j h => by
  have h2 := (Prod.ext_iff.1 (toLex_inj.1 h)).2
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · exact absurd h2 (basePos_lt hij).ne
  · exact Fin.ext hij
  · exact absurd h2 (basePos_lt hij).ne'

/-- The last point is after exactly the points that it has passed. -/
theorem movedKey_lt_last_iff (r : ℝ) (j : Fin m) :
    (movedKey m r j.castSucc < movedKey m r (Fin.last m) ↔ basePos m j ≤ r) ∧
      (movedKey m r (Fin.last m) < movedKey m r j.castSucc ↔ ¬ basePos m j ≤ r) := by
  have h : basePos m j < basePos m m := basePos_lt j.isLt
  constructor <;>
    simp only [movedKey, Fin.castSucc_ne_last, if_false, if_true, Prod.Lex.toLex_lt_toLex,
      Fin.val_castSucc, Fin.val_last, not_le]
  · constructor
    · rintro (h1 | ⟨h1, -⟩)
      · exact h1.le
      · exact h1.le
    · intro h1
      rcases h1.lt_or_eq with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h2, h⟩
  · constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact h1
      · exact absurd h2 (lt_asymm h)
    · exact Or.inl

/-- The place of the moved last point. -/
theorem rank_movedKey_last (r : ℝ) :
    (rank (movedKey m r) (Fin.last m) : ℕ) = numPassed m r := by
  rw [rank_val (movedKey_injective r)]
  refine (Finset.card_bij (fun j _ => Fin.castSucc j) ?_ ?_ ?_).symm
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (movedKey_lt_last_iff r j).1.2 hj
  · exact fun _ _ _ _ h => Fin.castSucc_injective _ h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    induction j using Fin.lastCases with
    | last => exact absurd hj (lt_irrefl _)
    | cast i => exact ⟨i, by simpa using (movedKey_lt_last_iff r i).1.1 hj, rfl⟩

/-- The place of a resting point. -/
theorem rank_movedKey_castSucc (r : ℝ) (j : Fin m) :
    (rank (movedKey m r) j.castSucc : ℕ) = if basePos m j ≤ r then (j : ℕ) else (j : ℕ) + 1 := by
  rw [rank_val (movedKey_injective r)]
  have hbase : ∀ i : Fin m, movedKey m r i.castSucc < movedKey m r j.castSucc ↔ (i : ℕ) < j := by
    intro i
    simp only [movedKey, Fin.castSucc_ne_last, if_false, Fin.val_castSucc,
      Prod.Lex.toLex_lt_toLex]
    refine ⟨fun h => ?_, fun h => Or.inl (basePos_lt h)⟩
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact hij
    · rw [hij] at h; rcases h with h | ⟨-, h⟩ <;> exact absurd h (lt_irrefl _)
    · rcases h with h | ⟨h, -⟩ <;> linarith [basePos_lt (m := m) hij]
  split_ifs with hj
  · rw [show ({i | movedKey m r i < movedKey m r j.castSucc} : Finset (Fin (m + 1))) =
        Finset.Iio j.castSucc from ?_, Fin.card_Iio, Fin.val_castSucc]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    induction i using Fin.lastCases with
    | last =>
      refine ⟨fun h => absurd hj ((movedKey_lt_last_iff r j).2.1 h), fun h => ?_⟩
      exact absurd h (not_lt.2 (Fin.le_last _))
    | cast i => rw [hbase, Fin.castSucc_lt_castSucc_iff]; rfl
  · rw [show ({i | movedKey m r i < movedKey m r j.castSucc} : Finset (Fin (m + 1))) =
        insert (Fin.last m) (Finset.Iio j.castSucc) from ?_, Finset.card_insert_of_notMem
        (by simp [not_lt.2 (Fin.le_last _)]), Fin.card_Iio,
      Fin.val_castSucc]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_Iio]
    induction i using Fin.lastCases with
    | last => simpa using (movedKey_lt_last_iff r j).2.2 hj
    | cast i =>
      rw [hbase, Fin.castSucc_lt_castSucc_iff]
      simp [Fin.castSucc_ne_last]

/-- The order of the moved keys depends only on the passed base positions. -/
theorem rank_movedKey_congr {r r' : ℝ}
    (h : ∀ j : Fin m, basePos m j ≤ r ↔ basePos m j ≤ r') :
    rank (movedKey m r) = rank (movedKey m r') := by
  ext j
  induction j using Fin.lastCases with
  | last =>
    rw [rank_movedKey_last, rank_movedKey_last, numPassed, numPassed]
    simp only [h]
  | cast i => rw [rank_movedKey_castSucc, rank_movedKey_castSucc]; simp only [h]

/-- Passing one more base position exchanges two neighbouring places. -/
theorem rank_movedKey_pass {r r' : ℝ} {i : Fin m} (hi : basePos m i = r) (hi' : r' < r)
    (h : ∀ j : Fin m, j ≠ i → (basePos m j ≤ r ↔ basePos m j ≤ r')) :
    rank (movedKey m r) * (rank (movedKey m r'))⁻¹ = adjSwap i ∧
      numPassed m r = (i : ℕ) + 1 ∧ numPassed m r' = i := by
  have hq : ∀ j : Fin m, basePos m j ≤ r ↔ (j : ℕ) ≤ i := fun j => by
    rw [← hi]
    exact ⟨fun hle => not_lt.1 fun hlt => (basePos_lt hlt).not_ge hle,
      fun hle => (lt_or_eq_of_le hle).elim (fun hh => (basePos_lt hh).le) fun hh => by rw [hh]⟩
  have hq' : ∀ j : Fin m, basePos m j ≤ r' ↔ (j : ℕ) < i := fun j => by
    by_cases hji : j = i
    · subst hji; simp [hi, not_le.2 hi']
    · rw [← h j hji, hq]
      have : (j : ℕ) ≠ i := fun hh => hji (Fin.ext hh)
      omega
  have hA : numPassed m r = (i : ℕ) + 1 := by
    rw [numPassed, show (Finset.univ.filter fun j : Fin m => basePos m j ≤ r) = Finset.Iic i by
      ext j; simp [hq]]
    simp
  have hB : numPassed m r' = i := by
    rw [numPassed, show (Finset.univ.filter fun j : Fin m => basePos m j ≤ r') = Finset.Iio i by
      ext j; simp [hq']]
    simp
  refine ⟨?_, hA, hB⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext j
  rw [Equiv.Perm.mul_apply, adjSwap_val]
  induction j using Fin.lastCases with
  | last =>
    rw [rank_movedKey_last, rank_movedKey_last, hA, hB]
    simp
  | cast l =>
    rw [rank_movedKey_castSucc, rank_movedKey_castSucc]
    simp only [hq, hq']
    split_ifs <;> omega

namespace MoveRel

variable {G : Type*} [Group G] {hole : Prop} {T : Fin m → G} {P : G} {H : Fin (m + 1) → G}
  (hM : MoveRel hole T P H)
include hM

/-- The value on the vertical translation of the last point. -/
theorem braidHom_verticalLoop :
    hM.braidHom (EllipticBraid.verticalLoop hole (Fin.last m)) =
      (ascProd (extendOne fun i => (T i)⁻¹) m)⁻¹ * P := by
  classical
  obtain ⟨hT0, hT1⟩ := basePos_mem (m := m) le_rfl
  set A := basePos m m with hA
  set pre := ascProd (extendOne fun i => (T i)⁻¹) with hpre
  let h : I → G := fun t =>
    if (t : ℝ) < 1 - A then 1 else P⁻¹ * pre (numPassed m ((t : ℝ) - (1 - A)))
  have hend : ∀ j : Fin m, basePos m j ≤ 1 - (1 - A) := fun j => by
    have := (basePos_lt (m := m) j.isLt).le; linarith
  have hval : (h 1)⁻¹ * h 0 = (pre m)⁻¹ * P := by
    simp only [h, Set.Icc.coe_one, Set.Icc.coe_zero]
    rw [if_neg (by linarith), if_pos (by linarith), show numPassed m (1 - (1 - A)) = m by
      rw [numPassed, Finset.filter_true_of_mem fun j _ => hend j]; simp, mul_one, mul_inv_rev,
      inv_inv]
  rw [EllipticBraid.verticalLoop, hM.braidHom_loopOfFamily _ _ _ _ _ _ h ?_, hval]
  intro t
  let r : ℝ := Int.fract (A + (t : ℝ))
  have hmem : ∀ j : Fin (m + 1), 0 < basePos m j ∧ basePos m j < 1 := fun j =>
    basePos_mem (by omega)
  have hy : ∀ u : I, ∀ j : Fin (m + 1),
      ((EllipticBraid.translatePoints (Fin.last m) (0, 1) u j).2,
        -(EllipticBraid.translatePoints (Fin.last m) (0, 1) u j).1) =
      ((if j = Fin.last m then A + (u : ℝ) else basePos m j), basePos m j - 1) := by
    intro u j
    unfold EllipticBraid.translatePoints
    split_ifs with hj
    · subst hj; simp [basePoints_eq, hA]
    · simp [basePoints_eq]
  have hwrap : ∀ j : Fin (m + 1), wrap (fun i =>
      ((EllipticBraid.translatePoints (Fin.last m) (0, 1) t i).2,
      -(EllipticBraid.translatePoints (Fin.last m) (0, 1) t i).1)) j =
      (if j = Fin.last m then r else basePos m j, basePos m j) := by
    intro j
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hy t j)
    simp only at e1 e2
    simp only [wrap, e1, e2]
    refine Prod.ext ?_ (fract_sub_one' _ ⟨(hmem j).1.le, (hmem j).2⟩)
    split_ifs with hj
    · rfl
    · exact Int.fract_eq_self.2 ⟨(hmem j).1.le, (hmem j).2⟩
  have hb : ∀ s : I, (fun i => wrap (fun i =>
        ((EllipticBraid.translatePoints (Fin.last m) (0, 1) t i).2,
        -(EllipticBraid.translatePoints (Fin.last m) (0, 1) t i).1)) i +
        (((EllipticBraid.translatePoints (Fin.last m) (0, 1) s i).2,
          -(EllipticBraid.translatePoints (Fin.last m) (0, 1) s i).1) -
        ((EllipticBraid.translatePoints (Fin.last m) (0, 1) t i).2,
          -(EllipticBraid.translatePoints (Fin.last m) (0, 1) t i).1))) =
      fun j : Fin (m + 1) =>
        (if j = Fin.last m then r + ((s : ℝ) - t) else basePos m j, basePos m j) := by
    intro s
    funext j
    rw [hwrap, hy, hy]
    split_ifs with hj <;> refine Prod.ext ?_ ?_ <;> simp
  have hmotion : ∀ s : I, hM.motion (wrap fun i =>
        ((EllipticBraid.translatePoints (Fin.last m) (0, 1) t i).2,
        -(EllipticBraid.translatePoints (Fin.last m) (0, 1) t i).1))
      (fun j : Fin (m + 1) =>
        (if j = Fin.last m then r + ((s : ℝ) - t) else basePos m j, basePos m j)) =
      permBraid T (rank (movedKey m r) * (rank (movedKey m (r + ((s : ℝ) - t))))⁻¹) *
        P ^ (if r + ((s : ℝ) - t) < 0 then 1 else 0) := by
    intro s
    have hA' : (fun i => toLex (wrap (fun i =>
        ((EllipticBraid.translatePoints (Fin.last m) (0, 1) t i).2,
        -(EllipticBraid.translatePoints (Fin.last m) (0, 1) t i).1)) i)) = movedKey m r := by
      funext j; rw [hwrap]; rfl
    have hB : nearKey (fun j : Fin (m + 1) =>
        (if j = Fin.last m then r + ((s : ℝ) - t) else basePos m j, basePos m j)) =
        movedKey m (r + ((s : ℝ) - t)) := by
      funext j
      rw [nearKey, Int.fract_eq_self.2 ⟨(hmem j).1.le, (hmem j).2⟩]
      rfl
    have hJ : crossedBottom (fun j : Fin (m + 1) =>
        (if j = Fin.last m then r + ((s : ℝ) - t) else basePos m j, basePos m j)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ => not_lt.2 (hmem i).1.le
    have hL : Finset.card (crossedLeft (fun j : Fin (m + 1) =>
        (if j = Fin.last m then r + ((s : ℝ) - t) else basePos m j, basePos m j))) =
        if r + ((s : ℝ) - t) < 0 then 1 else 0 := by
      rw [show crossedLeft (fun j : Fin (m + 1) =>
        (if j = Fin.last m then r + ((s : ℝ) - t) else basePos m j, basePos m j)) =
          if r + ((s : ℝ) - t) < 0 then {Fin.last m} else ∅ from ?_]
      · split_ifs <;> simp
      ext i
      by_cases hi : i = Fin.last m
      · subst hi; split_ifs with h0 <;> simp [crossedLeft, h0]
      · have := (hmem i).1.le
        split_ifs <;> simp [crossedLeft, hi, not_lt.2 this]
    rw [motion, hA', hB, hJ, hL, moveWord, Finset.map_empty, hM.hProd_empty, mul_one]
  simp only [hb, hmotion]
  rcases lt_or_ge (t : ℝ) (1 - A) with ht | ht
  · have hr : r = A + t := Int.fract_eq_self.2 ⟨by linarith [t.2.1], by linarith⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually_lt continuousAt_const ht]
      with s hs
    have hsame : rank (movedKey m r) = rank (movedKey m (r + ((s : ℝ) - t))) :=
      rank_movedKey_congr fun j => by
        have := (basePos_lt (m := m) j.isLt).le
        rw [hr]
        exact ⟨fun _ => by linarith [s.2.1], fun _ => by linarith [t.2.1]⟩
    rw [hsame, mul_inv_cancel, permBraid_one hM.braid,
      if_neg (by rw [hr]; linarith [s.2.1]), pow_zero]
    simp only [h, if_pos hs, if_pos ht, mul_one]
  · have hr : r = (t : ℝ) - (1 - A) := by
      refine Int.fract_eq_iff.2 ⟨by linarith, by linarith [t.2.2], 1, by push_cast; ring⟩
    have hrs : ∀ s : I, r + ((s : ℝ) - t) = (s : ℝ) - (1 - A) := fun s => by rw [hr]; ring
    have hev : ∀ᶠ s : I in 𝓝 t, ((1 - A < (t : ℝ)) → 1 - A < (s : ℝ)) ∧
        ∀ j : Fin m, (basePos m j < r → basePos m j < r + ((s : ℝ) - t)) ∧
          (r < basePos m j → r + ((s : ℝ) - t) < basePos m j) := by
      have hc : ContinuousAt (fun s : I => r + ((s : ℝ) - t)) t :=
        continuousAt_const.add (continuous_subtype_val.continuousAt.sub continuousAt_const)
      refine .and ?_ (eventually_all.2 fun j => .and ?_ ?_)
      · by_cases h0 : 1 - A < (t : ℝ)
        · exact (continuousAt_const.eventually_lt continuous_subtype_val.continuousAt h0).mono
            fun s hs _ => hs
        · exact Eventually.of_forall fun s hs => absurd hs h0
      · by_cases h0 : basePos m j < r
        · exact (continuousAt_const.eventually_lt hc (by simpa using h0)).mono fun s hs _ => hs
        · exact Eventually.of_forall fun s hs => absurd hs h0
      · by_cases h0 : r < basePos m j
        · exact (hc.eventually_lt continuousAt_const (by simpa using h0)).mono fun s hs _ => hs
        · exact Eventually.of_forall fun s hs => absurd hs h0
    filter_upwards [hev] with s hs
    obtain ⟨hs1, hs2⟩ := hs
    simp only [h, if_neg (not_lt.2 ht), ← hr]
    by_cases hsA : (s : ℝ) < 1 - A
    · have ht0 : r = 0 := by
        rw [hr]
        rcases ht.lt_or_eq with h0 | h0
        · exact absurd (hs1 h0) (not_lt.2 hsA.le)
        · linarith
      have hsame : rank (movedKey m r) = rank (movedKey m (r + ((s : ℝ) - t))) :=
        rank_movedKey_congr fun j => by
          have := (hmem j.castSucc).1
          simp only [Fin.val_castSucc] at this
          rw [hrs]
          exact ⟨fun h0 => absurd h0 (not_le.2 (by linarith)),
            fun h0 => absurd h0 (not_le.2 (by linarith))⟩
      have hnp : numPassed m r = 0 := by
        rw [numPassed, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        have := (hmem j.castSucc).1
        simp only [Fin.val_castSucc] at this
        rw [ht0]; linarith
      rw [if_pos hsA, hsame, mul_inv_cancel, permBraid_one hM.braid,
        if_pos (by rw [hrs]; linarith), hnp, hpre, ascProd_zero]
      group
    · rw [if_neg hsA, if_neg (by rw [hrs]; linarith), pow_zero, mul_one, ← hrs s]
      by_cases htie : ∃ j : Fin m, basePos m j = r ∧ r + ((s : ℝ) - t) < r
      · obtain ⟨j, hj, hlt⟩ := htie
        obtain ⟨e1, e2, e3⟩ := rank_movedKey_pass hj hlt fun l hl => by
          rcases lt_trichotomy (basePos m l) r with h0 | h0 | h0
          · exact ⟨fun _ => ((hs2 l).1 h0).le, fun _ => h0.le⟩
          · exfalso
            rw [← hj] at h0
            rcases lt_trichotomy (l : ℕ) j with h1 | h1 | h1
            · exact absurd h0 (basePos_lt h1).ne
            · exact hl (Fin.ext h1)
            · exact absurd h0 (basePos_lt h1).ne'
          · exact ⟨fun h1 => absurd h1 (not_le.2 h0),
              fun h1 => absurd h1 (not_le.2 ((hs2 l).2 h0))⟩
        rw [e1, e2, e3, permBraid_adjSwap hM.braid, hpre, ascProd_succ, extendOne_val]
        group
      · have hsame : ∀ l : Fin m, basePos m l ≤ r ↔ basePos m l ≤ r + ((s : ℝ) - t) := by
          intro l
          rcases lt_trichotomy (basePos m l) r with h0 | h0 | h0
          · exact ⟨fun _ => ((hs2 l).1 h0).le, fun _ => h0.le⟩
          · have : ¬ r + ((s : ℝ) - t) < r := fun h1 => htie ⟨l, h0, h1⟩
            rw [h0]
            exact ⟨fun _ => not_lt.1 this, fun _ => le_rfl⟩
          · exact ⟨fun h1 => absurd h1 (not_le.2 h0),
              fun h1 => absurd h1 (not_le.2 ((hs2 l).2 h0))⟩
        rw [rank_movedKey_congr hsame, mul_inv_cancel, permBraid_one hM.braid, mul_one,
          numPassed, numPassed]
        simp only [hsame]

end MoveRel

/-- Elements with the relations of braidings and loop operators define a homomorphism out of the
braid group of the torus with these values on the standard generators. If the torus is closed,
`x⁻¹ y x y⁻¹` has to be the loop of the last point around the others. -/
theorem GenRel.exists_torusBraidHom {G : Type*} [Group G] {c : Fin m → G} {x y : G}
    (h : GenRel c x y) {hole : Prop} (hp : ¬ hole → x⁻¹ * y * x * y⁻¹ = pointLoop (fromLast c) m) :
    ∃ φ : EllipticBraid.PuncturedTorusBraidGroup hole (m + 1) →* G,
      (∀ i : Fin (m + 1 - 1), φ (EllipticBraid.exchange hole i) = c ⟨i, i.isLt⟩) ∧
        φ (EllipticBraid.horizontalLoop hole (Fin.last m)) = x ∧
          φ (EllipticBraid.verticalLoop hole (Fin.last m)) = y := by
  have hM := h.moveRel hp
  refine ⟨hM.braidHom, fun i => ?_, ?_, ?_⟩
  · rw [hM.braidHom_exchange, moveT, inv_inv]
  · rw [hM.braidHom_horizontalLoop, moveH_last, inv_inv]
  · rw [hM.braidHom_verticalLoop, moveP]
    simp only [moveT, inv_inv]
    group

/-- Elements with the relations of braidings and loop operators define a homomorphism out of the
braid group of the punctured torus with these values on the standard generators. -/
theorem GenRel.exists_braidHom {G : Type*} [Group G] {c : Fin m → G} {x y : G}
    (h : GenRel c x y) :
    ∃ φ : EllipticBraid.PuncturedTorusBraidGroup True (m + 1) →* G,
      (∀ i : Fin (m + 1 - 1), φ (EllipticBraid.exchange True i) = c ⟨i, i.isLt⟩) ∧
        φ (EllipticBraid.horizontalLoop True (Fin.last m)) = x ∧
          φ (EllipticBraid.verticalLoop True (Fin.last m)) = y :=
  h.exists_torusBraidHom fun hp => absurd trivial hp

end PuncturedTorusBraid
