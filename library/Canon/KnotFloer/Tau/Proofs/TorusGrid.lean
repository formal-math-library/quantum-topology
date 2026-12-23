/-
The levels of the grid diagrams of torus knots.
-/
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Grid.HatTauAscent
import Canon.Lemmas.Grid.HatTauColumn
import Canon.Lemmas.Grid.TauFunction
import Canon.Lemmas.Grid.TotalAlexander
import Mathlib.GroupTheory.Perm.Fin

/-!
# The levels of the grid diagrams of torus knots

For `p, q ≥ 1` let `shiftGrid p q` be the diagram of grid number `p + q` with its `O`s on the
diagonal and its `X`s shifted by `q` rows, and `shiftGridMirror p q` its reflection in a
horizontal line.  In a diagram with the `O`s on the diagonal the state `1` is killed by the
rectangles without `O`, and removing the variables from the first column on carries it to a
chain with coefficient one at the state of the upper left corners of the `O`s.  So for a knot
such a diagram has a class of `Ĉ` of the level `A(1) + n - 1`.

## Main results

* `Grid.Diagram.hasHatCycle_of_O_eq_one`: the ascent for a diagonal of `O`s.
* `Grid.Diagram.hasHatCycle_shiftGrid`: `shiftGrid p q` has a class of level
  `-(p - 1) (q - 1) / 2`.
* `Grid.Diagram.le_of_hasHatCycle_shiftGridMirror`: its reflection has none below
  `(p - 1) (q - 1) / 2`.
-/

open Finset

namespace Grid

namespace Diagram

variable {n m p q : ℕ}

/-! ### The ascent from the diagonal -/

/-- With the `O`s on the diagonal, an empty rectangle with content in `{k}` out of a state that
fixes the columns after `k` has its left side at most at `k` and its right side at most at
`k + 1`. -/
private theorem sides_le (G : Diagram n) (hO : G.O = 1) {k : Fin n} (r : EmptyRectB n)
    (hx : ∀ i, k < i → r.src i = i) (hr : G.rectContent r.rect ⊆ {k}) :
    (r.rect.left : ℕ) ≤ k ∧ (r.rect.right : ℕ) ≤ k + 1 := by
  have hab := r.rect.left_ne_right
  have hcd := r.rect.bottom_ne_top
  have key : ∀ j : Fin n, InArc r.rect.left r.rect.right j →
      InArc r.rect.bottom r.rect.top j → j = k := fun j h1 h2 =>
    Finset.mem_singleton.1 (hr (by
      rw [rectContent, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [RectB.chain, if_pos]
      exact ⟨h1, by rwa [hO]⟩))
  have hstay : ∀ i, i ≤ k → r.src i ≤ k := fun i hi => by
    by_contra h
    have e : r.src i = i := r.src.injective (hx _ (not_le.1 h))
    exact h (e.symm ▸ hi)
  have ha : r.rect.left ≤ k := by
    by_contra h
    have hb : r.rect.bottom = r.rect.left := r.src_left.symm.trans (hx _ (not_le.1 h))
    refine h (le_of_eq (key _ ?_ ?_))
    · unfold InArc
      omega
    · rw [hb] at hcd ⊢
      unfold InArc
      omega
  refine ⟨ha, ?_⟩
  by_contra h
  have ht : r.rect.top = r.rect.right := r.src_right.symm.trans (hx _ (by omega))
  have hbo : r.rect.bottom ≤ k := r.src_left ▸ hstay _ ha
  have h1 : (r.rect.right : ℕ) - 1 < n := by omega
  have := key ⟨(r.rect.right : ℕ) - 1, h1⟩
    (by unfold InArc; simp only [Fin.le_def, Fin.lt_def] at *; omega)
    (by rw [ht] at hcd ⊢; unfold InArc; simp only [Fin.le_def, Fin.lt_def] at *; omega)
  rw [Fin.ext_iff] at this
  simp only at this
  omega

/-- The rectangle from the cycle on the first `k + 1` columns to the cycle on one more. -/
private def cycleRect (k : Fin (m + 1)) : EmptyRectB (m + 2) where
  src := Fin.cycleRange k.castSucc
  tgt := Fin.cycleRange k.succ
  rect :=
    { left := k.castSucc
      right := k.succ
      bottom := 0
      top := k.succ
      left_ne_right := Fin.castSucc_lt_succ.ne
      bottom_ne_top := (Fin.succ_ne_zero k).symm }
  src_left := Fin.cycleRange_self _
  src_right := Fin.cycleRange_of_gt Fin.castSucc_lt_succ
  tgt_left := by
    rw [Fin.cycleRange_of_lt Fin.castSucc_lt_succ]
    exact Fin.coeSucc_eq_succ
  tgt_right := Fin.cycleRange_self _
  agree i h1 h2 := by
    rcases lt_trichotomy i k.castSucc with h | h | h
    · rw [Fin.cycleRange_of_lt h, Fin.cycleRange_of_lt (h.trans Fin.castSucc_lt_succ)]
    · exact absurd h h1
    · have h3 : k.succ < i := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 h) (Ne.symm h2)
      rw [Fin.cycleRange_of_gt h, Fin.cycleRange_of_gt h3]
  empty i h := by
    unfold InOpenArc at h
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h
    omega

private theorem rectContent_cycleRect (G : Diagram (m + 2)) (hO : G.O = 1) (k : Fin (m + 1)) :
    G.rectContent (cycleRect k).rect = {k.castSucc} := by
  ext j
  rw [rectContent, Finset.mem_filter, Finset.mem_singleton, RectB.chain]
  simp only [cycleRect, hO, Equiv.Perm.one_apply, InArc, Fin.le_def, Fin.lt_def, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Finset.mem_univ, true_and]
  constructor
  · intro h
    split_ifs at h with h1
    · omega
    · exact absurd h zero_ne_one
  · intro h
    rw [if_pos]
    omega

/-- One step of the ascent: the support stays on the states fixing the later columns and the
coefficient at the cycle is kept. -/
private theorem rectCount_step (G : Diagram (m + 2)) (hO : G.O = 1) (k : Fin (m + 1))
    {v : Equiv.Perm (Fin (m + 2)) →₀ ZMod 2}
    (hv : ∀ x ∈ v.support, ∀ i, k.castSucc < i → x i = i) :
    (∀ x ∈ (G.rectCount {k.castSucc} v).support, ∀ i, k.succ < i → x i = i) ∧
      G.rectCount {k.castSucc} v (Fin.cycleRange k.succ) = v (Fin.cycleRange k.castSucc) := by
  classical
  have hval : ∀ y, G.rectCount {k.castSucc} v y = ∑ x ∈ v.support,
      ∑ r ∈ univ.filter (fun r : EmptyRectB (m + 2) => r.src = x),
        if G.rectContent r.rect = {k.castSucc} ∧ r.tgt = y then v x else 0 := by
    intro y
    conv_lhs => rw [← Finsupp.sum_single v]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, rectCount_single, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : G.rectContent r.rect = {k.castSucc}
    · rw [if_pos h1]
      simp [h1, Finsupp.single_apply]
    · rw [if_neg h1, if_neg fun h => h1 h.1, Finsupp.zero_apply, smul_zero]
  have hside : ∀ x ∈ v.support, ∀ r : EmptyRectB (m + 2), r.src = x →
      G.rectContent r.rect = {k.castSucc} →
      (r.rect.left : ℕ) ≤ k ∧ (r.rect.right : ℕ) ≤ k + 1 := fun x hx r hr hc => by
    simpa using G.sides_le hO r (by rw [hr]; exact hv x hx) hc.le
  refine ⟨fun y hy i hi => ?_, ?_⟩
  · rw [Finsupp.mem_support_iff, hval] at hy
    obtain ⟨x, hx, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨r, hr, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain rfl := (Finset.mem_filter.1 hr).2
    split_ifs at hy with h
    · obtain ⟨h1, h2⟩ := hside _ hx r rfl h.1
      rw [Fin.lt_def, Fin.val_succ] at hi
      rw [← h.2, r.agree i (by rw [ne_eq, Fin.ext_iff]; omega) (by rw [ne_eq, Fin.ext_iff]; omega)]
      exact hv _ hx i (by rw [Fin.lt_def, Fin.val_castSucc]; omega)
    · exact absurd rfl hy
  have huniq : ∀ x ∈ v.support, ∀ r : EmptyRectB (m + 2), r.src = x →
      G.rectContent r.rect = {k.castSucc} → r.tgt = Fin.cycleRange k.succ → r = cycleRect k := by
    intro x hx r hr hc ht
    obtain ⟨h1, h2⟩ := hside x hx r hr hc
    have hs : r.src k.succ = k.succ := by rw [hr]; exact hv x hx _ Fin.castSucc_lt_succ
    have hb : r.rect.right = k.succ := by
      by_contra hne
      have := r.agree k.succ (by rw [ne_eq, Fin.ext_iff, Fin.val_succ]; omega) (Ne.symm hne)
      rw [hs, ht, Fin.cycleRange_self] at this
      exact Fin.succ_ne_zero k this.symm
    have htop : r.rect.top = k.succ := by rw [← r.src_right, hb, hs]
    have hbot : r.rect.bottom = 0 := by rw [← r.tgt_right, hb, ht, Fin.cycleRange_self]
    have ha : r.rect.left = k.castSucc := by
      refine r.tgt.injective ?_
      rw [r.tgt_left, htop, ht]
      exact (cycleRect k).tgt_left.symm
    obtain ⟨src, tgt, ⟨a, b, c, d, hab, hcd⟩, e1, e2, e3, e4, hag, hem⟩ := r
    dsimp only at hb htop hbot ha ht
    subst hb htop hbot ha ht
    have hsrc : src = Fin.cycleRange k.castSucc := by
      ext1 i
      by_cases h1 : i = k.castSucc
      · subst h1
        exact e1.trans (cycleRect k).src_left.symm
      by_cases h2 : i = k.succ
      · subst h2
        exact e2.trans (cycleRect k).src_right.symm
      exact (hag i h1 h2).symm.trans ((cycleRect k).agree i h1 h2)
    subst hsrc
    rfl
  rw [hval]
  rw [Finset.sum_eq_single (Fin.cycleRange k.castSucc)
    (fun x hx hne => Finset.sum_eq_zero fun r hr => if_neg fun h => hne ?_)
    (fun h => Finset.sum_eq_zero fun _ _ => by
      rw [Finsupp.notMem_support_iff.1 h, ite_self])]
  · by_cases hx : Fin.cycleRange k.castSucc ∈ v.support
    · have hmem : cycleRect k ∈
          univ.filter (fun r : EmptyRectB (m + 2) => r.src = Fin.cycleRange k.castSucc) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ (cycleRect k), rfl⟩
      have hother : ∀ r ∈ univ.filter
            (fun r : EmptyRectB (m + 2) => r.src = Fin.cycleRange k.castSucc), r ≠ cycleRect k →
          ¬(G.rectContent r.rect = {k.castSucc} ∧ r.tgt = Fin.cycleRange k.succ) :=
        fun r hr hne h => hne (huniq _ hx r (Finset.mem_filter.1 hr).2 h.1 h.2)
      refine (Finset.sum_eq_single_of_mem (cycleRect k) hmem
        fun r hr hne => if_neg (hother r hr hne)).trans ?_
      exact if_pos ⟨G.rectContent_cycleRect hO k, rfl⟩
    · simp [Finsupp.notMem_support_iff.1 hx]
  · obtain rfl := (Finset.mem_filter.1 hr).2
    rw [huniq _ hx r rfl h.1 h.2]
    rfl

private theorem exists_ascent (G : Diagram (m + 2)) (hO : G.O = 1)
    (hG : ∀ i j, G.comp i = G.comp j) (k : Fin (m + 2)) :
    ∃ v, G.IsPartialCycle (Finset.Ici k) (G.totalAlexander 1 + (k : ℕ)) v ∧
      (∀ x ∈ v.support, ∀ i, k < i → x i = i) ∧ v (Fin.cycleRange k) = 1 := by
  induction k using Fin.induction with
  | zero =>
    refine ⟨Finsupp.single 1 1, ?_, fun x hx i _ => ?_, by simp⟩
    · rw [show Finset.Ici (0 : Fin (m + 2)) = univ from
        Finset.eq_univ_of_forall fun i => Finset.mem_Ici.2 (Fin.zero_le i)]
      refine G.isPartialCycle_univ ?_ ?_
      · refine Finsupp.single_mem_supported _ _ fun c => ?_
        have hsub : ∀ c', c' = c := fun c' => by
          obtain ⟨i, rfl⟩ := G.comp_surjective c'
          obtain ⟨j, rfl⟩ := G.comp_surjective c
          exact hG i j
        rw [Fin.val_zero, Nat.cast_zero, add_zero, totalAlexander_cast,
          Finset.sum_eq_single c (fun c' _ h => absurd (hsub c') h) (by simp)]
      · rw [rectCount_single]
        refine Finset.sum_eq_zero fun r hr => if_neg ?_
        refine Finset.ne_empty_of_mem (a := r.rect.left) ?_
        have hb : r.rect.bottom = r.rect.left := by
          rw [← r.src_left, (Finset.mem_filter.1 hr).2, Equiv.Perm.one_apply]
        have := r.rect.left_ne_right
        have := r.rect.bottom_ne_top
        rw [rectContent, Finset.mem_filter, RectB.chain, if_pos]
        · exact ⟨Finset.mem_univ _, rfl⟩
        · rw [hO, Equiv.Perm.one_apply]
          rw [hb] at *
          dsimp only
          unfold InArc
          constructor <;> omega
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hx
      rw [hx, Equiv.Perm.one_apply]
  | succ k ih =>
    obtain ⟨v, hv, hs, h1⟩ := ih
    obtain ⟨hs', h1'⟩ := G.rectCount_step hO k hs
    refine ⟨G.rectCount {k.castSucc} v, ?_, hs', h1'.trans h1⟩
    have h := hv.erase hG (i := k.castSucc) (Finset.mem_Ici.2 le_rfl)
    rw [show (Finset.Ici k.castSucc).erase k.castSucc = Finset.Ici k.succ by
      ext i
      simp only [Finset.mem_erase, Finset.mem_Ici, ne_eq, Fin.ext_iff, Fin.le_def,
        Fin.val_castSucc, Fin.val_succ]
      omega] at h
    convert h using 1
    simp [add_assoc]

/-- **A class above the diagonal.**  For a knot diagram with the `O`s on the diagonal the level
`A(1) + n - 1` has a class of `Ĉ`. -/
theorem hasHatCycle_of_O_eq_one (G : Diagram n) (hn : 2 ≤ n) (hO : G.O = 1)
    (hG : ∀ i j, G.comp i = G.comp j) (i : Fin n) :
    G.HasHatCycle i (G.totalAlexander 1 + ((n : ℤ) - 1)) := by
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  obtain ⟨v, hv, -, h1⟩ := G.exists_ascent hO hG (Fin.last (m + 1))
  rw [show Finset.Ici (Fin.last (m + 1)) = {Fin.last (m + 1)} by
    ext j; simp [Fin.last_le_iff]] at hv
  refine (G.hasHatCycle_iff_of_forall_comp_eq hG (Fin.last (m + 1)) i _).1 ?_
  have htop : G.topState = Fin.cycleRange (Fin.last (m + 1)) := by
    rw [Fin.cycleRange_last, topState, hO]
    rfl
  have h := hv.hasHatCycle (Finsupp.lapply G.topState) (fun x => ?_) (by
    rw [Finsupp.lapply_apply, htop, h1]; exact one_ne_zero)
  · convert h using 1
    simp
    ring
  · rw [Finsupp.lapply_apply, rectCount_single, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h
    · rw [Finsupp.single_eq_of_ne]
      exact fun e => G.rectContent_ne_empty_of_tgt_eq_topState r e.symm h
    · rfl

/-! ### The two diagrams -/

/-- The diagram with the `O`s on the diagonal and the `X`s shifted by `q` rows. -/
def shiftGrid (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : Diagram (p + q) where
  O := 1
  X := finRotate (p + q) ^ q
  O_ne_X i h := by
    have e := congrArg Fin.val h
    rw [Equiv.Perm.one_apply, Braid.ClosedBraid.val_finRotate_pow] at e
    rcases lt_or_ge ((i : ℕ) + q) (p + q) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at e
      omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at e
      omega

/-- The reflection of `shiftGrid p q` in a horizontal line. -/
def shiftGridMirror (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : Diagram (p + q) where
  O := Fin.revPerm
  X := Fin.revPerm * finRotate (p + q) ^ q
  O_ne_X i h := (shiftGrid p q hp hq).O_ne_X i
    (Fin.revPerm.injective (a₁ := i) (a₂ := (finRotate (p + q) ^ q) i) h)

variable {hp : 0 < p} {hq : 0 < q}

/-- The rows of the `X`s of `shiftGrid p q`. -/
theorem val_shiftGrid_X (i : Fin (p + q)) :
    ((shiftGrid p q hp hq).X i : ℕ) = if (i : ℕ) < p then (i : ℕ) + q else (i : ℕ) - p := by
  show ((finRotate (p + q) ^ q) i : ℕ) = _
  rw [Braid.ClosedBraid.val_finRotate_pow]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The rows of the `X`s of the reflection. -/
theorem val_shiftGridMirror_X (i : Fin (p + q)) :
    ((shiftGridMirror p q hp hq).X i : ℕ) =
      p + q - 1 - if (i : ℕ) < p then (i : ℕ) + q else (i : ℕ) - p := by
  rw [← val_shiftGrid_X (hp := hp) (hq := hq) i]
  show (Fin.rev ((shiftGrid p q hp hq).X i) : ℕ) = _
  rw [Fin.val_rev]
  omega

/-- For coprime `p` and `q` both diagrams have one component. -/
theorem comp_eq_shiftGrid (h : Nat.Coprime p q) (i j : Fin (p + q)) :
    (shiftGrid p q hp hq).comp i = (shiftGrid p q hp hq).comp j ∧
      (shiftGridMirror p q hp hq).comp i = (shiftGridMirror p q hp hq).comp j := by
  have h1 : (finRotate (p + q) ^ q).SameCycle i j := Braid.ClosedBraid.sameCycle_finRotate_pow
    (by omega) (Nat.coprime_add_self_right.2 h.symm) i j
  rw [comp_eq_comp_iff, comp_eq_comp_iff, next, next]
  exact ⟨by simpa [shiftGrid] using h1,
    by simpa [shiftGridMirror, mul_inv_rev, mul_assoc] using h1⟩

/-! ### The values -/

/-- The number of indices in an interval. -/
theorem card_filter_le_val_lt (a b : ℕ) (hb : b ≤ n) :
    #{i : Fin n | a ≤ (i : ℕ) ∧ (i : ℕ) < b} = b - a := by
  rw [← Nat.card_Ico a b]
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext c
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_Ico]
  exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hc => ⟨⟨c, by omega⟩, hc, rfl⟩⟩

/-- The pairs of a column `i` and a column `j ≥ p` with `j - p < i ≤ j`. -/
private theorem sum_band (p q : ℕ) : (∑ i : Fin (p + q), ∑ j : Fin (p + q),
    if p ≤ (j : ℕ) ∧ (j : ℕ) + 1 - p ≤ i ∧ (i : ℕ) < j + 1 then (1 : ℤ) else 0) = p * q := by
  rw [Finset.sum_comm]
  have h : ∀ j : Fin (p + q), (∑ i : Fin (p + q),
      if p ≤ (j : ℕ) ∧ (j : ℕ) + 1 - p ≤ i ∧ (i : ℕ) < j + 1 then (1 : ℤ) else 0) =
      if p ≤ (j : ℕ) ∧ (j : ℕ) < p + q then (p : ℤ) else 0 := by
    intro j
    by_cases hj : p ≤ (j : ℕ)
    · rw [if_pos ⟨hj, j.isLt⟩]
      simp only [hj, true_and]
      rw [← Finset.natCast_card_filter, card_filter_le_val_lt _ _ (by omega)]
      omega
    · simp [hj]
  simp only [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_filter_le_val_lt _ _ le_rfl, Nat.add_sub_cancel_left, mul_comm]

/-- The pairs of a column `i < p` and a column `j ≥ p`. -/
private theorem sum_block (p q : ℕ) : (∑ i : Fin (p + q), ∑ j : Fin (p + q),
    if (i : ℕ) < p ∧ p ≤ (j : ℕ) then (1 : ℤ) else 0) = p * q := by
  have h : ∀ i : Fin (p + q), (∑ j : Fin (p + q),
      if (i : ℕ) < p ∧ p ≤ (j : ℕ) then (1 : ℤ) else 0) =
      if 0 ≤ (i : ℕ) ∧ (i : ℕ) < p then (q : ℤ) else 0 := by
    intro i
    by_cases hi : (i : ℕ) < p
    · rw [if_pos ⟨Nat.zero_le _, hi⟩, show (q : ℤ) = ((p + q - p : ℕ) : ℤ) by simp,
        ← card_filter_le_val_lt (n := p + q) p (p + q) le_rfl, Finset.natCast_card_filter]
      simp [hi]
    · simp [hi]
  simp only [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_filter_le_val_lt _ _ (by omega), Nat.sub_zero]

private theorem two_mul_totalAlexander_of_comp_eq (G : Diagram n) (hn : 0 < n)
    (hG : ∀ i j, G.comp i = G.comp j) (x : Equiv.Perm (Fin n)) :
    2 * G.totalAlexander x =
      2 * ((pairCount (statePointsB x) (markPoints G.X univ) : ℤ) -
        pairCount (statePointsB x) (markPoints G.O univ)) +
      ((pairCount (markPoints G.O univ) (markPoints G.O univ) : ℤ) -
        pairCount (markPoints G.X univ) (markPoints G.X univ)) - ((n : ℤ) - 1) := by
  have h1 : Fintype.card G.Component = 1 :=
    Fintype.card_eq_one_iff.2 ⟨G.comp ⟨0, hn⟩, fun c => by
      obtain ⟨j, rfl⟩ := G.comp_surjective c
      exact hG _ _⟩
  have h := G.sum_alexander x
  rw [← G.totalAlexander_cast, h1, Nat.cast_one] at h
  have h' : ((2 * G.totalAlexander x : ℤ) : ℚ) =
      ((2 * ((pairCount (statePointsB x) (markPoints G.X univ) : ℤ) -
        pairCount (statePointsB x) (markPoints G.O univ)) +
      ((pairCount (markPoints G.O univ) (markPoints G.O univ) : ℤ) -
        pairCount (markPoints G.X univ) (markPoints G.X univ)) - ((n : ℤ) - 1) : ℤ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- The Alexander function of the state `1` of `shiftGrid p q`. -/
theorem two_mul_totalAlexander_shiftGrid (h : Nat.Coprime p q) :
    2 * (shiftGrid p q hp hq).totalAlexander 1 =
      -(((p : ℤ) - 1) * ((q : ℤ) - 1)) - 2 * (((p + q : ℕ) : ℤ) - 1) := by
  set G := shiftGrid p q hp hq
  have hX := val_shiftGrid_X (hp := hp) (hq := hq)
  have hA : (pairCount (statePointsB (1 : Equiv.Perm (Fin (p + q)))) (markPoints G.X univ) : ℤ) -
      pairCount (statePointsB (1 : Equiv.Perm (Fin (p + q)))) (markPoints G.O univ) =
      -((p : ℤ) * q) := by
    rw [pairCount_statePoints_markPoints, pairCount_statePoints_markPoints, ← sum_band p q,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hX j
    simp only [G, Fin.le_def, Equiv.Perm.one_apply, show (shiftGrid p q hp hq).O = 1 from rfl]
    split_ifs at * <;> omega
  have hB : (pairCount (markPoints G.O univ) (markPoints G.O univ) : ℤ) -
      pairCount (markPoints G.X univ) (markPoints G.X univ) = p * q := by
    rw [pairCount_markPoints_markPoints, pairCount_markPoints_markPoints, ← sum_block p q,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hX i
    have := hX j
    simp only [G, Fin.lt_def, Equiv.Perm.one_apply, show (shiftGrid p q hp hq).O = 1 from rfl]
    split_ifs at * <;> omega
  rw [G.two_mul_totalAlexander_of_comp_eq (by omega) fun i j => (comp_eq_shiftGrid h i j).1, hA, hB]
  push_cast
  ring

/-- The Alexander function of the top state of the reflection. -/
theorem two_mul_totalAlexander_shiftGridMirror (h : Nat.Coprime p q) :
    2 * (shiftGridMirror p q hp hq).totalAlexander (shiftGridMirror p q hp hq).topState =
      ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
  set G := shiftGridMirror p q hp hq
  have hX := val_shiftGridMirror_X (hp := hp) (hq := hq)
  have hO : ∀ i, (G.O i : ℕ) = p + q - 1 - i := fun i => by
    show (Fin.rev i : ℕ) = _
    rw [Fin.val_rev]
    omega
  have hT : ∀ i : Fin (p + q), (G.topState i : ℕ) = if (i : ℕ) = 0 then 0 else p + q - i := by
    intro i
    show (finRotate (p + q) (G.O i) : ℕ) = _
    rw [Braid.ClosedBraid.val_finRotate, hO]
    split_ifs with h0
    · rw [h0, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hA : (pairCount (statePointsB G.topState) (markPoints G.X univ) : ℤ) -
      pairCount (statePointsB G.topState) (markPoints G.O univ) = p * q := by
    rw [pairCount_statePoints_markPoints, pairCount_statePoints_markPoints, ← sum_band p q,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hX j
    have := hO j
    have := hT i
    simp only [G, Fin.le_def] at *
    split_ifs at * <;> omega
  have hB : (pairCount (markPoints G.O univ) (markPoints G.O univ) : ℤ) -
      pairCount (markPoints G.X univ) (markPoints G.X univ) = -((p : ℤ) * q) := by
    rw [pairCount_markPoints_markPoints, pairCount_markPoints_markPoints, ← sum_block p q,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hX i
    have := hX j
    have := hO i
    have := hO j
    simp only [G, Fin.lt_def] at *
    split_ifs at * <;> omega
  rw [G.two_mul_totalAlexander_of_comp_eq (by omega) fun i j => (comp_eq_shiftGrid h i j).2, hA, hB]
  push_cast
  ring

/-- **`shiftGrid p q` has a class of level `-(p - 1) (q - 1) / 2`.** -/
theorem hasHatCycle_shiftGrid (h : Nat.Coprime p q) {g : ℤ}
    (hg : 2 * g = ((p : ℤ) - 1) * ((q : ℤ) - 1)) (i : Fin (p + q)) :
    (shiftGrid p q hp hq).HasHatCycle i (-g) := by
  have h1 := two_mul_totalAlexander_shiftGrid (hp := hp) (hq := hq) h
  convert (shiftGrid p q hp hq).hasHatCycle_of_O_eq_one (by omega) rfl
    (fun a b => (comp_eq_shiftGrid h a b).1) i using 1
  omega

/-- **The reflection has no class below the level `(p - 1) (q - 1) / 2`.** -/
theorem le_of_hasHatCycle_shiftGridMirror (h : Nat.Coprime p q) {g : ℤ}
    (hg : 2 * g = ((p : ℤ) - 1) * ((q : ℤ) - 1)) {i : Fin (p + q)} {k : ℤ}
    (hk : (shiftGridMirror p q hp hq).HasHatCycle i k) : g ≤ k := by
  have key : ∀ {n : ℕ} (G : Diagram n), 2 ≤ n → (∀ a b, G.comp a = G.comp b) → ∀ {i : Fin n},
      G.HasHatCycle i k → G.totalAlexander G.topState ≤ k := by
    intro n G hn hG i hk
    obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
    exact G.totalAlexander_topState_le_of_hasHatCycle hG hk
  have h1 := two_mul_totalAlexander_shiftGridMirror (hp := hp) (hq := hq) h
  have h2 := key _ (by omega) (fun a b => (comp_eq_shiftGrid h a b).2) hk
  omega

end Diagram

end Grid
