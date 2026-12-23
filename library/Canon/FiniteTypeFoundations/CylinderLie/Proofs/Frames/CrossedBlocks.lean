/-
Conjugation of pure braids by crossings of forgotten strands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandBlocks
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BraidBands
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetStrands

/-!
# Forgotten strands crossed

When each crossing of a braid has a strand which is forgotten, conjugation by the braid renumbers
the generators of the pure braid group, up to forgetting.  Two blocks one of which is forgotten
cross in this way.

## Main definitions

* `FiniteTypeFoundations.CrossingsMeet`: each crossing of a word has a marked strand.

## Main results

* `FiniteTypeFoundations.PureBraid.forget_conj`: the renumbering.
* `FiniteTypeFoundations.crossingsMeet_blockWord`: two blocks, one of them marked.
* `FiniteTypeFoundations.toPerm_blockWord`: the permutation of two crossed blocks.
-/

open Braid Braid.BraidGroup Braid.PureBraidGroup Braid.Combing
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- Each crossing of the word has a marked strand, the marks at the bottom being `L`. -/
def CrossingsMeet : List (ℕ × Bool) → List Bool → Prop
  | [], _ => True
  | c :: w, L => (L.getD c.1 false = true ∨ L.getD (c.1 + 1) false = true) ∧
      CrossingsMeet w (swapAt c.1 L)

theorem crossingsMeet_append : ∀ (w w' : List (ℕ × Bool)) (L : List Bool),
    CrossingsMeet (w ++ w') L ↔ CrossingsMeet w L ∧ CrossingsMeet w' (permuteBy w L)
  | [], w', L => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | c :: w, w', L => by
    show (_ ∧ CrossingsMeet (w ++ w') (swapAt c.1 L)) ↔ _
    rw [crossingsMeet_append w w' (swapAt c.1 L)]
    exact and_assoc.symm

/-- A word after marks of strands which it leaves alone. -/
theorem crossingsMeet_shiftBy (A : List Bool) : ∀ (w : List (ℕ × Bool)) (L : List Bool),
    CrossingsMeet w L → CrossingsMeet (shiftBy A.length w) (A ++ L)
  | [], _, _ => trivial
  | c :: w, L, ⟨h, hw⟩ => by
    refine ⟨?_, ?_⟩
    · show (A ++ L).getD (c.1 + A.length) false = true ∨
        (A ++ L).getD (c.1 + A.length + 1) false = true
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        show c.1 + A.length - A.length = c.1 by omega,
        show c.1 + A.length + 1 - A.length = c.1 + 1 by omega]
      exact h
    · have e : swapAt (c.1 + A.length) (A ++ L) = A ++ swapAt c.1 L := by
        clear h hw
        induction A with
        | nil => rfl
        | cons a A ih => exact congrArg (a :: ·) ih
      show CrossingsMeet _ (swapAt (c.1 + A.length) (A ++ L))
      rw [e]
      exact crossingsMeet_shiftBy A w _ hw

/-- One strand past a block, it or the block marked. -/
theorem crossingsMeet_moveWord (p : Bool) : ∀ (a : Bool) (B R : List Bool),
    (a = true ∨ ∀ b ∈ B, b = true) →
      CrossingsMeet (moveWord p B.length) (a :: (B ++ R)) ∧
        permuteBy (moveWord p B.length) (a :: (B ++ R)) = B ++ a :: R
  | a, [], R, _ => ⟨trivial, rfl⟩
  | a, b :: B, R, h => by
    obtain ⟨ih, e⟩ := crossingsMeet_moveWord p a B R
      (h.imp_right fun h x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons, moveWord_succ]
    refine ⟨⟨?_, crossingsMeet_shiftBy [b] _ _ ih⟩, ?_⟩
    · rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (h b List.mem_cons_self)
    · show permuteBy (shiftBy [b].length _) ([b] ++ (a :: (B ++ R))) = _
      rw [permuteBy_shiftBy, e]
      rfl

/-- Two blocks, one of them marked, cross with a marked strand at each crossing. -/
theorem crossingsMeet_blockWord (p : Bool) : ∀ (A B R : List Bool),
    ((∀ a ∈ A, a = true) ∨ ∀ b ∈ B, b = true) →
      CrossingsMeet (blockWord p A.length B.length) (A ++ (B ++ R)) ∧
        permuteBy (blockWord p A.length B.length) (A ++ (B ++ R)) = B ++ (A ++ R)
  | [], B, R, _ => ⟨trivial, rfl⟩
  | a :: A, B, R, h => by
    obtain ⟨ih, e⟩ := crossingsMeet_blockWord p A B R
      (h.imp_left fun h x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hm, e'⟩ := crossingsMeet_moveWord p a B (A ++ R)
      (h.imp_left fun h => h a List.mem_cons_self)
    have e₁ : permuteBy (shiftBy [a].length (blockWord p A.length B.length))
        ([a] ++ (A ++ (B ++ R))) = a :: (B ++ (A ++ R)) := by
      rw [permuteBy_shiftBy, e]
      rfl
    rw [List.length_cons, blockWord]
    refine ⟨(crossingsMeet_append _ _ _).2 ⟨crossingsMeet_shiftBy [a] _ _ ih, ?_⟩, ?_⟩
    · show CrossingsMeet _ (permuteBy (shiftBy [a].length _) ([a] ++ (A ++ (B ++ R))))
      rw [e₁]
      exact hm
    · rw [permuteBy_append]
      show permuteBy _ (permuteBy (shiftBy [a].length _) ([a] ++ (A ++ (B ++ R)))) = _
      rw [e₁]
      exact e'

/-- Two marked blocks crossed among other strands. -/
theorem crossingsMeet_shiftBy_blockWord (p : Bool) {o a b : ℕ} {L : List Bool}
    (hL : o + a + b ≤ L.length)
    (h : (∀ k, o ≤ k → k < o + a → L.getD k false = true) ∨
      ∀ k, o + a ≤ k → k < o + a + b → L.getD k false = true) :
    CrossingsMeet (shiftBy o (blockWord p a b)) L := by
  have hget : ∀ i c : ℕ, i + c ≤ L.length →
      (∀ k, i ≤ k → k < i + c → L.getD k false = true) → ∀ x ∈ (L.drop i).take c, x = true := by
    intro i c hic hk x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take, List.length_drop] at hj
    have := hk (i + j) (by omega) (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)] at this
    simpa using this
  have e : L.take o ++ ((L.drop o).take a ++ ((L.drop (o + a)).take b ++ L.drop (o + a + b))) =
      L := by
    rw [show L.drop (o + a + b) = (L.drop (o + a)).drop b by rw [List.drop_drop],
      List.take_append_drop, show L.drop (o + a) = (L.drop o).drop a by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  have hm := crossingsMeet_blockWord p ((L.drop o).take a) ((L.drop (o + a)).take b)
    (L.drop (o + a + b)) (h.imp (hget o a (by omega)) (hget (o + a) b (by omega)))
  have hlen : ∀ i c : ℕ, i + c ≤ L.length → ((L.drop i).take c).length = c := fun i c hic => by
    simp; omega
  rw [hlen o a (by omega), hlen (o + a) b (by omega)] at hm
  have := crossingsMeet_shiftBy (L.take o) _ _ hm.1
  rwa [e, List.length_take, min_eq_left (by omega)] at this

/-- The permutation of two crossed blocks. -/
theorem toPerm_blockWord {n o a b : ℕ} {p : Bool} {v : List (Fin (n - 1) × Bool)}
    (hv : positions v = shiftBy o (blockWord p a b)) (h : o + a + b ≤ n) (j : Fin n) :
    (toPerm n (BraidGroup.mk n (FreeGroup.mk v)) j).val =
      if j.val < o then j.val else if j.val < o + a then j.val + b
        else if j.val < o + a + b then j.val - a else j.val := by
  have hrange : List.range n = List.range' 0 o ++ (List.range' o a ++
      (List.range' (o + a) b ++ List.range' (o + a + b) (n - (o + a + b)))) := by
    rw [List.range_eq_range', List.range'_append_1, List.range'_append_1]
    nth_rewrite 2 [show o = 0 + o by omega]
    rw [List.range'_append_1]
    congr 1
    omega
  have hblock : permuteBy (blockWord p a b) (List.range' o a ++
      (List.range' (o + a) b ++ List.range' (o + a + b) (n - (o + a + b)))) =
        List.range' (o + a) b ++
          (List.range' o a ++ List.range' (o + a + b) (n - (o + a + b))) := by
    have k := permuteBy_liftWord [(0, p)] [List.range' o a, List.range' (o + a) b,
      List.range' (o + a + b) (n - (o + a + b))]
    simpa [liftWord, crossLift, permuteBy, swapAt] using k
  have k := permuteBy_positions_ofFn v fun i : Fin n => i.val
  rw [List.ofFn_eq_map, List.map_coe_finRange_eq_range, hv, hrange] at k
  have e0 : (List.range' 0 o).length = o := List.length_range'
  rw [show shiftBy o (blockWord p a b) = shiftBy (List.range' 0 o).length (blockWord p a b) by
    rw [e0]] at k
  rw [permuteBy_shiftBy, hblock] at k
  have hj := congrArg (fun l : List ℕ => l[(toPerm n (BraidGroup.mk n (FreeGroup.mk v)) j).val]?) k
  simp only [List.getElem?_ofFn, Fin.is_lt, dif_pos, Fin.eta, Function.comp_apply,
    Equiv.symm_apply_apply, List.getElem?_append, List.length_range'] at hj
  have := (toPerm n (BraidGroup.mk n (FreeGroup.mk v)) j).isLt
  repeat' split_ifs at hj with _
  all_goals rw [List.getElem?_range' (by omega)] at hj
  all_goals simp only [Option.some.injEq, one_mul] at hj
  all_goals split_ifs <;> omega

namespace PureBraid

variable {n : ℕ}

/-- A generator conjugated by one crossing is the renumbered one, conjugated by the twist of the
two crossing strands. -/
theorem gen_zpow_conj_A (l : ℕ) (hl : l < n - 1) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (s t : Fin n) :
    ∃ e : ℤ, gen n l ^ ε * A s t * (gen n l ^ ε)⁻¹ =
      (gen n l * gen n l) ^ e * A (toPerm n (gen n l) s) (toPerm n (gen n l) t) *
        ((gen n l * gen n l) ^ e)⁻¹ := by
  set π := toPerm n (gen n l)
  set a : Fin n := ⟨l, by omega⟩
  set b : Fin n := ⟨l + 1, by omega⟩
  have hπ : π = Equiv.swap a b := toPerm_gen hl
  have hab : a ≠ b := fun h => by simp [a, b, Fin.ext_iff] at h
  have hA : gen n l * gen n l = A a b := gen_mul_gen l (by omega)
  by_cases hst : (s = a ∧ t = b) ∨ (s = b ∧ t = a)
  · refine ⟨0, ?_⟩
    have hπst : A (π s) (π t) = gen n l * gen n l := by
      rw [hA, hπ]
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [A_symm b a]
    have hst' : A s t = gen n l * gen n l := by
      rw [hA]
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [A_symm b a]
    rw [hπst, hst']
    rcases hε with rfl | rfl
    · simp; group
    · simp
  have key : ∀ x y : Fin n, x ≠ b → y ≠ b →
      gen n l * A x y * (gen n l)⁻¹ = A (π x) (π y) := fun x y hx hy =>
    gen_conj_A_of_ne l hl (fun h => hx (Fin.ext h)) fun h => hy (Fin.ext h)
  have hinv : ∀ x, π (π x) = x := fun x => by rw [hπ, Equiv.swap_apply_self]
  by_cases h : s ≠ b ∧ t ≠ b
  · rcases hε with rfl | rfl
    · exact ⟨0, by simpa using key s t h.1 h.2⟩
    · by_cases h' : π s ≠ b ∧ π t ≠ b
      · refine ⟨0, ?_⟩
        have := key _ _ h'.1 h'.2
        rw [hinv, hinv] at this
        simp [← this]
        group
      · refine ⟨-1, ?_⟩
        rw [← key s t h.1 h.2]
        group
  · have h' : π s ≠ b ∧ π t ≠ b := by
      rw [hπ]
      refine ⟨fun e => ?_, fun e => ?_⟩ <;>
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e <;> subst e <;>
        simp only [not_and_or, not_not] at h <;> rcases h with h | h <;>
        first
          | exact hab h
          | exact hst (Or.inl ⟨rfl, h⟩)
          | exact hst (Or.inr ⟨h, rfl⟩)
    have := key _ _ h'.1 h'.2
    rw [hinv, hinv] at this
    rcases hε with rfl | rfl
    · refine ⟨1, ?_⟩
      rw [← this]
      group
    · refine ⟨0, ?_⟩
      rw [← this]
      group

/-- **Conjugation by crossings of forgotten strands renumbers**, up to forgetting. -/
theorem forget_conj {W : Finset (Fin n)} {r : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n)}
    (hr : ∀ a b : Fin n, ∀ x : ↥(PureBraidGroup n), (x : BraidGroup n) = A a b →
      r x = if a ∈ W ∨ b ∈ W then 1 else x) :
    ∀ (v : List (Fin (n - 1) × Bool)),
      CrossingsMeet (positions v)
        (List.ofFn fun j => decide (toPerm n (BraidGroup.mk n (FreeGroup.mk v)) j ∈ W)) →
      ∀ s t, r (MulAut.conjNormal (BraidGroup.mk n (FreeGroup.mk v)) ⟨A s t, A_mem s t⟩) =
        r ⟨A (toPerm n (BraidGroup.mk n (FreeGroup.mk v)) s)
          (toPerm n (BraidGroup.mk n (FreeGroup.mk v)) t), A_mem _ _⟩ := by
  intro v
  induction v using List.reverseRecOn with
  | nil =>
    intro _ s t
    congr 1
    refine Subtype.ext ?_
    rw [show FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 from rfl]
    simp
  | append_singleton v c ih =>
    obtain ⟨i, p⟩ := c
    set B := BraidGroup.mk n (FreeGroup.mk v) with hB
    set g := gen n i.val with hg
    have hc : BraidGroup.mk n (FreeGroup.mk [(i, p)]) = g ^ (if p then (1 : ℤ) else -1) := by
      rw [hg, gen_of_lt i.isLt]
      cases p
      · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv]
        simp
      · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl]
        simp
    have hBg : BraidGroup.mk n (FreeGroup.mk (v ++ [(i, p)])) =
        B * g ^ (if p then (1 : ℤ) else -1) := by
      rw [← hc, hB, ← FreeGroup.mul_mk, map_mul]
    have hπ : toPerm n (g ^ (if p then (1 : ℤ) else -1)) = toPerm n g := by
      cases p
      · rw [if_neg Bool.false_ne_true, zpow_neg_one, map_inv, hg, toPerm_gen i.isLt]
        exact Equiv.swap_inv _ _
      · simp
    rw [hBg]
    simp only [map_mul (toPerm n), hπ, Equiv.Perm.mul_apply]
    have hpos : positions (v ++ [(i, p)]) = ((i : ℕ), p) :: positions v := by
      simp [positions]
    rw [hpos]
    rintro ⟨hmeet, hrest⟩ s t
    have hlt : i.val + 1 < n := by have := i.isLt; omega
    have hswap : swapAt (i : ℕ)
        (List.ofFn fun j => decide (toPerm n B (toPerm n g j) ∈ W)) =
        List.ofFn fun j => decide (toPerm n B j ∈ W) := by
      rw [swapAt_ofFn]
      refine congrArg List.ofFn (funext fun j => ?_)
      simp only [Function.comp_apply, hg, toPerm_gen i.isLt]
      congr 3
      exact Equiv.swap_apply_self _ _ _
    rw [hswap] at hrest
    have ih' := ih hrest
    set a : Fin n := ⟨i.val, by omega⟩
    set b : Fin n := ⟨i.val + 1, hlt⟩
    have htw : r (MulAut.conjNormal B ⟨A a b, A_mem a b⟩) = 1 := by
      rw [ih' a b, hr _ _ _ rfl, if_pos]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt,
        show i.val < n by omega, dif_pos, Option.getD_some, decide_eq_true_eq, hg,
        toPerm_gen i.isLt] at hmeet
      rcases hmeet with h | h
      · right; simpa [a, b] using h
      · left; simpa [a, b] using h
    obtain ⟨e, he⟩ := gen_zpow_conj_A i.val i.isLt (if p then (1 : ℤ) else -1)
      (by cases p <;> simp) s t
    have hstep : MulAut.conjNormal (B * g ^ (if p then (1 : ℤ) else -1))
        (⟨A s t, A_mem s t⟩ : ↥(PureBraidGroup n)) =
        MulAut.conjNormal B ((⟨A a b, A_mem a b⟩ : ↥(PureBraidGroup n)) ^ e *
          ⟨A (toPerm n g s) (toPerm n g t), A_mem _ _⟩ *
            ((⟨A a b, A_mem a b⟩ : ↥(PureBraidGroup n)) ^ e)⁻¹) := by
      rw [map_mul, MulAut.mul_apply]
      refine congrArg _ (Subtype.ext ?_)
      rw [MulAut.conjNormal_apply, he, gen_mul_gen i.val hlt]
      rfl
    rw [hstep]
    simp only [map_mul, map_zpow, map_inv, htw, one_zpow, one_mul, inv_one, mul_one]
    exact ih' _ _

end PureBraid

end FiniteTypeFoundations

end
