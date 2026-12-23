import Canon.Braid.ExponentSum
import Canon.Export.Invariant.SeifertSurgeryBraid
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.StrandCrossings
import Canon.Lemmas.Checks.Plumbing.StarShaped
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the surgery braid of Seifert type

* the framings of one leg, of two legs and of a leg with a handle; without handles they are the
  weights of the star-shaped plumbing graph of the Seifert invariants;
* the braids of one leg, of two legs, of a long second leg, of one handle and of two handles after a
  leg;
* the linking matrix of the closure is the matrix `M` of the star-shaped plumbing graph;
* every braid of this kind is pure, and its exponent sum is twice the number of leg strands;
* the central unknot alone is the trivial braid, a leg is not.
-/

namespace Export.SeifertSurgeryBraidSanity

open Braid Braid.BraidGroup
open scoped commutatorElement

theorem framing_single_leg : seifertSurgeryFraming [[2, 3]] 0 0 = ![0, 2, 3] := by
  funext p
  fin_cases p <;> rfl

theorem framing_two_legs_handle :
    seifertSurgeryFraming [[5], [-1, 7]] 1 0 = ![0, 5, -1, 7, 0, 0] := by
  funext p
  fin_cases p <;> rfl

/-- The centre takes any integer as framing; the handles keep `0`. -/
theorem framing_central : seifertSurgeryFraming [[2], [3]] 1 (-4) = ![-4, 2, 3, 0, 0] := by
  funext p
  fin_cases p <;> rfl

theorem framing_centre_any (cs : List (List ℤ)) (h : ℕ) (b : ℤ) :
    seifertSurgeryFraming cs h b ⟨0, by omega⟩ = b :=
  rfl

/-- The Brieskorn sphere `Σ(2, 3, 7)`. -/
theorem framing_sigma237 :
    seifertSurgeryFraming [[-2], [-3], [-7]] 0 (-1) = ![-1, -2, -3, -7] := by
  funext p
  fin_cases p <;> rfl

/-- All framings in their order: the centre, the legs one after another, the handles. -/
theorem ofFn_framing (cs : List (List ℤ)) (h : ℕ) (b : ℤ) :
    List.ofFn (seifertSurgeryFraming cs h b) = b :: cs.flatten ++ List.replicate (2 * h) 0 := by
  refine List.ext_getElem (by simp; ring) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn, seifertSurgeryFraming, List.getElem_append]
  split_ifs with hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · rw [List.getElem_replicate, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi),
      Option.getD_none]

/-- The source's case: a star-shaped plumbing graph with the central weight `b`, whose arms have
the weights `-k₁, …, -k_s` for the continued fractions `k₁, …, k_s` listed in `L`, has these
framings as its weights; its last arm is the first in `L`. -/
theorem ofFn_framing_isStar {s : ℕ} {Γ : Plumbing.Graph s} {v : Fin s} {b : ℤ} {L : List (List ℤ)}
    (h : Checks.StarShaped.IsStar b Γ v L) :
    List.ofFn (seifertSurgeryFraming (L.reverse.map (List.map Neg.neg)) 0 b) =
      List.ofFn Γ.weight := by
  rw [ofFn_framing]
  induction h with
  | point => simp
  | arm k h ih =>
    rw [Plumbing.Graph.attachChain, List.ofFn_fin_append, ← ih]
    simp [List.map_ofFn]
    rfl

theorem A_zero_one : PureBraidGroup.A (n := 3) 0 1 = σ (n := 3) 0 ^ 2 :=
  PureBraidGroup.A_adjacent (n := 3) 0

theorem A_one_two : PureBraidGroup.A (n := 3) 1 2 = σ (n := 3) 1 ^ 2 :=
  PureBraidGroup.A_adjacent (n := 3) 1

theorem A_zero_two :
    PureBraidGroup.A (n := 3) 0 2 = σ (n := 3) 1 * σ (n := 3) 0 ^ 2 * (σ (n := 3) 1)⁻¹ :=
  A_zero_one ▸ PureBraidGroup.A_succ_right (n := 3) (s := 0) (t := 1) (by decide) (by decide)

theorem braid_centre_alone : seifertSurgeryBraid [] 0 = 1 := by
  simp [seifertSurgeryBraid, legsBraid, handlesBraid]

/-- A leg of two strands: centre and first strand, then first and second strand, clasp once. -/
theorem braid_chain : seifertSurgeryBraid [[2, 3]] 0 = (σ (n := 3) 0 ^ 2 * σ (n := 3) 1 ^ 2) := by
  simp [seifertSurgeryBraid, legsBraid, legBraid, handlesBraid, fullTwistAt, List.range_succ,
    ← A_zero_one, ← A_one_two]

/-- The second leg starts at the centre too, and each of its later strands clasps the one before
it. -/
theorem braid_long_second_leg :
    seifertSurgeryBraid [[2], [3, 4, 5]] 0 =
      PureBraidGroup.A (n := 5) 0 1 * (PureBraidGroup.A (n := 5) 0 2 *
        PureBraidGroup.A (n := 5) 2 3 * PureBraidGroup.A (n := 5) 3 4) := by
  simp [seifertSurgeryBraid, legsBraid, legBraid, handlesBraid, fullTwistAt, List.range_succ,
    mul_assoc]

/-- Two legs of one strand each clasp the centre. -/
theorem braid_two_legs :
    seifertSurgeryBraid [[2], [3]] 0 =
      (σ (n := 3) 0 ^ 2 * (σ (n := 3) 1 * σ (n := 3) 0 ^ 2 * (σ (n := 3) 1)⁻¹)) := by
  rw [← A_zero_two, ← A_zero_one]
  simp [seifertSurgeryBraid, legsBraid, legBraid, handlesBraid, fullTwistAt, List.range_succ]

/-- One handle is the commutator of the full twists of its two strands with the centre. -/
theorem braid_handle :
    seifertSurgeryBraid [] 1 =
      (σ (n := 3) 0 ^ 2 * (σ (n := 3) 1 * σ (n := 3) 0 ^ 2 * (σ (n := 3) 1)⁻¹) *
        (σ (n := 3) 0 ^ 2)⁻¹ * (σ (n := 3) 1 * σ (n := 3) 0 ^ 2 * (σ (n := 3) 1)⁻¹)⁻¹) := by
  rw [← A_zero_two, ← A_zero_one]
  simp [seifertSurgeryBraid, legsBraid, handlesBraid, fullTwistAt, commutatorElement_def]

/-- After a leg of two strands the handles take the following strands, a new pair for each. -/
theorem braid_leg_two_handles :
    seifertSurgeryBraid [[2, 3]] 2 =
      PureBraidGroup.A (n := 7) 0 1 * PureBraidGroup.A (n := 7) 1 2 *
        (⁅PureBraidGroup.A (n := 7) 0 3, PureBraidGroup.A (n := 7) 0 4⁆ *
          ⁅PureBraidGroup.A (n := 7) 0 5, PureBraidGroup.A (n := 7) 0 6⁆) := by
  simp [seifertSurgeryBraid, legsBraid, legBraid, handlesBraid, fullTwistAt, List.range_succ]

theorem fullTwistAt_mem (n s t : ℕ) : fullTwistAt n s t ∈ PureBraidGroup n := by
  unfold fullTwistAt
  split
  · exact PureBraidGroup.A_mem _ _
  · exact one_mem _

theorem legBraid_mem (n o l : ℕ) : legBraid n o l ∈ PureBraidGroup n :=
  list_prod_mem fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact fullTwistAt_mem _ _ _

theorem legsBraid_mem (n : ℕ) : ∀ ls o, legsBraid n ls o ∈ PureBraidGroup n
  | [], _ => one_mem _
  | _ :: ls, _ => mul_mem (legBraid_mem _ _ _) (legsBraid_mem n ls _)

theorem handlesBraid_mem (n : ℕ) : ∀ h o, handlesBraid n h o ∈ PureBraidGroup n
  | 0, _ => one_mem _
  | h + 1, _ => by
    refine mul_mem ?_ (handlesBraid_mem n h _)
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem (fullTwistAt_mem _ _ _) (fullTwistAt_mem _ _ _))
      (inv_mem (fullTwistAt_mem _ _ _))) (inv_mem (fullTwistAt_mem _ _ _))

/-- The closure has one component for each strand. -/
theorem braid_pure (cs : List (List ℤ)) (h : ℕ) :
    seifertSurgeryBraid cs h ∈ PureBraidGroup (1 + cs.flatten.length + 2 * h) :=
  mul_mem (legsBraid_mem _ _ _) (handlesBraid_mem _ _ _)

theorem exponentSum_legsBraid (n : ℕ) : ∀ ls o, o + ls.sum < n →
    exponentSum n (legsBraid n ls o) = Multiplicative.ofAdd (2 * (ls.sum : ℤ))
  | [], _, _ => by simp [legsBraid]
  | l :: ls, o, ho => by
    simp only [List.sum_cons] at ho ⊢
    have hl : ∀ j ∈ List.range l, exponentSum n
        (fullTwistAt n (if j = 0 then 0 else o + j) (o + j + 1)) = Multiplicative.ofAdd (2 : ℤ) := by
      intro j hj
      have := List.mem_range.1 hj
      rw [fullTwistAt, dif_pos ⟨by split_ifs <;> omega, by omega⟩]
      exact PureBraidGroup.exponentSum_A fun e => by
        have := congrArg Fin.val e
        simp only at this
        split_ifs at this <;> omega
    have hp : ∀ x ∈ (List.range l).map (exponentSum n ∘ fun j =>
        fullTwistAt n (if j = 0 then 0 else o + j) (o + j + 1)),
        x = Multiplicative.ofAdd (2 : ℤ) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hl j hj
    rw [legsBraid, map_mul, exponentSum_legsBraid n ls (o + l) (by omega), legBraid, map_list_prod,
      List.map_map, List.eq_replicate_of_mem hp, List.prod_replicate, List.length_map,
      List.length_range, ← ofAdd_nsmul, ← ofAdd_add]
    congr 1
    simp
    ring

theorem exponentSum_handlesBraid (n : ℕ) : ∀ h o, exponentSum n (handlesBraid n h o) = 1
  | 0, _ => map_one _
  | h + 1, _ => by
    rw [handlesBraid, map_mul, exponentSum_handlesBraid n h, mul_one, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _

/-- Every leg strand brings one positive full twist; handles have linking number zero with the
centre and with each other. -/
theorem exponentSum_eq (cs : List (List ℤ)) (h : ℕ) :
    exponentSum _ (seifertSurgeryBraid cs h) =
      Multiplicative.ofAdd (2 * (cs.flatten.length : ℤ)) := by
  rw [seifertSurgeryBraid, map_mul, exponentSum_handlesBraid, mul_one,
    exponentSum_legsBraid _ _ _ (by rw [List.length_flatten]; omega), List.length_flatten]

theorem braid_leg_ne_one (c : ℤ) : seifertSurgeryBraid [[c]] 0 ≠ 1 := fun e => by
  have := exponentSum_eq [[c]] 0
  rw [e, map_one] at this
  have := congrArg Multiplicative.toAdd this
  simp at this

/-- A full twist has two crossings between its strands and no others. -/
theorem strandCrossings_fullTwistAt {n s t : ℕ} (hst : s < t) (ht : t < n) (a b : Fin n) :
    strandCrossings (fullTwistAt n s t) a b =
      if (a.val = s ∧ b.val = t) ∨ (a.val = t ∧ b.val = s) then 2 else 0 := by
  rw [fullTwistAt, dif_pos ⟨hst.trans ht, ht⟩, strandCrossings_A (by exact hst)]
  simp only [Fin.ext_iff]

theorem legsBraid_append_singleton (n l : ℕ) : ∀ ls o,
    legsBraid n (ls ++ [l]) o = legsBraid n ls o * legBraid n (o + ls.sum) l
  | [], o => by simp [legsBraid]
  | a :: ls, o => by
    rw [List.cons_append, legsBraid, legsBraid, legsBraid_append_singleton n l ls, mul_assoc,
      List.sum_cons, add_assoc]

/-- Along a leg each strand crosses twice the one before it, the first one the centre. -/
theorem strandCrossings_legBraid {n o : ℕ} : ∀ l : ℕ, o + l < n → ∀ a b : Fin n, a < b →
    strandCrossings (legBraid n o l) a b =
      if o < b.val ∧ b.val ≤ o + l ∧ a.val = (if b.val = o + 1 then 0 else b.val - 1) then 2
      else 0
  | 0, _, a, b, _ => by
    rw [if_neg (by omega)]
    exact strandCrossings_one a b
  | l + 1, h, a, b, hab => by
    have hl : legBraid n o (l + 1) =
        legBraid n o l * fullTwistAt n (if l = 0 then 0 else o + l) (o + l + 1) := by
      simp [legBraid, List.range_succ]
    rw [hl, strandCrossings_mul_of_mem (legBraid_mem n o l),
      strandCrossings_legBraid l (by omega) a b hab,
      strandCrossings_fullTwistAt (by split_ifs <;> omega) (by omega)]
    have hab' : a.val < b.val := hab
    split_ifs <;> omega

/-- An entry of the matrix of a plumbing graph off the diagonal. -/
theorem linkingMatrix_of_ne {s : ℕ} (Γ : Plumbing.Graph s) {i j : Fin s} (h : i ≠ j) {P : Prop}
    [Decidable P] (hP : Γ.graph.Adj i j ↔ P) : Γ.linkingMatrix i j = if P then 1 else 0 := by
  classical
  rw [Plumbing.Graph.linkingMatrix, Matrix.of_apply, if_neg h]
  exact if_congr hP rfl rfl

/-- The strands of the legs cross as the vertices of the star-shaped graph are joined. -/
theorem strandCrossings_isStar {s : ℕ} {Γ : Plumbing.Graph s} {v : Fin s} {b : ℤ}
    {L : List (List ℤ)} (h : Checks.StarShaped.IsStar b Γ v L) :
    v.val = 0 ∧ s = 1 + (L.reverse.map List.length).sum ∧
      ∀ n, s ≤ n → ∀ p q : Fin n, ∀ hpq : p.val < q.val,
        strandCrossings (legsBraid n (L.reverse.map List.length) 0) p q =
          if hq : q.val < s then 2 * Γ.linkingMatrix ⟨p, hpq.trans hq⟩ ⟨q, hq⟩ else 0 := by
  classical
  induction h with
  | point =>
    refine ⟨rfl, rfl, fun n _ p q hpq => ?_⟩
    rw [dif_neg (by omega)]
    exact strandCrossings_one p q
  | @arm s Γ v L m k h ih =>
    obtain ⟨hv, hs, ih⟩ := ih
    refine ⟨hv, ?_, fun n hn p q hpq => ?_⟩
    · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, List.length_ofFn]
      omega
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.length_ofFn,
      legsBraid_append_singleton, strandCrossings_mul_of_mem (legsBraid_mem _ _ _),
      strandCrossings_legBraid _ (by omega) p q hpq, zero_add, ih n (by omega) p q hpq]
    have hne : ∀ h h', (⟨p, h⟩ : Fin (s + (m + 1))) ≠ ⟨q, h'⟩ := fun _ _ e =>
      hpq.ne (Fin.mk.inj e)
    by_cases hq : q.val < s
    · rw [dif_pos hq, dif_pos (by omega), if_neg (by omega), add_zero]
      refine congrArg (2 * ·) ((linkingMatrix_of_ne Γ (fun e => hpq.ne (Fin.mk.inj e))
        Iff.rfl).trans (linkingMatrix_of_ne _ (hne _ _) ?_).symm)
      exact Γ.adj_attachChain_castAdd_castAdd v (-k) ⟨p, hpq.trans hq⟩ ⟨q, hq⟩
    rw [dif_neg hq, zero_add]
    by_cases hq' : q.val < s + (m + 1)
    · obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), Fin.natAdd s j = ⟨q, hq'⟩ :=
        ⟨⟨q - s, by omega⟩, Fin.ext (by simp; omega)⟩
      have hj' : s + j.val = q := congrArg Fin.val hj
      rw [dif_pos hq', linkingMatrix_of_ne _ (hne _ _)
        (P := (q.val = s ∧ p.val = 0) ∨ (s ≤ p.val ∧ p.val + 1 = q.val)) ?_]
      · split_ifs <;> omega
      rw [← hj]
      by_cases hp : p.val < s
      · refine (Γ.adj_attachChain_castAdd_natAdd v (-k) ⟨p, hp⟩ j).trans ?_
        rw [Fin.ext_iff, Fin.ext_iff, hv]
        simp only [Fin.val_zero]
        omega
      · obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), Fin.natAdd s i = ⟨p, hpq.trans hq'⟩ :=
          ⟨⟨p - s, by omega⟩, Fin.ext (by simp; omega)⟩
        have hi' : s + i.val = p := congrArg Fin.val hi
        rw [← hi, Γ.adj_attachChain_natAdd_natAdd v (-k) i j]
        omega
    · rw [dif_neg hq', if_neg (by omega)]

/-- **The linking matrix is that of the plumbing graph.** For a star-shaped plumbing graph, the
matrix with the framings on the diagonal and half the crossings of the strands of the braid off it,
which are the linking numbers of its closure, is the source's matrix `M` of the graph. -/
theorem linkingMatrix_isStar {s : ℕ} {Γ : Plumbing.Graph s} {v : Fin s} {b : ℤ}
    {L : List (List ℤ)} (h : Checks.StarShaped.IsStar b Γ v L) :
    ∃ hs : 1 + (L.reverse.map (List.map Neg.neg)).flatten.length + 2 * 0 = s, ∀ p q,
      Γ.linkingMatrix (Fin.cast hs p) (Fin.cast hs q) =
        if p = q then seifertSurgeryFraming (L.reverse.map (List.map Neg.neg)) 0 b p
        else strandCrossings (seifertSurgeryBraid (L.reverse.map (List.map Neg.neg)) 0) p q / 2 := by
  have hf := ofFn_framing_isStar h
  have hs : 1 + (L.reverse.map (List.map Neg.neg)).flatten.length + 2 * 0 = s := by
    simpa using congrArg List.length hf
  have hlen : (L.reverse.map (List.map Neg.neg)).map List.length = L.reverse.map List.length := by
    simp [Function.comp_def]
  refine ⟨hs, fun p q => ?_⟩
  have key : ∀ p q : Fin (1 + (L.reverse.map (List.map Neg.neg)).flatten.length + 2 * 0), p < q →
      Γ.linkingMatrix (Fin.cast hs p) (Fin.cast hs q) =
        strandCrossings (seifertSurgeryBraid (L.reverse.map (List.map Neg.neg)) 0) p q / 2 := by
    intro p q hpq
    have h1 := (strandCrossings_isStar h).2.2 _ hs.ge p q hpq
    rw [seifertSurgeryBraid, handlesBraid, mul_one, hlen, h1, dif_pos (by omega),
      Int.mul_ediv_cancel_left _ two_ne_zero]
    rfl
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · rw [if_neg hpq.ne, key p q hpq]
  · rw [if_pos rfl, Plumbing.Graph.linkingMatrix, Matrix.of_apply, if_pos rfl]
    have h1 := List.getElem_of_eq hf (i := p.val) (by rw [List.length_ofFn]; exact p.isLt)
    rw [List.getElem_ofFn, List.getElem_ofFn] at h1
    exact h1.symm
  · rw [if_neg hpq.ne', strandCrossings_comm, ← key q p hpq]
    exact congrFun (congrFun Γ.linkingMatrix_isSymm _) _

end Export.SeifertSurgeryBraidSanity
