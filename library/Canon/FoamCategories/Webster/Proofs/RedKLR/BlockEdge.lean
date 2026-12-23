import Canon.FoamCategories.Webster.Proofs.RedKLR.PairPass
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Flip

/-!
# A block of strands modulo black strands at its edge

Take the positions of a block of strands and the span of the diagrams that consist of any diagram
of the block over a sequence with a black strand at its left edge. Modulo this span a strand that
passes the block to the right slides over the dots and crossings of the block, keeps its own dots,
and passes together with a neighbour as if that had passed alone. Nothing is asked of the block.

## Main definitions

* `FloerLinks.Webster.RedKLR.blockAlg`: the diagrams of a block.
* `FloerLinks.Webster.RedKLR.edgeSpan`: those over a black strand at its left edge.

## Main results

* `FloerLinks.Webster.RedKLR.x_mul_pass_sub_mem`,
  `FloerLinks.Webster.RedKLR.tau_mul_pass_sub_mem`: the generators of the block.
* `FloerLinks.Webster.RedKLR.x_mul_pass_sub_mem'`: the dot of the strand.
* `FloerLinks.Webster.RedKLR.tau_mul_passPair_sub_mem`: two strands.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {μ : I →₀ ℕ} {R : Set I} {q n : ℕ}

variable (P μ) in
/-- The diagrams of the block of `n` strands from position `q` on, with all idempotents. -/
def blockAlg (q n : ℕ) : Subalgebra k (KLRAlgebra P μ) :=
  Algebra.adjoin k (Set.range (e P) ∪ (x P μ '' Set.Ico q (q + n)) ∪
    (tau P μ '' {a | q ≤ a ∧ a + 1 < q + n}))

variable (P μ R) in
/-- The diagrams of the block over a sequence whose strand at the left edge is black, times
anything. -/
def edgeSpan (q n : ℕ) : Submodule k (KLRAlgebra P μ) :=
  Submodule.span k {y | ∃ u ∈ blockAlg P μ q n, ∃ w : Canon.KLR.Seq μ,
    (∃ b ∉ R, w.1[q]? = some b) ∧ ∃ r, y = u * e P w * r}

/-- The idempotents are diagrams of every block. -/
theorem e_mem_blockAlg (s : Canon.KLR.Seq μ) : e P s ∈ blockAlg P μ q n :=
  Algebra.subset_adjoin (.inl (.inl ⟨s, rfl⟩))

/-- The dots of the block. -/
theorem x_mem_blockAlg {a : ℕ} (h : q ≤ a) (h' : a < q + n) : x P μ a ∈ blockAlg P μ q n :=
  Algebra.subset_adjoin (.inl (.inr ⟨a, ⟨h, h'⟩, rfl⟩))

/-- The crossings of the block. -/
theorem tau_mem_blockAlg {a : ℕ} (h : q ≤ a) (h' : a + 1 < q + n) :
    tau P μ a ∈ blockAlg P μ q n :=
  Algebra.subset_adjoin (.inr ⟨a, ⟨h, h'⟩, rfl⟩)

/-- A pass inside the block. -/
theorem pass_mem_blockAlg {i : ℕ} (h : i < n) :
    crossingWord P μ (passLetters q i) ∈ blockAlg P μ q n :=
  list_prod_mem fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    have := mem_passLetters ha
    exact tau_mem_blockAlg this.1 (by omega)

/-- The span is stable on the right. -/
theorem mul_mem_edgeSpan {y : KLRAlgebra P μ} (hy : y ∈ edgeSpan P μ R q n)
    (r : KLRAlgebra P μ) : y * r ∈ edgeSpan P μ R q n := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, hu, w, hw, r', rfl⟩ := hy
    exact Submodule.subset_span ⟨u, hu, w, hw, r' * r, mul_assoc _ _ _⟩
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul a y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy

/-- It is stable on the left under the diagrams of the block. -/
theorem mul_mem_edgeSpan_left {u : KLRAlgebra P μ} (hu : u ∈ blockAlg P μ q n)
    {y : KLRAlgebra P μ} (hy : y ∈ edgeSpan P μ R q n) : u * y ∈ edgeSpan P μ R q n := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u', hu', w, hw, r, rfl⟩ := hy
    exact Submodule.subset_span ⟨u * u', mul_mem hu hu', w, hw, r, by simp only [mul_assoc]⟩
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hy

/-- A colour in two positions occurs twice, so it is black. -/
theorem not_mem_of_getElem?_eq (hR : ∀ c ∈ R, μ c ≤ 1) {s : Canon.KLR.Seq μ} {c : I} {p p' : ℕ}
    (hne : p ≠ p') (h : s.1[p]? = some c) (h' : s.1[p']? = some c) : c ∉ R := fun hc => by
  obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.1 h'
  have h3 : 2 ≤ s.1.count c := by
    refine List.duplicate_iff_two_le_count.1 (List.duplicate_iff_exists_distinct_get.2 ?_)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨⟨_, h1⟩, ⟨_, h2⟩, hlt, h1'.symm, h2'.symm⟩
    · exact ⟨⟨_, h2⟩, ⟨_, h1⟩, hlt, h2'.symm, h1'.symm⟩
  have := congrArg (Multiset.count c) s.2
  rw [Multiset.coe_count, Finsupp.count_toMultiset] at this
  have := hR c hc
  omega

/-- A pass in two pieces. -/
theorem crossingWord_passLetters_add (o T₁ T₂ : ℕ) :
    crossingWord P μ (passLetters o (T₁ + T₂)) =
      crossingWord P μ (passLetters (o + T₁) T₂) * crossingWord P μ (passLetters o T₁) := by
  rw [passLetters_add, crossingWord_append]

/-- The first letter of a pass. -/
theorem crossingWord_passLetters_succ (o T : ℕ) :
    crossingWord P μ (passLetters o (T + 1)) =
      crossingWord P μ (passLetters (o + 1) T) * tau P μ o := by
  simp [crossingWord, passLetters]

/-- The last letter of a pass. -/
theorem crossingWord_passLetters_succ' (o T : ℕ) :
    crossingWord P μ (passLetters o (T + 1)) =
      tau P μ (o + T) * crossingWord P μ (passLetters o T) := by
  rw [passLetters_succ]
  simp [crossingWord]

/-- A correction term lies in the span if the strand at the edge below its upper part is black. -/
theorem dividedDiff_mem_edgeSpan (p : MvPolynomial (Fin 2) k) {a : ℕ} {cA c : List ℕ}
    {B : KLRAlgebra P μ} (hB : B ∈ blockAlg P μ q n) (hxa : x P μ a ∈ blockAlg P μ q n)
    (h₁ : Commute B (x P μ (a + 1))) (h₂ : Commute B (x P μ (a + 2)))
    (hA : Commute (crossingWord P μ cA) (x P μ a)) (hAB : Commute (crossingWord P μ cA) B)
    {s : Canon.KLR.Seq μ} (hw : ∃ b ∉ R, (wordSeq (cA ++ c) s).1[q]? = some b) :
    crossingWord P μ cA * dividedDiff p (x P μ a) (x P μ (a + 1)) (x P μ (a + 2)) *
      (B * crossingWord P μ c) * e P s ∈ edgeSpan P μ R q n := by
  simp only [dividedDiff, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  refine Submodule.subset_span ⟨x P μ a ^ i * B, mul_mem (pow_mem hxa i) hB,
    wordSeq (cA ++ c) s, hw, crossingWord P μ cA *
      (x P μ (a + 2) ^ (m 0 - 1 - i) * x P μ (a + 1) ^ m 1) * crossingWord P μ c, ?_⟩
  set A := crossingWord P μ cA
  set Z := crossingWord P μ c
  set Y := x P μ (a + 2) ^ (m 0 - 1 - i) * x P μ (a + 1) ^ m 1
  have hY : Commute Y B := ((h₂.symm.pow_left _).mul_left (h₁.symm.pow_left _))
  have hYe : ∀ t, Y * e P t = e P t * Y := fun t =>
    Commute.eq (((show Commute (x P μ (a + 2)) (e P t) from x_mul_e P _ t).pow_left _).mul_left
      ((show Commute (x P μ (a + 1)) (e P t) from x_mul_e P _ t).pow_left _))
  calc A * (x P μ a ^ i * x P μ (a + 2) ^ (m 0 - 1 - i) * x P μ (a + 1) ^ m 1) * (B * Z) * e P s
      = x P μ a ^ i * B * (A * Y * (Z * e P s)) := by
        simp only [Y, mul_assoc, (hA.pow_right i).left_comm]
        rw [← mul_assoc (x P μ (a + 2) ^ _) (x P μ (a + 1) ^ _), ← mul_assoc _ B,
          show x P μ (a + 2) ^ (m 0 - 1 - i) * x P μ (a + 1) ^ m 1 * B = B * Y from hY.eq,
          mul_assoc B, hAB.left_comm]
        simp only [Y, mul_assoc]
    _ = _ := by
        rw [crossingWord_mul_e, ← mul_assoc (A * Y), mul_assoc A Y, hYe, ← mul_assoc A,
          crossingWord_mul_e, wordSeq_append]
        simp only [mul_assoc, Z, A]

section Pass

variable (hR : ∀ c ∈ R, μ c ≤ 1) (hqn : q + n < size μ) (s : Canon.KLR.Seq μ)

include hR hqn

omit hR in
/-- The colour of a strand that passes, where it has reached `q + i`. -/
theorem getElem?_pass {i : ℕ} (hi : i ≤ n) :
    (wordSeq (passLetters q i) s).1[q + i]? = s.1[q]? :=
  getElem?_wordSeq_passLetters s q i (by rw [s.length_eq]; omega)

/-- Equal neighbours on the way of a passing strand make it black. -/
theorem exists_black_of_pass {i : ℕ} (hi : i < n) {c : I}
    (h : (wordSeq (passLetters q i) s).1[q + i]? = some c)
    (h' : ∃ p, p ≠ q + i ∧ (wordSeq (passLetters q i) s).1[p]? = some c) :
    ∀ (w : List ℕ), (∀ b ∈ w, q < b) → ∃ b ∉ R, (wordSeq w s).1[q]? = some b := fun w hw => by
  obtain ⟨p, hp, hp'⟩ := h'
  refine ⟨c, not_mem_of_getElem?_eq hR hp hp' h, ?_⟩
  rw [getElem?_wordSeq_of_far w s fun b hb => by have := hw b hb; omega,
    ← getElem?_pass hqn s hi.le, h]

/-- **A dot of the block** slides under a strand that passes it. -/
theorem x_mul_pass_sub_mem {i : ℕ} (hi : i < n) :
    (x P μ (q + i) * crossingWord P μ (passLetters q n) -
      crossingWord P μ (passLetters q n) * x P μ (q + i + 1)) * e P s ∈ edgeSpan P μ R q n := by
  set cA := passLetters (q + i + 1) (n - (i + 1)) with hcA
  set A := crossingWord P μ cA
  set B := crossingWord P μ (passLetters q i)
  have hS : crossingWord P μ (passLetters q n) = A * tau P μ (q + i) * B := by
    rw [show n = i + (n - (i + 1) + 1) by omega, crossingWord_passLetters_add,
      crossingWord_passLetters_succ]
  have hlo : ∀ b ∈ cA, q + i < b := fun b hb => by have := mem_passLetters hb; omega
  have hA : Commute (x P μ (q + i)) A := commute_x_crossingWord fun b hb => by
    have := hlo b hb; omega
  have hB : Commute (x P μ (q + i + 1)) B := commute_x_crossingWord fun b hb => by
    have := mem_passLetters hb; omega
  have hAB : Commute A B := commute_crossingWord fun b hb => commute_tau_crossingWord_of_far
    fun b' hb' => by have := mem_passLetters hb'; have := hlo b hb; omega
  set M := wordSeq (passLetters q i) s
  have hlen : q + i + 1 < M.1.length := by rw [M.length_eq]; omega
  obtain ⟨l₁, l₂, c, d, hM, hl⟩ := Canon.KLR.exists_eq_append_of_lt hlen
  have hrel := x_mul_tau_left P hM hl.symm
  have e1 : (x P μ (q + i) * crossingWord P μ (passLetters q n) -
      crossingWord P μ (passLetters q n) * x P μ (q + i + 1)) * e P s =
      A * ((x P μ (q + i) * tau P μ (q + i) - tau P μ (q + i) * x P μ (q + i + 1)) * e P M) *
        B := by
    rw [hS]
    simp only [sub_mul, mul_sub, mul_assoc, hA.left_comm]
    rw [← mul_assoc B, ← hB.eq, mul_assoc, crossingWord_mul_e]
  rw [e1, hrel]
  split_ifs with h
  swap
  · simp
  rw [mul_assoc A (e P M), ← crossingWord_mul_e, ← mul_assoc, hAB.eq, mul_assoc,
    crossingWord_mul_e, ← mul_assoc]
  refine Submodule.subset_span ⟨_, pass_mem_blockAlg hi, _,
    exists_black_of_pass hR hqn s hi (c := c) ?_ ⟨q + i + 1, by omega, ?_⟩ cA
      (fun b hb => by have := hlo b hb; omega), A, rfl⟩
  · show M.1[q + i]? = _
    rw [hM, ← hl]; simp
  · show M.1[q + i + 1]? = _
    rw [hM, ← hl, h]; simp

/-- **A crossing of the block** slides under a strand that passes it. -/
theorem tau_mul_pass_sub_mem {i : ℕ} (hi : i + 1 < n) :
    (tau P μ (q + i) * crossingWord P μ (passLetters q n) -
      crossingWord P μ (passLetters q n) * tau P μ (q + i + 1)) * e P s ∈
        edgeSpan P μ R q n := by
  set a := q + i with ha
  set cA := passLetters (a + 2) (n - (i + 2)) with hcA
  set A := crossingWord P μ cA
  set B := crossingWord P μ (passLetters q i)
  have hS : crossingWord P μ (passLetters q n) =
      A * tau P μ (a + 1) * tau P μ a * B := by
    rw [show n = i + (n - (i + 2) + 1 + 1) by omega, crossingWord_passLetters_add,
      crossingWord_passLetters_succ, crossingWord_passLetters_succ]
  have hlo : ∀ b ∈ cA, a + 2 ≤ b := fun b hb => (mem_passLetters hb).1
  have hA : Commute (tau P μ a) A := commute_tau_crossingWord_of_far fun b hb => by
    have := hlo b hb; omega
  have hB : Commute (tau P μ (a + 1)) B := commute_tau_crossingWord_of_far fun b hb => by
    have := mem_passLetters hb; omega
  set M := wordSeq (passLetters q i) s
  have hlen : a + 2 < M.1.length := by rw [M.length_eq]; omega
  obtain ⟨c, hc⟩ : ∃ c, M.1[a]? = some c := ⟨M.1[a], List.getElem?_eq_getElem _⟩
  obtain ⟨d, hd⟩ : ∃ d, M.1[a + 2]? = some d := ⟨M.1[a + 2], List.getElem?_eq_getElem _⟩
  have hM : M.1 = M.1.take a ++ c :: M.1[a + 1] :: d :: M.1.drop (a + 3) := by
    obtain ⟨p0, rfl⟩ := List.getElem?_eq_some_iff.1 hc
    obtain ⟨p2, rfl⟩ := List.getElem?_eq_some_iff.1 hd
    conv_lhs => rw [← List.take_append_drop a M.1, List.drop_eq_getElem_cons p0,
      List.drop_eq_getElem_cons (show a + 1 < M.1.length by omega), List.drop_eq_getElem_cons p2]
  have hrel := braid P hM (show a = (M.1.take a).length by simp; omega)
  have e1 : (tau P μ a * crossingWord P μ (passLetters q n) -
      crossingWord P μ (passLetters q n) * tau P μ (a + 1)) * e P s =
      A * ((tau P μ a * tau P μ (a + 1) * tau P μ a -
        tau P μ (a + 1) * tau P μ a * tau P μ (a + 1)) * e P M) * B := by
    rw [hS]
    simp only [sub_mul, mul_sub, mul_assoc, hA.left_comm]
    rw [← mul_assoc B, ← hB.eq, mul_assoc, crossingWord_mul_e]
  rw [e1, hrel]
  split_ifs with h
  swap
  · simp
  rw [← mul_assoc A (dividedDiff _ _ _ _), mul_assoc _ (e P M), ← crossingWord_mul_e,
    ← mul_assoc]
  have := dividedDiff_mem_edgeSpan (P := P) (R := R) (q := q) (n := n)
    (P.Q c (M.1[a + 1])) (a := a) (cA := cA) (c := []) (s := s)
    (pass_mem_blockAlg (show i < n by omega))
    (x_mem_blockAlg (by omega) (by omega))
    ((commute_x_crossingWord fun b hb => by have := mem_passLetters hb; omega).symm)
    ((commute_x_crossingWord fun b hb => by have := mem_passLetters hb; omega).symm)
    ((commute_x_crossingWord fun b hb => by have := hlo b hb; omega).symm)
    (commute_crossingWord fun b hb => commute_tau_crossingWord_of_far fun b' hb' => by
      have := mem_passLetters hb'; have := hlo b hb; omega)
    (exists_black_of_pass hR hqn s (by omega) hc ⟨a + 2, by omega, h ▸ hd⟩ _
      fun b hb => by simp at hb; have := hlo b hb; omega)
  simpa [A, crossingWord] using this

/-- **The dot of a strand** passes the block with it. -/
theorem x_mul_pass_sub_mem' :
    (x P μ (q + n) * crossingWord P μ (passLetters q n) -
      crossingWord P μ (passLetters q n) * x P μ q) * e P s ∈ edgeSpan P μ R q n := by
  suffices h : ∀ i ≤ n, crossingWord P μ (passLetters (q + i) (n - i)) *
      (x P μ (q + i) * crossingWord P μ (passLetters q i) -
        crossingWord P μ (passLetters q i) * x P μ q) * e P s ∈ edgeSpan P μ R q n by
    simpa [crossingWord, passLetters] using h n le_rfl
  intro i
  induction i with
  | zero => intro _; simp [crossingWord, passLetters]
  | succ i ih =>
    intro hi
    set cA := passLetters (q + i + 1) (n - (i + 1))
    set A := crossingWord P μ cA
    set B := crossingWord P μ (passLetters q i)
    set τ := tau P μ (q + i)
    have e0 : crossingWord P μ (passLetters (q + i) (n - i)) = A * τ := by
      rw [show n - i = n - (i + 1) + 1 by omega, crossingWord_passLetters_succ]
    have e1 : A * (x P μ (q + (i + 1)) * (τ * B) - τ * B * x P μ q) * e P s =
        A * τ * (x P μ (q + i) * B - B * x P μ q) * e P s -
          A * ((τ * x P μ (q + i) - x P μ (q + i + 1) * τ) * e P (wordSeq (passLetters q i) s)) *
            B := by
      simp only [mul_sub, sub_mul, mul_assoc, B, ← crossingWord_mul_e, Nat.add_assoc]
      abel
    rw [crossingWord_passLetters_succ', show q + (i + 1) = q + i + 1 from rfl]
    rw [show q + (i + 1) = q + i + 1 from rfl] at e1
    rw [e1, ← e0]
    refine sub_mem (ih (by omega)) ?_
    set M := wordSeq (passLetters q i) s
    obtain ⟨l₁, l₂, c, d, hM, hl⟩ := Canon.KLR.exists_eq_append_of_lt
      (show q + i + 1 < M.1.length by rw [M.length_eq]; omega)
    rw [tau_mul_x_left P hM hl.symm]
    split_ifs with h
    swap
    · simp
    have hlo : ∀ b ∈ cA, q + i < b := fun b hb => by have := mem_passLetters hb; omega
    have hAB : Commute A B := commute_crossingWord fun b hb => commute_tau_crossingWord_of_far
      fun b' hb' => by have := mem_passLetters hb'; have := hlo b hb; omega
    rw [mul_assoc A (e P M), ← crossingWord_mul_e, ← mul_assoc, hAB.eq, mul_assoc,
      crossingWord_mul_e, ← mul_assoc]
    refine Submodule.subset_span ⟨_, pass_mem_blockAlg (by omega), _,
      exists_black_of_pass hR hqn s (i := i) (by omega) (c := c) ?_ ⟨q + i + 1, by omega, ?_⟩ cA
        (fun b hb => by have := hlo b hb; omega), A, rfl⟩
    · show M.1[q + i]? = _
      rw [hM, ← hl]; simp
    · show M.1[q + i + 1]? = _
      rw [hM, ← hl, h]; simp

/-- **Two neighbours** pass the block together as one after the other. -/
theorem tau_mul_passPair_sub_mem (hqn' : q + n + 1 < size μ) :
    (tau P μ (q + n) * (crossingWord P μ (passLetters q n) *
        crossingWord P μ (passLetters (q + 1) n)) -
      crossingWord P μ (passLetters q n) * crossingWord P μ (passLetters (q + 1) n) *
        tau P μ q) * e P s ∈ edgeSpan P μ R q n := by
  suffices h : ∀ i ≤ n,
      crossingWord P μ (passLetters (q + i) (n - i)) *
        crossingWord P μ (passLetters (q + i + 1) (n - i)) *
      (tau P μ (q + i) * (crossingWord P μ (passLetters q i) *
          crossingWord P μ (passLetters (q + 1) i)) -
        crossingWord P μ (passLetters q i) * crossingWord P μ (passLetters (q + 1) i) *
          tau P μ q) * e P s ∈ edgeSpan P μ R q n by
    simpa [crossingWord, passLetters] using h n le_rfl
  intro i
  induction i with
  | zero => intro _; simp [crossingWord, passLetters]
  | succ i ih =>
    intro hi
    set a := q + i with ha
    set cA := passLetters (a + 1) (n - (i + 1)) ++ passLetters (a + 2) (n - (i + 1)) with hcA
    set A := crossingWord P μ cA
    set B₀ := crossingWord P μ (passLetters q i)
    set B₁ := crossingWord P μ (passLetters (q + 1) i)
    have e0 : crossingWord P μ (passLetters a (n - i)) *
        crossingWord P μ (passLetters (a + 1) (n - i)) = A * (tau P μ a * tau P μ (a + 1)) := by
      rw [show n - i = n - (i + 1) + 1 by omega, crossingWord_passLetters_succ,
        crossingWord_passLetters_succ]
      simp only [A, cA, crossingWord_append, mul_assoc]
      rw [(commute_tau_crossingWord_of_far (a := a)
        (w := passLetters (a + 2) (n - (i + 1))) fun b hb => by
          have := mem_passLetters hb; omega).left_comm]
    have e2 : crossingWord P μ (passLetters (a + 1) (n - (i + 1))) *
        crossingWord P μ (passLetters (a + 1 + 1) (n - (i + 1))) = A := by
      simp [A, cA, crossingWord_append]
    have e3 : crossingWord P μ (passLetters q (i + 1)) *
        crossingWord P μ (passLetters (q + 1) (i + 1)) =
        tau P μ a * tau P μ (a + 1) * (B₀ * B₁) := by
      rw [crossingWord_passLetters_succ', crossingWord_passLetters_succ',
        show q + 1 + i = a + 1 by omega]
      simp only [mul_assoc, B₀, B₁]
      rw [(commute_tau_crossingWord_of_far (a := a + 1)
        (w := passLetters q i) fun b hb => by have := mem_passLetters hb; omega).left_comm]
    set M := wordSeq (passLetters q i ++ passLetters (q + 1) i) s with hMdef
    have e1 : A * (tau P μ (a + 1) * (tau P μ a * tau P μ (a + 1) * (B₀ * B₁)) -
          tau P μ a * tau P μ (a + 1) * (B₀ * B₁) * tau P μ q) * e P s =
        A * (tau P μ a * tau P μ (a + 1)) *
            (tau P μ a * (B₀ * B₁) - B₀ * B₁ * tau P μ q) * e P s -
          A * ((tau P μ a * tau P μ (a + 1) * tau P μ a -
            tau P μ (a + 1) * tau P μ a * tau P μ (a + 1)) * e P M) * (B₀ * B₁) := by
      have hBe : B₀ * B₁ * e P s = e P M * (B₀ * B₁) := by
        simp only [B₀, B₁, M, ← crossingWord_append, crossingWord_mul_e]
      simp only [mul_sub, sub_mul, mul_assoc] at hBe ⊢
      rw [← hBe]
      abel
    rw [show q + (i + 1) = a + 1 by omega, e2, e3, e1, ← e0]
    refine sub_mem (ih (by omega)) ?_
    have hlen : a + 2 < M.1.length := by rw [M.length_eq]; omega
    obtain ⟨c, hc⟩ : ∃ c, M.1[a]? = some c := ⟨M.1[a], List.getElem?_eq_getElem _⟩
    obtain ⟨d, hd⟩ : ∃ d, M.1[a + 2]? = some d := ⟨M.1[a + 2], List.getElem?_eq_getElem _⟩
    have hM : M.1 = M.1.take a ++ c :: M.1[a + 1] :: d :: M.1.drop (a + 3) := by
      obtain ⟨p0, rfl⟩ := List.getElem?_eq_some_iff.1 hc
      obtain ⟨p2, rfl⟩ := List.getElem?_eq_some_iff.1 hd
      conv_lhs => rw [← List.take_append_drop a M.1, List.drop_eq_getElem_cons p0,
        List.drop_eq_getElem_cons (show a + 1 < M.1.length by omega), List.drop_eq_getElem_cons p2]
    rw [braid P hM (show a = (M.1.take a).length by simp; omega)]
    split_ifs with h
    swap
    · simp
    set s₁ := wordSeq (passLetters (q + 1) i) s
    rw [← mul_assoc A (dividedDiff _ _ _ _), mul_assoc _ (e P M),
      show e P M * (B₀ * B₁) = B₀ * B₁ * e P s by
        simp only [B₀, B₁, M, ← crossingWord_append, crossingWord_mul_e], ← mul_assoc]
    have hlo : ∀ b ∈ cA, a + 1 ≤ b := fun b hb => by
      rcases List.mem_append.1 hb with hb | hb <;> have := mem_passLetters hb <;> omega
    have hM₁ : M = wordSeq (passLetters q i) s₁ := wordSeq_append _ _ _
    refine dividedDiff_mem_edgeSpan _ (pass_mem_blockAlg (show i < n by omega))
      (x_mem_blockAlg (by omega) (by omega))
      ((commute_x_crossingWord fun b hb => by have := mem_passLetters hb; omega).symm)
      ((commute_x_crossingWord fun b hb => by have := mem_passLetters hb; omega).symm)
      ((commute_x_crossingWord fun b hb => by have := hlo b hb; omega).symm)
      (commute_crossingWord fun b hb => commute_tau_crossingWord_of_far fun b' hb' => by
        have := mem_passLetters hb'; have := hlo b hb; omega) ?_
    rw [wordSeq_append]
    exact exists_black_of_pass hR hqn s₁ (by omega) (hM₁ ▸ hc)
      ⟨a + 2, by omega, hM₁ ▸ h ▸ hd⟩ cA fun b hb => by have := hlo b hb; omega

end Pass

end FloerLinks.Webster.RedKLR

end
