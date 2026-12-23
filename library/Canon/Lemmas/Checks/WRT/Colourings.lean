/-
The number of colourings of a banded graph is the dimension of the space of its surface.
-/
import Canon.WRT.Colouring
import Canon.Lemmas.Verlinde.SineSums
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# The number of colourings of a banded graph

In a handlebody the colourings of any banded graph to which the handlebody retracts index a basis of
the space of the boundary surface.  So their number can depend on the surface, its banded points and
the level only, and has to be the dimension of that space.  This is proved here for
`WRT.colourings`: it fails for colourings without the bound on the sum at a vertex, and for odd
levels without the condition that the colours are even.

## Main statements

* `Checks.Colourings.ncard_colourings_two_mul`: the number at an even level, by Verlinde's formula;
* `Checks.Colourings.ncard_colourings_odd`: the number at an odd level;
* `Checks.Colourings.ncard_colourings_eq_of_genus_eq`: it does not depend on the graph.
-/

open Finset

namespace Checks.Colourings

/-- The incidences of a finite connected graph with at least one vertex of degree three, all its
other vertices being ends at banded points. -/
structure IsGraph {V E P : Type*} [Fintype V] [Fintype P] [DecidableEq E]
    (ends : V → Fin 3 → E) (leg : P → E) : Prop where
  /-- There is a vertex. -/
  nonempty : Nonempty V
  /-- Every edge has two ends. -/
  card_halfEdges (e : E) :
    #{h : (V × Fin 3) ⊕ P | Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg h = e} = 2
  /-- Every edge ends at a vertex of degree three. -/
  exists_end (e : E) : ∃ v i, ends v i = e
  /-- Two vertices are joined by a chain of edges. -/
  connected (v v' : V) :
    Relation.ReflTransGen (fun v v' => ∃ i i', ends v i = ends v' i') v v'

section graph

variable {V E P : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype P] [DecidableEq P]
  {ends : V → Fin 3 → E} {leg : P → E}

/-- An edge that ends at a vertex has one other end. -/
theorem IsGraph.exists_other (h : IsGraph ends leg) (v : V) (i : Fin 3) :
    ∃ k : (V × Fin 3) ⊕ P, k ≠ Sum.inl (v, i) ∧
      ({x : (V × Fin 3) ⊕ P | Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg x = ends v i} :
        Finset _) = {Sum.inl (v, i), k} := by
  obtain ⟨x, y, hxy, hs⟩ := card_eq_two.1 (h.card_halfEdges (ends v i))
  have hm : (Sum.inl (v, i) : (V × Fin 3) ⊕ P) ∈ ({x, y} : Finset _) := by
    rw [← hs]; simp
  rcases mem_insert.1 hm with rfl | hy
  · exact ⟨y, hxy.symm, hs⟩
  · obtain rfl := mem_singleton.1 hy
    exact ⟨x, hxy, by rw [hs, pair_comm]⟩

omit [DecidableEq V] [DecidableEq P] in
/-- Different banded points lie at different edges. -/
theorem IsGraph.injective_leg (h : IsGraph ends leg) : Function.Injective leg := by
  classical
  intro x y hxy
  obtain ⟨v, i, hv⟩ := h.exists_end (leg x)
  obtain ⟨k, -, hs⟩ := h.exists_other v i
  have hx : (Sum.inr x : (V × Fin 3) ⊕ P) ∈ ({Sum.inl (v, i), k} : Finset _) := by
    rw [← hs]; simp [hv]
  have hy : (Sum.inr y : (V × Fin 3) ⊕ P) ∈ ({Sum.inl (v, i), k} : Finset _) := by
    rw [← hs]; simp [hv, hxy]
  simp only [mem_insert, mem_singleton, reduceCtorEq, false_or] at hx hy
  exact Sum.inr_injective (hx.trans hy.symm)

omit [DecidableEq V] [DecidableEq P] in
/-- The edges have twice as many ends as there are edges. -/
theorem IsGraph.two_mul_card [Fintype E] (h : IsGraph ends leg) :
    2 * Fintype.card E = 3 * Fintype.card V + Fintype.card P := by
  have := card_eq_sum_card_fiberwise (s := (univ : Finset ((V × Fin 3) ⊕ P))) (t := univ)
    (f := Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg) fun _ _ => mem_univ _
  simp only [h.card_halfEdges, sum_const, card_univ, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul] at this
  omega

variable {A J : Type*} [Fintype A] [DecidableEq A] {S : A → J → ℝ} {κ : ℝ}

/-- The factor of an end of an edge of colour `a`: an entry of `S` at a vertex, and at a banded
point the condition that `a` is its colour. -/
def weight (S : A → J → ℝ) (c : P → A) (F : V → J) : (V × Fin 3) ⊕ P → A → ℝ :=
  Sum.elim (fun q a => S a (F q.1)) fun x a => if a = c x then 1 else 0

/-- The sum over the colours of one edge, with the same label at its two ends. -/
theorem sum_weight_const [DecidableEq J] (h : IsGraph ends leg)
    (hS : ∀ j k, ∑ a, S a j * S a k = if j = k then κ else 0) (c : P → A) (j : J) (e : E) :
    ∑ a, ∏ k with Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg k = e,
        weight S c (fun _ => j) k a =
      (∏ x with leg x = e, S (c x) j) * if e ∈ univ.image leg then 1 else κ := by
  obtain ⟨v, i, rfl⟩ := h.exists_end e
  obtain ⟨k, hk, hs⟩ := h.exists_other v i
  simp only [hs, prod_pair hk.symm]
  rcases k with q | x
  · have hn (x : P) : leg x ≠ ends v i := fun hx => by
      have : (Sum.inr x : (V × Fin 3) ⊕ P) ∈ ({Sum.inl (v, i), Sum.inl q} : Finset _) := by
        rw [← hs]; simp [hx]
      simp at this
    rw [filter_false_of_mem fun x _ => hn x, prod_empty, if_neg (by simpa using hn), one_mul]
    simpa [weight] using hS j j
  · have hx : leg x = ends v i := by
      have : (Sum.inr x : (V × Fin 3) ⊕ P) ∈ ({Sum.inl (v, i), Sum.inr x} : Finset _) := by simp
      rw [← hs] at this
      simpa using this
    have hf : ({y | leg y = ends v i} : Finset P) = {x} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hy => h.injective_leg (hy.trans hx.symm), fun hy => hy ▸ hx⟩
    rw [hf, prod_singleton, if_pos (mem_image.2 ⟨x, mem_univ _, hx⟩), mul_one]
    simp [weight]

/-- The sum over the colours of one edge, with different labels at its two ends. -/
theorem sum_weight_eq_zero [DecidableEq J] (h : IsGraph ends leg)
    (hS : ∀ j k, ∑ a, S a j * S a k = if j = k then κ else 0) (c : P → A) (F : V → J)
    {v v' : V} {i i' : Fin 3} (he : ends v i = ends v' i') (hF : F v ≠ F v') :
    ∑ a, ∏ k with Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg k = ends v i,
        weight S c F k a = 0 := by
  obtain ⟨k, hk, hs⟩ := h.exists_other v i
  have hm : (Sum.inl (v', i') : (V × Fin 3) ⊕ P) ∈ ({Sum.inl (v, i), k} : Finset _) := by
    rw [← hs]; simp [he]
  obtain rfl : k = Sum.inl (v', i') := by
    rcases mem_insert.1 hm with h' | h'
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
      exact absurd (congrArg F h'.1.symm) hF
    · exact (mem_singleton.1 h').symm
  simp only [hs, prod_pair hk.symm]
  simpa [weight, hF] using hS (F v) (F v')

omit [DecidableEq V] [DecidableEq P] in
/-- **The state sum of a graph**, with the fusion coefficients at its vertices, for orthogonal
columns of `S`. -/
theorem sum_colours [Fintype E] [Fintype J] [DecidableEq J] (h : IsGraph ends leg)
    (hS : ∀ j k, ∑ a, S a j * S a k = if j = k then κ else 0) (D : J → ℝ) (c : P → A) :
    ∑ σ : E → A, (∏ v, ∑ j, D j * ∏ i, S (σ (ends v i)) j) *
        ∏ x, (if σ (leg x) = c x then (1 : ℝ) else 0) =
      ∑ j, D j ^ Fintype.card V * κ ^ (Fintype.card E - Fintype.card P) * ∏ x, S (c x) j := by
  classical
  have h₁ (σ : E → A) : (∏ v, ∑ j, D j * ∏ i, S (σ (ends v i)) j) *
        ∏ x, (if σ (leg x) = c x then (1 : ℝ) else 0) =
      ∑ F : V → J, (∏ v, D (F v)) * ∏ e, ∏ k with
        Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg k = e, weight S c F k (σ e) := by
    rw [prod_univ_sum, Fintype.piFinset_univ, sum_mul]
    refine sum_congr rfl fun F _ => ?_
    rw [prod_mul_distrib, mul_assoc]
    congr 1
    have h₂ : ∏ e, ∏ k with Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg k = e,
        weight S c F k (σ e) = ∏ k, weight S c F k
          (σ (Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg k)) := by
      rw [← prod_fiberwise univ (Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg)]
      refine prod_congr rfl fun e _ => prod_congr rfl fun k hk => ?_
      rw [(mem_filter.1 hk).2]
    rw [h₂, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp [weight]
  simp only [h₁]
  rw [sum_comm]
  simp only [← mul_sum]
  have h₃ (F : V → J) : ∑ σ : E → A, ∏ e, ∏ k with
        Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg k = e, weight S c F k (σ e) =
      ∏ e, ∑ a, ∏ k with
        Sum.elim (fun q : V × Fin 3 => ends q.1 q.2) leg k = e, weight S c F k a := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  simp only [h₃]
  symm
  obtain ⟨v₀⟩ := h.nonempty
  refine Fintype.sum_of_injective (fun j _ => j) (fun j k hjk => congrFun hjk v₀)
    _ _ (fun F hF => ?_) fun j => ?_
  · obtain ⟨v, v', i, i', he, hv⟩ : ∃ v v' i i', ends v i = ends v' i' ∧ F v ≠ F v' := by
      by_contra hc
      push Not at hc
      refine hF ⟨F v₀, funext fun v => ?_⟩
      have := h.connected v₀ v
      induction this with
      | refl => rfl
      | tail _ hs ih => obtain ⟨i, i', he⟩ := hs; exact ih.trans (hc _ _ i i' he)
    rw [prod_eq_zero (mem_univ (ends v i)) (sum_weight_eq_zero h hS c F he hv), mul_zero]
  · simp only [sum_weight_const h hS, prod_mul_distrib, prod_const, card_univ]
    rw [prod_fiberwise univ leg, prod_ite, prod_const_one, one_mul, prod_const, mul_comm (∏ _, _),
      ← mul_assoc]
    congr 3
    rw [← sdiff_eq_filter, card_univ_sdiff, card_image_of_injective _ h.injective_leg, card_univ]

end graph

/-- **The fusion rule** of the colours at a level, as a sum over the labels. -/
theorem sum_sin_mul_sin_mul_sin {r a : ℕ} (ha : 0 < a) (har : a < r) {b c : ℕ} (hb : b ≤ r)
    (hc : c ≤ r) :
    ∑ j ∈ range r, Real.sin (Real.pi * a * j / r) * Real.sin (Real.pi * b * j / r) *
        Real.sin (Real.pi * c * j / r) / Real.sin (Real.pi * j / r) =
      if (a + b + c) % 2 = 1 ∧ a < b + c ∧ b < a + c ∧ c < a + b ∧ a + b + c < 2 * r
        then (r : ℝ) / 2 else 0 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (ha.trans har).ne'
  have h0 (x : ℝ) (j : ℕ) : x * Real.sin (Real.pi * r * j / r) = 0 := by
    rw [show Real.pi * r * j / r = j * Real.pi by field_simp, Real.sin_nat_mul_pi, mul_zero]
  induction b using Nat.twoStepInduction generalizing c with
  | zero =>
    rw [if_neg (by omega)]
    simp
  | one =>
    obtain rfl | hc₀ := Nat.eq_zero_or_pos c
    · rw [if_neg (by omega)]
      simp
    obtain rfl | hcr := hc.eq_or_lt
    · rw [if_neg (by omega)]
      exact sum_eq_zero fun j _ => by rw [h0, zero_div]
    rw [sum_congr rfl (g := fun j : ℕ => Real.sin (Real.pi * a * j / r) *
      Real.sin (Real.pi * c * j / r)) fun j hj => ?_,
      Verlinde.sum_sin_mul_sin_pi_div r a c ha har hc₀ hcr]
    · exact if_congr (by omega) rfl rfl
    · obtain rfl | hj₀ := Nat.eq_zero_or_pos j
      · simp
      have := (Verlinde.sin_pi_mul_div_pos j r hj₀ (mem_range.1 hj)).ne'
      rw [Nat.cast_one, mul_one]
      field_simp
  | more b ih₀ ih₁ =>
    obtain _ | c := c
    · rw [if_neg (by omega)]
      simp
    obtain hcr | hcr := hc.eq_or_lt
    · rw [if_neg (by omega), hcr]
      exact sum_eq_zero fun j _ => by rw [h0, zero_div]
    have key (j : ℕ) : Real.sin (Real.pi * a * j / r) * Real.sin (Real.pi * (b + 2 : ℕ) * j / r) *
        Real.sin (Real.pi * (c + 1 : ℕ) * j / r) / Real.sin (Real.pi * j / r) =
        Real.sin (Real.pi * a * j / r) * Real.sin (Real.pi * (b + 1 : ℕ) * j / r) *
          Real.sin (Real.pi * (c + 2 : ℕ) * j / r) / Real.sin (Real.pi * j / r) +
        Real.sin (Real.pi * a * j / r) * Real.sin (Real.pi * (b + 1 : ℕ) * j / r) *
          Real.sin (Real.pi * c * j / r) / Real.sin (Real.pi * j / r) -
        Real.sin (Real.pi * a * j / r) * Real.sin (Real.pi * b * j / r) *
          Real.sin (Real.pi * (c + 1 : ℕ) * j / r) / Real.sin (Real.pi * j / r) := by
      have e (d : ℕ) : Real.sin (Real.pi * (d + 2 : ℕ) * j / r) =
          2 * Real.cos (Real.pi * j / r) * Real.sin (Real.pi * (d + 1 : ℕ) * j / r) -
            Real.sin (Real.pi * d * j / r) := by
        rw [show Real.pi * (d + 2 : ℕ) * j / r = Real.pi * (d + 1 : ℕ) * j / r + Real.pi * j / r by
            push_cast; ring,
          show Real.pi * d * j / r = Real.pi * (d + 1 : ℕ) * j / r - Real.pi * j / r by
            push_cast; ring, Real.sin_add, Real.sin_sub]
        ring
      rw [e b, e c]
      ring
    rw [sum_congr rfl fun j _ => key j, sum_sub_distrib, sum_add_distrib, ih₁ (by omega) (by omega),
      ih₁ (by omega) (by omega), ih₀ (by omega) hc]
    split_ifs <;> first | (exfalso; omega) | ring1

/-- A sum over the numbers below `2 m + 1` of a function with `f (2 m + 1 - j) = f j` is twice the
sum over the odd ones. -/
theorem sum_range_eq_two_mul {f : ℕ → ℝ} (m : ℕ) (h0 : f 0 = 0)
    (h : ∀ j, j < m → f (2 * (j + 1)) = f (2 * (m - 1 - j) + 1)) :
    ∑ j ∈ range (2 * m + 1), f j = 2 * ∑ j ∈ range m, f (2 * j + 1) := by
  have key (n : ℕ) : ∑ j ∈ range (2 * n + 1), f j =
      f 0 + ∑ j ∈ range n, f (2 * j + 1) + ∑ j ∈ range n, f (2 * (j + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ, show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
      ring
  rw [key, h0, sum_congr rfl fun j hj => h j (mem_range.1 hj),
    sum_range_reflect (fun j => f (2 * j + 1)) m]
  ring

section count

variable {V E P : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Fintype P] {ends : V → Fin 3 → E}
  {leg : P → E}

/-- The number of colourings of a graph, for colours whose fusion rule is diagonal in the basis of
the columns of `S`. -/
theorem ncard_colourings_eq {N : ℕ} (h : IsGraph ends leg) {A J : Type*} [Fintype A]
    [DecidableEq A] [Fintype J] [DecidableEq J] {ι : A → ℕ} (hι : Function.Injective ι)
    (hr : ∀ n, n ∈ Set.range ι ↔ n + 2 ≤ WRT.colourLevel N ∧ (Odd N → Even n))
    {S : A → J → ℝ} {κ : ℝ} (hS : ∀ j k, ∑ a, S a j * S a k = if j = k then κ else 0) {D : J → ℝ}
    (hD : ∀ a b c, ∑ j, D j * (S a j * S b j * S c j) =
      if TuraevViro.Admissible (WRT.colourLevel N) (ι a) (ι b) (ι c) then 1 else 0) (c : P → A) :
    ((WRT.colourings N ends leg fun x => ι (c x)).ncard : ℝ) =
      ∑ j, D j ^ Fintype.card V * κ ^ (Fintype.card E - Fintype.card P) * ∏ x, S (c x) j := by
  classical
  have hset : WRT.colourings N ends leg (fun x => ι (c x)) = (fun σ : E → A => fun e => ι (σ e)) ''
      ((univ.filter fun σ : E → A => (∀ v, TuraevViro.Admissible (WRT.colourLevel N)
        (ι (σ (ends v 0))) (ι (σ (ends v 1))) (ι (σ (ends v 2)))) ∧
          ∀ x, σ (leg x) = c x : Finset (E → A)) : Set (E → A)) := by
    ext τ
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      choose σ hσ using fun e => (hr (τ e)).2 (h₁ e)
      obtain rfl : (fun e => ι (σ e)) = τ := funext hσ
      exact ⟨σ, by simpa using ⟨h₂, fun x => hι (h₃ x)⟩, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
      exact ⟨fun e => (hr _).1 ⟨σ e, rfl⟩, hσ.1, fun x => congrArg ι (hσ.2 x)⟩
  rw [hset, Set.ncard_image_of_injective _ fun σ τ hστ => funext fun e => hι (congrFun hστ e),
    Set.ncard_coe_finset, ← sum_colours h hS D c, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Fin.prod_univ_three, hD, Finset.prod_ite_zero, prod_const_one]
  split_ifs <;> simp_all

/-- The factors of a term of the state sum, in terms of the genus. -/
theorem term_eq {κ s : ℝ} (hκ : κ ≠ 0) {nV nE nP g : ℕ} (hE : 2 * nE = 3 * nV + nP)
    (hg : nV + 2 = 2 * g + nP) (hV : 0 < nV) :
    (κ⁻¹ / s) ^ nV * κ ^ (nE - nP) = κ ^ ((g : ℤ) - 1) / s ^ (2 * g + nP - 2) := by
  have h₁ : ((nE - nP : ℕ) : ℤ) = nV + ((g : ℤ) - 1) := by omega
  rw [← zpow_natCast κ (nE - nP), h₁, zpow_add₀ hκ, show 2 * g + nP - 2 = nV by omega, div_pow,
    inv_pow, zpow_natCast]
  field_simp

/-- **The Verlinde formula at an even level.**  The number of colourings at the level `2 r` of a
connected graph of genus `g` is the dimension of the space of the surface of genus `g` with its
banded points, in the `SU(2)` theory; it does not depend on the graph. -/
theorem ncard_colourings_two_mul (h : IsGraph ends leg) {r g : ℕ} (hr : 2 ≤ r)
    (hg : Fintype.card V + 2 = 2 * g + Fintype.card P) {colour : P → ℕ}
    (hc : ∀ x, colour x + 2 ≤ r) :
    ((WRT.colourings (2 * r) ends leg colour).ncard : ℝ) = ∑ j ∈ Ico 1 r,
      ((r : ℝ) / 2) ^ ((g : ℤ) - 1) * (∏ x, Real.sin (Real.pi * (colour x + 1 : ℕ) * j / r)) /
        Real.sin (Real.pi * j / r) ^ (2 * g + Fintype.card P - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hlev : WRT.colourLevel (2 * (m + 1)) = m + 1 := by
    simp [WRT.colourLevel, Nat.not_odd_iff_even]
  have hκ : ((m + 1 : ℕ) : ℝ) / 2 ≠ 0 := by positivity
  have := h.nonempty
  let S (a j : Fin m) : ℝ := Real.sin (Real.pi * (a + 1 : ℕ) * (j + 1 : ℕ) / (m + 1 : ℕ))
  have hS (j k : Fin m) : ∑ a, S a j * S a k = if j = k then ((m + 1 : ℕ) : ℝ) / 2 else 0 := by
    have := Verlinde.sum_sin_mul_sin_pi_div (m + 1) (j + 1) (k + 1) (by omega) (by omega)
      (by omega) (by omega)
    rw [sum_range_succ'] at this
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, add_zero] at this
    rw [Fin.sum_univ_eq_sum_range (fun a => Real.sin (Real.pi * (a + 1 : ℕ) * (j + 1 : ℕ) /
      (m + 1 : ℕ)) * Real.sin (Real.pi * (a + 1 : ℕ) * (k + 1 : ℕ) / (m + 1 : ℕ)))]
    rw [sum_congr rfl fun a _ => by
      rw [mul_right_comm Real.pi, mul_right_comm Real.pi ((a + 1 : ℕ) : ℝ)], this]
    exact if_congr (by rw [Fin.ext_iff]; omega) rfl rfl
  have hD (a b c : Fin m) : ∑ j : Fin m, (((m + 1 : ℕ) : ℝ) / 2)⁻¹ /
      Real.sin (Real.pi * (j + 1 : ℕ) / (m + 1 : ℕ)) * (S a j * S b j * S c j) =
        if TuraevViro.Admissible (WRT.colourLevel (2 * (m + 1))) a b c then 1 else 0 := by
    have := sum_sin_mul_sin_mul_sin (r := m + 1) (a := a + 1) (b := b + 1) (c := c + 1) (by omega)
      (by omega) (by omega) (by omega)
    rw [sum_range_succ'] at this
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, add_zero] at this
    rw [Fin.sum_univ_eq_sum_range (fun j => (((m + 1 : ℕ) : ℝ) / 2)⁻¹ /
      Real.sin (Real.pi * (j + 1 : ℕ) / (m + 1 : ℕ)) *
        (Real.sin (Real.pi * (a + 1 : ℕ) * (j + 1 : ℕ) / (m + 1 : ℕ)) *
          Real.sin (Real.pi * (b + 1 : ℕ) * (j + 1 : ℕ) / (m + 1 : ℕ)) *
          Real.sin (Real.pi * (c + 1 : ℕ) * (j + 1 : ℕ) / (m + 1 : ℕ))))]
    rw [sum_congr rfl fun j _ => show _ = (((m + 1 : ℕ) : ℝ) / 2)⁻¹ * _ from
      (div_mul_eq_mul_div _ _ _).trans (mul_div_assoc _ _ _), ← mul_sum, this, mul_ite, mul_zero,
      inv_mul_cancel₀ hκ, hlev]
    refine if_congr ?_ rfl rfl
    rw [TuraevViro.Admissible, Nat.even_iff]
    omega
  have key := ncard_colourings_eq h (N := 2 * (m + 1)) (ι := fun a : Fin m => (a : ℕ))
    Fin.val_injective (fun n => ?_) hS hD fun x => ⟨colour x, by have := hc x; omega⟩
  · rw [key, sum_Ico_eq_sum_range, Fin.sum_univ_eq_sum_range (fun j => ((((m + 1 : ℕ) : ℝ) / 2)⁻¹ /
      Real.sin (Real.pi * (j + 1 : ℕ) / (m + 1 : ℕ))) ^ Fintype.card V *
        (((m + 1 : ℕ) : ℝ) / 2) ^ (Fintype.card E - Fintype.card P) *
          ∏ x, Real.sin (Real.pi * (colour x + 1 : ℕ) * (j + 1 : ℕ) / (m + 1 : ℕ))),
      Nat.add_sub_cancel]
    refine sum_congr rfl fun j _ => ?_
    rw [term_eq hκ h.two_mul_card hg Fintype.card_pos, add_comm 1 j, div_mul_eq_mul_div]
  · rw [hlev]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨by have := a.2; dsimp only; omega,
        fun h => absurd (even_two_mul _) (Nat.not_even_iff_odd.2 h)⟩
    · rintro ⟨hn, -⟩
      exact ⟨⟨n, by omega⟩, rfl⟩

/-- For an odd multiple the sine is the same at `j` and at `2 m + 1 - j`. -/
theorem sin_odd_reflect (a : ℕ) {m i : ℕ} (hi : i < m) :
    Real.sin (Real.pi * (2 * a + 1 : ℕ) * (2 * (i + 1) : ℕ) / (2 * m + 1 : ℕ)) =
      Real.sin (Real.pi * (2 * a + 1 : ℕ) * (2 * (m - 1 - i) + 1 : ℕ) / (2 * m + 1 : ℕ)) := by
  have hm : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h₁ : ((2 * (m - 1 - i) + 1 : ℕ) : ℝ) = (2 * m + 1 : ℕ) - (2 * (i + 1) : ℕ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by omega : 2 * (m - 1 - i) + 1 + 2 * (i + 1) = 2 * m + 1)
  have h₂ : Real.pi * (2 * a + 1 : ℕ) * (2 * (m - 1 - i) + 1 : ℕ) / (2 * m + 1 : ℕ) =
      (2 * a + 1 : ℕ) * Real.pi -
        Real.pi * (2 * a + 1 : ℕ) * (2 * (i + 1) : ℕ) / (2 * m + 1 : ℕ) := by
    rw [h₁]
    field_simp
  rw [h₂, Real.sin_nat_mul_pi_sub, Odd.neg_one_pow ⟨a, rfl⟩, neg_one_mul, neg_neg]

/-- **The Verlinde formula at an odd level.**  The number of colourings at the level `2 m + 1` of a
connected graph of genus `g` is the dimension of the space of the surface of genus `g` with its
banded points, in the `SO(3)` theory; it does not depend on the graph. -/
theorem ncard_colourings_odd (h : IsGraph ends leg) {m g : ℕ} (hm : 1 ≤ m)
    (hg : Fintype.card V + 2 = 2 * g + Fintype.card P) {colour : P → ℕ}
    (hc : ∀ x, colour x < 2 * m ∧ Even (colour x)) :
    ((WRT.colourings (2 * m + 1) ends leg colour).ncard : ℝ) = ∑ j ∈ range m,
      (((2 * m + 1 : ℕ) : ℝ) / 4) ^ ((g : ℤ) - 1) *
        (∏ x, Real.sin (Real.pi * (colour x + 1 : ℕ) * (2 * j + 1 : ℕ) / (2 * m + 1 : ℕ))) /
          Real.sin (Real.pi * (2 * j + 1 : ℕ) / (2 * m + 1 : ℕ)) ^
            (2 * g + Fintype.card P - 2) := by
  have hlev : WRT.colourLevel (2 * m + 1) = 2 * m + 1 := if_pos ⟨m, rfl⟩
  have hκ : ((2 * m + 1 : ℕ) : ℝ) / 4 ≠ 0 := by positivity
  have := h.nonempty
  let S (a j : Fin m) : ℝ :=
    Real.sin (Real.pi * (2 * a + 1 : ℕ) * (2 * j + 1 : ℕ) / (2 * m + 1 : ℕ))
  have hS (j k : Fin m) : ∑ a, S a j * S a k = if j = k then ((2 * m + 1 : ℕ) : ℝ) / 4 else 0 := by
    have := Verlinde.sum_sin_mul_sin_pi_div (2 * m + 1) (2 * j + 1) (2 * k + 1) (by omega)
      (by omega) (by omega) (by omega)
    rw [sum_range_eq_two_mul m (by simp) fun i hi => by
      rw [sin_odd_reflect _ hi, sin_odd_reflect _ hi], mul_comm, ← eq_div_iff two_ne_zero] at this
    rw [Fin.sum_univ_eq_sum_range (fun a => Real.sin (Real.pi * (2 * a + 1 : ℕ) * (2 * j + 1 : ℕ) /
      (2 * m + 1 : ℕ)) * Real.sin (Real.pi * (2 * a + 1 : ℕ) * (2 * k + 1 : ℕ) / (2 * m + 1 : ℕ))),
      sum_congr rfl fun a _ => by
        rw [mul_right_comm Real.pi, mul_right_comm Real.pi ((2 * a + 1 : ℕ) : ℝ)]]
    rw [this, ite_div, zero_div]
    exact if_congr (by rw [Fin.ext_iff]; omega) (by ring) rfl
  have hD (a b c : Fin m) : ∑ j : Fin m, (((2 * m + 1 : ℕ) : ℝ) / 4)⁻¹ /
      Real.sin (Real.pi * (2 * j + 1 : ℕ) / (2 * m + 1 : ℕ)) * (S a j * S b j * S c j) =
        if TuraevViro.Admissible (WRT.colourLevel (2 * m + 1)) (2 * a) (2 * b) (2 * c)
          then 1 else 0 := by
    have := sum_sin_mul_sin_mul_sin (r := 2 * m + 1) (a := 2 * a + 1) (b := 2 * b + 1)
      (c := 2 * c + 1) (by omega) (by omega) (by omega) (by omega)
    rw [sum_range_eq_two_mul m (by simp) fun i hi => by
      have := sin_odd_reflect 0 hi
      rw [mul_zero, zero_add, Nat.cast_one, mul_one] at this
      rw [sin_odd_reflect _ hi, sin_odd_reflect _ hi, sin_odd_reflect _ hi, this], mul_comm,
      ← eq_div_iff two_ne_zero] at this
    rw [Fin.sum_univ_eq_sum_range (fun j => (((2 * m + 1 : ℕ) : ℝ) / 4)⁻¹ /
      Real.sin (Real.pi * (2 * j + 1 : ℕ) / (2 * m + 1 : ℕ)) *
        (Real.sin (Real.pi * (2 * a + 1 : ℕ) * (2 * j + 1 : ℕ) / (2 * m + 1 : ℕ)) *
          Real.sin (Real.pi * (2 * b + 1 : ℕ) * (2 * j + 1 : ℕ) / (2 * m + 1 : ℕ)) *
          Real.sin (Real.pi * (2 * c + 1 : ℕ) * (2 * j + 1 : ℕ) / (2 * m + 1 : ℕ))))]
    rw [sum_congr rfl fun j _ => show _ = (((2 * m + 1 : ℕ) : ℝ) / 4)⁻¹ * _ from
      (div_mul_eq_mul_div _ _ _).trans (mul_div_assoc _ _ _), ← mul_sum, this, ite_div, mul_ite,
      zero_div, mul_zero, hlev, div_div, show (2 : ℝ) * 2 = 4 by norm_num, inv_mul_cancel₀ hκ]
    refine if_congr ?_ rfl rfl
    rw [TuraevViro.Admissible, Nat.even_iff]
    omega
  have key := ncard_colourings_eq h (N := 2 * m + 1) (ι := fun a : Fin m => 2 * (a : ℕ))
    (fun a b hab => Fin.ext (by simpa using hab)) (fun n => ?_) hS hD
    fun x => ⟨colour x / 2, by have := (hc x).1; omega⟩
  · have hx (x : P) : 2 * (colour x / 2) = colour x := Nat.two_mul_div_two_of_even (hc x).2
    simp only [hx] at key
    rw [key, Fin.sum_univ_eq_sum_range (fun j => ((((2 * m + 1 : ℕ) : ℝ) / 4)⁻¹ /
      Real.sin (Real.pi * (2 * j + 1 : ℕ) / (2 * m + 1 : ℕ))) ^ Fintype.card V *
        (((2 * m + 1 : ℕ) : ℝ) / 4) ^ (Fintype.card E - Fintype.card P) *
          ∏ x, Real.sin (Real.pi * (2 * (colour x / 2) + 1 : ℕ) * (2 * j + 1 : ℕ) /
            (2 * m + 1 : ℕ)))]
    refine sum_congr rfl fun j _ => ?_
    simp only [hx]
    rw [term_eq hκ h.two_mul_card hg Fintype.card_pos, div_mul_eq_mul_div]
  · rw [hlev]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨by have := a.2; dsimp only; omega, fun _ => even_two_mul _⟩
    · rintro ⟨hn, he⟩
      obtain ⟨k, rfl⟩ := (he ⟨m, rfl⟩).two_dvd
      exact ⟨⟨k, by omega⟩, rfl⟩

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype P] in
/-- Without colours, or with a wrong colour at a banded point, there is no colouring. -/
theorem colourings_eq_empty [Nonempty V] {N : ℕ} {colour : P → ℕ}
    (hn : ¬ (2 ≤ WRT.colourLevel N ∧
      ∀ x, colour x + 2 ≤ WRT.colourLevel N ∧ (Odd N → Even (colour x)))) :
    WRT.colourings N ends leg colour = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hσ => hn
    ⟨by have := (hσ.1 (ends (Classical.arbitrary V) 0)).1; omega, fun x => hσ.2.2 x ▸ hσ.1 (leg x)⟩

/-- **The number of colourings does not depend on the graph**, but on its genus, the colours at the
banded points and the level only. -/
theorem ncard_colourings_eq_of_genus_eq {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq E']
    {ends' : V' → Fin 3 → E'} {leg' : P → E'} (h : IsGraph ends leg) (h' : IsGraph ends' leg')
    {g : ℕ} (hg : Fintype.card V + 2 = 2 * g + Fintype.card P)
    (hg' : Fintype.card V' + 2 = 2 * g + Fintype.card P) (N : ℕ) (colour : P → ℕ) :
    (WRT.colourings N ends leg colour).ncard = (WRT.colourings N ends' leg' colour).ncard := by
  have := h.nonempty
  have := h'.nonempty
  by_cases hn : 2 ≤ WRT.colourLevel N ∧
    ∀ x, colour x + 2 ≤ WRT.colourLevel N ∧ (Odd N → Even (colour x))
  swap
  · rw [colourings_eq_empty hn, colourings_eq_empty hn, Set.ncard_empty, Set.ncard_empty]
  obtain ⟨hn, hc⟩ := hn
  rw [← Nat.cast_inj (R := ℝ)]
  obtain ⟨m, rfl⟩ | ⟨r, rfl⟩ := (Nat.even_or_odd N).symm
  · have hlev : WRT.colourLevel (2 * m + 1) = 2 * m + 1 := if_pos ⟨m, rfl⟩
    rw [hlev] at hn hc
    have hc' (x : P) : colour x < 2 * m ∧ Even (colour x) :=
      ⟨by have := (hc x).1; omega, (hc x).2 ⟨m, rfl⟩⟩
    rw [ncard_colourings_odd h (by omega) hg hc', ncard_colourings_odd h' (by omega) hg' hc']
  · have hlev : WRT.colourLevel (r + r) = r := by
      simp [WRT.colourLevel, ← two_mul, Nat.not_odd_iff_even]
    rw [hlev] at hn hc
    rw [← two_mul, ncard_colourings_two_mul h hn hg fun x => (hc x).1,
      ncard_colourings_two_mul h' hn hg' fun x => (hc x).1]

end count

end Checks.Colourings
