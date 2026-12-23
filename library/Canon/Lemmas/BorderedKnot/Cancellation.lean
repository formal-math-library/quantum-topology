/-
Cancelling pairs of generators in a type DA bimodule.
-/
import Canon.Lemmas.BorderedKnot.CancellationModule
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Cancellation gives a type DA bimodule

The sums over zigzags through cancelled pairs are finite, and they are the operations transferred
along the perturbed retraction.  Hence what remains after cancellation is a type DA bimodule,
graded by a one-manifold when the bimodule was.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.IsCancellable.cancel_op`: the operations as finite sums.
* `BorderedKnot.DAOperations.IsCancellable.isDABimodule_cancel`: the laws.
* `BorderedKnot.DAOperations.IsCancellable.isGradedBy_cancel`: the grading.
-/

open Finsupp (single)

namespace BorderedKnot

open Coefficients SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

namespace DAOperations

variable {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {Pair : X.Gen → X.Gen → Prop}

variable (X) in
/-- The zigzags of at most `n` steps that read the given inputs. -/
noncomputable def zigzagsOf : ℕ → List (PureElement m₁ k₁ S₁) →
    Finset (List (List (PureElement m₁ k₁ S₁) × X.Gen × X.Gen) × List (PureElement m₁ k₁ S₁))
  | 0, as => {([], as)}
  | n + 1, as => insert ([], as) <|
    ((Finset.range (as.length + 1)).sigma fun j => (Finset.univ : Finset X.Gen).sigma fun _ =>
      (Finset.univ : Finset X.Gen).sigma fun _ => zigzagsOf n (as.drop j)).image
        fun q => ((as.take q.1, q.2.1, q.2.2.1) :: q.2.2.2.1, q.2.2.2.2)

/-- The defining property of the zigzags of at most `n` steps. -/
theorem mem_zigzagsOf :
    ∀ (n : ℕ) (as : List (PureElement m₁ k₁ S₁))
      (p : List (List (PureElement m₁ k₁ S₁) × X.Gen × X.Gen) × List (PureElement m₁ k₁ S₁)),
      p ∈ X.zigzagsOf n as ↔ p.1.length ≤ n ∧ (p.1.map fun s => s.1).flatten ++ p.2 = as
  | 0, as, (r, last) => by
    simp only [zigzagsOf, Finset.mem_singleton, Prod.mk.injEq, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨rfl, h⟩; exact ⟨rfl, by simpa using h⟩
  | n + 1, as, (r, last) => by
    simp only [zigzagsOf, Finset.mem_insert, Finset.mem_image, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_univ, true_and, mem_zigzagsOf n, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨⟨j, t, s, r', last'⟩, ⟨-, hlen, hfl⟩, e, rfl⟩)
      · simp
      · simp only at e hlen hfl
        subst e
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        simp only [List.map_cons, List.flatten_cons, List.append_assoc, hfl, List.take_append_drop]
    · rintro ⟨hlen, hfl⟩
      rcases r with _ | ⟨⟨u, t, s⟩, r'⟩
      · exact Or.inl ⟨rfl, by simpa using hfl⟩
      · refine Or.inr ⟨⟨u.length, t, s, r', last⟩, ?_, ?_, rfl⟩
        · simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hfl
          subst hfl
          refine ⟨?_, by simpa using hlen, ?_⟩
          · simp only [List.length_append]; omega
          · simp
        · simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hfl
          subst hfl
          simp

variable (X Pair) in
/-- The sum over the zigzags of at most `n` steps. -/
noncomputable def zigzagSum (n : ℕ) (g : X.Gen) (as : List (PureElement m₁ k₁ S₁)) (h : X.Gen) :
    SliceAlgebra m₂ k₂ S₂ :=
  ∑ p ∈ X.zigzagsOf n as, X.zigzag Pair g p.1 p.2 h

/-- The sum over zigzags splits off the first step. -/
theorem zigzagSum_succ (n : ℕ) (g : X.Gen) (as : List (PureElement m₁ k₁ S₁)) (h : X.Gen) :
    X.zigzagSum Pair (n + 1) g as h = X.reduced Pair g as h +
      ∑ j ∈ Finset.range (as.length + 1), ∑ t : X.Gen, ∑ s : X.Gen,
        if Pair s t then X.reduced Pair g (as.take j) t * X.zigzagSum Pair n s (as.drop j) h
        else 0 := by
  rw [zigzagSum, zigzagsOf, Finset.sum_insert (by simp), Finset.sum_image]
  · congr 1
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hst : Pair s t
    · simp only [zigzag, hst, if_true, zigzagSum, Finset.mul_sum]
    · simp only [zigzag, hst, if_false, Finset.sum_const_zero]
  · rintro ⟨j, t, s, r, last⟩ hj ⟨j', t', s', r', last'⟩ hj' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at hj hj'
    simp only [Prod.mk.injEq, List.cons.injEq] at e
    obtain ⟨⟨⟨ej, rfl, rfl⟩, rfl⟩, rfl⟩ := e
    have hlen := congrArg List.length ej
    simp only [List.length_take] at hlen
    obtain rfl : j = j' := by omega
    rfl

/-- A bound on the number of steps of a zigzag from a generator over a number of inputs. -/
noncomputable def stepBound (Pair : X.Gen → X.Gen → Prop) (ρ : X.Gen → ℕ) (g : X.Gen) (L : ℕ) :
    ℕ :=
  L * (Finset.univ.sup ρ + 2) + if ∃ t, Pair g t then ρ g + 1 else Finset.univ.sup ρ + 2

/-- A step of a zigzag lowers the bound. -/
theorem stepBound_lt {ρ : X.Gen → ℕ}
    (hρ : ∀ {s t s' t'}, Pair s t → Pair s' t' → X.reduced Pair s [] t' ≠ 0 → ρ s' < ρ s)
    {g t s : X.Gen} (hst : Pair s t) {as u v : List (PureElement m₁ k₁ S₁)} (huv : u ++ v = as)
    (hne : X.reduced Pair g u t ≠ 0) :
    stepBound Pair ρ s v.length < stepBound Pair ρ g as.length := by
  have hR : ρ s ≤ Finset.univ.sup ρ := Finset.le_sup (Finset.mem_univ s)
  have hsrc : ∃ u, Pair s u := ⟨t, hst⟩
  subst huv
  unfold stepBound
  rw [if_pos hsrc, List.length_append]
  rcases u with _ | ⟨a, u⟩
  · simp only [List.length_nil, zero_add]
    split_ifs with hg
    · obtain ⟨t', hg⟩ := hg
      have := hρ hg hst hne
      omega
    · omega
  · have : (v.length + 1) * (Finset.univ.sup ρ + 2) ≤
        ((a :: u).length + v.length) * (Finset.univ.sup ρ + 2) :=
      Nat.mul_le_mul_right _ (by simp only [List.length_cons]; omega)
    rw [Nat.add_mul, one_mul] at this
    split_ifs <;> omega

/-- A zigzag that contributes has boundedly many steps. -/
theorem length_le_stepBound {ρ : X.Gen → ℕ}
    (hρ : ∀ {s t s' t'}, Pair s t → Pair s' t' → X.reduced Pair s [] t' ≠ 0 → ρ s' < ρ s) :
    ∀ (r : List (List (PureElement m₁ k₁ S₁) × X.Gen × X.Gen)) (g : X.Gen)
      (last : List (PureElement m₁ k₁ S₁)) (h : X.Gen), X.zigzag Pair g r last h ≠ 0 →
        r.length ≤ stepBound Pair ρ g ((r.map fun s => s.1).flatten ++ last).length
  | [], _, _, _, _ => by simp
  | (u, t, s) :: r, g, last, h, hne => by
    simp only [zigzag] at hne
    split_ifs at hne with hst
    · have h1 : X.reduced Pair g u t ≠ 0 := fun e => hne (by rw [e, zero_mul])
      have h2 := length_le_stepBound hρ r s last h fun e => hne (by rw [e, mul_zero])
      have h3 := stepBound_lt (Pair := Pair) hρ hst (v := (r.map fun s => s.1).flatten ++ last)
        rfl h1
      simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc]
      omega
    · exact absurd rfl hne

/-- The operations after cancellation are the sums over boundedly many zigzags. -/
theorem IsCancellable.cancel_op (hP : X.IsCancellable Pair) :
    ∃ ρ : X.Gen → ℕ,
      (∀ {s t s' t'}, Pair s t → Pair s' t' → X.reduced Pair s [] t' ≠ 0 → ρ s' < ρ s) ∧
      ∀ (g h : (X.cancel Pair).Gen) (as : List (PureElement m₁ k₁ S₁)) (n : ℕ),
        stepBound Pair ρ g.1 as.length ≤ n →
          (X.cancel Pair).op g as h = X.zigzagSum Pair n g.1 as h.1 := by
  obtain ⟨ρ, hρ⟩ := hP.ranked
  refine ⟨ρ, hρ, fun g h as n hn => ?_⟩
  refine (finsum_eq_sum_of_support_subset _ (s := X.zigzagsOf n as) fun p hp => ?_).trans
    (Finset.sum_congr rfl fun p hp => if_pos ((mem_zigzagsOf n as p).1 hp).2)
  rw [Function.mem_support] at hp
  split_ifs at hp with hfl
  · refine Finset.mem_coe.2 ((mem_zigzagsOf n as p).2 ⟨?_, hfl⟩)
    have := length_le_stepBound (Pair := Pair) hρ p.1 g.1 p.2 h.1 hp
    rw [hfl] at this
    omega
  · exact absurd rfl hp

/-- A nonzero element has a term. -/
theorem exists_coeff_ne_zero {m k : ℕ} {S : Finset ℕ} {a : SliceAlgebra m k S} (h : a ≠ 0) :
    ∃ b, coeff a b ≠ 0 := by
  by_contra hh
  exact h (Finsupp.ext fun b => not_not.1 fun hb => hh ⟨b, hb⟩)

/-- A term of a reduced operation is a term of the operation. -/
theorem IsCancellable.coeff_op_of_reduced (hP : X.IsCancellable Pair) {g h : X.Gen}
    {as : List (PureElement m₁ k₁ S₁)} {b : PureElement m₂ k₂ S₂}
    (hb : coeff (X.reduced Pair g as h) b ≠ 0) : coeff (X.op g as h) b ≠ 0 := by
  unfold reduced at hb
  split_ifs at hb with hc
  · by_cases he : b = PureElement.idem (X.left g)
    · subst he
      obtain ⟨rfl, hp⟩ := hc
      exact hP.arrow hp
    · intro h0
      refine hb ?_
      rw [coeff_eq, map_add, Finsupp.add_apply, ← coeff_eq, ← coeff_eq, h0, zero_add]
      exact Finsupp.single_eq_of_ne he
  · rwa [add_zero] at hb

/-- A property of the terms of the operations that composes through pairs holds for the terms of
zigzags. -/
theorem IsCancellable.zigzag_induction (hP : X.IsCancellable Pair)
    (C : X.Gen → List (PureElement m₁ k₁ S₁) → X.Gen → PureElement m₂ k₂ S₂ → Prop)
    (base : ∀ g as h b, coeff (X.op g as h) b ≠ 0 → C g as h b)
    (step : ∀ g u t s v h b₁ b₂ b, C g u t b₁ → Pair s t → C s v h b₂ →
      PureElement.mul b₁ b₂ = some b → C g (u ++ v) h b) :
    ∀ (r : List (List (PureElement m₁ k₁ S₁) × X.Gen × X.Gen)) (g : X.Gen)
      (last : List (PureElement m₁ k₁ S₁)) (h : X.Gen) (b : PureElement m₂ k₂ S₂),
      coeff (X.zigzag Pair g r last h) b ≠ 0 →
        C g ((r.map fun s => s.1).flatten ++ last) h b
  | [], g, last, h, b, hb => base g last h b (hP.coeff_op_of_reduced hb)
  | (u, t, s) :: r, g, last, h, b, hb => by
    simp only [zigzag] at hb
    split_ifs at hb with hst
    · obtain ⟨b₁, b₂, h1, h2, hm⟩ := exists_mul_of_coeff_ne_zero hb
      have := step g u t s _ h b₁ b₂ b (base g u t b₁ (hP.coeff_op_of_reduced h1)) hst
        (hP.zigzag_induction C base step r s last h b₂ h2) hm
      simpa using this
    · exact absurd rfl hb

/-- A property of the terms of the operations that composes through pairs holds after
cancellation. -/
theorem IsCancellable.cancel_induction (hP : X.IsCancellable Pair)
    (C : X.Gen → List (PureElement m₁ k₁ S₁) → X.Gen → PureElement m₂ k₂ S₂ → Prop)
    (base : ∀ g as h b, coeff (X.op g as h) b ≠ 0 → C g as h b)
    (step : ∀ g u t s v h b₁ b₂ b, C g u t b₁ → Pair s t → C s v h b₂ →
      PureElement.mul b₁ b₂ = some b → C g (u ++ v) h b)
    (g : (X.cancel Pair).Gen) (as : List (PureElement m₁ k₁ S₁)) (h : (X.cancel Pair).Gen)
    (b : PureElement m₂ k₂ S₂) (hb : coeff ((X.cancel Pair).op g as h) b ≠ 0) :
    C g.1 as h.1 b := by
  obtain ⟨ρ, -, hop⟩ := hP.cancel_op
  rw [hop g h as _ le_rfl, zigzagSum, coeff_eq, map_sum, Finsupp.finsetSum_apply] at hb
  obtain ⟨p, hp, hpb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [← ((mem_zigzagsOf _ as p).1 hp).2]
  exact hP.zigzag_induction C base step p.1 g.1 p.2 h.1 b hpb

/-- Inputs that follow on one another, one list after the other. -/
theorem composable_append {m k : ℕ} {S : Finset ℕ} :
    ∀ {x y z : IdemState m k} {as bs : List (PureElement m k S)},
      Composable x as y → Composable y bs z → Composable x (as ++ bs) z
  | _, _, _, [], _, h, h' => by obtain rfl : _ = _ := h; exact h'
  | _, _, _, _ :: _, _, h, h' => ⟨h.1, composable_append h.2 h'⟩

/-- A zigzag over an idempotent input is only the unit. -/
theorem IsCancellable.zigzag_idem (hP : X.IsCancellable Pair) (hX : X.IsDABimodule)
    {e : IdemState m₁ k₁} :
    ∀ (r : List (List (PureElement m₁ k₁ S₁) × X.Gen × X.Gen)) (g : X.Gen)
      (last : List (PureElement m₁ k₁ S₁)) (h : X.Gen), (∀ s, ¬ Pair s g) → IsUnpaired Pair h →
        PureElement.idem e ∈ (r.map fun s => s.1).flatten ++ last →
          X.zigzag Pair g r last h ≠ 0 → r = [] ∧ last = [PureElement.idem e] ∧ g = h
  | [], g, last, h, _, _, hmem, hne => by
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
    have hb := hP.coeff_op_of_reduced hb
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hmem
    rcases last with _ | ⟨a, _ | ⟨a', l⟩⟩
    · simp at hmem
    · obtain rfl : PureElement.idem e = a := by simpa using hmem
      refine ⟨rfl, rfl, by_contra fun hgh => hb ?_⟩
      have hc := hX.incoming g [PureElement.idem e] h fun h0 => hb (by rw [h0]; rfl)
      obtain rfl : e = X.right g := hc.1
      rw [hX.unit_other g h hgh]
      rfl
    · rw [hX.unit_among g _ h (by simp) ⟨e, hmem⟩] at hb
      exact absurd rfl hb
  | (u, t, s) :: r, g, last, h, hg, hh, hmem, hne => by
    simp only [zigzag] at hne
    split_ifs at hne with hst
    · obtain ⟨b, hb⟩ := exists_coeff_ne_zero (a := X.reduced Pair g u t)
        fun e' => hne (by rw [e', zero_mul])
      have hb := hP.coeff_op_of_reduced hb
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.mem_append] at hmem
      rcases hmem with hu | hrest
      · rcases u with _ | ⟨a, _ | ⟨a', l⟩⟩
        · simp at hu
        · obtain rfl : PureElement.idem e = a := by simpa using hu
          have hc := hX.incoming g [PureElement.idem e] t fun h0 => hb (by rw [h0]; rfl)
          obtain rfl : e = X.right g := hc.1
          rw [hX.unit_other g t fun e' => hg s (e' ▸ hst)] at hb
          exact absurd rfl hb
        · rw [hX.unit_among g _ t (by simp) ⟨e, hu⟩] at hb
          exact absurd rfl hb
      · obtain ⟨-, -, rfl⟩ := hP.zigzag_idem hX r s last h (fun s' hs' => hP.disjoint hs' hst) hh
          (List.mem_append.2 hrest) fun e' => hne (by rw [e', mul_zero])
        exact absurd hst (hh t).1
    · exact absurd rfl hne

/-- The transferred operations from one entry are the sums over zigzags. -/
theorem IsCancellable.perturbed_apply (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) {N : ℕ}
    (hN : (((vecOp hX [] + pairOp hX hP) ∘ₗ pairBack hX hP :
      X.endingVectors →ₗ[ZMod 2] X.endingVectors) : Module.End (ZMod 2) X.endingVectors) ^ N = 0)
    {ρ : X.Gen → ℕ}
    (hρ : ∀ {s t s' t'}, Pair s t → Pair s' t' → X.reduced Pair s [] t' ≠ 0 → ρ s' < ρ s) :
    ∀ (n : ℕ) (g : X.Gen) (as : List (PureElement m₁ k₁ S₁)),
      stepBound Pair ρ g as.length ≤ n → (∀ s, ¬ Pair s g) →
      ∀ (v : X.endingVectors), (∀ x, x ≠ g → v.1 x = 0) → ∀ h : (X.cancel Pair).Gen,
        (Perturbation.perturbed (vecOp hX) (pairOp hX hP) (pairBack hX hP)
          (restrictUnpaired X Pair) N as v).1 h =
          v.1 g * X.zigzagSum Pair n g as h.1 +
            if as = [] ∧ g = h.1 then differential (v.1 g) else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g as hn hg v hv h
  have hpos : 0 < n := by
    refine lt_of_lt_of_le ?_ hn
    unfold stepBound; split <;> omega
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- a block on the vector with one entry
  have hblock : ∀ u y, ((Perturbation.block (vecOp hX) (pairOp hX hP) u) v).1 y =
      v.1 g * X.reduced Pair g u y + if u = [] ∧ g = y then differential (v.1 g) else 0 := by
    intro u y
    by_cases hu : u = []
    · subst hu
      rw [Perturbation.block, if_pos rfl, perturbation_apply,
        Finset.sum_eq_single g (fun x _ hx => by rw [hv x hx, zero_mul]) (by simp)]
      congr 1
      by_cases hy : g = y
      · subst hy; simp
      · rw [if_neg fun hh => hy hh.2, hv y (Ne.symm hy), map_zero]
    · rw [Perturbation.block, if_neg hu, vecOp_apply, if_neg hu, if_neg fun hh => hu hh.1,
        add_zero, add_zero, Finset.sum_eq_single g (fun x _ hx => by rw [hv x hx, zero_mul])
          (by simp), reduced, if_neg fun hh => hu hh.1, add_zero]
  rw [Perturbation.perturbed_eq hN as, zigzagSum_succ, mul_add, LinearMap.add_apply]
  show (Perturbation.block (vecOp hX) (pairOp hX hP) as v).1 h.1 + _ = _
  rw [hblock, add_assoc, add_assoc, add_left_cancel_iff, add_comm]
  congr 1
  let ev : (X.endingVectors →ₗ[ZMod 2] X.unpairedVectors Pair) →+ SliceAlgebra m₂ k₂ S₂ :=
    AddMonoidHom.mk' (fun L => (L v).1 h) fun _ _ => rfl
  show ev (splitSum _ as) = _
  rw [map_splitSum, splitSum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (Perturbation.perturbed (vecOp hX) (pairOp hX hP) (pairBack hX hP)
    (restrictUnpaired X Pair) N (as.drop j) (pairBack hX hP
      (Perturbation.block (vecOp hX) (pairOp hX hP) (as.take j) v))).1 h = _
  -- the way back, as a sum of vectors with one entry at a source
  let one : X.Gen → X.endingVectors := fun s =>
    ⟨fun x => if x = s then ∑ t, (if Pair s t then v.1 g * X.reduced Pair g (as.take j) t else 0)
      else 0, fun x => by
      beta_reduce
      split_ifs with hx
      · subst hx
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with hst
        · rw [mul_assoc]
          congr 1
          rw [show X.leftIdem x = X.leftIdem t by rw [leftIdem, leftIdem, hP.left_eq hX hst]]
          refine mul_idem_of_right fun b hb => ?_
          exact (hX.outgoing g _ t b (hP.coeff_op_of_reduced hb)).2
        · exact zero_mul _
      · exact zero_mul _⟩
  have hback : pairBack hX hP (Perturbation.block (vecOp hX) (pairOp hX hP) (as.take j) v) =
      ∑ s, one s := by
    refine Subtype.ext (funext fun x => ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Finset.sum_eq_single x (fun s _ hs => if_neg (Ne.symm hs)) (by simp)]
    show (∑ t, if Pair x t then _ else 0) = if x = x then _ else 0
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with hxt
    · rw [hblock, if_neg fun hh => hg x (by rw [hh.2]; exact hxt), add_zero]
    · rfl
  rw [hback]
  let ev₂ : X.endingVectors →+ SliceAlgebra m₂ k₂ S₂ := AddMonoidHom.mk' (fun w =>
    (Perturbation.perturbed (vecOp hX) (pairOp hX hP) (pairBack hX hP)
      (restrictUnpaired X Pair) N (as.drop j) w).1 h) fun w w' => by
    simp only [map_add]; rfl
  show ev₂ (∑ s, one s) = _
  rw [map_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  show (Perturbation.perturbed (vecOp hX) (pairOp hX hP) (pairBack hX hP)
      (restrictUnpaired X Pair) N (as.drop j) (one s)).1 h = _
  by_cases hz : (one s).1 s = 0
  · rw [show one s = 0 from Subtype.ext (funext fun x => by
      by_cases hx : x = s
      · subst hx; exact hz
      · exact if_neg hx), map_zero, Finset.mul_sum]
    refine Eq.trans (b := (0 : SliceAlgebra m₂ k₂ S₂)) rfl ?_
    have hz' : (∑ t, if Pair s t then v.1 g * X.reduced Pair g (as.take j) t else 0) = 0 := by
      refine Eq.trans ?_ hz
      exact (if_pos rfl).symm
    refine Eq.trans (b := (∑ t, if Pair s t then v.1 g * X.reduced Pair g (as.take j) t else 0) *
      X.zigzagSum Pair n s (as.drop j) h.1) (by rw [hz', zero_mul]) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp [mul_assoc]
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ t, if Pair s t then v.1 g * X.reduced Pair g (as.take j) t else 0) ≠ 0 from
      fun e => hz ((if_pos rfl).trans e))
  have hst : Pair s t := by_contra fun e => ht (if_neg e)
  rw [if_pos hst] at ht
  have hlt := stepBound_lt (Pair := Pair) hρ hst (List.take_append_drop j as)
    fun e => ht (by rw [e, mul_zero])
  rw [ih n (by omega) s (as.drop j) (by omega) (fun s' hs' => hP.disjoint hs' hst) (one s)
      (fun x hx => if_neg hx) h,
    if_neg fun hh => (h.2 t).1 (by rw [← hh.2]; exact hst), add_zero, Finset.mul_sum]
  show (if s = s then _ else 0) * _ = _
  rw [if_pos rfl, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t' _ => ?_
  split_ifs <;> simp [mul_assoc]

/-- What remains after cancellation satisfies the structure equation. -/
theorem IsCancellable.cancel_structure_eq (hP : X.IsCancellable Pair) (hX : X.IsDABimodule)
    (g : (X.cancel Pair).Gen) (as : List (PureElement m₁ k₁ S₁)) (h : (X.cancel Pair).Gen) :
    (X.cancel Pair).relation g as h = 0 := by
  obtain ⟨N, hN⟩ := hP.perturbation_nilpotent hX
  obtain ⟨ρ, hρ, hop⟩ := hP.cancel_op
  obtain ⟨hD, hE, hι, hp, hpι⟩ := hP.retraction hX
  set T := fun bs => Perturbation.perturbed (vecOp hX) (pairOp hX hP) (pairBack hX hP)
    (restrictUnpaired X Pair) N bs ∘ₗ extendUnpaired X Pair with hT
  -- the operations from a vector with one entry
  have hone : ∀ (z : (X.cancel Pair).Gen) (w : X.unpairedVectors Pair),
      (∀ u, u ≠ z → w.1 u = 0) → ∀ bs (u : (X.cancel Pair).Gen), (T bs w).1 u =
        w.1 z * (X.cancel Pair).op z bs u +
          if bs = [] ∧ z = u then differential (w.1 z) else 0 := by
    intro z w hw bs u
    rw [hop z u bs _ le_rfl]
    have he : (extendUnpaired X Pair w).1 z.1 = w.1 z := dif_pos z.2
    refine (hP.perturbed_apply hX hN hρ _ z.1 bs le_rfl (fun s => (z.2 s).2)
      (extendUnpaired X Pair w) (fun x hx => ?_) u).trans ?_
    · show (if h : IsUnpaired Pair x then w.1 ⟨x, h⟩ else 0) = 0
      split_ifs with hu
      · exact hw _ fun e => hx (congrArg Subtype.val e)
      · rfl
    · rw [he]
      congr 1
      exact if_congr (and_congr_right fun _ => ⟨fun e => Subtype.ext e, fun e => e ▸ rfl⟩) rfl rfl
  let one : (z : (X.cancel Pair).Gen) → SliceAlgebra m₂ k₂ S₂ → X.unpairedVectors Pair :=
    fun z c => ⟨fun u => if u = z then c * X.leftIdem z.1 else 0, fun u => by
      beta_reduce
      split_ifs with hu
      · subst hu; rw [mul_assoc, leftIdem_mul_self]
      · exact zero_mul _⟩
  set w₀ := one g (X.leftIdem g.1)
  have hg0 : w₀.1 g = X.leftIdem g.1 := (if_pos rfl).trans (leftIdem_mul_self g.1)
  have hg1 : ∀ bs (u : (X.cancel Pair).Gen), (T bs w₀).1 u = (X.cancel Pair).op g bs u :=
      fun bs u => by
    refine (hone g w₀ (fun u hu => if_neg hu) bs u).trans ?_
    rw [hg0, leftIdem, differential_idem, ite_self, add_zero]
    refine idem_mul_of_left fun b hb => ?_
    exact hP.cancel_induction (fun x _ _ c => c.left = X.left x)
      (fun x bs y c hc => (hX.outgoing x bs y c hc).1)
      (fun x _ _ _ _ _ b₁ b₂ c h1 _ _ hm => ((PureElement.of_mul_eq_some hm).2.2.1).trans h1)
      g bs u b hb
  have hcut : ∀ u v, (T v (T u w₀)).1 h = ∑ z, (X.cancel Pair).op g u z * (X.cancel Pair).op z v h +
      if v = [] then differential ((X.cancel Pair).op g u h) else 0 := by
    intro u v
    let ev₃ : (X.cancel Pair).Gen → X.unpairedVectors Pair →+ SliceAlgebra m₂ k₂ S₂ := fun y =>
      AddMonoidHom.mk' (fun w => w.1 y) fun _ _ => rfl
    have hsum : T u w₀ = ∑ z, one z ((T u w₀).1 z) := by
      refine Subtype.ext (funext fun y : (X.cancel Pair).Gen => ?_)
      show ev₃ y (T u w₀) = ev₃ y (∑ z, one z ((T u w₀).1 z))
      rw [map_sum]
      refine Eq.trans ?_ (Finset.sum_eq_single y (fun z _ hz => ?_) (by simp)).symm
      · exact ((T u w₀).2 y).symm.trans (if_pos rfl).symm
      · exact if_neg (Ne.symm hz)
    show ev₃ h (T v (T u w₀)) = _
    rw [hsum, map_sum, map_sum]
    refine (Finset.sum_congr rfl fun z _ =>
      hone z (one z ((T u w₀).1 z)) (fun y hy => if_neg hy) v h).trans ?_
    rw [Finset.sum_add_distrib]
    have hval : ∀ z, (one z ((T u w₀).1 z)).1 z = (X.cancel Pair).op g u z := fun z =>
      ((if_pos rfl).trans ((T u w₀).2 z)).trans (hg1 u z)
    congr 1
    · exact Finset.sum_congr rfl fun z _ => by rw [hval]
    · rw [Finset.sum_eq_single h (fun z _ hz => if_neg fun hh => hz hh.2) (by simp)]
      simp [hval]
  let ev : (X.unpairedVectors Pair →ₗ[ZMod 2] X.unpairedVectors Pair) →+
      SliceAlgebra m₂ k₂ S₂ := AddMonoidHom.mk' (fun L => (L w₀).1 h) fun _ _ => rfl
  have hrel : ev (splitSum (fun u v => T v ∘ₗ T u) as +
      Coefficients.extend T (barD mulCoef diffCoef as)) = 0 :=
    (congrArg ev (Perturbation.relation_perturbed (vecOp_relation hX) hD hE hι hp hpι hN as)).trans
      (map_zero ev)
  have hext : ev (Coefficients.extend T (barD mulCoef diffCoef as)) =
      Coefficients.extend (fun l => (X.cancel Pair).op g l h) (barD mulCoef diffCoef as) := by
    induction barD mulCoef diffCoef as using Finsupp.induction_linear with
    | zero => simp
    | add c c' hc hc' => simp [map_add, hc, hc']
    | single l r =>
      simp only [Coefficients.extend, Finsupp.linearCombination_single]
      rw [← hg1]
      rfl
  rw [map_add, map_splitSum, splitSum_congr as (fun u v =>
      (show ev (T v ∘ₗ T u) = _ from hcut u v)),
    splitSum_add,
    splitSum_of_snd (fun u v => if v = [] then differential ((X.cancel Pair).op g u h) else 0) as
      (fun u a v => if_neg (List.cons_ne_nil a v)), if_pos rfl, hext, extend_barD,
    splitSum_eq_sum] at hrel
  refine Eq.trans ?_ hrel
  unfold relation
  abel

/-- What remains after cancellation is a type DA bimodule. -/
theorem IsCancellable.isDABimodule_cancel (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) :
    (X.cancel Pair).IsDABimodule where
  outgoing g as h b hb :=
    hP.cancel_induction (fun x _ y c => c.left = X.left x ∧ c.right = X.left y)
      (fun x bs y c hc => hX.outgoing x bs y c hc)
      (fun x _ _ _ _ y _ _ c h1 _ h2 hm => ⟨(PureElement.of_mul_eq_some hm).2.2.1.trans h1.1,
        (PureElement.of_mul_eq_some hm).2.2.2.1.trans h2.2⟩) g as h b hb
  incoming g as h hne := by
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
    exact hP.cancel_induction (fun x bs y _ => Composable (X.right x) bs (X.right y))
      (fun x bs y c hc => hX.incoming x bs y fun e => hc (by rw [e]; rfl))
      (fun x u t s v y _ _ _ h1 hst h2 _ =>
        composable_append h1 ((hP.right_eq hX hst) ▸ h2)) g as h b hb
  unit_self g := by
    obtain ⟨ρ, -, hop⟩ := hP.cancel_op
    rw [hop g g _ _ le_rfl, zigzagSum, Finset.sum_eq_single ([], [PureElement.idem (X.right g.1)])]
    · show X.reduced Pair g.1 _ g.1 = _
      rw [reduced, if_neg fun hh => by simp at hh, add_zero]
      exact hX.unit_self g.1
    · intro p hp hne
      by_contra hz
      have hfl := ((mem_zigzagsOf _ _ p).1 hp).2
      obtain ⟨e1, e2, -⟩ := hP.zigzag_idem hX (e := X.right g.1) p.1 g.1 p.2 g.1
        (fun s => (g.2 s).2) g.2 (by rw [hfl]; exact List.mem_singleton_self _) hz
      exact hne (Prod.ext e1 e2)
    · exact fun hn => absurd ((mem_zigzagsOf _ _ _).2 ⟨Nat.zero_le _, rfl⟩) hn
  unit_other g h hgh := by
    obtain ⟨ρ, -, hop⟩ := hP.cancel_op
    rw [hop g h _ _ le_rfl, zigzagSum]
    refine Finset.sum_eq_zero fun p hp => by_contra fun hz => ?_
    have hfl := ((mem_zigzagsOf _ _ p).1 hp).2
    exact hgh (Subtype.ext (hP.zigzag_idem hX (e := X.right g.1) p.1 g.1 p.2 h.1
      (fun s => (g.2 s).2) h.2 (by rw [hfl]; exact List.mem_singleton_self _) hz).2.2)
  unit_among g as h hl hs := by
    obtain ⟨e, he⟩ := hs
    obtain ⟨ρ, -, hop⟩ := hP.cancel_op
    rw [hop g h _ _ le_rfl, zigzagSum]
    refine Finset.sum_eq_zero fun p hp => by_contra fun hz => ?_
    have hfl := ((mem_zigzagsOf _ _ p).1 hp).2
    obtain ⟨e1, e2, -⟩ := hP.zigzag_idem hX (e := e) p.1 g.1 p.2 h.1 (fun s => (g.2 s).2) h.2
      (by rw [hfl]; exact he) hz
    rw [e1, e2] at hfl
    rw [← hfl] at hl
    simp at hl
  maslov_op g as h b hb :=
    hP.cancel_induction (fun x bs y c =>
        c.maslov + X.maslov y = X.maslov x + (bs.map PureElement.maslov).sum + bs.length - 1)
      (fun x bs y c hc => hX.maslov_op x bs y c hc)
      (fun x u t s v y b₁ b₂ c h1 hst h2 hm => by
        have h3 := hX.maslov_op s [] t _ (hP.arrow hst)
        rw [(PureElement.idem_gradings _).1] at h3
        simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero] at h3
        rw [PureElement.maslov_mul hm]
        simp only [List.map_append, List.sum_append, List.length_append, Nat.cast_add]
        omega) g as h b hb
  alexander_op g as h b hb :=
    hP.cancel_induction (fun x bs y c =>
        c.alexander + X.alexander y = X.alexander x + (bs.map PureElement.alexander).sum)
      (fun x bs y c hc => hX.alexander_op x bs y c hc)
      (fun x u t s v y b₁ b₂ c h1 hst h2 hm => by
        have h3 := hX.alexander_op s [] t _ (hP.arrow hst)
        rw [(PureElement.idem_gradings _).2.1] at h3
        simp only [List.map_nil, List.sum_nil, zero_add, add_zero] at h3
        rw [PureElement.alexander_mul hm]
        simp only [List.map_append, List.sum_append]
        linarith) g as h b hb
  structure_eq g as h := hP.cancel_structure_eq hX g as h

/-- What remains after cancellation is graded by the same one-manifold. -/
theorem IsCancellable.isGradedBy_cancel (hP : X.IsCancellable Pair) (hX : X.IsDABimodule)
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hA : X.IsGradedBy W) : (X.cancel Pair).IsGradedBy W := by
  obtain ⟨hW, -, gr, hgr1, hgr2, hgr3⟩ := hA
  refine ⟨hW, (hP.isDABimodule_cancel hX).maslov_op, fun g => gr g.1, fun g => hgr1 g.1,
    fun g => hgr2 g.1, fun g as h b hb p hp => ?_⟩
  have hzero : ∀ s t, Pair s t → gr s p = gr t p := fun s t hst => by
    have := hgr3 s [] t _ (hP.arrow hst) p hp
    have hw := (PureElement.idem_gradings (S := S₂) (X.left s)).2.2
    have h0 : ∀ q : ℕ ⊕ ℕ, Sum.elim (fun t => (((PureElement.idem (X.left s) :
        PureElement m₂ k₂ S₂).totalWeight t : ℕ) : ℚ) / 2) (fun _ => (0 : ℚ)) q = 0 ∧
        Sum.elim (fun _ => (0 : ℚ)) (fun t => ((inputWeight
          ([] : List (PureElement m₁ k₁ S₁)) t : ℕ) : ℚ) / 2) q = 0 := fun q => by
      rcases q with q | q <;> simp [hw, inputWeight]
    simp only [(h0 p).1, (h0 p).2, (h0 (W p)).1, (h0 (W p)).2, mul_zero, add_zero] at this
    exact this
  exact hP.cancel_induction (fun x bs y c =>
    let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
      (fun t => if t ∈ S₁ then -1 else 1)
    let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (c.totalWeight t : ℚ) / 2) (fun _ => 0)
    let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight bs t : ℚ) / 2)
    gr x p + (σ p * inp p + σ (W p) * inp (W p)) =
      gr y p + (σ p * out p + σ (W p) * out (W p)))
    (fun x bs y c hc => hgr3 x bs y c hc p hp)
    (fun x u t s v y b₁ b₂ c h1 hst h2 hm => by
      have h3 := hzero s t hst
      have ho : ∀ q : ℕ ⊕ ℕ, Sum.elim (fun t => (c.totalWeight t : ℚ) / 2) (fun _ => 0) q =
          Sum.elim (fun t => (b₁.totalWeight t : ℚ) / 2) (fun _ => 0) q +
            Sum.elim (fun t => (b₂.totalWeight t : ℚ) / 2) (fun _ => 0) q := fun q => by
        rcases q with q | q <;> simp [PureElement.totalWeight_mul hm, add_div]
      have hi : ∀ q : ℕ ⊕ ℕ,
          Sum.elim (fun _ => 0) (fun t => (inputWeight (u ++ v) t : ℚ) / 2) q =
          Sum.elim (fun _ => 0) (fun t => (inputWeight u t : ℚ) / 2) q +
            Sum.elim (fun _ => 0) (fun t => (inputWeight v t : ℚ) / 2) q := fun q => by
        rcases q with q | q <;> simp [inputWeight, add_div]
      simp only [ho, hi, mul_add] at h1 h2 ⊢
      linarith) g as h b hb

end DAOperations

end BorderedKnot
