/-
The string and dilaton equations of the integrals of Chern characters of the Hodge bundle.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HodgeNumber

/-!
# String and dilaton equations

Mumford's recursion carries the string and the dilaton equation of the intersection numbers of the
cotangent classes to the integrals with Chern characters of the Hodge bundle inserted: both sides
are unfolded at the same largest insertion, so no other input is needed.  In the string equation
the terms of the boundary cancel in pairs and leave what the new point picks up from a component
of genus zero, which cancels against the points raised from the height zero.

## Main results

* `GromovWitten.hodgeCharNumber_zero_cons_of_psi`: the string equation, with the exceptional
  values `⟨τ_0³⟩_0 = 1` and `∫ ch_1 = 1/24` in genus one.
* `GromovWitten.hodgeCharNumber_one_cons_of_psi`: the dilaton equation.
* `GromovWitten.hodgeNumber_zero_cons_of_psi`, `GromovWitten.hodgeNumber_one_cons_of_psi`: both
  for the integral of a polynomial in the Chern classes.
-/

noncomputable section

open Finset

namespace GromovWitten

/-- The numbers with one point lowered by one, summed over the points of positive height. -/
def loweredSum (F : Multiset ℕ → ℚ) (d : Multiset ℕ) : ℚ :=
  (d.map fun k => if k = 0 then 0 else F ((k - 1) ::ₘ d.erase k)).sum

/-- The exceptional value of the string equation at the points `d`. -/
def stringDefect (g : ℕ) (c d : Multiset ℕ) : ℚ :=
  if g = 0 ∧ c = 0 ∧ d = {0, 0} then 1 else if g = 1 ∧ c = {0} ∧ d = 0 then 1 / 24 else 0

/-- The exceptional value of the dilaton equation at the points `d`. -/
def dilatonDefect (g : ℕ) (c d : Multiset ℕ) : ℚ :=
  if g = 1 ∧ c = 0 ∧ d = 0 then 1 / 24 else 0

/-- The products of two families over the ways of sharing out the points. -/
def pairProd (F G : Multiset ℕ → ℚ) (a b : ℕ) (d : Multiset ℕ) : ℚ :=
  (d.antidiagonal.map fun p => F (a ::ₘ p.1) * G (b ::ₘ p.2)).sum

/-- The boundary term of Mumford's formula, with two further points of heights `a` and `b`. -/
def boundaryTerm (F : ℕ → Multiset ℕ → Multiset ℕ → ℚ) (g : ℕ) (c : Multiset ℕ) (a b : ℕ)
    (d : Multiset ℕ) : ℚ :=
  (if 0 < g then F (g - 1) c (a ::ₘ b ::ₘ d) else 0) +
    ∑ g' ∈ range (g + 1),
      (c.antidiagonal.map fun u => pairProd (F g' u.1) (F (g - g') u.2) a b d).sum

/-- Mumford's operator of the insertion `ch_(2s+1)`, before the Bernoulli factor. -/
def mumfordTerm (F : ℕ → Multiset ℕ → Multiset ℕ → ℚ) (g s : ℕ) (c d : Multiset ℕ) : ℚ :=
  F g c ((2 * s + 2) ::ₘ d) - (d.map fun k => F g c ((k + (2 * s + 1)) ::ₘ d.erase k)).sum +
    (1 / 2) * ∑ a ∈ range (2 * s + 1), (-1) ^ a * boundaryTerm F g c a (2 * s - a) d

/-- Every insertion has positive degree. -/
theorem card_le_sum_degree (c : Multiset ℕ) : c.card ≤ (c.map fun i => 2 * i + 1).sum := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons x c ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega

/-- A sum over a multiset of finite sums may be taken in the other order. -/
theorem sum_map_finsetSum {ι α : Type*} (s : Finset ι) (m : Multiset α) (f : ι → α → ℚ) :
    (m.map fun k => ∑ a ∈ s, f a k).sum = ∑ a ∈ s, (m.map (f a)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, sum_add_distrib]

/-- Choosing a point of the first part of a decomposition is choosing a point and decomposing
the others. -/
theorem sum_antidiagonal_erase_fst (d : Multiset ℕ) (G : ℕ → Multiset ℕ → Multiset ℕ → ℚ) :
    (d.antidiagonal.map fun p => (p.1.map fun k => G k (p.1.erase k) p.2).sum).sum =
      (d.map fun k => ((d.erase k).antidiagonal.map fun p => G k p.1 p.2).sum).sum := by
  induction d using Multiset.induction_on generalizing G with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Function.comp_def, Prod.map_fst, Prod.map_snd, id, Multiset.map_cons, Multiset.sum_cons,
      Multiset.erase_cons_head, Multiset.sum_map_add]
    rw [Multiset.map_congr rfl (g := fun k => (((s.erase k).antidiagonal.map fun p =>
          G k p.1 (x ::ₘ p.2)).sum + ((s.erase k).antidiagonal.map fun p =>
          G k (x ::ₘ p.1) p.2).sum)) (fun k hk => by
        rw [Multiset.erase_cons_tail_of_mem hk, Multiset.antidiagonal_cons]
        simp [Multiset.map_map]),
      Multiset.sum_map_add, ← ih fun k q r => G k q (x ::ₘ r),
      ← ih fun k q r => G k (x ::ₘ q) r]
    have e : ∀ p : Multiset ℕ × Multiset ℕ,
        (p.1.map fun k => G k ((x ::ₘ p.1).erase k) p.2).sum =
          (p.1.map fun k => G k (x ::ₘ p.1.erase k) p.2).sum := fun p =>
      congrArg Multiset.sum (Multiset.map_congr rfl fun k hk => by
        rw [Multiset.erase_cons_tail_of_mem hk])
    simp only [e]
    abel

/-- Two different points may be chosen in either order. -/
theorem sum_map_erase_comm (d : Multiset ℕ) (G : ℕ → ℕ → Multiset ℕ → ℚ) :
    (d.map fun m => ((d.erase m).map fun k => G m k ((d.erase m).erase k)).sum).sum =
      (d.map fun k => ((d.erase k).map fun m => G m k ((d.erase k).erase m)).sum).sum := by
  induction d using Multiset.induction_on generalizing G with
  | empty => simp
  | cons x t ih =>
    have e : ∀ H : ℕ → ℕ → Multiset ℕ → ℚ,
        ((x ::ₘ t).map fun m =>
          (((x ::ₘ t).erase m).map fun k => H m k (((x ::ₘ t).erase m).erase k)).sum).sum =
        (t.map fun k => H x k (t.erase k)).sum + (t.map fun m => H m x (t.erase m)).sum +
          (t.map fun m =>
            ((t.erase m).map fun k => H m k (x ::ₘ (t.erase m).erase k)).sum).sum := by
      intro H
      have f : ∀ m ∈ t,
          (((x ::ₘ t).erase m).map fun k => H m k (((x ::ₘ t).erase m).erase k)).sum =
            H m x (t.erase m) +
              ((t.erase m).map fun k => H m k (x ::ₘ (t.erase m).erase k)).sum := fun m hm => by
        rw [Multiset.erase_cons_tail_of_mem hm, Multiset.map_cons, Multiset.sum_cons,
          Multiset.erase_cons_head]
        exact congrArg _ (congrArg Multiset.sum (Multiset.map_congr rfl fun k hk => by
          rw [Multiset.erase_cons_tail_of_mem hk]))
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head, Multiset.map_congr rfl f,
        Multiset.sum_map_add, add_assoc]
    rw [e G, e (fun k m q => G m k q), ih fun m k q => G m k (x ::ₘ q)]
    abel

/-- Decompositions may be read in the other order. -/
theorem sum_antidiagonal_swap (d : Multiset ℕ) (G : Multiset ℕ → Multiset ℕ → ℚ) :
    (d.antidiagonal.map fun p => G p.2 p.1).sum =
      (d.antidiagonal.map fun p => G p.1 p.2).sum := by
  induction d using Multiset.induction_on generalizing G with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Function.comp_def, Prod.map_fst, Prod.map_snd, id]
    rw [ih fun q r => G (x ::ₘ q) r, ih fun q r => G q (x ::ₘ r), add_comm]

/-- Only one decomposition has an empty first part. -/
theorem sum_antidiagonal_fst_eq_zero (d : Multiset ℕ) (H : Multiset ℕ → ℚ) :
    (d.antidiagonal.map fun p => if p.1 = 0 then H p.2 else 0).sum = H d := by
  induction d using Multiset.induction_on generalizing H with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Function.comp_def, Prod.map_fst, Prod.map_snd, id, Multiset.cons_ne_zero, if_false]
    rw [ih fun r => H (x ::ₘ r)]
    simp

/-- The decompositions with first part a point of height zero. -/
theorem sum_antidiagonal_fst_eq_singleton (d : Multiset ℕ) (H : Multiset ℕ → ℚ) :
    (d.antidiagonal.map fun p => if p.1 = {0} then H p.2 else 0).sum =
      (d.map fun k => if k = 0 then H (d.erase k) else 0).sum := by
  have h : ∀ q r : Multiset ℕ, (if q = {0} then H r else 0) =
      (q.map fun k => if k = 0 then (if q.erase k = 0 then H r else 0) else 0).sum := by
    intro q r
    by_cases h0 : 0 ∈ q
    · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h0
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · rw [if_neg (fun e => ht ((Multiset.cons_inj_right 0).1 (e.trans rfl))), eq_comm]
        refine Multiset.sum_eq_zero fun y hy => ?_
        obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hy
        split_ifs with hk hk'
        · subst hk
          exact absurd (by simpa using hk') ht
        · rfl
        · rfl
    · rw [if_neg (fun e => h0 (by simp [e])), eq_comm]
      refine Multiset.sum_eq_zero fun y hy => ?_
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hy
      rw [if_neg (fun e : k = 0 => h0 (e ▸ hk))]
  simp only [h]
  rw [sum_antidiagonal_erase_fst d fun k q r => if k = 0 then (if q = 0 then H r else 0) else 0]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => ?_)
  split_ifs
  · exact sum_antidiagonal_fst_eq_zero _ H
  · simp

/-- The decompositions with second part a point of height zero. -/
theorem sum_antidiagonal_snd_eq_singleton (d : Multiset ℕ) (H : Multiset ℕ → ℚ) :
    (d.antidiagonal.map fun p => if p.2 = {0} then H p.1 else 0).sum =
      (d.map fun k => if k = 0 then H (d.erase k) else 0).sum := by
  rw [sum_antidiagonal_swap d fun q r => if q = {0} then H r else 0,
    sum_antidiagonal_fst_eq_singleton]

/-- Lowering one of the points with a further one set apart. -/
theorem loweredSum_cons (F : Multiset ℕ → ℚ) (a : ℕ) (d : Multiset ℕ) :
    loweredSum F (a ::ₘ d) =
      (if a = 0 then 0 else F ((a - 1) ::ₘ d)) + loweredSum (fun e => F (a ::ₘ e)) d := by
  simp only [loweredSum, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
  refine congrArg _ (congrArg Multiset.sum (Multiset.map_congr rfl fun k hk => ?_))
  rw [Multiset.erase_cons_tail_of_mem hk, Multiset.cons_swap]

/-- Lowering is additive. -/
theorem loweredSum_add (F G : Multiset ℕ → ℚ) (d : Multiset ℕ) :
    loweredSum (fun e => F e + G e) d = loweredSum F d + loweredSum G d := by
  simp only [loweredSum, ← Multiset.sum_map_add]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => by split_ifs <;> simp)

/-- Lowering commutes with multiples. -/
theorem loweredSum_mul (x : ℚ) (F : Multiset ℕ → ℚ) (d : Multiset ℕ) :
    loweredSum (fun e => x * F e) d = x * loweredSum F d := by
  simp only [loweredSum, ← Multiset.sum_map_mul_left]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => by split_ifs <;> simp)

/-- Lowering commutes with finite sums. -/
theorem loweredSum_sum {ι : Type*} (s : Finset ι) (F : ι → Multiset ℕ → ℚ) (d : Multiset ℕ) :
    loweredSum (fun e => ∑ a ∈ s, F a e) d = ∑ a ∈ s, loweredSum (F a) d := by
  simp only [loweredSum, ← sum_map_finsetSum]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => by split_ifs <;> simp)

/-- Lowering commutes with sums over a multiset. -/
theorem loweredSum_multisetSum {α : Type*} (m : Multiset α) (F : α → Multiset ℕ → ℚ)
    (d : Multiset ℕ) :
    loweredSum (fun e => (m.map fun u => F u e).sum) d =
      (m.map fun u => loweredSum (F u) d).sum := by
  simp only [loweredSum]
  rw [Multiset.sum_map_sum_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => by split_ifs <;> simp)

/-- Lowering a point and then decomposing is decomposing and then lowering in either part. -/
theorem loweredSum_antidiagonal (Φ : Multiset ℕ → Multiset ℕ → ℚ) (d : Multiset ℕ) :
    loweredSum (fun e => (e.antidiagonal.map fun p => Φ p.1 p.2).sum) d =
      (d.antidiagonal.map fun p =>
        loweredSum (fun q => Φ q p.2) p.1 + loweredSum (fun r => Φ p.1 r) p.2).sum := by
  simp only [loweredSum, Multiset.sum_map_add]
  rw [sum_antidiagonal_erase_fst d fun k q r => if k = 0 then 0 else Φ ((k - 1) ::ₘ q) r,
    sum_antidiagonal_swap d fun q r =>
      (q.map fun k => if k = 0 then 0 else Φ r ((k - 1) ::ₘ q.erase k)).sum,
    sum_antidiagonal_erase_fst d fun k q r => if k = 0 then 0 else Φ r ((k - 1) ::ₘ q),
    ← Multiset.sum_map_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => ?_)
  split_ifs with hk
  · simp
  rw [sum_antidiagonal_swap (d.erase k) fun q r => Φ q ((k - 1) ::ₘ r), Multiset.antidiagonal_cons]
  simp [Multiset.map_map, add_comm]

/-- A new point of height zero in a product of two families with string equations. -/
theorem pairProd_zero_cons (F G : Multiset ℕ → ℚ) (δ ε : ℕ → Multiset ℕ → ℚ) (a b : ℕ)
    (hF : ∀ x e, F (0 ::ₘ x ::ₘ e) = loweredSum F (x ::ₘ e) + δ x e)
    (hG : ∀ x e, G (0 ::ₘ x ::ₘ e) = loweredSum G (x ::ₘ e) + ε x e) (d : Multiset ℕ) :
    pairProd F G a b (0 ::ₘ d) =
      loweredSum (pairProd F G a b) d + (if a = 0 then 0 else pairProd F G (a - 1) b d) +
          (if b = 0 then 0 else pairProd F G a (b - 1) d) +
        ((d.antidiagonal.map fun p => δ a p.1 * G (b ::ₘ p.2)).sum +
          (d.antidiagonal.map fun p => F (a ::ₘ p.1) * ε b p.2).sum) := by
  have e1 : ∀ (x : ℕ) (e : Multiset ℕ), F (x ::ₘ 0 ::ₘ e) =
      (if x = 0 then 0 else F ((x - 1) ::ₘ e)) + loweredSum (fun q => F (x ::ₘ q)) e + δ x e :=
    fun x e => by rw [Multiset.cons_swap, hF, loweredSum_cons]
  have e2 : ∀ (x : ℕ) (e : Multiset ℕ), G (x ::ₘ 0 ::ₘ e) =
      (if x = 0 then 0 else G ((x - 1) ::ₘ e)) + loweredSum (fun q => G (x ::ₘ q)) e + ε x e :=
    fun x e => by rw [Multiset.cons_swap, hG, loweredSum_cons]
  have e3 : loweredSum (pairProd F G a b) d = (d.antidiagonal.map fun p =>
      loweredSum (fun q => F (a ::ₘ q)) p.1 * G (b ::ₘ p.2) +
        F (a ::ₘ p.1) * loweredSum (fun q => G (b ::ₘ q)) p.2).sum := by
    rw [show pairProd F G a b = fun e => (e.antidiagonal.map fun p =>
      F (a ::ₘ p.1) * G (b ::ₘ p.2)).sum from rfl,
      loweredSum_antidiagonal fun q r => F (a ::ₘ q) * G (b ::ₘ r)]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
    rw [mul_comm _ (G (b ::ₘ p.2)), ← loweredSum_mul, ← loweredSum_mul]
    exact congrArg (· + _) (congrArg (loweredSum · p.1) (funext fun q => mul_comm _ _))
  have e4 : (if a = 0 then 0 else pairProd F G (a - 1) b d) = (d.antidiagonal.map fun p =>
      (if a = 0 then 0 else F ((a - 1) ::ₘ p.1)) * G (b ::ₘ p.2)).sum := by
    split_ifs <;> simp [pairProd]
  have e5 : (if b = 0 then 0 else pairProd F G a (b - 1) d) = (d.antidiagonal.map fun p =>
      F (a ::ₘ p.1) * (if b = 0 then 0 else G ((b - 1) ::ₘ p.2))).sum := by
    split_ifs <;> simp [pairProd]
  rw [e3, e4, e5]
  simp only [pairProd, Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id, e1, e2,
    ← Multiset.sum_map_add]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => by ring)

/-- A new point of height one in a product of two families with dilaton equations. -/
theorem pairProd_one_cons (F G : Multiset ℕ → ℚ) (χ ψ : ℚ) (a b : ℕ)
    (hF : ∀ x e, F (1 ::ₘ x ::ₘ e) = (χ + (Multiset.card e : ℚ)) * F (x ::ₘ e))
    (hG : ∀ x e, G (1 ::ₘ x ::ₘ e) = (ψ + (Multiset.card e : ℚ)) * G (x ::ₘ e)) (d : Multiset ℕ) :
    pairProd F G a b (1 ::ₘ d) = (χ + ψ + (Multiset.card d : ℚ)) * pairProd F G a b d := by
  simp only [pairProd, Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id,
    Multiset.cons_swap a 1, Multiset.cons_swap b 1, hF, hG, ← Multiset.sum_map_mul_left,
    ← Multiset.sum_map_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
  have h : ((p.1.card : ℚ) + p.2.card) = d.card := by
    exact_mod_cast card_add_card_of_mem_antidiagonal hp
  linear_combination (F (a ::ₘ p.1) * G (b ::ₘ p.2)) * h

/-- Two points of height zero with one of them set apart. -/
theorem cons_eq_pair_iff {a : ℕ} {e : Multiset ℕ} :
    a ::ₘ e = ({0, 0} : Multiset ℕ) ↔ a = 0 ∧ e = {0} := by
  constructor
  · intro h
    have hm : a ∈ ({0, 0} : Multiset ℕ) := h ▸ Multiset.mem_cons_self a e
    have ha : a = 0 := by simpa using hm
    subst ha
    exact ⟨rfl, (Multiset.cons_inj_right 0).1 h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The exceptional value next to a further point. -/
theorem stringDefect_cons (g : ℕ) (c : Multiset ℕ) (a : ℕ) (e : Multiset ℕ) :
    stringDefect g c (a ::ₘ e) = if g = 0 ∧ c = 0 ∧ a = 0 ∧ e = {0} then 1 else 0 := by
  simp only [stringDefect, cons_eq_pair_iff, Multiset.cons_ne_zero, and_false, if_false]

/-- **The boundary term with a new point of height zero**: the points are lowered, and two more
terms come from the component of genus zero through the new point. -/
theorem boundaryTerm_zero_cons {F : ℕ → Multiset ℕ → Multiset ℕ → ℚ} (g : ℕ) (c : Multiset ℕ)
    (a b : ℕ) (d : Multiset ℕ) (hs : 2 < 2 * g + d.card)
    (hF : ∀ g' u e, u ≤ c → F g' u (0 ::ₘ e) = loweredSum (F g' u) e + stringDefect g' u e) :
    boundaryTerm F g c a b (0 ::ₘ d) =
      loweredSum (boundaryTerm F g c a b) d + (if a = 0 then 0 else boundaryTerm F g c (a - 1) b d) +
          (if b = 0 then 0 else boundaryTerm F g c a (b - 1) d) +
        ((if a = 0 then (d.map fun k => if k = 0 then F g c (b ::ₘ d.erase k) else 0).sum else 0) +
          if b = 0 then (d.map fun k => if k = 0 then F g c (a ::ₘ d.erase k) else 0).sum
            else 0) := by
  have hu : ∀ u ∈ c.antidiagonal, u.1 ≤ c ∧ u.2 ≤ c := fun u hu => by
    rw [← Multiset.mem_antidiagonal.1 hu]
    exact ⟨Multiset.le_add_right _ _, Multiset.le_add_left _ _⟩
  have hR : (if 0 < g then F (g - 1) c (a ::ₘ b ::ₘ 0 ::ₘ d) else 0) =
      loweredSum (fun e => if 0 < g then F (g - 1) c (a ::ₘ b ::ₘ e) else 0) d +
        (if a = 0 then 0 else if 0 < g then F (g - 1) c ((a - 1) ::ₘ b ::ₘ d) else 0) +
        (if b = 0 then 0 else if 0 < g then F (g - 1) c (a ::ₘ (b - 1) ::ₘ d) else 0) := by
    split_ifs with hg
    all_goals try (simp [loweredSum]; done)
    all_goals
      rw [Multiset.cons_swap b 0, Multiset.cons_swap a 0, hF _ _ _ le_rfl, stringDefect,
        if_neg (fun h => by
          have := congrArg Multiset.card h.2.2
          simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at this
          omega),
        if_neg (fun h => Multiset.cons_ne_zero h.2.2), loweredSum_cons, loweredSum_cons]
      simp [*]
      try ring
  have hP : ∀ g' ∈ range (g + 1), ∀ u ∈ c.antidiagonal,
      pairProd (F g' u.1) (F (g - g') u.2) a b (0 ::ₘ d) =
        loweredSum (pairProd (F g' u.1) (F (g - g') u.2) a b) d +
            (if a = 0 then 0 else pairProd (F g' u.1) (F (g - g') u.2) (a - 1) b d) +
            (if b = 0 then 0 else pairProd (F g' u.1) (F (g - g') u.2) a (b - 1) d) +
          ((if g' = 0 ∧ a = 0 then (if u.1 = 0 then
              (d.map fun k => if k = 0 then F (g - g') u.2 (b ::ₘ d.erase k) else 0).sum else 0)
              else 0) +
            if g - g' = 0 ∧ b = 0 then (if u.2 = 0 then
              (d.map fun k => if k = 0 then F g' u.1 (a ::ₘ d.erase k) else 0).sum else 0)
              else 0) := by
    intro g' _ u hu'
    rw [pairProd_zero_cons _ _ (fun x e => stringDefect g' u.1 (x ::ₘ e))
      (fun x e => stringDefect (g - g') u.2 (x ::ₘ e)) a b
      (fun x e => hF g' u.1 _ (hu u hu').1) (fun x e => hF (g - g') u.2 _ (hu u hu').2)]
    congr 2
    · simp only [stringDefect_cons]
      split_ifs with h h1
      · rw [← sum_antidiagonal_fst_eq_singleton d fun r => F (g - g') u.2 (b ::ₘ r)]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
        simp [h.1, h.2, h1]
      · exact Multiset.sum_eq_zero fun y hy => by
          obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hy
          rw [if_neg (fun hh => h1 hh.2.1), zero_mul]
      · exact Multiset.sum_eq_zero fun y hy => by
          obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hy
          rw [if_neg (fun hh => h ⟨hh.1, hh.2.2.1⟩), zero_mul]
    · simp only [stringDefect_cons]
      split_ifs with h h1
      · rw [← sum_antidiagonal_snd_eq_singleton d fun r => F g' u.1 (a ::ₘ r)]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
        simp [h.1, h.2, h1]
      · exact Multiset.sum_eq_zero fun y hy => by
          obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hy
          rw [if_neg (fun hh => h1 hh.2.1), mul_zero]
      · exact Multiset.sum_eq_zero fun y hy => by
          obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hy
          rw [if_neg (fun hh => h ⟨hh.1, hh.2.2.1⟩), mul_zero]
  have hA : (∑ g' ∈ range (g + 1), (c.antidiagonal.map fun u =>
      if g' = 0 ∧ a = 0 then (if u.1 = 0 then
        (d.map fun k => if k = 0 then F (g - g') u.2 (b ::ₘ d.erase k) else 0).sum else 0)
        else 0).sum) =
      if a = 0 then (d.map fun k => if k = 0 then F g c (b ::ₘ d.erase k) else 0).sum else 0 := by
    rw [sum_eq_single 0 (fun g' _ hg' => by simp [hg']) (by simp)]
    by_cases ha : a = 0
    · simpa [ha] using sum_antidiagonal_fst_eq_zero c fun r =>
        (d.map fun k => if k = 0 then F g r (b ::ₘ d.erase k) else 0).sum
    · simp [ha]
  have hB : (∑ g' ∈ range (g + 1), (c.antidiagonal.map fun u =>
      if g - g' = 0 ∧ b = 0 then (if u.2 = 0 then
        (d.map fun k => if k = 0 then F g' u.1 (a ::ₘ d.erase k) else 0).sum else 0)
        else 0).sum) =
      if b = 0 then (d.map fun k => if k = 0 then F g c (a ::ₘ d.erase k) else 0).sum else 0 := by
    rw [sum_eq_single g (fun g' hg' hne => by
      have : ¬g - g' = 0 := by have := mem_range.1 hg'; omega
      simp [this]) (by simp)]
    by_cases hb : b = 0
    · simp only [Nat.sub_self, hb, and_self, if_true]
      rw [sum_antidiagonal_swap c fun q r => if q = 0 then
        (d.map fun k => if k = 0 then F g r (a ::ₘ d.erase k) else 0).sum else 0]
      exact sum_antidiagonal_fst_eq_zero c fun r =>
        (d.map fun k => if k = 0 then F g r (a ::ₘ d.erase k) else 0).sum
    · simp [hb]
  rw [show boundaryTerm F g c a b = fun e => (if 0 < g then F (g - 1) c (a ::ₘ b ::ₘ e) else 0) +
      ∑ g' ∈ range (g + 1), (c.antidiagonal.map fun u =>
        pairProd (F g' u.1) (F (g - g') u.2) a b e).sum from rfl]
  simp only [loweredSum_add, loweredSum_sum, loweredSum_multisetSum, boundaryTerm]
  rw [hR, ← hA, ← hB,
    sum_congr rfl fun g' hg' => congrArg Multiset.sum (Multiset.map_congr rfl (hP g' hg'))]
  simp only [Multiset.sum_map_add, sum_add_distrib]
  have e1 : ∀ (p : Prop) [Decidable p] (f : ℕ → Multiset ℕ × Multiset ℕ → ℚ),
      (∑ g' ∈ range (g + 1), (c.antidiagonal.map fun u => if p then 0 else f g' u).sum) =
        if p then 0 else ∑ g' ∈ range (g + 1), (c.antidiagonal.map (f g')).sum := by
    intro p _ f
    split_ifs <;> simp
  rw [e1, e1]
  split_ifs <;> ring

/-- **The boundary term with a new point of height one** is multiplied by the Euler number. -/
theorem boundaryTerm_one_cons {F : ℕ → Multiset ℕ → Multiset ℕ → ℚ} (g : ℕ) (c : Multiset ℕ)
    (a b : ℕ) (d : Multiset ℕ)
    (hF : ∀ g' u e, u ≤ c → e ≠ 0 →
      F g' u (1 ::ₘ e) = (2 * g' - 2 + (Multiset.card e : ℚ)) * F g' u e) :
    boundaryTerm F g c a b (1 ::ₘ d) =
      (2 * g - 2 + (Multiset.card d : ℚ)) * boundaryTerm F g c a b d := by
  have hu : ∀ u ∈ c.antidiagonal, u.1 ≤ c ∧ u.2 ≤ c := fun u hu => by
    rw [← Multiset.mem_antidiagonal.1 hu]
    exact ⟨Multiset.le_add_right _ _, Multiset.le_add_left _ _⟩
  simp only [boundaryTerm, mul_add, mul_sum, ← Multiset.sum_map_mul_left]
  congr 1
  · split_ifs with hg
    · rw [Multiset.cons_swap b 1, Multiset.cons_swap a 1, hF _ _ _ le_rfl Multiset.cons_ne_zero]
      simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1 ≤ g from hg)]
      ring
    · simp
  · refine sum_congr rfl fun g' hg' =>
      congrArg Multiset.sum (Multiset.map_congr rfl fun u hu' => ?_)
    have h : ∀ g'' v, v ≤ c → ∀ x e, F g'' v (1 ::ₘ x ::ₘ e) =
        (2 * g'' - 1 + (Multiset.card e : ℚ)) * F g'' v (x ::ₘ e) := fun g'' v hv x e => by
      rw [hF g'' v _ hv Multiset.cons_ne_zero, Multiset.card_cons]
      push_cast
      ring
    rw [pairProd_one_cons _ _ (2 * g' - 1) (2 * (g - g' : ℕ) - 1) a b
      (h g' u.1 (hu u hu').1) (h (g - g') u.2 (hu u hu').2)]
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.1 hg'))]
    ring

/-- Mumford's recursion through its operator. -/
theorem hodgeCharNumber_eq_mumfordTerm (g : ℕ) (c d : Multiset ℕ) (hc : c.card ≠ 0)
    (hs : 2 < 2 * g + d.card) :
    hodgeCharNumber g c d = bernoulli (2 * c.sup + 2) / (Nat.factorial (2 * c.sup + 2)) *
      mumfordTerm hodgeCharNumber g c.sup (c.erase c.sup) d := by
  rw [hodgeCharNumber_eq g c d hc hs]
  rfl

/-- **Mumford's operator commutes with the string equation**: with a new point of height zero it
is the sum over the lowered points. -/
theorem mumfordStep_zero_cons {F : ℕ → Multiset ℕ → Multiset ℕ → ℚ} (g s : ℕ) (c d : Multiset ℕ)
    (hs : 2 < 2 * g + d.card)
    (hF : ∀ g' u e, u ≤ c → F g' u (0 ::ₘ e) = loweredSum (F g' u) e + stringDefect g' u e) :
    mumfordTerm F g s c (0 ::ₘ d) = loweredSum (mumfordTerm F g s c) d := by
  set l := 2 * s + 1 with hl
  set Z := (d.map fun k => if k = 0 then F g c ((2 * s) ::ₘ d.erase k) else 0).sum with hZ
  have hdef : ∀ e : Multiset ℕ, e ≠ 0 → e.card = d.card ∨ e.card = d.card + 1 →
      F g c (0 ::ₘ e) = loweredSum (F g c) e := by
    intro e he hcard
    rw [hF g c e le_rfl, stringDefect, if_neg (fun h => by
      have := congrArg Multiset.card h.2.2
      simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at this
      omega), if_neg (fun h => he h.2.2), add_zero]
  have h1 : F g c ((2 * s + 2) ::ₘ 0 ::ₘ d) =
      F g c (l ::ₘ d) + loweredSum (fun e => F g c ((2 * s + 2) ::ₘ e)) d := by
    rw [Multiset.cons_swap, hdef _ Multiset.cons_ne_zero (Or.inr (Multiset.card_cons _ _)),
      loweredSum_cons, if_neg (by omega)]
    congr 2
  have h2 : ((0 ::ₘ d).map fun k => F g c ((k + l) ::ₘ (0 ::ₘ d).erase k)).sum =
      F g c (l ::ₘ d) + loweredSum (fun e => (e.map fun k => F g c ((k + l) ::ₘ e.erase k)).sum) d
        + Z := by
    have e : ∀ k ∈ d, F g c ((k + l) ::ₘ (0 ::ₘ d).erase k) =
        F g c ((k + l - 1) ::ₘ d.erase k) +
          loweredSum (fun q => F g c ((k + l) ::ₘ q)) (d.erase k) := fun k hk => by
      rw [Multiset.erase_cons_tail_of_mem hk, Multiset.cons_swap,
        hdef _ Multiset.cons_ne_zero (Or.inl (by rw [Multiset.card_cons,
          Multiset.card_erase_add_one hk])), loweredSum_cons, if_neg (by omega)]
    have e' : loweredSum (fun e => (e.map fun k => F g c ((k + l) ::ₘ e.erase k)).sum) d + Z =
        (d.map fun k => F g c ((k + l - 1) ::ₘ d.erase k) +
          loweredSum (fun q => F g c ((k + l) ::ₘ q)) (d.erase k)).sum := by
      rw [hZ, Multiset.sum_map_add, loweredSum]
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
      have f : ∀ m ∈ d, (if m = 0 then 0 else F g c ((m - 1 + l) ::ₘ d.erase m) +
          ((d.erase m).map fun k =>
            F g c ((k + l) ::ₘ ((m - 1) ::ₘ d.erase m).erase k)).sum) =
          (if m = 0 then 0 else F g c ((m + l - 1) ::ₘ d.erase m)) +
          ((d.erase m).map fun k => if m = 0 then 0
            else F g c ((k + l) ::ₘ (m - 1) ::ₘ (d.erase m).erase k)).sum := fun m _ => by
        split_ifs with hm
        · simp
        · rw [show m - 1 + l = m + l - 1 by omega]
          exact congrArg _ (congrArg Multiset.sum (Multiset.map_congr rfl fun k hk => by
            rw [Multiset.erase_cons_tail_of_mem hk]))
      rw [Multiset.map_congr rfl f, Multiset.sum_map_add, add_right_comm, ← Multiset.sum_map_add]
      congr 1
      · refine congrArg Multiset.sum (Multiset.map_congr rfl fun m _ => ?_)
        split_ifs with hm
        · rw [zero_add, show m + l - 1 = 2 * s by omega]
        · rw [add_zero]
      · simp only [loweredSum]
        rw [sum_map_erase_comm d fun m k q => if m = 0 then 0 else
          F g c ((k + l) ::ₘ (m - 1) ::ₘ q)]
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head, Multiset.map_congr rfl e,
      zero_add, add_assoc, e']
  have h3 : (∑ a ∈ range (2 * s + 1), (-1 : ℚ) ^ a * boundaryTerm F g c a (2 * s - a) (0 ::ₘ d)) =
      loweredSum (fun e => ∑ a ∈ range (2 * s + 1),
        (-1 : ℚ) ^ a * boundaryTerm F g c a (2 * s - a) e) d + 2 * Z := by
    simp only [boundaryTerm_zero_cons g c _ _ d hs hF, mul_add, loweredSum_sum, loweredSum_mul,
      sum_add_distrib]
    set B := fun x y => boundaryTerm F g c x y d with hB
    have t : (∑ a ∈ range (2 * s + 1), (-1 : ℚ) ^ a * if a = 0 then 0 else B (a - 1) (2 * s - a)) +
        (∑ a ∈ range (2 * s + 1),
          (-1 : ℚ) ^ a * if 2 * s - a = 0 then 0 else B a (2 * s - a - 1)) = 0 := by
      rw [sum_range_succ', sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, if_true, mul_zero, add_zero]
      rw [← sum_add_distrib]
      refine sum_eq_zero fun a ha => ?_
      have := mem_range.1 ha
      rw [if_neg (by omega), if_neg (by omega), pow_succ,
        show 2 * s - (a + 1) = 2 * s - a - 1 by omega]
      ring
    have za : (∑ a ∈ range (2 * s + 1), (-1 : ℚ) ^ a * if a = 0 then
        (d.map fun k => if k = 0 then F g c ((2 * s - a) ::ₘ d.erase k) else 0).sum else 0) = Z := by
      rw [sum_eq_single 0 (fun a _ ha => by simp [ha]) (by simp)]
      simp [hZ]
    have zb : (∑ a ∈ range (2 * s + 1), (-1 : ℚ) ^ a * if 2 * s - a = 0 then
        (d.map fun k => if k = 0 then F g c (a ::ₘ d.erase k) else 0).sum else 0) = Z := by
      rw [sum_eq_single (2 * s) (fun a ha hne => by
        have := mem_range.1 ha
        rw [if_neg (by omega), mul_zero]) (by simp)]
      simp [hZ, pow_mul]
    rw [za, zb]
    simp only [hB] at t
    linear_combination t
  have hM : loweredSum (mumfordTerm F g s c) d = loweredSum (fun e => F g c ((2 * s + 2) ::ₘ e)) d +
      (-1) * loweredSum (fun e => (e.map fun k => F g c ((k + l) ::ₘ e.erase k)).sum) d +
      (1 / 2) * loweredSum (fun e => ∑ a ∈ range (2 * s + 1),
        (-1 : ℚ) ^ a * boundaryTerm F g c a (2 * s - a) e) d := by
    rw [← loweredSum_mul, ← loweredSum_mul, ← loweredSum_add, ← loweredSum_add]
    exact congrArg (loweredSum · d) (funext fun e => by simp only [mumfordTerm, ← hl]; ring)
  rw [hM]
  simp only [mumfordTerm, ← hl, h1, h2]
  rw [hl] at h2 ⊢
  rw [h3]
  ring

/-- **Mumford's operator commutes with the dilaton equation**: a new point of height one
multiplies it by the Euler number. -/
theorem mumfordTerm_one_cons {F : ℕ → Multiset ℕ → Multiset ℕ → ℚ} (g s : ℕ) (c d : Multiset ℕ)
    (hF : ∀ g' u e, u ≤ c → e ≠ 0 →
      F g' u (1 ::ₘ e) = (2 * g' - 2 + (Multiset.card e : ℚ)) * F g' u e) :
    mumfordTerm F g s c (1 ::ₘ d) =
      (2 * g - 2 + (Multiset.card d : ℚ)) * mumfordTerm F g s c d := by
  set χ : ℚ := 2 * g - 2 + (Multiset.card d : ℚ) with hχ
  have h1 : F g c ((2 * s + 2) ::ₘ 1 ::ₘ d) = (χ + 1) * F g c ((2 * s + 2) ::ₘ d) := by
    rw [Multiset.cons_swap, hF g _ _ le_rfl Multiset.cons_ne_zero, hχ, Multiset.card_cons]
    push_cast
    ring
  have h2 : ((1 ::ₘ d).map fun k => F g c ((k + (2 * s + 1)) ::ₘ (1 ::ₘ d).erase k)).sum =
      F g c ((2 * s + 2) ::ₘ d) +
        χ * (d.map fun k => F g c ((k + (2 * s + 1)) ::ₘ d.erase k)).sum := by
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head,
      ← Multiset.sum_map_mul_left, show 1 + (2 * s + 1) = 2 * s + 2 by omega]
    refine congrArg _ (congrArg Multiset.sum (Multiset.map_congr rfl fun k hk => ?_))
    rw [Multiset.erase_cons_tail_of_mem hk, Multiset.cons_swap,
      hF g _ _ le_rfl Multiset.cons_ne_zero, Multiset.card_cons, Multiset.card_erase_add_one hk]
  have h3 : (∑ a ∈ range (2 * s + 1), (-1 : ℚ) ^ a * boundaryTerm F g c a (2 * s - a) (1 ::ₘ d)) =
      χ * ∑ a ∈ range (2 * s + 1), (-1 : ℚ) ^ a * boundaryTerm F g c a (2 * s - a) d := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [boundaryTerm_one_cons g c _ _ d hF]
    ring
  rw [mumfordTerm, h1, h2, h3, mumfordTerm]
  ring

/-- **The string equation** of the integrals of Chern characters, from that of the intersection
numbers. -/
theorem hodgeCharNumber_zero_cons_of_psi
    (hψ : ∀ g d, psiNumber g (0 ::ₘ d) = loweredSum (psiNumber g) d + stringDefect g 0 d)
    (g : ℕ) (c d : Multiset ℕ) :
    hodgeCharNumber g c (0 ::ₘ d) =
      loweredSum (hodgeCharNumber g c) d + stringDefect g c d := by
  induction hk : c.card using Nat.strong_induction_on generalizing g c d with
  | _ k ih =>
    subst hk
    by_cases hc : c.card = 0
    · obtain rfl := Multiset.card_eq_zero.1 hc
      exact hψ g d
    have hc' : c ≠ 0 := fun h => hc (by rw [h, Multiset.card_zero])
    by_cases hs : 2 < 2 * g + d.card
    · have hlt : (c.erase c.sup).card < c.card := by
        rw [Multiset.card_erase_of_mem (sup_mem (Nat.pos_of_ne_zero hc))]
        exact Nat.pred_lt hc
      rw [hodgeCharNumber_eq_mumfordTerm g c (0 ::ₘ d) hc (by rw [Multiset.card_cons]; omega),
        mumfordStep_zero_cons g c.sup (c.erase c.sup) d hs
          (fun g' u e hu => ih _ ((Multiset.card_le_card hu).trans_lt hlt) g' u e rfl),
        stringDefect, if_neg (fun h => hc' h.2.1), if_neg (fun h => by
          have := congrArg Multiset.card h.2.2
          simp only [Multiset.card_zero] at this
          omega),
        add_zero, ← loweredSum_mul]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun m hm => ?_)
      split_ifs
      · rfl
      rw [hodgeCharNumber_eq_mumfordTerm g c _ hc (by
        rw [Multiset.card_cons, Multiset.card_erase_add_one hm]
        exact hs)]
    · have hl : loweredSum (hodgeCharNumber g c) d = 0 := by
        refine Multiset.sum_eq_zero fun y hy => ?_
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hy
        split_ifs
        · rfl
        exact hodgeCharNumber_eq_zero_of_unstable g c _ (by
          rw [Multiset.card_cons, Multiset.card_erase_add_one hm]
          exact hs)
      rw [hl, zero_add, stringDefect, if_neg (fun h => hc' h.2.1)]
      by_cases hc1 : g = 1 ∧ c = {0} ∧ d = 0
      · obtain ⟨rfl, rfl, rfl⟩ := hc1
        have h11 : psiNumber 1 (2 ::ₘ {0}) = 1 / 24 := by
          rw [← Multiset.cons_zero, Multiset.cons_swap, hψ, stringDefect,
            if_neg (fun h => by omega), if_neg (fun h => Multiset.cons_ne_zero h.2.2)]
          simpa [loweredSum] using psiNumber_one_one
        have hu : ∀ g' (e : Multiset ℕ), g' = 0 → e.card ≤ 2 → psiNumber g' e = 0 :=
          fun g' e h0 he => psiNumber_eq_zero g' e fun h => by omega
        rw [if_pos ⟨rfl, rfl, rfl⟩, hodgeCharNumber_eq_mumfordTerm 1 _ _ (by simp) (by simp)]
        simp only [Multiset.sup_singleton, Multiset.erase_singleton, hodgeCharNumber_zero,
          mumfordTerm, boundaryTerm, pairProd, Multiset.map_singleton, Multiset.sum_singleton,
          Multiset.antidiagonal_zero, Finset.sum_range_succ, Finset.sum_range_zero, mul_zero,
          zero_add, Nat.sub_self, tsub_zero, Nat.zero_lt_one, if_true, pow_zero, one_mul,
          Multiset.cons_zero]
        have hp : ∀ p ∈ ({0} : Multiset ℕ).antidiagonal, psiNumber 0 (0 ::ₘ p.1) = 0 ∧
            psiNumber 0 (0 ::ₘ p.2) = 0 := fun p hp => by
          have hp' : p.1.card + p.2.card = 1 := card_add_card_of_mem_antidiagonal hp
          constructor <;> exact hu 0 _ rfl (by rw [Multiset.card_cons]; omega)
        rw [h11, psiNumber_one_one, psiNumber_zero_three _ (by simp) (by simp), bernoulli_two,
          Multiset.sum_eq_zero (fun y hy => by
            obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.1 hy
            rw [(hp p hp').1, zero_mul]),
          Multiset.sum_eq_zero (fun y hy => by
            obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.1 hy
            rw [(hp p hp').2, mul_zero])]
        norm_num
      · rw [if_neg hc1]
        refine hodgeCharNumber_eq_zero g c _ fun hdim => hc1 ?_
        rw [Multiset.sum_cons, Multiset.card_cons, zero_add] at hdim
        obtain ⟨j, t, rfl⟩ : ∃ j t, c = j ::ₘ t :=
          ⟨c.sup, c.erase c.sup,
            (Multiset.cons_erase (sup_mem (Nat.pos_of_ne_zero hc))).symm⟩
        rw [Multiset.map_cons, Multiset.sum_cons] at hdim
        have ht := card_le_sum_degree t
        have hg : g = 1 := by omega
        have hd : d = 0 := Multiset.card_eq_zero.1 (by omega)
        obtain rfl : j = 0 := by omega
        obtain rfl : t = 0 := Multiset.card_eq_zero.1 (by omega)
        exact ⟨hg, rfl, hd⟩

/-- **The dilaton equation** of the integrals of Chern characters, from that of the intersection
numbers. -/
theorem hodgeCharNumber_one_cons_of_psi
    (hψ : ∀ g d, psiNumber g (1 ::ₘ d) =
      (2 * g - 2 + (Multiset.card d : ℚ)) * psiNumber g d + dilatonDefect g 0 d)
    (g : ℕ) (c d : Multiset ℕ) :
    hodgeCharNumber g c (1 ::ₘ d) =
      (2 * g - 2 + (Multiset.card d : ℚ)) * hodgeCharNumber g c d + dilatonDefect g c d := by
  induction hk : c.card using Nat.strong_induction_on generalizing g c d with
  | _ k ih =>
    subst hk
    by_cases hc : c.card = 0
    · obtain rfl := Multiset.card_eq_zero.1 hc
      exact hψ g d
    have hc' : c ≠ 0 := fun h => hc (by rw [h, Multiset.card_zero])
    rw [dilatonDefect, if_neg (fun h => hc' h.2.1), add_zero]
    by_cases hs : 2 < 2 * g + d.card
    · have hlt : (c.erase c.sup).card < c.card := by
        rw [Multiset.card_erase_of_mem (sup_mem (Nat.pos_of_ne_zero hc))]
        exact Nat.pred_lt hc
      have hF : ∀ g' u e, u ≤ c.erase c.sup → e ≠ 0 → hodgeCharNumber g' u (1 ::ₘ e) =
          (2 * g' - 2 + (Multiset.card e : ℚ)) * hodgeCharNumber g' u e := fun g' u e hu he => by
        rw [ih _ ((Multiset.card_le_card hu).trans_lt hlt) g' u e rfl, dilatonDefect,
          if_neg (fun h => he h.2.2), add_zero]
      rw [hodgeCharNumber_eq_mumfordTerm g c (1 ::ₘ d) hc (by rw [Multiset.card_cons]; omega),
        hodgeCharNumber_eq_mumfordTerm g c d hc hs, mumfordTerm_one_cons g _ _ d hF]
      ring
    · rw [hodgeCharNumber_eq_zero_of_unstable g c d hs, mul_zero]
      refine hodgeCharNumber_eq_zero g c _ fun hdim => ?_
      rw [Multiset.sum_cons, Multiset.card_cons] at hdim
      have ht := card_le_sum_degree c
      omega

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The string equation of Hodge integrals** over a stable space. -/
theorem hodgeNumber_zero_cons_of_psi
    (hψ : ∀ g d, psiNumber g (0 ::ₘ d) = loweredSum (psiNumber g) d + stringDefect g 0 d)
    (g : ℕ) (d : Multiset ℕ) (hs : 2 < 2 * g + d.card) (P : MvPolynomial ℕ R) :
    hodgeNumber g (0 ::ₘ d) P =
      (d.map fun k => if k = 0 then 0 else hodgeNumber g ((k - 1) ::ₘ d.erase k) P).sum := by
  have h : ∀ c : Multiset ℕ, algebraMap ℚ R (hodgeCharNumber g c (0 ::ₘ d)) =
      (d.map fun k => if k = 0 then (0 : R)
        else algebraMap ℚ R (hodgeCharNumber g c ((k - 1) ::ₘ d.erase k))).sum := fun c => by
    rw [hodgeCharNumber_zero_cons_of_psi hψ, stringDefect, if_neg (fun h => by
        have := congrArg Multiset.card h.2.2
        simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at this
        omega), if_neg (fun h => by
        have := congrArg Multiset.card h.2.2
        simp only [Multiset.card_zero] at this
        omega), add_zero, loweredSum, map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => ?_)
    rw [Function.comp_apply]
    split_ifs <;> simp
  simp only [hodgeNumber, h]
  generalize MvPolynomial.eval₂ MvPolynomial.C _ P = Q
  simp only [← Multiset.sum_map_mul_left]
  induction Q.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [sum_insert ha, ih, ← Multiset.sum_map_add]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => ?_)
    split_ifs <;> simp

/-- **The dilaton equation of Hodge integrals** off the exceptional case. -/
theorem hodgeNumber_one_cons_of_psi
    (hψ : ∀ g d, psiNumber g (1 ::ₘ d) =
      (2 * g - 2 + (Multiset.card d : ℚ)) * psiNumber g d + dilatonDefect g 0 d)
    (g : ℕ) (d : Multiset ℕ) (he : ¬(g = 1 ∧ d = 0)) (P : MvPolynomial ℕ R) :
    hodgeNumber g (1 ::ₘ d) P =
      (2 * g - 2 + (Multiset.card d : R)) * hodgeNumber g d P := by
  simp only [hodgeNumber, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [hodgeCharNumber_one_cons_of_psi hψ, dilatonDefect, if_neg (fun h => he ⟨h.1, h.2.2⟩),
    add_zero, map_mul]
  simp only [map_sub, map_add, map_mul, map_natCast, map_ofNat]
  ring

end GromovWitten
