/-
Face labels that solve the edge equations of a gluing of coloured tetrahedra.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Inversions
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# Face labels of a coloured gluing

Let two finite sets be identified by four bijections, one for each colour of a face. For two
colours the composite of one bijection and the inverse of the other permutes the first set, and
its orbits are the edges of the remaining two colours. There is a labelling of the faces modulo two
whose sum around each edge is one more than the length of the orbit.

By linear algebra it is enough that, for every invariant family on the edges whose sum in each
face vanishes, the parities of the restricted permutations add up to zero. These are counted by
inversions, for ranks that sort by the values of the family at a tetrahedron.

## Main results

* `FiniteTypeFoundations.SpinLift.exists_face_labels`: the labelling.
-/

noncomputable section

namespace FiniteTypeFoundations.SpinLift

/-- A sum over the elements where a function modulo two is one. -/
theorem sum_filter_eq_one {α : Type*} [Fintype α] (a f : α → ZMod 2) :
    ∑ t with a t = 1, f t = ∑ t, a t * f t := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (a t) with h | h <;> simp [h]

section Orbit

variable {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)

/-- The orbit of a point. -/
def orbit (t : α) : Finset α := {u | π.SameCycle t u}

/-- The parity of a cycle is one more than the length of its orbit. -/
theorem parity_cycleOf (t : α) :
    parity (Equiv.Perm.sign (π.cycleOf t)) = ((orbit π t).card : ZMod 2) + 1 := by
  by_cases h : π t = t
  · rw [(π.cycleOf_eq_one_iff).2 h, map_one, parity_one]
    have : orbit π t = {t} := by
      ext u
      simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hu => ?_, fun hu => hu ▸ Equiv.Perm.SameCycle.refl π t⟩
      obtain ⟨i, rfl⟩ := hu
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h i
    rw [this, Finset.card_singleton, Nat.cast_one, CharTwo.add_self_eq_zero]
  · have hsupp : (π.cycleOf t).support = orbit π t := by
      ext u
      simp [orbit, Equiv.Perm.mem_support_cycleOf_iff' h]
    rw [(π.isCycle_cycleOf h).sign, hsupp]
    have key : ∀ n : ℕ, parity (-(-1) ^ n) = (n : ZMod 2) + 1 := fun n => by
      induction n with
      | zero => simp [parity]
      | succ n ih =>
        rw [pow_succ, ← neg_mul, parity_mul, ih, Nat.cast_succ]
        simp [parity]
    exact key _


/-- The permutation restricted to an invariant set, as a permutation of the whole type. -/
def restrict (a : α → ZMod 2) (ha : ∀ t, a (π t) = a t) : Equiv.Perm α where
  toFun t := if a t = 1 then π t else t
  invFun t := if a t = 1 then π.symm t else t
  left_inv t := by by_cases h : a t = 1 <;> simp [h, ha]
  right_inv t := by
    have h' : a (π.symm t) = a t := by rw [← ha, Equiv.apply_symm_apply]
    by_cases h : a t = 1 <;> simp [h, h']

omit [Fintype α] [DecidableEq α] in
/-- The value of a restriction. -/
theorem restrict_apply (a : α → ZMod 2) (ha : ∀ t, a (π t) = a t) (t : α) :
    restrict π a ha t = if a t = 1 then π t else t := rfl

/-- The parity of restrictions is additive. -/
theorem parity_restrict_add (a b : α → ZMod 2) (ha : ∀ t, a (π t) = a t)
    (hb : ∀ t, b (π t) = b t) :
    parity (Equiv.Perm.sign (restrict π (a + b) fun t => by simp [ha, hb])) =
      parity (Equiv.Perm.sign (restrict π a ha)) + parity (Equiv.Perm.sign (restrict π b hb)) := by
  have hab : ∀ t, (a * b) (π t) = (a * b) t := fun t => by simp [ha, hb]
  have e : restrict π a ha * restrict π b hb =
      restrict π (a + b) (fun t => by simp [ha, hb]) *
        (restrict π (a * b) hab * restrict π (a * b) hab) := by
    ext t
    simp only [Equiv.Perm.mul_apply, restrict_apply, Pi.add_apply, Pi.mul_apply]
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (a t) with h | h <;>
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (b t) with h' | h' <;>
      simp [h, h', ha, hb, CharTwo.add_self_eq_zero]
  rw [← parity_mul, ← map_mul, e, map_mul, map_mul, Int.units_mul_self, mul_one]

/-- The cycles weighted by a function add up to the restriction to its orbit sums. -/
theorem sum_mul_parity_cycleOf (c : α → ZMod 2) :
    ∃ ha : ∀ t, (∑ s, c s * ind (π.SameCycle s (π t))) = ∑ s, c s * ind (π.SameCycle s t),
      ∑ t, c t * parity (Equiv.Perm.sign (π.cycleOf t)) =
        parity (Equiv.Perm.sign
          (restrict π (fun u => ∑ s, c s * ind (π.SameCycle s u)) ha)) := by
  have hinv : ∀ (S : Finset α) t, (∑ s ∈ S, c s * ind (π.SameCycle s (π t))) =
      ∑ s ∈ S, c s * ind (π.SameCycle s t) := fun S t => by
    simp only [ind, Equiv.Perm.sameCycle_apply_right]
  refine ⟨hinv Finset.univ, ?_⟩
  suffices ∀ (S : Finset α) (a : α → ZMod 2) (ha : ∀ t, a (π t) = a t),
      a = (fun u => ∑ s ∈ S, c s * ind (π.SameCycle s u)) →
      ∑ t ∈ S, c t * parity (Equiv.Perm.sign (π.cycleOf t)) =
        parity (Equiv.Perm.sign (restrict π a ha)) from
    this Finset.univ _ (hinv Finset.univ) rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rintro a ha rfl
    rw [Finset.sum_empty, show restrict π _ ha = 1 from Equiv.ext fun t => by
      simp [restrict_apply], map_one, parity_one]
  | @insert s S hs ih =>
    rintro a ha rfl
    have h1 : ∀ t, (fun u => c s * ind (π.SameCycle s u)) (π t) =
        (fun u => c s * ind (π.SameCycle s u)) t := fun t => by
      simp only [ind, Equiv.Perm.sameCycle_apply_right]
    have e : restrict π (fun u => ∑ x ∈ insert s S, c x * ind (π.SameCycle x u)) ha =
        restrict π ((fun u => c s * ind (π.SameCycle s u)) +
        fun u => ∑ x ∈ S, c x * ind (π.SameCycle x u)) (fun t => by
          simp only [Pi.add_apply, hinv, h1]) :=
      Equiv.ext fun t => by simp [restrict_apply, Finset.sum_insert hs]
    rw [Finset.sum_insert hs, e, parity_restrict_add π _ _ h1 (hinv S), ← ih _ (hinv S) rfl]
    congr 1
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (c s) with h | h
    · rw [show restrict π _ h1 = 1 from Equiv.ext fun t => by simp [restrict_apply, h],
        map_one, parity_one, h, zero_mul]
    · refine Eq.trans (by rw [h, one_mul]) (?_ : parity (Equiv.Perm.sign (π.cycleOf s)) = _)
      refine congrArg (fun p => parity (Equiv.Perm.sign p)) (Equiv.ext fun t => ?_)
      rw [restrict_apply, Equiv.Perm.cycleOf_apply]
      simp [h, ind]

/-- The parity of a restriction is the parity of the inversions of the permutation on the set. -/
theorem parity_restrict (a : α → ZMod 2) (ha : ∀ t, a (π t) = a t) {r : α → ℕ}
    (hr : Function.Injective r) :
    parity (Equiv.Perm.sign (restrict π a ha)) = inversions {t | a t = 1} r r π := by
  obtain ⟨s, hs, hlt⟩ := exists_rank fun t => if a t = 1 then 0 else 1
  rw [← inversions_univ _ r hr, inversions_eq_of_image_eq (restrict π a ha).injective.injOn
    (Finset.image_univ_equiv _) hr.injOn hs.injOn,
    inversions_eq_of_image_eq (W := {t | a t = 1}) π.injective.injOn (by
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_)
        (Finset.card_image_of_injective _ π.injective).ge
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      simpa [ha] using ht) hr.injOn hs.injOn]
  have hz : ∀ t u, a t ≠ 1 ∨ a u ≠ 1 → reversal s s (restrict π a ha) t u = 0 := fun t u h => by
    by_cases ht : a t = 1 <;> by_cases hu : a u = 1
    · exact (h.elim (absurd ht) (absurd hu))
    · simp [reversal, ind, restrict_apply, ht, hu, hlt t u (by simp [ht, hu]),
        hlt (π t) u (by simp [ha, ht, hu]), CharTwo.add_self_eq_zero]
    · simp [reversal, ind, restrict_apply, ht, hu, (hlt u t (by simp [ht, hu])).asymm,
        (hlt (π u) t (by simp [ha, ht, hu])).asymm, CharTwo.add_self_eq_zero]
    · simp [reversal, restrict_apply, ht, hu, CharTwo.add_self_eq_zero]
  have hsub : ∀ t, (fun u => ind (s t < s u) * reversal s s (restrict π a ha) t u) =
      fun u => if a t = 1 ∧ a u = 1 then ind (s t < s u) * reversal s s π t u else 0 := fun t =>
    funext fun u => by
      by_cases h : a t = 1 ∧ a u = 1
      · simp [reversal, restrict_apply, h]
      · rw [if_neg h, hz t u (not_and_or.1 h), mul_zero]
  simp only [inversions, hsub, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ← Finset.sum_filter]

end Orbit

/-- The values of the edges of a tetrahedron of a pattern: the first index is the face and the
second the face that follows it around the edge. -/
def edgeValue (p : ZMod 2 × ZMod 2 × ZMod 2) (k l : Fin 4) : ZMod 2 :=
  ![![0, p.1 + p.2.1, p.1 + p.2.2, p.2.1 + p.2.2], ![p.1 + p.2.1, 0, p.1, p.2.1],
    ![p.1 + p.2.2, p.1, 0, p.2.2], ![p.2.1 + p.2.2, p.2.1, p.2.2, 0]] k l

/-- The class of a pattern at a face. -/
def faceClass (k : Fin 4) (p : ZMod 2 × ZMod 2 × ZMod 2) : ℕ :=
  ∑ l : Fin 4, (edgeValue p k l).val * 2 ^ (l : ℕ)

/-- The number of a pattern. -/
def patternCode (p : ZMod 2 × ZMod 2 × ZMod 2) : ℕ := p.1.val * 4 + p.2.1.val * 2 + p.2.2.val

/-- The common marked edges of two patterns at a face, modulo two. -/
def facePairing (k : Fin 4) (p q : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ l : Fin 4, edgeValue p k l * edgeValue q k l

/-- The contribution of a pair of patterns. -/
def weight (p q : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ k : Fin 4, ind (faceClass k p < faceClass k q) *
    (ind (patternCode p < patternCode q) * facePairing k p q)

/-- Symmetric values with vanishing sums at the faces come from a pattern. -/
theorem eq_edgeValue {a : Fin 4 → Fin 4 → ZMod 2} (hsymm : ∀ k l, a k l = a l k)
    (hdiag : ∀ k, a k k = 0) (hrow : ∀ k, ∑ l, a k l = 0) (k l : Fin 4) :
    a k l = edgeValue (a 1 2, a 1 3, a 2 3) k l := by
  have h1 := hrow 1
  have h2 := hrow 2
  have h3 := hrow 3
  simp only [Fin.sum_univ_four, hdiag, hsymm 1 0, hsymm 2 0, hsymm 2 1, hsymm 3 0, hsymm 3 1,
    hsymm 3 2, add_zero] at h1 h2 h3
  fin_cases k <;> fin_cases l <;>
    simp [edgeValue, hdiag, hsymm 1 0, hsymm 2 0, hsymm 2 1, hsymm 3 0, hsymm 3 1, hsymm 3 2]
  all_goals first
    | linear_combination h1 - CharTwo.add_self_eq_zero (a 1 2) - CharTwo.add_self_eq_zero (a 1 3)
    | linear_combination h2 - CharTwo.add_self_eq_zero (a 1 2) - CharTwo.add_self_eq_zero (a 2 3)
    | linear_combination h3 - CharTwo.add_self_eq_zero (a 1 3) - CharTwo.add_self_eq_zero (a 2 3)

/-- A sum of a function of a key is a sum over the keys with the numbers of their occurrences. -/
theorem sum_comp_eq {α P : Type*} [Fintype α] [Fintype P] [DecidableEq P] (g : α → P)
    (f : P → ZMod 2) : ∑ t, f (g t) = ∑ p, (∑ t, ind (g t = p)) * f p := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [ind]

/-- A double sum of a function of two keys by the numbers of their occurrences. -/
theorem sum_comp_pair {α : Type*} [Fintype α] (g : α → ZMod 2 × ZMod 2 × ZMod 2) :
    ∑ t, ∑ u, weight (g t) (g u) =
      ∑ p, ∑ q, (∑ t, ind (g t = p)) * (∑ u, ind (g u = q)) * weight p q := by
  rw [sum_comp_eq g fun p => ∑ u, weight p (g u)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_comp_eq g (weight p), Finset.mul_sum]
  simp only [mul_assoc]

variable {α β : Type*} [Fintype α] [Fintype β] (σ : Fin 4 → α ≃ β)

/-- **The quadratic identity**: two sides identified at every face, with patterns of the same
classes at each face, have the same quadratic form. -/
theorem sum_weight_add_sum_weight {pat : α → ZMod 2 × ZMod 2 × ZMod 2}
    {pat' : β → ZMod 2 × ZMod 2 × ZMod 2}
    (h : ∀ k t, faceClass k (pat' (σ k t)) = faceClass k (pat t)) :
    (∑ t, ∑ u, weight (pat t) (pat u)) + ∑ t, ∑ u, weight (pat' t) (pat' u) = 0 := by
  set n : ZMod 2 × ZMod 2 × ZMod 2 → ZMod 2 := fun p => ∑ t, ind (pat t = p)
  set n' : ZMod 2 × ZMod 2 × ZMod 2 → ZMod 2 := fun p => ∑ t, ind (pat' t = p)
  have hcls : ∀ (k : Fin 4) (c : ℕ),
      ∑ t, ind (faceClass k (pat t) = c) = ∑ t, ind (faceClass k (pat' t) = c) := fun k c =>
    Fintype.sum_equiv (σ k) _ _ fun t => by rw [h]
  have hpair : ∀ (k : Fin 4) (p q : ZMod 2 × ZMod 2 × ZMod 2),
      (∀ x, ind (faceClass k x = faceClass k p) = ind (x = p) + ind (x = q)) →
      n p + n' p = n q + n' q := fun k p q hpq => by
    have e := hcls k (faceClass k p)
    simp only [hpq, Finset.sum_add_distrib] at e
    linear_combination e + CharTwo.add_self_eq_zero (n' p) - CharTwo.add_self_eq_zero (n q)
  have h1 : ∀ p, n p + n' p = n (p.1, p.2.1, p.2.2 + 1) + n' (p.1, p.2.1, p.2.2 + 1) := fun p =>
    hpair 1 p _ (by revert p; unfold faceClass edgeValue ind; decide)
  have h2 : ∀ p, n p + n' p = n (p.1, p.2.1 + 1, p.2.2) + n' (p.1, p.2.1 + 1, p.2.2) := fun p =>
    hpair 2 p _ (by revert p; unfold faceClass edgeValue ind; decide)
  have h3 : ∀ p, n p + n' p = n (p.1 + 1, p.2.1, p.2.2) + n' (p.1 + 1, p.2.1, p.2.2) := fun p =>
    hpair 3 p _ (by revert p; unfold faceClass edgeValue ind; decide)
  have hn : ∀ p, n' p = n p + (n 0 + n' 0) := fun p => by
    have hconst : n p + n' p = n 0 + n' 0 := by
      obtain ⟨x, y, z⟩ := p
      have hx : n (x, y, z) + n' (x, y, z) = n (0, y, z) + n' (0, y, z) := by
        rcases (show ∀ w : ZMod 2, w = 0 ∨ w = 1 by decide) x with rfl | rfl
        exacts [rfl, by simpa using (h3 (0, y, z)).symm]
      have hy : n (0, y, z) + n' (0, y, z) = n (0, 0, z) + n' (0, 0, z) := by
        rcases (show ∀ w : ZMod 2, w = 0 ∨ w = 1 by decide) y with rfl | rfl
        exacts [rfl, by simpa using (h2 (0, 0, z)).symm]
      have hz : n (0, 0, z) + n' (0, 0, z) = n (0, 0, 0) + n' (0, 0, 0) := by
        rcases (show ∀ w : ZMod 2, w = 0 ∨ w = 1 by decide) z with rfl | rfl
        exacts [rfl, by simpa using (h1 (0, 0, 0)).symm]
      exact hx.trans (hy.trans hz)
    linear_combination hconst - CharTwo.add_self_eq_zero (n p)
  obtain ⟨d, hd⟩ : ∃ d, ∀ p, n' p = n p + d := ⟨_, hn⟩
  rw [sum_comp_pair pat, sum_comp_pair pat']
  show ∑ p, ∑ q, n p * n q * weight p q + ∑ p, ∑ q, n' p * n' q * weight p q = 0
  simp only [hd]
  have hrows : ∀ p, (∑ q, weight p q) + ∑ q, weight q p = 0 := by
    unfold weight facePairing faceClass edgeValue patternCode ind
    decide
  have htot : ∑ p, ∑ q, weight p q = 0 := by
    unfold weight facePairing faceClass edgeValue patternCode ind
    decide
  calc _ = d * (∑ p, n p * ((∑ q, weight p q) + ∑ q, weight q p)) +
        d * d * ∑ p, ∑ q, weight p q := by
        simp only [Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun p q => d * (n p * weight q p))]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        linear_combination CharTwo.add_self_eq_zero (n p * n q * weight p q)
    _ = 0 := by simp [hrows, htot]

/-- **The parities at the edges add up to zero.** -/
theorem sum_inversions_eq_zero (A : Fin 4 → Fin 4 → α → ZMod 2)
    (hsymm : ∀ k l t, A k l t = A l k t) (hdiag : ∀ k t, A k k t = 0)
    (hinv : ∀ k l t, A k l ((σ l).symm (σ k t)) = A k l t) (hrow : ∀ k t, ∑ l, A k l t = 0)
    {r : α → ℕ} {r' : β → ℕ} (hr : Function.Injective r) (hr' : Function.Injective r')
    (hrp : ∀ t u, patternCode (A 1 2 t, A 1 3 t, A 2 3 t) <
      patternCode (A 1 2 u, A 1 3 u, A 2 3 u) → r t < r u)
    (hrp' : ∀ t u, patternCode (A 1 2 ((σ 1).symm t), A 1 3 ((σ 1).symm t), A 2 3 ((σ 2).symm t)) <
      patternCode (A 1 2 ((σ 1).symm u), A 1 3 ((σ 1).symm u), A 2 3 ((σ 2).symm u)) →
        r' t < r' u) :
    ∑ k, ∑ l, inversions {t | A k l t = 1} r r' (σ k) = 0 := by
  set pat := fun t => (A 1 2 t, A 1 3 t, A 2 3 t)
  set pat' := fun t => (A 1 2 ((σ 1).symm t), A 1 3 ((σ 1).symm t), A 2 3 ((σ 2).symm t))
  have hA : ∀ k l t, A k l t = edgeValue (pat t) k l := fun k l t =>
    eq_edgeValue (a := fun k l => A k l t) (fun k l => hsymm k l t) (fun k => hdiag k t)
      (fun k => hrow k t) k l
  have hA' : ∀ k l t, A k l ((σ k).symm t) = edgeValue (pat' t) k l := fun k l t =>
    eq_edgeValue (a := fun k l => A k l ((σ k).symm t)) (fun k l => by
      have := hinv k l ((σ k).symm t)
      rw [Equiv.apply_symm_apply] at this
      rw [← this, hsymm]) (fun k => hdiag k _) (fun k => hrow k _) k l
  have hcls : ∀ k t, faceClass k (pat' (σ k t)) = faceClass k (pat t) := fun k t => by
    simp only [faceClass, ← hA', Equiv.symm_apply_apply, ← hA]
  have hzero : ∀ k p q, faceClass k p = faceClass k q → facePairing k p q = 0 := by
    unfold faceClass facePairing edgeValue
    decide
  have hcode : ∀ p q, patternCode p = patternCode q → p = q := by
    unfold patternCode
    decide
  have key : ∀ k, ∑ l, inversions {t | A k l t = 1} r r' (σ k) =
      (∑ t, ∑ u, ind (faceClass k (pat t) < faceClass k (pat u)) *
        (ind (patternCode (pat t) < patternCode (pat u)) * facePairing k (pat t) (pat u))) +
      ∑ t, ∑ u, ind (faceClass k (pat' t) < faceClass k (pat' u)) *
        (ind (patternCode (pat' t) < patternCode (pat' u)) *
          facePairing k (pat' t) (pat' u)) := fun k => by
    have e : ∑ l, inversions {t | A k l t = 1} r r' (σ k) = ∑ t, ∑ u, ind (r t < r u) *
        (reversal r r' (σ k) t u * facePairing k (pat t) (pat u)) := by
      simp only [inversions, sum_filter_eq_one, facePairing, Finset.mul_sum, ← hA]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => by ring
    obtain ⟨s, hs, hlt⟩ := exists_rank fun t => faceClass k (pat t)
    rw [e, sum_ind_lt_mul hr.injOn hs.injOn fun t ht u hu => by
      rw [reversal_comm (W := Finset.univ) hr.injOn (hr'.comp (σ k).injective).injOn
        (Finset.mem_univ t) (Finset.mem_univ u)]
      simp only [facePairing, mul_comm (edgeValue (pat t) k _)]]
    rw [Fintype.sum_equiv (σ k).symm (fun t => ∑ u, ind (faceClass k (pat' t) < faceClass k
      (pat' u)) * (ind (patternCode (pat' t) < patternCode (pat' u)) * facePairing k (pat' t)
        (pat' u))) (fun t => ∑ u, ind (faceClass k (pat t) < faceClass k (pat u)) *
      (ind (patternCode (pat' (σ k t)) < patternCode (pat' (σ k u))) *
        facePairing k (pat t) (pat u))) fun t => Fintype.sum_equiv (σ k).symm _ _ fun u => by
      simp only [Equiv.apply_symm_apply, facePairing, ← hA', ← hA]
      rw [← hcls k ((σ k).symm t), ← hcls k ((σ k).symm u), Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases lt_trichotomy (faceClass k (pat t)) (faceClass k (pat u)) with hk | hk | hk
    · have hne : patternCode (pat t) ≠ patternCode (pat u) := fun he =>
        hk.ne (by rw [hcode _ _ he])
      have hne' : patternCode (pat' (σ k t)) ≠ patternCode (pat' (σ k u)) := fun he =>
        hk.ne (by rw [← hcls k t, ← hcls k u, hcode _ _ he])
      rcases hne.lt_or_gt with h1 | h1 <;> rcases hne'.lt_or_gt with h2 | h2 <;>
        simp [ind, reversal, hlt t u hk, hk, h1, h1.asymm, h2, h2.asymm,
          hrp _ _ h1, (hrp _ _ h1).asymm, hrp' _ _ h2, (hrp' _ _ h2).asymm,
          CharTwo.add_self_eq_zero]
    · rw [hzero k _ _ hk]
      simp
    · simp [ind, (hlt u t hk).asymm, hk.asymm]
  rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_add_distrib]
  refine Eq.trans ?_ (sum_weight_add_sum_weight σ hcls)
  congr 1 <;>
    (simp only [weight]
     rw [Finset.sum_comm]
     exact Finset.sum_congr rfl fun t _ => Finset.sum_comm)

variable [DecidableEq α] [DecidableEq β]

/-- **Labels of the faces** whose sum around each edge is one more than the length of its orbit. -/
theorem exists_face_labels :
    ∃ x : α → Fin 4 → ZMod 2, ∀ k l : Fin 4, k < l → ∀ t,
      ∑ u ∈ orbit ((σ k).trans (σ l).symm) t, (x u k + x u l) =
        ((orbit ((σ k).trans (σ l).symm) t).card : ZMod 2) + 1 := by
  let π : Fin 4 → Fin 4 → Equiv.Perm α := fun k l => (σ k).trans (σ l).symm
  let M : (α × Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 × Fin 4 × α → ZMod 2) :=
    { toFun := fun x i => ind (i.1 < i.2.1) *
        ∑ u ∈ orbit (π i.1 i.2.1) i.2.2, (x (u, i.1) + x (u, i.2.1))
      map_add' := fun x y => funext fun i => by
        simp only [Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun u _ => by ring)
      map_smul' := fun z x => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring }
  let b : Fin 4 × Fin 4 × α → ZMod 2 := fun i =>
    ind (i.1 < i.2.1) * parity (Equiv.Perm.sign ((π i.1 i.2.1).cycleOf i.2.2))
  suffices b ∈ LinearMap.range M by
    obtain ⟨x, hx⟩ := this
    refine ⟨fun t k => x (t, k), fun k l hkl t => ?_⟩
    have := congrFun hx (k, l, t)
    simpa [M, b, π, ind, hkl, parity_cycleOf] using this
  by_contra hb
  obtain ⟨φ, hφb, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
  refine hφb ?_
  set c : Fin 4 × Fin 4 × α → ZMod 2 := fun i => φ (Pi.single i 1)
  have hφc : ∀ y, φ y = ∑ i, c i * y i := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (y i) = y i • Pi.single i (1 : ZMod 2) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  let a : Fin 4 → Fin 4 → α → ZMod 2 := fun k l u =>
    ind (k < l) * ∑ t, c (k, l, t) * ind ((π k l).SameCycle t u)
  let A : Fin 4 → Fin 4 → α → ZMod 2 := fun k l u => a k l u + a l k u
  have hinv : ∀ k l t, A k l ((σ l).symm (σ k t)) = A k l t := fun k l t => by
    have h1 : ∀ s, (π k l).SameCycle s ((σ l).symm (σ k t)) ↔ (π k l).SameCycle s t := fun s =>
      Equiv.Perm.sameCycle_apply_right (f := π k l)
    have h2 : ∀ s, (π l k).SameCycle s ((σ l).symm (σ k t)) ↔ (π l k).SameCycle s t := fun s => by
      rw [← Equiv.Perm.sameCycle_apply_right (f := π l k)]
      simp [π]
    simp only [A, a, ind, h1, h2]
  have hrow : ∀ k t, ∑ l, A k l t = 0 := fun k₀ t₀ => by
    have h : φ (M (Pi.single (t₀, k₀) 1)) = 0 :=
      (Submodule.mem_bot (ZMod 2)).1 (hφ ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self M _))
    rw [hφc] at h
    refine Eq.trans ?_ h
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have e : ∀ k l t, c (k, l, t) * M (Pi.single (t₀, k₀) 1) (k, l, t) =
        (ind (k = k₀) + ind (l = k₀)) * (ind (k < l) * (c (k, l, t) *
          ind ((π k l).SameCycle t t₀))) := fun k l t => by
      simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib, Pi.single_apply,
        Prod.mk.injEq]
      by_cases hk : k = k₀ <;> by_cases hl : l = k₀ <;>
        simp [ind, hk, hl, orbit, Finset.sum_ite_eq', mul_comm,
          CharTwo.add_self_eq_zero]
    simp only [e, ← Finset.mul_sum, A, a]
    rw [Finset.sum_add_distrib]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [eq_comm, Fintype.sum_eq_single k₀ fun x hx => by simp [ind, hx]]
      simp [ind]
    · rw [eq_comm, Finset.sum_comm, Fintype.sum_eq_single k₀ fun x hx => by simp [ind, hx]]
      simp [ind]
  obtain ⟨r, hr, hrp⟩ := exists_rank fun t => patternCode (A 1 2 t, A 1 3 t, A 2 3 t)
  obtain ⟨r', hr', hrp'⟩ := exists_rank fun t => patternCode
    (A 1 2 ((σ 1).symm t), A 1 3 ((σ 1).symm t), A 2 3 ((σ 2).symm t))
  have hsymm : ∀ k l t, A k l t = A l k t := fun k l t => add_comm _ _
  have hdiag : ∀ k t, A k k t = 0 := fun k t => CharTwo.add_self_eq_zero _
  have hzero := sum_inversions_eq_zero σ A hsymm hdiag hinv hrow hr hr' hrp hrp'
  rw [hφc]
  refine Eq.trans ?_ hzero
  have hpair : ∀ k l, k < l → ∑ t, c (k, l, t) * b (k, l, t) =
      inversions {t | A k l t = 1} r r' (σ k) + inversions {t | A l k t = 1} r r' (σ l) :=
      fun k l hkl => by
    obtain ⟨ha, e⟩ := sum_mul_parity_cycleOf (π := π k l) fun t => c (k, l, t)
    simp only [b, ind, hkl, if_true, one_mul] at e ⊢
    rw [e, parity_restrict (π k l) _ ha hr]
    have hW : ∀ t, (∑ s, c (k, l, s) * if (π k l).SameCycle s t then 1 else 0) = A k l t :=
      fun t => by simp [A, a, ind, hkl, hkl.asymm]
    simp only [hW]
    have himage : ({t | A k l t = 1} : Finset α).image (σ k) =
        ({t | A k l t = 1} : Finset α).image (σ l) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(σ l).symm (σ k t), by rwa [hinv], Equiv.apply_symm_apply _ _⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(σ k).symm (σ l t), by rwa [hsymm, hinv, hsymm], Equiv.apply_symm_apply _ _⟩
    rw [show ⇑(π k l) = (σ l).symm ∘ σ k from rfl,
      inversions_comp (r' := r') (σ k).injective.injOn hr.injOn hr'.injOn
        (hr.comp (σ l).symm.injective).injOn, himage, inversions_symm (σ l) hr hr']
    exact congrArg _ (by simp only [hsymm k l])
  have hall : ∀ k l, ∑ t, c (k, l, t) * b (k, l, t) = ind (k < l) *
      (inversions {t | A k l t = 1} r r' (σ k) + inversions {t | A l k t = 1} r r' (σ l)) :=
      fun k l => by
    by_cases h : k < l
    · rw [hpair k l h]; simp [ind, h]
    · simp [b, ind, h]
  have hd : ∀ k, inversions {t | A k k t = 1} r r' (σ k) = 0 := fun k => by
    simp [inversions, hdiag]
  simp only [Fintype.sum_prod_type, hall]
  simp [Fin.sum_univ_four, ind, hd]
  ring

end FiniteTypeFoundations.SpinLift

end
