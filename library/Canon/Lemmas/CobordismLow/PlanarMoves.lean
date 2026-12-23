import Canon.Lemmas.CobordismLow.HandleMoves
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.OfFn

/-!
# Planar changes of the parameters are moves

Cutting a connected surface along one loop of each handle leaves a planar surface, with two ends
for each handle and one for each leg. A diffeomorphism of that planar surface, fixed near its
ends, changes the rotation at an end by a multiple of its winding plus a symmetric combination of
the degrees of the other ends. Such a change is an equivalence of parameters.

## Main definitions

* `CobordismLow.HandleMoves.endDegree`: the degrees of the ends of the planar surface.
* `CobordismLow.HandleMoves.planarChange`: the change at an end.

## Main results

* `CobordismLow.HandleMoves.equiv_planarChange`: planar changes are moves.
* `CobordismLow.HandleMoves.equiv_twist_fst`, `CobordismLow.HandleMoves.equiv_twist_snd`: twists
  along one loop of a handle are moves.
-/

namespace CobordismLow.HandleMoves

variable {ι : Type*} {g : ℕ}

/-- The degrees of the ends left by cutting the handles: `a + 1` and `1 - a` for a handle whose
first loop turns `a` times, and `q i` for a leg. -/
def endDegree (v : Fin g → ℤ × ℤ) (q : ι → ℤ) : (Fin g × Bool) ⊕ ι → ℤ
  | .inl (k, true) => (v k).1 + 1
  | .inl (k, false) => 1 - (v k).1
  | .inr i => q i

/-- The change of rotation at an end made by a planar diffeomorphism that rotates the ends `r`
times and winds each two of them `A` times about each other. -/
def planarChange {E : Type*} [Fintype E] (u : E → ℤ) (r : E → ℤ) (A : E → E → ℤ) (e : E) : ℤ :=
  (u e - 1) * r e + ∑ f, A e f * u f

/-- The weighted sum of the planar changes is even. -/
theorem cast_sum_mul_planarChange {E : Type*} [Fintype E] (u r : E → ℤ) (A : E → E → ℤ)
    (hA : ∀ e f, A e f = A f e) (h0 : ∀ e, A e e = 0) :
    ((∑ e, u e * planarChange u r A e : ℤ) : ZMod 2) = 0 := by
  classical
  have hidem : ∀ z : ZMod 2, z * (z - 1) = 0 := by decide
  push_cast [planarChange]
  simp only [mul_add, ← mul_assoc, hidem, zero_mul, zero_add, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun {p} hp => ?_)
    (fun _ => Finset.mem_univ _) Prod.swap_swap
  · simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hA p.2 p.1]
    have key : ∀ a b c : ZMod 2, a * c * b + b * c * a = 0 := by decide
    exact key _ _ _
  · intro e
    obtain ⟨x, y⟩ := p
    obtain rfl : y = x := congrArg Prod.fst e
    simp [h0] at hp

variable [DecidableEq ι] [Fintype ι]

/-- In genus zero a planar change lies in the lattice of rotations. -/
theorem planarChange_mem_zeroLattice (q r : ι → ℤ) (A : ι → ι → ℤ) (hA : ∀ i j, A i j = A j i)
    (h0 : ∀ i, A i i = 0) : planarChange q r A ∈ zeroLattice q := by
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have e : planarChange q r A =
      (∑ i, r i • (Pi.single i (q i - 1) : ι → ℤ)) +
        ∑ i, ∑ j, if i < j then
          A i j • (Pi.single i (q j) + Pi.single j (q i) : ι → ℤ) else 0 := by
    funext x
    have hite : ∀ i j, (if i < j then A i j • (Pi.single i (q j) + Pi.single j (q i) : ι → ℤ)
        else 0) x = (if i = x then (if i < j then A i j * q j else 0) else 0) +
          (if j = x then (if i < j then A i j * q i else 0) else 0) := by
      intro i j
      split_ifs <;> simp_all [Pi.single_apply, mul_add, eq_comm]
    have hsingle : (∑ i, (r i • (Pi.single i (q i - 1) : ι → ℤ)) x) = (q x - 1) * r x := by
      simp [Pi.single_apply, mul_comm]
    have hsum : (∑ i, ∑ j, (if i = x then (if i < j then A i j * q j else 0) else 0)) =
        ∑ j, if x < j then A x j * q j else 0 := by
      simp [← Finset.sum_filter]
    have hsum' : (∑ i, ∑ j, (if j = x then (if i < j then A i j * q i else 0) else 0)) =
        ∑ j, if j < x then A x j * q j else 0 := by
      simp [hA x]
    simp only [planarChange, Pi.add_apply, Finset.sum_apply, hsingle, hite,
      Finset.sum_add_distrib, hsum, hsum']
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy x j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [h0]
    · simp [h, h.not_gt]
  rw [e]
  have hr : ∀ i, Pi.single i (q i - 1) ∈ zeroLattice q := fun i =>
    AddSubgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
  have hp : ∀ i j, i ≠ j → Pi.single i (q j) + Pi.single j (q i) ∈ zeroLattice q := fun i j h =>
    AddSubgroup.subset_closure (Or.inr ⟨i, j, h, rfl⟩)
  refine add_mem (sum_mem fun i _ => AddSubgroup.zsmul_mem _ (hr i) _)
    (sum_mem fun i _ => sum_mem fun j _ => ?_)
  split_ifs with h
  · exact AddSubgroup.zsmul_mem _ (hp i j h.ne) _
  · exact zero_mem _

/-- A planar change does not alter the class of the parameters: the second loop of each handle
changes by the difference at its two ends, and each leg by the change at its end. -/
theorem equiv_planarChange {q : ι → ℤ} (v : Fin g → ℤ × ℤ) (t : ι → ℤ)
    (hq : Even (∑ i, q i)) (r : (Fin g × Bool) ⊕ ι → ℤ)
    (A : (Fin g × Bool) ⊕ ι → (Fin g × Bool) ⊕ ι → ℤ) (hA : ∀ e f, A e f = A f e)
    (h0 : ∀ e, A e e = 0) :
    Equiv q ⟨List.ofFn v, t⟩
      ⟨List.ofFn fun k => ((v k).1, (v k).2 + (planarChange (endDegree v q) r A (.inl (k, true)) -
          planarChange (endDegree v q) r A (.inl (k, false)))),
        t + fun i => planarChange (endDegree v q) r A (.inr i)⟩ := by
  classical
  set D := planarChange (endDegree v q) r A with hD
  have harf : arf q ⟨List.ofFn v, t⟩ = arf q
      ⟨List.ofFn fun k => ((v k).1, (v k).2 + (D (.inl (k, true)) - D (.inl (k, false)))),
        t + fun i => D (.inr i)⟩ := by
    have key := cast_sum_mul_planarChange (endDegree v q) r A hA h0
    rw [← hD, Fintype.sum_sum_type, Fintype.sum_prod_type] at key
    simp only [Fintype.sum_bool, endDegree] at key
    push_cast at key
    simp only [arf, List.map_ofFn, List.sum_ofFn, Function.comp_def, Pi.add_apply, mul_add]
    push_cast
    have e : ∀ k : Fin g, ((v k).1 + 1 : ZMod 2) * ((D (.inl (k, true)) : ZMod 2) -
        D (.inl (k, false))) = ((v k).1 + 1) * D (.inl (k, true)) +
          (1 - (v k).1 : ZMod 2) * D (.inl (k, false)) := by
      have h : ∀ a x y : ZMod 2, (a + 1) * (x - y) = (a + 1) * x + (1 - a) * y := by decide
      exact fun k => h _ _ _
    simp only [e, Finset.sum_add_distrib] at key ⊢
    linear_combination -key
  rcases g with _ | _ | g
  · simp only [List.ofFn_zero]
    rw [equiv_genus_zero_iff, add_sub_cancel_left]
    let j : ι → (Fin 0 × Bool) ⊕ ι := .inr
    have e : (fun i => D (j i)) = planarChange q (r ∘ j) (fun a b => A (j a) (j b)) := by
      funext i
      simp [hD, planarChange, Fintype.sum_sum_type, endDegree, j]
    change (fun i => D (j i)) ∈ zeroLattice q
    rw [e]
    exact planarChange_mem_zeroLattice q _ _ (fun a b => hA _ _) fun a => h0 _
  · rw [equiv_genus_one_iff hq (by simp) (by simp)]
    refine ⟨?_, harf⟩
    simp only [List.ofFn_succ, List.ofFn_zero, divisor]
    have key : ((Int.gcd (v 0).1 (Finset.univ.gcd q) : ℕ) : ℤ) ∣
        D (.inl (0, true)) - D (.inl (0, false)) := by
      set G := ((Int.gcd (v 0).1 (Finset.univ.gcd q) : ℕ) : ℤ)
      have ha : G ∣ (v 0).1 := Int.gcd_dvd_left _ _
      have hs : ∀ c : ι → ℤ, G ∣ ∑ i, c i * q i := fun c => Finset.dvd_sum fun i _ =>
        ((Int.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))).mul_left _
      simp only [hD, planarChange, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
        endDegree]
      simp only [Fin.sum_univ_zero, Fin.sum_univ_succ, h0, zero_mul, zero_add, add_zero]
      rw [hA (.inl (0, false)) (.inl (0, true))]
      have e : ∀ a x y z m m' : ℤ, ((a + 1 - 1) * x + (z * (1 - a) + m)) -
          ((1 - a - 1) * y + (z * (a + 1) + m')) = a * (x + y - 2 * z) + (m - m') := by
        intros; ring
      rw [e]
      exact dvd_add (ha.mul_right _) (dvd_sub (hs _) (hs _))
    generalize D (.inl (0, true)) - D (.inl (0, false)) = d at key
    apply Nat.dvd_antisymm <;>
      refine Int.dvd_gcd (Int.dvd_coe_gcd ?_ ?_) (Int.gcd_dvd_right _ _)
    · exact (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
    · exact dvd_add ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _))
        ((Int.dvd_coe_gcd ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _))
          (Int.gcd_dvd_right _ _)).trans key)
    · exact (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
    · have h1 := (Int.dvd_coe_gcd ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _))
        (Int.gcd_dvd_right (Int.gcd (v 0).1 ((v 0).2 + d)) (Finset.univ.gcd q))).trans key
      exact (dvd_add_left h1).1 ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _))
  · exact (equiv_genus_ge_two_iff hq (by simp) (by simp)).2 harf

omit [Fintype ι] in
/-- A move of a single handle may be made at any position. -/
theorem equiv_update {q : ι → ℤ} (v : Fin g → ℤ × ℤ) (t : ι → ℤ) (k : Fin g) (w : ℤ × ℤ)
    (h : ∀ l, Equiv q ⟨v k :: l, t⟩ ⟨w :: l, t⟩) :
    Equiv q ⟨List.ofFn v, t⟩ ⟨List.ofFn (Function.update v k w), t⟩ := by
  have e : List.ofFn (Function.update v k w) = (List.ofFn v).set k w :=
    List.ext_getElem (by simp) fun n h₁ _ => by
      simp [List.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm]
  have hk : (k : ℕ) < (List.ofFn v).length := by simp
  have p₁ : (List.ofFn v).Perm (v k :: (List.ofFn v).eraseIdx k) := by
    simpa using (List.getElem_cons_eraseIdx_perm hk).symm
  have p₂ := List.set_perm_cons_eraseIdx hk w
  rw [e]
  exact .trans _ _ _ (.rel _ _ (.perm t p₁)) ((h _).trans _ _ _ (.rel _ _ (.perm t p₂.symm)))

omit [Fintype ι] in
/-- A twist along the second loop of a handle adds a multiple of its turns to the first. -/
theorem equiv_twist_fst {q : ι → ℤ} (v : Fin g → ℤ × ℤ) (t : ι → ℤ) (k : Fin g) (m : ℤ) :
    Equiv q ⟨List.ofFn v, t⟩
      ⟨List.ofFn (Function.update v k ((v k).1 + m * (v k).2, (v k).2)), t⟩ := by
  refine equiv_update v t k _ fun l => ?_
  refine (Relation.EqvGen.rel _ _ (Step.turn _ _ l t)).trans _ _ _
    ((equiv_shear_mul _ _ (-m) l t).trans _ _ _ ((equiv_turn_symm _ _ l t).trans _ _ _ ?_))
  rw [show -(-(v k).1 + -m * (v k).2) = (v k).1 + m * (v k).2 by ring]
  exact .refl _

omit [Fintype ι] in
/-- A twist along the first loop of a handle adds a multiple of its turns to the second. -/
theorem equiv_twist_snd {q : ι → ℤ} (v : Fin g → ℤ × ℤ) (t : ι → ℤ) (k : Fin g) (m : ℤ) :
    Equiv q ⟨List.ofFn v, t⟩
      ⟨List.ofFn (Function.update v k ((v k).1, (v k).2 + m * (v k).1)), t⟩ :=
  equiv_update v t k _ fun l => equiv_shear_mul _ _ m l t

end CobordismLow.HandleMoves
