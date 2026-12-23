/-
Graded symmetric functionals from their values on lists in one order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Permutations

/-!
# Polarisation

A monomial in the fields is a multilinear function `φ` of as many fields as it has factors, taken at
one and the same field.  The coefficient of `t₁ ⋯ tₖ` in its value at `t₁ x₁ + ⋯ + tₖ xₖ` is the sum
of the values of `φ` on the vectors `x₁, …, xₖ` in all orders, with the Koszul signs of the
parameters.

## Main definitions

* `FieldTheoryResults.BVBFV.polarisation`: this sum.

## Main results

* `FieldTheoryResults.BVBFV.polarisation_mem_formalFunctions`: it is a formal function.
* `FieldTheoryResults.BVBFV.polarisation_indicator`: **a formal function is the polarisation of its values on
  lists in one order**, up to the number of orders that agree.

This file contains lemmas and an auxiliary definition only.
-/

open _root_.BVBFV QuantisationTheory.BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {k : ℕ}

/-- The sign of a composite of permutations. -/
theorem negOnePow_permutationExponent_trans (τ π : Equiv.Perm (Fin k)) (u : Fin k → ℤ) :
    (permutationExponent (τ.trans π) u).negOnePow =
      (permutationExponent τ u).negOnePow * (permutationExponent π (u ∘ τ.symm)).negOnePow := by
  have hflt : ∀ (σ : Equiv.Perm (Fin k)) (u : Fin k → ℤ), permutationExponent σ u =
      ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), if σ a' < σ a then u a * u a' else 0 := by
    intro σ u
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a' _ => by by_cases h : a < a' <;> simp [h]
  let h : Fin k → Fin k → ℤ := fun b b' =>
    if (b < b' ∧ π b' < π b) ∨ (b' < b ∧ π b < π b') then u (τ.symm b) * u (τ.symm b') else 0
  have h1 : permutationExponent π (u ∘ τ.symm) =
      ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), h (τ a) (τ a') := by
    rw [sum_lt_comp_perm h fun b b' => by simp only [h, or_comm, mul_comm], hflt]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' ha' => ?_
    have hlt : a < a' := (Finset.mem_filter.1 ha').2
    simp [h, hlt, hlt.not_gt]
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff, h1, hflt, hflt, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun a' ha' => ?_
  have hne : τ a ≠ τ a' := fun h => ((Finset.mem_filter.1 ha').2).ne (τ.injective h)
  have hne' : π (τ a) ≠ π (τ a') := fun h => hne (π.injective h)
  simp only [h, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases lt_or_gt_of_ne hne with h2 | h2 <;> rcases lt_or_gt_of_ne hne' with h3 | h3 <;>
    simp [h2, h3, h2.not_gt, h3.not_gt]

/-- The exponent of exchanging two neighbours. -/
theorem permutationExponent_swap (u : Fin k → ℤ) {i j : Fin k} (h : j.1 = i.1 + 1) :
    permutationExponent (Equiv.swap i j) u = u i * u j := by
  rw [permutationExponent, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [if_pos]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.lt_def]
    omega
  · intro b _ hb
    refine if_neg ?_
    rw [Equiv.swap_apply_left, Equiv.swap_apply_def]
    simp only [Fin.lt_def, Fin.ext_iff] at hb ⊢
    split_ifs <;> omega
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun b' _ => if_neg ?_
    simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at hb ⊢
    split_ifs <;> omega
  · simp

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R]

/-- The **polarisation** of a function `φ` of lists of vectors: the sum of its values on a list in
all orders, with the Koszul signs of the parameters of the vectors. -/
def polarisation (φ : List W.Point → R) (l : List W.Point) : R :=
  ∑ π : Equiv.Perm (Fin l.length),
    (((permutationExponent π fun a => W.degree (l.get a).1).negOnePow : ℤˣ) : ℤ) *
      φ (List.ofFn fun a => l.get (π.symm a))

/-- The polarisation on a list of given entries. -/
theorem polarisation_ofFn (φ : List W.Point → R) (v : Fin k → W.Point) :
    polarisation φ (List.ofFn v) = ∑ π : Equiv.Perm (Fin k),
      (((permutationExponent π fun a => W.degree (v a).1).negOnePow : ℤˣ) : ℤ) *
        φ (List.ofFn fun a => v (π.symm a)) := by
  have key : ∀ (l : List W.Point) (k : ℕ) (h : k = l.length) (v : Fin k → W.Point),
      (∀ a, v a = l.get (Fin.cast h a)) → polarisation φ l = ∑ π : Equiv.Perm (Fin k),
        (((permutationExponent π fun a => W.degree (v a).1).negOnePow : ℤˣ) : ℤ) *
          φ (List.ofFn fun a => v (π.symm a)) := by
    rintro l _ rfl v hv
    obtain rfl : v = l.get := funext hv
    rfl
  exact key _ k (List.length_ofFn).symm v fun a => by simp

/-- The polarisation is additive. -/
theorem polarisation_add (φ ψ : List W.Point → R) :
    polarisation (φ + ψ) = polarisation φ + polarisation ψ := by
  funext l
  simp only [polarisation, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The polarisation is homogeneous. -/
theorem polarisation_smul (c : R) (φ : List W.Point → R) :
    polarisation (c • φ) = c • polarisation φ := by
  funext l
  simp only [polarisation, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- **The polarisation on permuted entries.** -/
theorem polarisation_comp (φ : List W.Point → R) (v : Fin k → W.Point) (τ : Equiv.Perm (Fin k)) :
    polarisation φ (List.ofFn v) =
      (((permutationExponent τ fun a => W.degree (v a).1).negOnePow : ℤˣ) : ℤ) *
        polarisation φ (List.ofFn fun a => v (τ.symm a)) := by
  rw [polarisation_ofFn, polarisation_ofFn, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π => ?_).symm
  rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, show (Equiv.mulRight τ) π = τ.trans π from rfl,
    negOnePow_permutationExponent_trans]
  rfl

/-- **The polarisation has the Koszul rule.** -/
theorem polarisation_exchange (φ : List W.Point → R) (pre post : List W.Point) (x y : W.Point) :
    polarisation φ (pre ++ x :: y :: post) =
      koszulSign R (W.degree x.1) (W.degree y.1) * polarisation φ (pre ++ y :: x :: post) := by
  have hl : pre.length + 1 < (pre ++ x :: y :: post).length := by simp
  have h := polarisation_comp φ (pre ++ x :: y :: post).get
    (Equiv.swap ⟨pre.length, (Nat.lt_succ_self _).trans hl⟩ ⟨pre.length + 1, hl⟩)
  rw [List.ofFn_get, permutationExponent_swap _ rfl, Equiv.symm_swap] at h
  have h0 : (pre ++ x :: y :: post).get ⟨pre.length, (Nat.lt_succ_self _).trans hl⟩ = x := by simp
  have h1 : (pre ++ x :: y :: post).get ⟨pre.length + 1, hl⟩ = y := by
    simp [List.getElem_append_right]
  rw [h0, h1] at h
  rw [h, koszulSign]
  refine congrArg (_ * ·) (congrArg _ (List.ext_getElem (by simp [add_assoc]) fun m hm hm' => ?_))
  rw [List.getElem_ofFn, Equiv.swap_apply_def]
  simp only [Fin.mk.injEq]
  split_ifs with h2 h3
  · subst h2
    simp [List.getElem_append_right]
  · subst h3
    simp [List.getElem_append_right]
  · rcases lt_or_gt_of_ne h2 with h4 | h4
    · simp [List.getElem_append_left h4]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show pre.length + 2 ≤ m by omega)
      simp [List.getElem_append_right, add_assoc, add_comm 2 r]

/-- A list with one entry replaced, split at this entry. -/
theorem ofFn_update (w : Fin k → W.Point) (j : Fin k) (x : W.Point) :
    List.ofFn (Function.update w j x) =
      (List.ofFn w).take j ++ x :: (List.ofFn w).drop (j + 1) := by
  have h := List.set_eq_take_append_cons_drop (l := List.ofFn w) (i := j) (a := x)
  rw [if_pos (by simp)] at h
  rw [← h]
  refine List.ext_getElem (by simp) fun m hm hm' => ?_
  rw [List.getElem_ofFn, List.getElem_set, Function.update_apply]
  simp only [Fin.ext_iff, List.getElem_ofFn, eq_comm]

/-- A list with a marked entry as a list of entries one of which is replaced. -/
theorem exists_append_cons_eq_ofFn_update (pre post : List W.Point) (y : W.Point) :
    ∃ (k : ℕ) (w : Fin k → W.Point) (j : Fin k),
      ∀ x : W.Point, pre ++ x :: post = List.ofFn (Function.update w j x) := by
  refine ⟨_, (pre ++ y :: post).get, ⟨pre.length, by simp⟩, fun x => ?_⟩
  rw [ofFn_update, List.ofFn_get]
  simp

/-- **A functional with the Koszul rule is the polarisation of its values on lists in one order**,
up to the number of orders of the list on which `p` holds. -/
theorem polarisation_indicator {F : List W.Point → R}
    (hF : ∀ (pre post : List W.Point) (x y : W.Point), F (pre ++ x :: y :: post) =
      koszulSign R (W.degree x.1) (W.degree y.1) * F (pre ++ y :: x :: post))
    (p : List W.Point → Prop) [DecidablePred p] (v : Fin k → W.Point) :
    polarisation (fun l => if p l then F l else 0) (List.ofFn v) =
      (Finset.univ.filter fun π : Equiv.Perm (Fin k) =>
        p (List.ofFn fun a => v (π.symm a))).card • F (List.ofFn v) := by
  rw [polarisation_ofFn, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs
  · exact (apply_ofFn_eq_permutation F hF v π).symm
  · exact mul_zero _

variable [Algebra ℝ R]

/-- **The polarisation of a multilinear function is a formal function.** -/
theorem polarisation_mem_formalFunctions {φ : List W.Point → R}
    (hadd : ∀ (pre post : List W.Point) (i : W.Index) (v v' : W.space i),
      φ (pre ++ ⟨i, v + v'⟩ :: post) = φ (pre ++ ⟨i, v⟩ :: post) + φ (pre ++ ⟨i, v'⟩ :: post))
    (hsmul : ∀ (pre post : List W.Point) (i : W.Index) (c : ℝ) (v : W.space i),
      φ (pre ++ ⟨i, c • v⟩ :: post) = c • φ (pre ++ ⟨i, v⟩ :: post)) :
    polarisation φ ∈ formalFunctions W R := by
  have key : ∀ {k : ℕ} (w : Fin k → W.Point) (j : Fin k) (i : W.Index) (v : W.space i),
      polarisation φ (List.ofFn (Function.update w j ⟨i, v⟩)) = ∑ π : Equiv.Perm (Fin k),
        (((permutationExponent π (Function.update (fun a => W.degree (w a).1) j
          (W.degree i))).negOnePow : ℤˣ) : ℤ) *
            φ ((List.ofFn fun a => w (π.symm a)).take (π j) ++ ⟨i, v⟩ ::
              (List.ofFn fun a => w (π.symm a)).drop (π j + 1)) := by
    intro k w j i v
    rw [polarisation_ofFn]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← ofFn_update]
    refine congrArg₂ (fun u l => (((permutationExponent π u).negOnePow : ℤˣ) : ℤ) * φ l)
      (funext fun a => ?_) (congrArg List.ofFn (funext fun a => ?_))
    · by_cases h : a = j
      · subst h
        simp
      · simp [h]
    · by_cases h : a = π j
      · subst h
        simp
      · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (by rw [← h']; simp)]
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, polarisation_exchange φ⟩
  · obtain ⟨k, w, j, hw⟩ := exists_append_cons_eq_ofFn_update pre post ⟨i, v⟩
    simp only [hw, key, hadd, mul_add, Finset.sum_add_distrib]
  · obtain ⟨k, w, j, hw⟩ := exists_append_cons_eq_ofFn_update pre post ⟨i, v⟩
    simp only [hw, key, hsmul, Finset.smul_sum, mul_smul_comm]

end FieldTheoryResults.BVBFV
