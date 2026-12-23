/-
The shadow weights of the crossings of a tangle seen from its orbit of fixed points.
-/
import Canon.Bridge.Proofs.Montesinos.BaseChange
import Canon.Bridge.Proofs.Montesinos.Orientation.Averages

/-!
# Shadow weights of tangles

Seen from a multiset whose projections all regions keep, every crossing has weight zero.  Moving
the view to a common point costs, for each tangle, terms at its four ends; round a closed row
these add up to `24 η` times the total turning.

## Main definitions

* `FibredBoundary.endSum`

## Main results

* `FibredBoundary.weight_eq_zero`, `FibredBoundary.sum_endSum`
-/

noncomputable section

open scoped LinearAlgebra.Projectivization
open Canon (ShadowCocycle)

namespace FibredBoundary

open Points

variable {κ : ℝ} {ξ : Line}

/-- An element of the class moves averaged orientations to their negatives. -/
theorem orient_smul_involution {m : group κ ξ} (hm : m ∈ (involutions κ ξ).carrier)
    (P Q R : Points) : orient (m • P) (m • Q) (m • R) = -orient P Q R := by
  obtain ⟨L, hL, hd⟩ := hm.2
  rw [orient_smul hL, sgn, sign_neg hd, SignType.coe_neg_one, neg_one_mul]

/-- An element of the class fixes its point. -/
theorem smul_axisPoint_self {m : group κ ξ} (hm : m ∈ (involutions κ ξ).carrier) :
    m • axisPoint κ ξ m = axisPoint κ ξ m := by
  have h : axisPoint κ ξ (m * m * m⁻¹) = m • axisPoint κ ξ m :=
    (shadow κ ξ).axisPoint_conj m hm m
  rw [mul_inv_cancel_right] at h
  exact h.symm

/-- **Seen from a multiset kept by the regions a crossing has weight zero.** -/
theorem weight_eq_zero {D : Canon.UnorientedDiagram} (C : D.Colouring (involutions κ ξ))
    {R : Fin D.numCrossings × Fin 4 → group κ ξ} (hR : C.IsRegion R) (Q : Points)
    (j : Fin D.numCrossings) (hK : ∀ s, R (j, s) ∈ keeping Q) :
    ((shadow κ ξ).withBase Q).weight Q (fun s => R (j, s)) = 0 := by
  set U := R (j, 0) * (R (j, 3))⁻¹ with hUd
  set O := R (j, 3) * (R (j, 2))⁻¹ with hOd
  have hU : U ∈ (involutions κ ξ).carrier := (hR.meridian C (j, 0)).2
  have hO : O ∈ (involutions κ ξ).carrier := (hR.meridian C (j, 3)).2
  have hUU : U * U = 1 := (involutions κ ξ).mul_self _ hU
  have h0 : R (j, 0) = U * R (j, 3) := by rw [hUd, inv_mul_cancel_right]
  have h1 : R (j, 1) = U * R (j, 2) := by
    have hl : R (j, 2) * (R (j, 1))⁻¹ = U := ShadowCocycle.lower_meridian C hR j
    rw [← hl, ← (involutions κ ξ).inv_eq
      (hl ▸ hU : R (j, 2) * (R (j, 1))⁻¹ ∈ (involutions κ ξ).carrier), mul_inv_rev, inv_inv,
      inv_mul_cancel_right]
  have hO' : R (j, 1) * (R (j, 0))⁻¹ = U * O * U⁻¹ := by
    have hOi : O = R (j, 2) * (R (j, 3))⁻¹ := by
      conv_lhs => rw [← (involutions κ ξ).inv_eq hO, hOd, mul_inv_rev, inv_inv]
    rw [h0, h1, mul_inv_rev, hOi]
    simp only [mul_assoc]
  have hUQ : (U • Q).1.map Prod.fst = Q.1.map Prod.fst :=
    mem_keeping.1 (mul_mem (hK 0) (inv_mem (hK 3)))
  have key : ∀ r : group κ ξ,
      pairCochain κ ξ Q ((U * r) • Q) (axisPoint κ ξ U) (axisPoint κ ξ (U * O * U⁻¹)) =
        pairCochain κ ξ (U • Q) (r • Q) (axisPoint κ ξ U) (axisPoint κ ξ O) := by
    intro r
    have h : axisPoint κ ξ (U * O * U⁻¹) = U • axisPoint κ ξ O :=
      (shadow κ ξ).axisPoint_conj O hO U
    rw [h, ← pairCochain_smul κ ξ U (U • Q) (r • Q), smul_axisPoint_self hU, smul_smul U U Q, hUU,
      one_smul, mul_smul]
  have hkeep : orient (R (j, 3) • Q) (axisPoint κ ξ U) (axisPoint κ ξ O) =
      orient (R (j, 2) • Q) (axisPoint κ ξ U) (axisPoint κ ξ O) :=
    orient_eq_of_map_fst ((mem_keeping.1 (hK 3)).trans (mem_keeping.1 (hK 2)).symm) rfl rfl
  simp only [ShadowCocycle.weight, ShadowCocycle.corner, ShadowCocycle.withBase, shadow, ← hUd,
    ← hOd, hO']
  rw [h0, h1, key, key]
  have e3 := pairCochain_sub_eq (κ := κ) (ξ := ξ) hUQ (R (j, 3) • Q) (axisPoint κ ξ U)
    (axisPoint κ ξ O)
  have e2 := pairCochain_sub_eq (κ := κ) (ξ := ξ) hUQ (R (j, 2) • Q) (axisPoint κ ξ U)
    (axisPoint κ ξ O)
  rw [hkeep] at e3
  linarith

/-- The term at a region `r` beside an end with meridian `m` when the view moves from `Q` to `p`. -/
def endTerm (Q p : Points) (r m : group κ ξ) : ℝ :=
  (shadow κ ξ).shiftTerm Q p Q p r m

/-- The terms at the four ends of a tangle with tops `t`, `t'` and twist `h`, whose outer regions
are `1`, `t'`, `h`, `t`. -/
def endSum (Q p : Points) (t t' h : group κ ξ) : ℝ :=
  endTerm Q p t' t' - endTerm Q p t t + endTerm Q p h (h * t') - endTerm Q p t' (h * t') +
    endTerm Q p t (h * t) - endTerm Q p h (h * t)

/-- The four ends of one tangle. -/
theorem endSum_eq (Q p : Points) {t t' : group κ ξ} (ht : t ∈ (involutions κ ξ).carrier)
    (ht' : t' ∈ (involutions κ ξ).carrier) (hQ : t ∈ keeping Q) (hQ' : t' ∈ keeping Q) (η : ℝ) :
    endSum Q p t t' (shift κ ξ η) =
      -4 * η * (orient Q p (t' • p) - orient Q p (t • p)) -
        16 * η * (orient Q p (axisPoint κ ξ t') - orient Q p (axisPoint κ ξ t)) := by
  have same : ∀ {m : group κ ξ}, m ∈ (involutions κ ξ).carrier → m ∈ keeping Q →
      endTerm Q p m (shift κ ξ η * m) = endTerm Q p m m + 4 * η * orient Q p (m • p) := by
    intro m hm hmQ
    have h0 : orient Q (m • Q) (m • p) = 0 :=
      (orient_eq_of_map_fst rfl (mem_keeping.1 hmQ) rfl).trans (orient_self_left Q _)
    simp only [endTerm, ShadowCocycle.shiftTerm, shadow, axisPoint_shift_mul κ ξ hm,
      pairCochain_shift_last, h0]
    ring
  have other : ∀ {m : group κ ξ}, m ∈ (involutions κ ξ).carrier →
      endTerm Q p (shift κ ξ η) (shift κ ξ η * m) = -16 * η * orient Q p (axisPoint κ ξ m) := by
    intro m hm
    have hd : ∀ a b d : Points, pairCochain κ ξ a b b d = 0 := fun a b d => by
      linarith [pairCochain_swap_middle κ ξ a b b d]
    have hd' : ∀ a c d : Points, pairCochain κ ξ a a c d = 0 := fun a c d => by
      linarith [pairCochain_swap_first κ ξ a a c d]
    have hs : orient Q p (shift κ ξ (η / 2) • axisPoint κ ξ m) = orient Q p (axisPoint κ ξ m) :=
      orient_eq_of_map_fst rfl rfl (map_fst_shift κ ξ _ _)
    have hq : orient Q (shift κ ξ η • Q) (shift κ ξ (η / 2) • axisPoint κ ξ m) = 0 :=
      (orient_eq_of_map_fst rfl (map_fst_shift κ ξ _ _) rfl).trans (orient_self_left Q _)
    simp only [endTerm, ShadowCocycle.shiftTerm, shadow, axisPoint_shift_mul κ ξ hm]
    rw [pairCochain_shift_third κ ξ η Q p p, hd,
      pairCochain_shift_third κ ξ η Q (shift κ ξ η • Q) p, hq,
      pairCochain_shift_second κ ξ η Q Q p, hd', hs]
    ring
  rw [endSum, same ht hQ, same ht' hQ', other ht, other ht']
  ring

/-- The relation at a cut between two tangles. -/
theorem orient_cut {x : group κ ξ} (hx : x ∈ (involutions κ ξ).carrier) (p Q Q' : Points)
    (hQ : x ∈ keeping Q) (hQ' : x ∈ keeping Q') :
    orient Q p (x • p) - orient Q' p (x • p) =
      2 * (orient p (axisPoint κ ξ x) Q - orient p (axisPoint κ ξ x) Q') := by
  set m := axisPoint κ ξ x
  have h1 : orient Q Q' (x • p) = -orient Q Q' p :=
    (orient_eq_of_map_fst (mem_keeping.1 hQ).symm (mem_keeping.1 hQ').symm rfl).trans
      (orient_smul_involution hx Q Q' p)
  have h2 : orient m Q Q' = 0 := by
    have h := orient_smul_involution hx m Q Q'
    rw [orient_eq_of_map_fst
      (congrArg (fun P : Points => P.1.map Prod.fst) (smul_axisPoint_self hx))
      (mem_keeping.1 hQ) (mem_keeping.1 hQ')] at h
    linarith
  linarith [orient_cocycle Q Q' p (x • p), orient_cocycle p m Q Q', orient_swap01 Q p Q',
    orient_swap12 p Q Q', orient_swap01 p Q Q', orient_swap12 Q p Q']

/-- **Round a closed row** the terms at the ends add up to `24 η` times the turning. -/
theorem sum_endSum {n : ℕ} {t : ℕ → group κ ξ} {Q : ℕ → Points}
    (ht : ∀ j, t j ∈ (involutions κ ξ).carrier) (hQ : ∀ j, t j ∈ keeping (Q j))
    (hQ' : ∀ j, t (j + 1) ∈ keeping (Q j)) (htn : t n = t 0) (hQn : Q n = Q 0) (p : Points)
    (η : ℝ) :
    ∑ j ∈ Finset.range n, endSum (Q j) p (t j) (t (j + 1)) (shift κ ξ η) =
      24 * η * ∑ j ∈ Finset.range n,
        (orient (Q j) (axisPoint κ ξ (t (j + 1))) (axisPoint κ ξ (t j)) -
          orient p (axisPoint κ ξ (t (j + 1))) (axisPoint κ ξ (t j))) := by
  set m : ℕ → Points := fun j => axisPoint κ ξ (t j)
  have cyc : ∀ f : ℕ → ℝ, f n = f 0 → ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.range n, f j :=
    fun f hf => by
      have h := (Finset.sum_range_succ' f n).symm.trans (Finset.sum_range_succ f n)
      linarith
  have s1 := cyc (fun j => orient (Q j) p (t j • p)) (by simp only [htn, hQn])
  have s2 := cyc (fun j => orient p (m j) (Q j)) (by simp only [m, htn, hQn])
  have cut := Finset.sum_congr rfl fun j (_ : j ∈ Finset.range n) =>
    orient_cut (ht (j + 1)) p (Q j) (Q (j + 1)) (hQ' j) (hQ (j + 1))
  have conv : ∀ j, orient (Q j) p (m (j + 1)) - orient (Q j) p (m j) =
      -(orient (Q j) (m (j + 1)) (m j) - orient p (m (j + 1)) (m j)) := fun j => by
    linarith [orient_cocycle (Q j) p (m (j + 1)) (m j)]
  have swp : ∀ A B : Points, orient p A B = orient B p A := fun A B => by
    linarith [orient_swap12 p A B, orient_swap01 p B A, orient_swap12 B p A]
  simp only [endSum_eq _ _ (ht _) (ht _) (hQ _) (hQ' _), Finset.sum_sub_distrib,
    ← Finset.mul_sum] at cut ⊢
  have conv' := Finset.sum_congr rfl fun j (_ : j ∈ Finset.range n) => conv j
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at conv'
  simp only [m, swp _ (Q _)] at cut s2 conv'
  linear_combination (-4 * η) * cut + (-4 * η) * s1 + (8 * η) * s2 + (-24 * η) * conv'

end FibredBoundary

end
