import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Segments
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IAStates.Segments
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The band of the strands and the sign of the pairing

The strands of an `A`-lamination are the pieces of the leaves of its shear that lie in a band of
finite width, and a segment of a leaf entered by a right turn and left by a left turn lies in
this band. Consequently, when a lamination satisfies the first criterion with the shear of a
second point, their pairing is not negative, and it vanishes only when the second criterion
holds too.

## Main results

* `pairing_nonneg_of_leftRightNonneg`: the sign of the pairing.
* `rightLeftNonpos_of_pairing_eq_zero`: the case of equality.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IA

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ)

/-- A piece above the band turns right for ever. -/
theorem iterate_snd_nonneg_of_above {p : (E × Bool) × ℤ}
    (hp : (l.bundle (otherEnd (Γ.right p.1)) : ℤ) ≤ p.2) (n : ℕ) :
    0 ≤ ((leafNext Γ (shear Γ l.coord))^[n] p).2 := by
  induction n generalizing p with
  | zero => exact le_trans (Int.natCast_nonneg _) hp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih ?_
    rw [leafNext_of_nonneg Γ _ (le_trans (Int.natCast_nonneg _) hp)]
    simp only
    rw [shear_right]
    have h1 : l.width p.1 = l.bundle p.1 + l.bundle (otherEnd (Γ.right p.1)) := rfl
    have h2 : l.width (Γ.right p.1) =
        l.bundle (Γ.right p.1) + l.bundle (otherEnd (Γ.right (Γ.right p.1))) := rfl
    omega

/-- A common period of all strands. -/
theorem iterate_factorial_eq {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.next^[l.strands.card.factorial] s = s := by
  obtain ⟨P, hP, h, -⟩ := exists_period l hs
  exact (show Function.IsPeriodicPt l.next (P + 1) s from h).trans_dvd
    (Nat.dvd_factorial P.succ_pos hP)

/-- A sum over the strands, edge by edge. -/
theorem sum_strands (f : (E × Bool) × ℕ → ℤ) :
    ∑ t ∈ l.strands, f t = ∑ d, ∑ j ∈ Finset.range (l.width d), f (d, j) := by
  unfold ATropicalPoint.strands
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun d _ =>
      Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).2
  · intro d _ d' _ hdd'
    rw [Function.onFun, Finset.disjoint_left]
    rintro t ht ht'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j', -, h⟩ := Finset.mem_image.1 ht'
    exact hdd' (Prod.mk.inj h).1.symm

/-- The successor permutes the strands. -/
theorem sum_strands_next (f : (E × Bool) × ℕ → ℤ) :
    ∑ t ∈ l.strands, f (l.next t) = ∑ t ∈ l.strands, f t := by
  have himage : l.strands.image l.next = l.strands := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
      exact next_mem_strands l hu
    · rw [Finset.card_image_of_injOn (next_injOn l)]
  conv_rhs => rw [← himage, Finset.sum_image (next_injOn l)]

/-- The shear of a point summed over the strands is four times the pairing. -/
theorem sum_strands_shear (a : E → ℤ) :
    ∑ t ∈ l.strands, shear Γ a t.1.1 = 4 * pairing l.coord (shear Γ a) := by
  let w : Γ.Hole → ℤ := fun P => l.loopWeight P.out
  have hw : ∀ d, l.loopWeight d = w (Γ.hole d) := fun d =>
    loopWeight_eq_of_hole_eq l (Quotient.out_eq (Γ.hole d)).symm
  have h0 : ∑ d : E × Bool, w (Γ.hole d) * shear Γ a d.1 = 0 := by
    have h := pairing_shear_comm Γ (fun e => w (Γ.hole (e, false)) + w (Γ.hole (e, true))) a
    rw [shear_holeLoops, pairing_zero_right, neg_zero] at h
    rw [← h, pairing, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    ring
  have h1 : ∀ d : E × Bool, (l.width d : ℤ) * shear Γ a d.1 =
      2 * (l.coord d.1 * shear Γ a d.1) - w (Γ.hole d) * shear Γ a d.1 -
        w (Γ.hole (otherEnd d)) * shear Γ a d.1 := by
    intro d
    rw [← hw, ← hw]
    linear_combination shear Γ a d.1 * width_add_loopWeight l d
  have h2 : ∑ d : E × Bool, w (Γ.hole (otherEnd d)) * shear Γ a d.1 = 0 := by
    rw [← h0, ← Equiv.sum_comp otherEnd]
    simp only [otherEnd_otherEnd_eq]
    rfl
  rw [sum_strands]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h1, Finset.sum_sub_distrib,
    h0, h2, sub_zero]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The weights of all the closed strands, each run round for the common period. -/
theorem sum_edgeWeight_period (a : E → ℤ) :
    ∑ t ∈ l.strands, edgeWeight (shear Γ a) (strandCount l t l.strands.card.factorial) =
      l.strands.card.factorial * (4 * pairing l.coord (shear Γ a)) := by
  have h : ∀ i : ℕ, ∀ f : (E × Bool) × ℕ → ℤ,
      ∑ t ∈ l.strands, f (l.next^[i] t) = ∑ t ∈ l.strands, f t := by
    intro i
    induction i with
    | zero => exact fun f => rfl
    | succ i ih =>
      intro f
      simp only [Function.iterate_succ_apply']
      rw [ih fun t => f (l.next t), sum_strands_next]
  simp only [edgeWeight_strandCount]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => h i fun t => shear Γ a t.1.1,
    Finset.sum_const, sum_strands_shear, Finset.card_range, nsmul_eq_mul]

/-- **The sign of the pairing.** -/
theorem pairing_nonneg_of_leftRightNonneg {a : E → ℤ}
    (h : LeftRightNonneg Γ (shear Γ l.coord) (shear Γ a)) :
    0 ≤ pairing l.coord (shear Γ a) := by
  have h1 := Finset.sum_nonneg fun t (ht : t ∈ l.strands) =>
    period_nonneg l h ht (iterate_factorial_eq l ht)
  rw [sum_edgeWeight_period] at h1
  have h2 : (0 : ℤ) < l.strands.card.factorial := by exact_mod_cast Nat.factorial_pos _
  linarith [nonneg_of_mul_nonneg_right h1 h2]

/-- **The case of equality.** -/
theorem rightLeftNonpos_of_pairing_eq_zero {a : E → ℤ}
    (h : LeftRightNonneg Γ (shear Γ l.coord) (shear Γ a))
    (h0 : pairing l.coord (shear Γ a) = 0) :
    RightLeftNonpos Γ (shear Γ l.coord) (shear Γ a) := by
  have hall : ∀ t ∈ l.strands,
      edgeWeight (shear Γ a) (strandCount l t l.strands.card.factorial) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
      period_nonneg l h ht (iterate_factorial_eq l ht)).1
      (by rw [sum_edgeWeight_period, h0]; ring)
  rintro ⟨d, u⟩ hu n hn
  obtain ⟨d₀, rfl⟩ := Γ.left.surjective d
  simp only [shear_left] at hu
  obtain ⟨j, hj⟩ : ∃ j : ℕ, u + l.bundle (Γ.left d₀) = (j : ℤ) :=
    ⟨(u + l.bundle (Γ.left d₀)).toNat, by omega⟩
  have hjw : j < l.width (Γ.left d₀) := by
    by_contra hge
    have h1 : l.width (Γ.left d₀) =
        l.bundle (Γ.left d₀) + l.bundle (otherEnd (Γ.right (Γ.left d₀))) := rfl
    exact not_lt.2 (iterate_snd_nonneg_of_above l (p := (Γ.left d₀, u)) (by simp only; omega) n) hn
  have hs : ((Γ.left d₀, j) : (E × Bool) × ℕ) ∈ l.strands := (mem_strands l _).2 hjw
  rw [show ((Γ.left d₀, u) : (E × Bool) × ℤ) = piece l (Γ.left d₀, j) from
    Prod.ext rfl (by simp only [piece]; omega)] at hn ⊢
  rw [piece_iterate] at hn
  rw [← edgeWeight_strandCount_succ]
  set s : (E × Bool) × ℕ := (Γ.left d₀, j) with hsd
  set N := l.strands.card.factorial
  have h1 : n + 2 ≤ (n + 2) * N := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  obtain ⟨m, hm⟩ : ∃ m, (n + 2) * N = n + 1 + (m + 1) := ⟨(n + 2) * N - (n + 2), by omega⟩
  have hback : l.next (l.next^[m] (l.next^[n + 1] s)) = s := by
    rw [← Function.iterate_succ_apply' l.next, ← Function.iterate_add_apply,
      show m.succ + (n + 1) = (n + 2) * N by omega]
    exact iterate_mul_eq_self l (iterate_factorial_eq l hs) _
  have hright : 0 ≤ (piece l (l.next^[m] (l.next^[n + 1] s))).2 := by
    refine not_lt.1 fun hlt => ?_
    rw [piece_neg_iff] at hlt
    rw [show l.next (l.next^[m] (l.next^[n + 1] s)) =
      (Γ.left (l.next^[m] (l.next^[n + 1] s)).1, (l.next^[m] (l.next^[n + 1] s)).2) from
        if_pos hlt, hsd] at hback
    obtain ⟨hd, hj'⟩ := Prod.mk.inj hback
    rw [Γ.left.injective hd, hj'] at hlt
    omega
  have hseg : strandCount l (l.next^[n + 1] s) (m + 1) ∈ segments l := by
    refine AddSubmonoid.subset_closure ⟨_, iterate_mem_strands l _ hs, m, ?_, hright, rfl⟩
    rw [Function.iterate_succ_apply', isEntryLeft_next_iff]
    exact hn
  have h2 := segments_nonneg l h hseg
  have h3 := congrArg (edgeWeight (shear Γ a)) (strandCount_add l s (n + 1) (m + 1))
  rw [← hm, strandCount_mul l (iterate_factorial_eq l hs), map_add, map_nsmul, hall s hs,
    nsmul_zero] at h3
  omega

end ConjectureProofs.FGDuality
