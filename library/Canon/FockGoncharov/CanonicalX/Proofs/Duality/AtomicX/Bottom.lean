import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.ClassPieces
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Exclusion
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.GoodPositive

/-!
# The coefficient at the bottom exponent of the closed curves

Let `(i, u)` be a splitting of the coordinates of a point `l` and let `l'` be a point that the
curves `i` do not cross. The exponent of `l` lowered by the shear of `i` has the coefficient one
in the function of the curves of `l'` when the two points are equal, and zero when they are not.

## Main results

* `IsSplit.coeff_bottom`: the coefficient.
-/

namespace ConjectureProofs.FGDuality.AtomicX

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IA IXStates Function

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- The exponent of a product of projections of coordinates is minus the shear of the numbers of
factors. -/
theorem stateShift_eq_neg_shear (n : E → ℕ) :
    stateShift Γ n = -shear Γ fun e => (n e : ℤ) := by
  funext e
  have h1 := pairing_stateShift (Γ := Γ) (Pi.single e 1) n
  have h2 := pairing_shear_comm Γ (fun e => (n e : ℤ)) (Pi.single e 1)
  rw [show pairing (fun e => (n e : ℤ)) (shear Γ (Pi.single e 1)) =
    ∑ f, (n f : ℤ) * shear Γ (Pi.single e 1) f from rfl, ← h1] at h2
  simp only [pairing, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h2
  simpa using h2

variable {l l' : XTropicalPoint Γ} {i u : E → ℤ} (h : IsSplit Γ l.coord i u)
include h

/-- The closed leaves of the point have the shear of the curves. -/
theorem IsSplit.shear_closedReps :
    shear Γ (fun e => (((∑ s ∈ closedReps l, fullCount l s) e : ℕ) : ℤ)) = shear Γ i := by
  classical
  set P := classPieces l (closedReps l)
  have hcard : ∀ e, ((lam Γ i).width (e, false) : ℤ) =
      2 * (((∑ s ∈ closedReps l, fullCount l s) e : ℕ) : ℤ) := by
    intro e
    have h1 := card_filter_half (lam Γ i) P (e, false) fun p hp _ q hq =>
      h.exists_strand (isClosedPiece_of_mem_classPieces subset_rfl hp) q hq
    rw [Finset.filter_true_of_mem fun j hj => mem_classPieces_closedReps
      (h.of_strand ((mem_strands _ ((e, false), j)).2 (Finset.mem_range.1 hj))).1,
      Finset.card_range, card_classPieces subset_rfl] at h1
    rw [h1]
    push_cast
    ring
  have h2 := shear_width (lam Γ i)
  rw [coord_ofCoord, funext hcard] at h2
  funext e
  have h3 := congrFun h2 e
  rw [show (fun e => 2 * (((∑ s ∈ closedReps l, fullCount l s) e : ℕ) : ℤ)) =
    (2 : ℤ) • (fun e => (((∑ s ∈ closedReps l, fullCount l s) e : ℕ) : ℤ)) from rfl,
    shear_smul] at h3
  simp only [Pi.smul_apply, smul_eq_mul] at h3
  omega

variable (hS : LeftRightNonneg Γ (shear Γ i) l'.coord)
include hS

/-- The states that reach the bottom exponent have weight zero. -/
theorem IsSplit.stateWeight_eq_zero {n : E →₀ ℕ} (hn : n ∈ (ixStates l').support)
    (heq : l'.coord + stateShift Γ (⇑n) = l.coord - shear Γ i) : stateWeight l' n = 0 := by
  rw [stateShift_eq_neg_shear, ← sub_eq_add_neg, sub_eq_iff_eq_add] at heq
  have hmem := mem_states_of_mem_support l' n hn
  have h1 : pairing (fun e => (n e : ℤ)) (shear Γ i) ≤ 0 :=
    sum_mul_nonpos l' ((leftRightNonneg_iff_rightLeftNonpos Γ _ _).1 hS) hmem
  have h2 : pairing (fun e => (n e : ℤ)) l'.coord ≤ 0 := (sum_coord_mul_nonpos l' hmem).1
  have h3 : pairing (fun e => (n e : ℤ)) u ≥ 0 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (Int.natCast_nonneg _) (h.nonneg e)
  have h4 : pairing (fun e => (n e : ℤ)) (shear Γ i) =
      2 * (pairing (fun e => (n e : ℤ)) l.coord - pairing (fun e => (n e : ℤ)) u) := by
    rw [h.shear_eq, pairing_smul_right, pairing_sub_right]
  have h5 : pairing (fun e => (n e : ℤ)) l'.coord =
      pairing (fun e => (n e : ℤ)) l.coord - pairing (fun e => (n e : ℤ)) (shear Γ i) := by
    rw [heq, pairing_add_right, pairing_sub_right, pairing_shear_self, add_zero]
  exact le_antisymm h2 (show 0 ≤ pairing (fun e => (n e : ℤ)) l'.coord by omega)

/-- Only all the classes of the closed leaves reach the bottom exponent, and only for the point
itself. -/
theorem IsSplit.eq_closedReps {T : Finset ((E × Bool) × ℤ)} (hT : T ⊆ closedReps l')
    (heq : l'.coord = l.coord - shear Γ i +
      shear Γ fun e => (((∑ s ∈ T, fullCount l' s) e : ℕ) : ℤ)) :
    l'.coord = l.coord ∧ T = closedReps l' := by
  classical
  set n : E → ℤ := fun e => (((∑ s ∈ T, fullCount l' s) e : ℕ) : ℤ) with hn
  have h0 : pairing n l'.coord = 0 := by
    have h1 : stateWeight l' (∑ s ∈ T, fullCount l' s) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun s _ => stateWeight_fullCount l' s
    exact h1
  have hsupp : (∑ s ∈ T, fullCount l' s) ∈ (ixStates l').support := by
    rw [MvPolynomial.mem_support_iff]
    intro hz
    have h1 := sum_coeff_ixStates l' (A := {∑ s ∈ T, fullCount l' s}) fun m hm => by
      rw [Finset.mem_singleton.1 hm, map_sum]
      exact Finset.sum_eq_zero fun s _ => stateWeight_fullCount l' s
    rw [Finset.sum_singleton, hz] at h1
    exact absurd h1.symm (Finset.card_ne_zero.2
      ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT, Finset.mem_singleton_self _⟩⟩)
  have hle : pairing n (shear Γ i) ≤ 0 :=
    sum_mul_nonpos l' ((leftRightNonneg_iff_rightLeftNonpos Γ _ _).1 hS)
      (mem_states_of_mem_support l' _ hsupp)
  have hP : IsClassSet Γ l'.coord (classPieces l' T) n :=
    { closed := fun p hp => isClosedPiece_of_mem_classPieces hT hp
      next := fun p hp => next_mem_classPieces hT hp
      rev := fun p hp => rev_mem_classPieces hT hp
      parallel := fun p hp q _ hq => mem_classPieces_of_sameFst hT hp fun k => (hq k).symm
      count := fun e => by rw [card_classPieces hT e] }
  obtain ⟨hshear, hall⟩ := hP.shear_eq h heq h0 hle hS
  have hy : l'.coord = l.coord := by rw [heq, hshear, sub_add_cancel]
  refine ⟨hy, hT.antisymm fun s hs => mem_of_mem_classPieces hT hs ?_⟩
  have hcl : s ∈ l'.closed := (exists_reps l').choose_spec.choose_spec.1.1 hs
  have hp : IsClosedPiece Γ l.coord s := by
    rw [← hy]
    obtain ⟨h1, h2⟩ := (IXFlip.mem_closed_iff l' s).1 hcl
    exact isClosedPiece_of_isSwitch h1 h2
  obtain ⟨t₀, ht₀, he⟩ := h.exists_strand hp (s.1, 2 * s.2)
    (Prod.ext rfl (by simp only [half]; omega))
  have hturn := exists_turns (lam Γ i) ht₀
  rw [he, coord_ofCoord, h.shear_eq,
    show (2 : ℤ) • (l.coord - u) = shear Γ (lam Γ ((2 : ℤ) • n - i)).coord by
      rw [h.shear_lam heq, hy]] at hturn
  obtain ⟨t, ht, he'⟩ := exists_strand_of_turns _ hturn.1 hturn.2
  have := hall t ht
  rwa [he', show half ((s.1, 2 * s.2) : (E × Bool) × ℤ) = s from
    Prod.ext rfl (by simp only [half]; omega)] at this

open Classical in
/-- **The coefficient at the bottom exponent of the closed curves.** -/
theorem IsSplit.coeff_bottom :
    (ixPoly l').coeff (l.coord - shear Γ i) = if l'.coord = l.coord then 1 else 0 := by
  set A := (ixStates l').support.filter fun n : E →₀ ℕ =>
    l'.coord + stateShift Γ (⇑n) = l.coord - shear Γ i with hA
  rw [coeff_ixPoly, ← Nat.cast_sum,
    sum_coeff_ixStates l' fun n hn => h.stateWeight_eq_zero hS (Finset.mem_filter.1 hn).1
      (Finset.mem_filter.1 hn).2]
  have hT : ∀ T ∈ (closedReps l').powerset, ∑ s ∈ T, fullCount l' s ∈ A →
      l'.coord = l.coord ∧ T = closedReps l' := by
    intro T hT hmem
    have he := (Finset.mem_filter.1 hmem).2
    rw [stateShift_eq_neg_shear, ← sub_eq_add_neg, sub_eq_iff_eq_add] at he
    exact h.eq_closedReps hS (Finset.mem_powerset.1 hT) he
  split_ifs with hy
  · obtain rfl : l' = l := by
      rw [← IXFlip.ofCoord_coord _ l', hy, IXFlip.ofCoord_coord]
    rw [Nat.cast_eq_one, Finset.card_eq_one]
    refine ⟨closedReps l', Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 subset_rfl, ?_⟩,
      fun T hTm => (hT T (Finset.mem_filter.1 hTm).1 (Finset.mem_filter.1 hTm).2).2⟩⟩
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff]
      intro hz
      have h1 := sum_coeff_ixStates l' (A := {∑ s ∈ closedReps l', fullCount l' s})
        fun m hm => by
          rw [Finset.mem_singleton.1 hm, map_sum]
          exact Finset.sum_eq_zero fun s _ => stateWeight_fullCount l' s
      rw [Finset.sum_singleton, hz] at h1
      exact absurd h1.symm (Finset.card_ne_zero.2 ⟨closedReps l', Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 subset_rfl, Finset.mem_singleton_self _⟩⟩)
    · rw [stateShift_eq_neg_shear, h.shear_closedReps, sub_eq_add_neg]
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun T hTp hm => hy (hT T hTp hm).1

end ConjectureProofs.FGDuality.AtomicX
