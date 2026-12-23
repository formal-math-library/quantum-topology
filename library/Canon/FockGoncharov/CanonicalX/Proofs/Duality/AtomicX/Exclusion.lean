import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Exclusion
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Split

/-!
# Exclusion at the bottom exponent of the closed curves

Let `(i, u)` be a splitting of `x` and let `y` be a point that the curves `i` do not cross. When
the bottom exponent `x - shear i` is `y` minus the shear of the numbers `n` along the edges of a
set of whole classes of closed leaves of `y`, then these classes are all the closed leaves:
`n` has the shear of `i`, and `y` is `x`. The proof subtracts the other classes from the
lamination with the coordinates `2 n - i`, which is excluded on the `X`-space.

## Main results

* `IsSplit.avoid_of_weight`: the states of velocity zero avoid the arcs.
* `IsClassSet.shear_eq`: the exclusion.
-/

namespace ConjectureProofs.FGDuality.AtomicX

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IA IXFlip Function

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

variable (Γ) in
/-- A set of whole classes of closed leaves of `y` with `n e` pieces along the edge `e`. -/
structure IsClassSet (y : E → ℤ) (P : Finset ((E × Bool) × ℤ)) (n : E → ℤ) : Prop where
  /-- The pieces lie on closed leaves. -/
  closed : ∀ p ∈ P, IsClosedPiece Γ y p
  /-- The set contains the piece after each of its pieces. -/
  next : ∀ p ∈ P, leafNext Γ y p ∈ P
  /-- The set contains each of its pieces in both directions. -/
  rev : ∀ p ∈ P, (XTropicalPoint.ofCoord y : XTropicalPoint Γ).rev p ∈ P
  /-- The set contains the leaves parallel to its leaves. -/
  parallel : ∀ p ∈ P, ∀ q, IsClosedPiece Γ y q →
    (∀ i, ((leafNext Γ y)^[i] q).1 = ((leafNext Γ y)^[i] p).1) → q ∈ P
  /-- The numbers of the pieces along the edges. -/
  count : ∀ e, ((P.filter fun p => p.1 = (e, false)).card : ℤ) = n e

namespace IsClassSet

variable {y n : E → ℤ} {P : Finset ((E × Bool) × ℤ)} (hP : IsClassSet Γ y P n)
include hP

/-- The numbers along the edges are not negative. -/
theorem nonneg (e : E) : 0 ≤ n e :=
  hP.count e ▸ Int.natCast_nonneg _

/-- The pieces run along edges with a positive number. -/
theorem pos_of_mem {p : (E × Bool) × ℤ} (hp : p ∈ P) : 0 < n p.1.1 := by
  rw [← hP.count]
  refine Int.natCast_pos.2 (Finset.card_pos.2 ?_)
  obtain ⟨⟨e, b⟩, j⟩ := p
  cases b
  · exact ⟨_, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
  · exact ⟨_, Finset.mem_filter.2 ⟨hP.rev _ hp, rfl⟩⟩

end IsClassSet

variable {x i u y n : E → ℤ} (h : IsSplit Γ x i u)
include h

omit [DecidableEq E] in
/-- **The states of velocity zero avoid the arcs.** -/
theorem IsSplit.avoid_of_weight (heq : y = x - shear Γ i + shear Γ n) (hn : ∀ e, 0 ≤ n e)
    (h0 : pairing n y = 0) (hle : pairing n (shear Γ i) ≤ 0) :
    (∀ e, n e = 0 ∨ u e = 0) ∧ pairing n (shear Γ i) = 0 := by
  have hnu : 0 ≤ pairing n u := Finset.sum_nonneg fun e _ => mul_nonneg (hn e) (h.nonneg e)
  have h1 : pairing n y = pairing n (x - u) + pairing n u - pairing n (shear Γ i) := by
    rw [heq, pairing_add_right, pairing_shear_self, pairing_sub_right, pairing_sub_right]
    ring
  have h2 : pairing n (shear Γ i) = 2 * pairing n (x - u) := by
    rw [h.shear_eq, pairing_smul_right]
  have h3 : pairing n u = 0 := by omega
  refine ⟨fun e => mul_eq_zero.1 ?_, by omega⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => mul_nonneg (hn e) (h.nonneg e)).1 h3 e
    (Finset.mem_univ e)

/-- The curves do not cross twice the closed part of a point that they do not cross. -/
theorem IsSplit.leftRightNonneg_double (hS : LeftRightNonneg Γ (shear Γ i) y) :
    LeftRightNonneg Γ (shear Γ i) ((2 : ℤ) • (y - u)) := by
  intro s hs m hm
  obtain ⟨t, ht, rfl⟩ := exists_strand_of_leftRight (lam Γ i) (p := s)
    (by rw [coord_ofCoord]; exact hs) (n := m) (by rw [coord_ofCoord]; exact hm)
  have hsum : segmentSum Γ (shear Γ i) ((2 : ℤ) • (y - u)) (piece (lam Γ i) t) m =
      2 * segmentSum Γ (shear Γ i) y (piece (lam Γ i) t) m := by
    unfold segmentSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := piece_iterate (lam Γ i) t k
    rw [coord_ofCoord] at hk
    rw [hk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      show (piece (lam Γ i) ((lam Γ i).next^[k] t)).1 = ((lam Γ i).next^[k] t).1 from rfl,
      h.eq_zero_of_strand (iterate_mem_strands _ k ht), sub_zero]
  rw [hsum]
  linarith [hS _ hs m hm]

variable (heq : y = x - shear Γ i + shear Γ n) (h0 : pairing n y = 0)
  (hle : pairing n (shear Γ i) ≤ 0)
include heq h0 hle

variable {P : Finset ((E × Bool) × ℤ)} (hP : IsClassSet Γ y P n)
include hP

/-- The classes avoid the arcs. -/
theorem IsClassSet.eq_zero_of_mem {p : (E × Bool) × ℤ} (hp : p ∈ P) : u p.1.1 = 0 :=
  ((h.avoid_of_weight heq hP.nonneg h0 hle).1 _).resolve_left (hP.pos_of_mem hp).ne'

/-- The leaves of the classes are leaves of the closed part of `y`. -/
theorem IsClassSet.iterate_eq {p : (E × Bool) × ℤ} (hp : p ∈ P) (k : ℕ) :
    (leafNext Γ (y - u))^[k] p = (leafNext Γ y)^[k] p ∧ (leafNext Γ y)^[k] p ∈ P := by
  have hmem : ∀ m, (leafNext Γ y)^[m] p ∈ P := by
    intro m
    induction m with
    | zero => exact hp
    | succ m ih => rw [iterate_succ_apply']; exact hP.next _ ih
  refine ⟨iterate_eq_of_eq _ _ _ (fun m => ?_) k, hmem k⟩
  rw [Pi.sub_apply, hP.eq_zero_of_mem h heq h0 hle (hmem m), sub_zero]

omit h0 hle hP in
/-- The lamination of the exclusion has twice the closed part of `y` as its shear. -/
theorem IsSplit.shear_lam :
    shear Γ (lam Γ ((2 : ℤ) • n - i)).coord = (2 : ℤ) • (y - u) := by
  have hn : shear Γ n = y - (x - shear Γ i) := by rw [heq]; abel
  rw [coord_ofCoord, shear_sub, shear_smul, hn, h.shear_eq]
  funext e
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The classes lie under strands of the lamination of the exclusion. -/
theorem IsClassSet.exists_strand {p q : (E × Bool) × ℤ} (hp : p ∈ P) (hq : half q = p) :
    ∃ t ∈ (lam Γ ((2 : ℤ) • n - i)).strands, piece (lam Γ ((2 : ℤ) • n - i)) t = q := by
  have key : ∀ k, half ((leafNext Γ (shear Γ (lam Γ ((2 : ℤ) • n - i)).coord))^[k] q) =
      (leafNext Γ y)^[k] p := fun k => by
    rw [h.shear_lam heq, half_iterate, hq, (hP.iterate_eq h heq h0 hle hp k).1]
  obtain ⟨-, ⟨a, ha⟩, b, hb⟩ := hP.closed p hp
  refine exists_strand_of_turns _ ⟨a, ?_⟩ ⟨b, ?_⟩
  · have := congrArg Prod.snd (key a)
    simp only [half] at this
    omega
  · have := congrArg Prod.snd (key b)
    simp only [half] at this
    omega

/-- The strands of the lamination of the exclusion over the classes are followed by such
strands only. -/
theorem IsClassSet.half_next_mem_iff (t : (E × Bool) × ℕ) :
    half (piece (lam Γ ((2 : ℤ) • n - i)) ((lam Γ ((2 : ℤ) • n - i)).next t)) ∈ P ↔
      half (piece (lam Γ ((2 : ℤ) • n - i)) t) ∈ P := by
  set l := lam Γ ((2 : ℤ) • n - i)
  rw [← piece_next, h.shear_lam heq, half_leafNext]
  set q := half (piece l t)
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨N, hN, hper⟩ := (hP.closed _ hq).1
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    set q₁ := leafNext Γ (y - u) q
    obtain ⟨he, hmem⟩ := hP.iterate_eq h heq h0 hle hq Q
    obtain ⟨he', -⟩ := hP.iterate_eq h heq h0 hle hmem 1
    simp only [iterate_one] at he'
    have hnext : leafNext Γ (y - u) ((leafNext Γ y)^[Q] q₁) = q₁ := by
      rw [he', ← iterate_succ_apply' (leafNext Γ y)]
      exact hper
    rwa [IXFlip.next_injective (XTropicalPoint.ofCoord (y - u) : XTropicalPoint Γ) hnext] at hmem
  · have h1 := (hP.iterate_eq h heq h0 hle hq 1).1
    simp only [iterate_one] at h1
    exact h1 ▸ hP.next _ hq

/-- The strands over the classes are the same in both directions. -/
theorem IsClassSet.half_srev_mem_iff {t : (E × Bool) × ℕ}
    (ht : t ∈ (lam Γ ((2 : ℤ) • n - i)).strands) :
    half (piece (lam Γ ((2 : ℤ) • n - i)) (srev (lam Γ ((2 : ℤ) • n - i)) t)) ∈ P ↔
      half (piece (lam Γ ((2 : ℤ) • n - i)) t) ∈ P := by
  set l := lam Γ ((2 : ℤ) • n - i) with hl
  obtain ⟨d, hd⟩ := Γ.left.surjective t.1
  have hpos : half (piece l (srev l t)) =
      (XTropicalPoint.ofCoord (y - u) : XTropicalPoint Γ).rev (half (piece l t)) := by
    have h1 := shear_left l d
    rw [hd, h.shear_lam heq, Pi.smul_apply, smul_eq_mul] at h1
    have h2 := width_left l d
    rw [hd] at h2
    rw [mem_strands] at ht
    refine Prod.ext rfl ?_
    simp only [half, piece, srev, XTropicalPoint.rev, XTropicalPoint.ofCoord]
    omega
  rw [hpos]
  constructor
  · intro hq
    have hz := hP.eq_zero_of_mem h heq h0 hle hq
    have hq' := hP.rev _ hq
    rwa [show (XTropicalPoint.ofCoord y : XTropicalPoint Γ).rev
      ((XTropicalPoint.ofCoord (y - u) : XTropicalPoint Γ).rev (half (piece l t))) =
        half (piece l t) from ?_] at hq'
    have hz' : u t.1.1 = 0 := hz
    simp [XTropicalPoint.rev, XTropicalPoint.ofCoord, half, piece, otherEnd_otherEnd_eq, hz',
      show (otherEnd t.1).1 = t.1.1 from rfl]
  · intro hq
    have hz : u t.1.1 = 0 := hP.eq_zero_of_mem h heq h0 hle hq
    convert hP.rev _ hq using 1
    simp [XTropicalPoint.rev, XTropicalPoint.ofCoord, half, piece, hz]

/-- The strands over the classes make up whole classes of parallel strands. -/
theorem IsClassSet.half_mem_of_route_eq {t t' : (E × Bool) × ℕ}
    (ht : t ∈ (lam Γ ((2 : ℤ) • n - i)).strands) (ht' : t' ∈ (lam Γ ((2 : ℤ) • n - i)).strands)
    (hr : (lam Γ ((2 : ℤ) • n - i)).route t = (lam Γ ((2 : ℤ) • n - i)).route t')
    (hq : half (piece (lam Γ ((2 : ℤ) • n - i)) t) ∈ P) :
    half (piece (lam Γ ((2 : ℤ) • n - i)) t') ∈ P := by
  set l := lam Γ ((2 : ℤ) • n - i)
  have hfst : ∀ k, (l.next^[k] t').1 = (l.next^[k] t).1 := fun k =>
    fst_eq_of_route_eq l (iterate_mem_strands l k ht') (iterate_mem_strands l k ht)
      (by rw [route_iterate l k ht', route_iterate l k ht, hr])
  have hz : ∀ s k, (leafNext Γ (y - u))^[k] (half (piece l s)) = half (piece l (l.next^[k] s)) :=
    fun s k => by rw [← half_iterate, ← h.shear_lam heq, piece_iterate]
  have hy : ∀ k, (leafNext Γ y)^[k] (half (piece l t')) = half (piece l (l.next^[k] t')) := by
    intro k
    rw [iterate_eq_of_eq y (y - u) _ (fun m => ?_) k, hz]
    obtain ⟨he, hm⟩ := hP.iterate_eq h heq h0 hle hq m
    rw [hz] at he
    rw [hz, show (half (piece l (l.next^[m] t'))).1 = (l.next^[m] t').1 from rfl, hfst m,
      Pi.sub_apply]
    have h1 := hP.eq_zero_of_mem h heq h0 hle (he ▸ hm)
    simp only [half, piece] at h1
    omega
  obtain ⟨N, -, hN, -⟩ := exists_period l ht'
  obtain ⟨⟨a, ha⟩, b, hb⟩ := exists_turns l ht'
  rw [piece_iterate] at ha hb
  refine hP.parallel _ hq _ ⟨mk_mem_periodicPts N.succ_pos (by show _ = _; rw [hy, hN]),
    ⟨a, ?_⟩, b, ?_⟩ fun k => ?_
  · rw [hy]; simp only [half]; omega
  · rw [hy]; simp only [half]; omega
  · rw [hy, ← (hP.iterate_eq h heq h0 hle hq k).1, hz]
    exact hfst k

/-- Two strands lie over each piece of the classes. -/
theorem IsClassSet.card_over (e : E) :
    (((Finset.range ((lam Γ ((2 : ℤ) • n - i)).width (e, false))).filter fun j =>
      half (piece (lam Γ ((2 : ℤ) • n - i)) ((e, false), j)) ∈ P).card : ℤ) = 2 * n e := by
  rw [card_filter_half _ P (e, false) fun p hp _ q hq => hP.exists_strand h heq h0 hle hp hq,
    ← hP.count e]
  push_cast
  ring

/-- **Exclusion**: the classes have the shear of the curves, and every strand lies over them. -/
theorem IsClassSet.shear_eq (hS : LeftRightNonneg Γ (shear Γ i) y) : shear Γ n = shear Γ i ∧
    ∀ t ∈ (lam Γ ((2 : ℤ) • n - i)).strands,
      half (piece (lam Γ ((2 : ℤ) • n - i)) t) ∈ P := by
  classical
  set l := lam Γ ((2 : ℤ) • n - i) with hl
  have hsl := h.shear_lam heq
  rw [← hl] at hsl
  have hni : pairing i (shear Γ n) = 0 := by
    rw [pairing_shear_comm, (h.avoid_of_weight heq hP.nonneg h0 hle).2, neg_zero]
  have h1 : LeftRightNonneg Γ (shear Γ (lam Γ i).coord) (shear Γ ((2 : ℤ) • n - i)) := by
    rw [coord_ofCoord, show shear Γ ((2 : ℤ) • n - i) = shear Γ l.coord by rw [hl, coord_ofCoord],
      hsl]
    exact h.leftRightNonneg_double hS
  have h2 : pairing (lam Γ i).coord (shear Γ ((2 : ℤ) • n - i)) = 0 := by
    rw [coord_ofCoord, shear_sub, shear_smul, pairing_sub_right, pairing_smul_right, hni,
      pairing_shear_self]
    ring
  have h3 : LeftRightNonneg Γ (shear Γ l.coord) (shear Γ i) := by
    have := rightLeftNonpos_of_pairing_eq_zero (lam Γ i) h1 h2
    rw [coord_ofCoord] at this
    rw [hl, coord_ofCoord]
    exact (leftRightNonneg_iff_rightLeftNonpos Γ _ _).2 this
  let W : (E × Bool) × ℕ → ℤ := fun t => if half (piece l t) ∈ P then 0 else 1
  have hW : IsCurveWeight l W :=
    ⟨fun t _ => if_congr (hP.half_next_mem_iff h heq h0 hle t) rfl rfl,
      fun t ht => if_congr (hP.half_srev_mem_iff h heq h0 hle ht) rfl rfl⟩
  have hroute : ∀ t ∈ l.strands, ∀ t' ∈ l.strands, l.route t = l.route t' → W t = W t' :=
    fun t ht t' ht' hr => if_congr
      ⟨hP.half_mem_of_route_eq h heq h0 hle ht ht' hr,
        hP.half_mem_of_route_eq h heq h0 hle ht' ht hr.symm⟩ rfl rfl
  have hW' : edgeTotal l W = (fun e => (l.width (e, false) : ℤ)) - (2 : ℤ) • n := by
    funext e
    have h4 := hP.card_over h heq h0 hle e
    rw [← hl] at h4
    have h5 := Finset.sum_boole (R := ℤ) (fun j => half (piece l ((e, false), j)) ∈ P)
      (Finset.range (l.width (e, false)))
    simp only [edgeTotal, W, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h4, ← h5, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun j _ => by split_ifs <;> ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hall : ∀ t ∈ l.strands, half (piece l t) ∈ P := by
    intro t ht
    by_contra hne
    refine not_leftRightNonneg_sub_edgeTotal hW hroute ht (by simp [W, hne]) ?_
    rwa [shear_sub, hW', shear_sub, shear_width, shear_smul,
      show shear Γ l.coord - ((2 : ℤ) • shear Γ l.coord - (2 : ℤ) • shear Γ n) = shear Γ i from ?_]
    rw [hl, coord_ofCoord, shear_sub, shear_smul]
    funext e
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, hall⟩
  have hw : (fun e => (l.width (e, false) : ℤ)) = (2 : ℤ) • n := by
    have h6 : edgeTotal l W = 0 := by
      funext e
      refine Finset.sum_eq_zero fun j hj => ?_
      have hmem : ((e, false), j) ∈ l.strands :=
        (mem_strands l ((e, false), j)).2 (Finset.mem_range.1 hj)
      exact if_pos (hall ((e, false), j) hmem)
    rw [h6] at hW'
    exact sub_eq_zero.1 hW'.symm
  have h7 := shear_width l
  rw [hw, hl, coord_ofCoord, shear_sub, shear_smul] at h7
  funext e
  have h8 := congrFun h7 e
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h8
  omega

end ConjectureProofs.FGDuality.AtomicX
