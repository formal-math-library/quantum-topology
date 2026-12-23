import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Straighten.Corners

/-!
# The crossings on a flipped edge

A flip at a most crossed edge makes the crossings on that edge fewer, unless at each of its
vertices there is no start and a second edge is most crossed too.

## Main statements

* `isNeutral_of_not_lt`.
-/

namespace ConjectureProofs.FGDuality.Straighten

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint Function IXFlip

/-- The corners at a most crossed edge with a coordinate that is not negative: the corner away
from the edge has no more crossings than the edge, and equally many only in the neutral case. -/
theorem corner_le_of_nonneg {A₀ A₁ A₂ T₀ T₁ T₂ M : ℕ} (h : A₀ + T₀ + T₁ = M)
    (h₁ : A₁ + T₁ + T₂ ≤ M) (h₂ : A₂ + T₂ + T₀ ≤ M) (n₁ : A₁ ≠ 0 → A₀ = 0 ∧ T₀ = 0)
    (n₂ : A₂ ≠ 0 → A₁ = 0 ∧ T₁ = 0) (n₀ : A₀ ≠ 0 → A₂ = 0 ∧ T₂ = 0) :
    A₂ + T₂ + A₁ ≤ A₀ + T₀ ∧ (A₂ + T₂ + A₁ = A₀ + T₀ →
      A₀ = 0 ∧ A₁ = 0 ∧ A₂ = 0 ∧ A₁ + T₁ + T₂ = M) := by
  omega

/-- The corners at a most crossed edge with a negative coordinate. -/
theorem corner_le_of_neg {A₀ A₁ A₂ T₀ T₁ T₂ M : ℕ} (h : A₀ + T₀ + T₁ = M)
    (h₁ : A₁ + T₁ + T₂ ≤ M) (h₂ : A₂ + T₂ + T₀ ≤ M) (n₁ : A₁ ≠ 0 → A₀ = 0 ∧ T₀ = 0)
    (n₂ : A₂ ≠ 0 → A₁ = 0 ∧ T₁ = 0) (n₀ : A₀ ≠ 0 → A₂ = 0 ∧ T₂ = 0) :
    A₂ + T₂ ≤ T₁ ∧ (A₂ + T₂ = T₁ → A₀ = 0 →
      A₁ = 0 ∧ A₂ = 0 ∧ A₂ + T₂ + T₀ = M) := by
  omega

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {l : XTropicalPoint Γ}
  {k : E}

/-- The turn of a shifted piece onto the new edge. -/
theorem next_flip_onto (hk : ¬ Γ.IsLoop k) {u : E × Bool} (hu : u.1 = k) {i : ℤ}
    (hi : -max 0 (l.coord k) ≤ i) :
    (flipPoint k l).next (shiftPiece k l (otherEnd (Γ.rot u), i)) =
      (otherEnd u, i + max 0 (l.coord k) - l.coord k) := by
  obtain ⟨-, -, f5, f6⟩ := flip_vertices Γ k hu hk
  obtain ⟨sp, -⟩ := endShift_at (x := l.coord) Γ k hu hk
  have hc : (flipPoint k l).coord (otherEnd u).1 = -l.coord k := tropXFlip_self Γ k hk _ hu
  have h := next_of_rot (flipPoint k l) f5 f6 (i + max 0 (l.coord k))
  rw [if_neg (by omega), hc] at h
  simp only [shiftPiece, otherEnd_otherEnd_eq, sp]
  rw [h, sub_eq_add_neg]

/-- The turns on both sides of a diagonal piece of the flipped edge with a negative coordinate
correspond. -/
theorem next_flip_mid (hk : ¬ Γ.IsLoop k) {u : E × Bool} (hu : u.1 = k) {i : ℤ} (h0 : 0 ≤ i)
    (h1 : i < -l.coord k) :
    (flipPoint k l).next (u, i) = shiftPiece k l (l.next (u, i + l.coord k)) := by
  obtain ⟨-, f4, -, f6⟩ := flip_vertices Γ k hu hk
  have hv : (otherEnd u).1 = k := hu
  obtain ⟨-, -, -, -, kt⟩ := IXFlip.ends_ne Γ k hu hk
  obtain ⟨-, st⟩ := endShift_at (x := l.coord) Γ k hv hk
  have n' := next_of_rot (flipPoint k l) f6 f4 i
  rw [otherEnd_otherEnd_eq, if_neg (not_lt.2 h0)] at n'
  have n := next_of_rot l (Γ.rot_rot_rot (otherEnd u)) (rfl : Γ.rot (otherEnd u) = _)
    (i + l.coord k)
  rw [otherEnd_otherEnd_eq, if_pos (by omega)] at n
  rw [n, n']
  have hA : (flipPoint k l).coord (Γ.rot (Γ.rot (otherEnd u))).1 = _ :=
    tropXFlip_fst Γ k hk _ kt
  simp only [shiftPiece, Prod.mk.injEq, true_and, hA, st]
  omega

variable [Fintype E]

open Classical in
variable (l) in
/-- The diagonal pieces along `u`, entered by a left turn, of leaves that are not closed. -/
noncomputable def openDiag (u : E × Bool) : Finset ℤ :=
  (Finset.Ico 0 (l.coord u.1)).filter fun j => (u, j) ∉ periodicPts l.next

omit [Fintype E] in
/-- Both orientations of an edge have equally many such pieces. -/
theorem card_openDiag_otherEnd (u : E × Bool) :
    (openDiag l (otherEnd u)).card = (openDiag l u).card := by
  classical
  have ho : (otherEnd u).1 = u.1 := rfl
  refine Finset.card_nbij' (fun j => l.coord u.1 - 1 - j) (fun j => l.coord u.1 - 1 - j)
    ?_ ?_ ?_ ?_
  · intro j hj
    simp only [openDiag, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico, ho] at hj ⊢
    refine ⟨by omega, fun h => hj.2 ?_⟩
    rw [← rev_mem_periodicPts]
    unfold XTropicalPoint.rev
    rwa [otherEnd_otherEnd_eq]
  · intro j hj
    simp only [openDiag, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico, ho] at hj ⊢
    exact ⟨by omega, fun h => hj.2 (rev_mem_periodicPts.1 h)⟩
  all_goals intro j _; simp only; omega

variable (hD : ∀ p, 0 ≤ l.holeSum p)
include hD

/-- Backwards, the crossings on one side are those on the other side. -/
theorem card_filter_rev (u : E × Bool) (c : ℤ) :
    ((crossesOn l u).filter fun j => j < c).card =
      ((crossesOn l (otherEnd u)).filter fun j => l.coord u.1 - c ≤ j).card := by
  classical
  refine Finset.card_nbij' (fun j => l.coord u.1 - 1 - j) (fun j => l.coord u.1 - 1 - j)
    ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hj ⊢
    dsimp only
    exact ⟨isCross_rev.2 hj.1, by omega⟩
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hj ⊢
    dsimp only
    have h := isCross_rev.2 hj.1
    unfold XTropicalPoint.rev at h
    rw [otherEnd_otherEnd_eq] at h
    exact ⟨h, by omega⟩
  all_goals intro j _; simp only; omega

open Classical in
/-- The starts at the end after `u` are the pieces along `u` that wind at their end only. -/
theorem card_ends (u : E × Bool) :
    starts l (Γ.rot u) = ((openDiag l u).filter fun j =>
      AllRight l (u, j) ∧ ¬ AllRight l (l.rev (u, j))).card := by
  classical
  unfold starts
  refine Finset.card_nbij' (fun i => l.coord (Γ.rot u).1 - 1 - i + l.coord u.1)
    (fun j => l.coord u.1 - 1 - j + l.coord (Γ.rot u).1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hi
    obtain ⟨⟨h1, h2, -⟩, hle, hA⟩ := hi
    have hn : l.next (l.rev (Γ.rot u, i)) =
        (u, l.coord (Γ.rot u).1 - 1 - i + l.coord u.1) := by
      rw [next_rev_of_le hle, Γ.rot_rot_rot]
    rw [hn] at hA
    have hr : ¬ AllRight l (l.rev (l.next (l.rev (Γ.rot u, i)))) := fun h => by
      have h' := ((allRight_rev_next _).1 h).2
      rw [rev_rev] at h'
      exact h2 h'
    have hp : l.next (l.rev (Γ.rot u, i)) ∉ periodicPts l.next := fun h =>
      h1 (rev_mem_periodicPts.1 (next_mem_periodicPts.1 h))
    rw [hn] at hr hp
    have h0 := hA 0
    simp only [iterate_zero_apply] at h0
    simp only [openDiag, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨⟨h0, by omega⟩, hp⟩, hA, hr⟩
  · intro j hj
    simp only [openDiag, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_Ico] at hj
    obtain ⟨⟨⟨h0, h1⟩, hp⟩, hA, hr⟩ := hj
    rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD]
    have hn := next_rev_of_lt (l := l) h1
    have hs : 0 ≤ (l.rev (u, j)).2 := by show 0 ≤ l.coord u.1 - 1 - j; omega
    have g1 : IsCross l (l.next (l.rev (u, j))) :=
      ⟨fun h => hp (rev_mem_periodicPts.1 (next_mem_periodicPts.1 h)),
        fun h => hr ((allRight_iff _).2 ⟨hs, h⟩),
        fun h => absurd ((allRight_rev_next _).1 h).1 (not_lt.2 hs)⟩
    have hback : l.next (l.rev (l.next (l.rev (u, j)))) = (u, j) := by
      rw [next_rev_next, rev_rev]
    rw [hn] at g1 hback
    refine ⟨g1, by dsimp only; omega, ?_⟩
    rw [hback]
    exact hA
  all_goals intro j _; simp only; omega

/-- On a crossed edge every open diagonal piece with left and right turn is a crossing or winds
at one of its ends. -/
theorem card_openDiag (u : E × Bool) (hM : (crossesOn l u).card ≠ 0) :
    (openDiag l u).card = ((crossesOn l u).filter fun j => 0 ≤ j ∧ j < l.coord u.1).card +
      starts l (Γ.rot u) + starts l (Γ.rot (otherEnd u)) := by
  classical
  have hnot : ∀ j, AllRight l (u, j) → ¬ AllRight l (l.rev (u, j)) := by
    intro j hA hB
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 hM
    rw [mem_crossesOn hD] at hi
    rcases le_total i j with h | h
    · exact hi.2.2 (hB.mono_rev h)
    · exact hi.2.1 (hA.mono h)
  have e1 : ((openDiag l u).filter fun j => AllRight l (u, j)).card = starts l (Γ.rot u) := by
    rw [card_ends hD u]
    congr 1
    exact Finset.filter_congr fun j _ => ⟨fun h => ⟨h, hnot j h⟩, And.left⟩
  have e2 : ((openDiag l u).filter fun j => AllRight l (l.rev (u, j))).card =
      starts l (Γ.rot (otherEnd u)) := by
    rw [card_ends hD (otherEnd u)]
    have ho : (otherEnd u).1 = u.1 := rfl
    have hrev : ∀ j, l.rev (otherEnd u, l.coord u.1 - 1 - j) = (u, j) := fun j => by
      simp only [XTropicalPoint.rev, otherEnd_otherEnd_eq, ho, Prod.mk.injEq, true_and]
      ring
    refine Finset.card_nbij' (fun j => l.coord u.1 - 1 - j) (fun j => l.coord u.1 - 1 - j)
      ?_ ?_ ?_ ?_
    · intro j hj
      simp only [openDiag, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_Ico, ho, hrev] at hj ⊢
      exact ⟨⟨by omega, fun h => hj.1.2 (rev_mem_periodicPts.1 h)⟩, hj.2,
        fun h => hnot j h hj.2⟩
    · intro j hj
      simp only [openDiag, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_Ico, ho] at hj ⊢
      obtain ⟨⟨hb, hp⟩, hA, -⟩ := hj
      refine ⟨⟨by omega, fun h => hp ?_⟩, ?_⟩
      · rw [← rev_mem_periodicPts]
        unfold XTropicalPoint.rev
        rwa [otherEnd_otherEnd_eq, ho]
      · unfold XTropicalPoint.rev
        dsimp only
        rwa [show l.coord u.1 - 1 - (l.coord u.1 - 1 - j) = j by ring]
    all_goals intro j _; simp only; omega
  have e3 : ((crossesOn l u).filter fun j => 0 ≤ j ∧ j < l.coord u.1) =
      (openDiag l u).filter fun j => ¬ (AllRight l (u, j) ∨ AllRight l (l.rev (u, j))) := by
    ext j
    simp only [openDiag, Finset.mem_filter, mem_crossesOn hD, IsCross, Finset.mem_Ico]
    tauto
  rw [← e1, ← e2, e3, ← Finset.card_filter_add_card_filter_not
      (fun j => AllRight l (u, j) ∨ AllRight l (l.rev (u, j))),
    Finset.filter_or, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun j _ h => hnot j h)]
  omega

variable (hk : ¬ Γ.IsLoop k) (hD' : ∀ p, 0 ≤ (flipPoint k l).holeSum p)
include hk hD'

/-- The crossings that enter the new edge by a right turn. -/
theorem card_new_filter_le {u : E × Bool} (hu : u.1 = k) :
    ((crossesOn (flipPoint k l) (otherEnd u)).filter fun i => -l.coord k ≤ i).card =
      starts l (Γ.rot (Γ.rot u)) + passes l (Γ.rot (Γ.rot u)) + (openDiag l u).card := by
  classical
  obtain ⟨-, kp, -, -, -⟩ := IXFlip.ends_ne Γ k hu hk
  have hd : (otherEnd (Γ.rot u)).1 ≠ k := kp
  obtain ⟨sp, -⟩ := endShift_at (x := l.coord) Γ k hu hk
  have hs : ∀ i, -max 0 (l.coord k) ≤ i → 0 ≤ (shiftPiece k l (otherEnd (Γ.rot u), i)).2 := by
    intro i hi
    simp only [shiftPiece, otherEnd_otherEnd_eq, sp]
    omega
  have hC : ∀ i, -max 0 (l.coord k) ≤ i →
      (IsCross (flipPoint k l) (otherEnd u, i + max 0 (l.coord k) - l.coord k) ↔
        (otherEnd (Γ.rot u), i) ∉ periodicPts l.next ∧ ¬ AllRight l (otherEnd (Γ.rot u), i)) := by
    intro i hi
    rw [← next_flip_onto hk hu hi]
    unfold IsCross
    rw [next_mem_periodicPts, mem_periodicPts_shift hk hd]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, fun h => h2 ((allRight_iff _).1 ((allRight_shift hk hd).2 h)).2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 ((allRight_shift hk hd).1 ((allRight_iff _).2 ⟨hs i hi, h⟩)),
        fun h => absurd ((allRight_rev_next _).1 h).1 (not_lt.2 (hs i hi))⟩
  have hq : ∀ i : ℤ, 0 ≤ i → l.next (otherEnd (Γ.rot u), i) =
      (Γ.rot (Γ.rot u), i + l.coord (Γ.rot (Γ.rot u)).1) := fun i hi => by
    rw [next_of_rot l (rfl : Γ.rot u = _) (rfl : Γ.rot (Γ.rot u) = _), if_neg (not_lt.2 hi)]
  have hn : ∀ i : ℤ, i < 0 → l.next (otherEnd (Γ.rot u), i) = (u, i + l.coord k) := fun i hi => by
    rw [next_of_rot l (rfl : Γ.rot u = _) (rfl : Γ.rot (Γ.rot u) = _), if_pos hi, hu]
  set S := ((crossesOn (flipPoint k l) (otherEnd u)).filter fun i => -l.coord k ≤ i) with hS
  rw [← Finset.card_filter_add_card_filter_not (s := S)
    (fun i => max 0 (l.coord k) - l.coord k ≤ i), ← card_filter_le, hS, Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  · refine Finset.card_nbij'
      (fun i => i - max 0 (l.coord k) + l.coord k + l.coord (Γ.rot (Γ.rot u)).1)
      (fun j => j - l.coord (Γ.rot (Γ.rot u)).1 + max 0 (l.coord k) - l.coord k) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD'] at hi
      rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD]
      obtain ⟨hc, -, hle⟩ := hi
      dsimp only
      rw [show i = i - max 0 (l.coord k) + l.coord k + max 0 (l.coord k) - l.coord k by ring,
        hC _ (by omega)] at hc
      refine ⟨?_, by omega⟩
      rw [← hq _ (by omega)]
      exact ⟨fun h => hc.1 (next_mem_periodicPts.1 h),
        fun h => hc.2 ((allRight_iff _).2 ⟨by show (0 : ℤ) ≤ _; omega, h⟩),
        fun h => absurd ((allRight_rev_next _).1 h).1 (by show ¬ _ < (0 : ℤ); omega)⟩
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hj
      rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD']
      obtain ⟨hc, hle⟩ := hj
      dsimp only
      refine ⟨(hC _ (by omega)).2 ?_, by omega, by omega⟩
      have e := hq (j - l.coord (Γ.rot (Γ.rot u)).1) (by omega)
      rw [sub_add_cancel] at e
      rw [← e] at hc
      exact ⟨fun h => hc.1 (next_mem_periodicPts.2 h),
        fun h => hc.2.1 ((allRight_iff _).1 h).2⟩
    all_goals intro j _; simp only; omega
  · refine Finset.card_nbij' (fun i => i - max 0 (l.coord k) + l.coord k + l.coord k)
      (fun j => j - l.coord k + max 0 (l.coord k) - l.coord k) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD'] at hi
      obtain ⟨hc, hle, hlt⟩ := hi
      simp only [openDiag, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico, hu]
      rw [show i = i - max 0 (l.coord k) + l.coord k + max 0 (l.coord k) - l.coord k by ring,
        hC _ (by omega)] at hc
      refine ⟨by omega, ?_⟩
      rw [← hn _ (by omega)]
      exact fun h => hc.1 (next_mem_periodicPts.1 h)
    · intro j hj
      simp only [openDiag, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico, hu] at hj
      rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD']
      dsimp only
      refine ⟨(hC _ (by omega)).2 ?_, by omega, by omega⟩
      have e := hn (j - l.coord k) (by omega)
      rw [sub_add_cancel] at e
      exact ⟨fun h => hj.2 (e ▸ next_mem_periodicPts.2 h),
        not_allRight_of_neg (by show _ < (0 : ℤ); omega)⟩
    all_goals intro j _; simp only; omega

/-- The crossings of the new edge with a positive coordinate are among those of the old one, and
fewer when there is a start. -/
theorem card_new_mid_le {u : E × Bool} (hu : u.1 = k) (hx : l.coord k < 0) :
    let old := ((crossesOn l u).filter fun j => l.coord k ≤ j ∧ j < 0).card
    let new := ((crossesOn (flipPoint k l) u).filter fun j => 0 ≤ j ∧ j < -l.coord k).card
    new ≤ old ∧ (starts l u = 0 ∨ new < old) := by
  classical
  have hv : (otherEnd u).1 = k := hu
  obtain ⟨-, -, kq, -, kt⟩ := IXFlip.ends_ne Γ k hu hk
  have hc' : (flipPoint k l).coord u.1 = -l.coord k := tropXFlip_self Γ k hk u hu
  have hrot : ∀ w : E × Bool, Γ.left w = Γ.rot (Γ.rot (otherEnd w)) := fun w => by
    refine Γ.rot.injective ?_
    rw [rot_left, Γ.rot_rot_rot]
  -- the pieces after the two directions of a crossing of the new edge
  have hnext : ∀ i, 0 ≤ i → i < -l.coord k →
      (l.next (u, i + l.coord k)).1.1 ≠ k ∧ (l.next (l.rev (u, i + l.coord k))).1.1 ≠ k ∧
      (flipPoint k l).next ((flipPoint k l).rev (u, i)) =
        shiftPiece k l (l.next (l.rev (u, i + l.coord k))) := by
    intro i h0 h1
    have hr : l.rev (u, i + l.coord k) = (otherEnd u, -1 - i) := by
      simp only [XTropicalPoint.rev, hu, Prod.mk.injEq, true_and]
      ring
    have hr' : (flipPoint k l).rev (u, i) = (otherEnd u, -l.coord k - 1 - i) := by
      simp only [XTropicalPoint.rev, hc']
    refine ⟨?_, ?_, ?_⟩
    · simp only [XTropicalPoint.next, if_pos (show i + l.coord k < 0 by omega), hrot]
      exact kt
    · simp only [hr, XTropicalPoint.next, if_pos (show (-1 - i : ℤ) < 0 by omega), hrot,
        otherEnd_otherEnd_eq]
      exact kq
    · rw [hr, hr', next_flip_mid hk hv (by omega) (by omega)]
      congr 3
      omega
  have key : ∀ i, i ∈ ((crossesOn (flipPoint k l) u).filter fun j => 0 ≤ j ∧ j < -l.coord k) →
      i + l.coord k ∈ ((crossesOn l u).filter fun j => l.coord k ≤ j ∧ j < 0) ∧
        ¬ AllRight l (l.next (l.rev (u, i + l.coord k))) := by
    intro i hi
    rw [Finset.mem_filter, mem_crossesOn hD'] at hi
    obtain ⟨⟨hp, -, hb⟩, h0, h1⟩ := hi
    obtain ⟨g1, g2, g3⟩ := hnext i h0 h1
    rw [Finset.mem_filter, mem_crossesOn hD]
    refine ⟨⟨⟨fun h => hp ?_, not_allRight_of_neg (by show _ < (0 : ℤ); omega),
      not_allRight_of_neg (by show l.coord u.1 - 1 - _ < (0 : ℤ); rw [hu]; omega)⟩,
      by omega, by omega⟩, fun h => hb ((allRight_iff _).2 ⟨?_, ?_⟩)⟩
    · rw [← next_mem_periodicPts, next_flip_mid hk hu h0 h1, mem_periodicPts_shift hk g1,
        next_mem_periodicPts]
      exact h
    · show 0 ≤ (flipPoint k l).coord u.1 - 1 - i
      omega
    · rw [g3, allRight_shift hk g2]
      exact h
  refine ⟨Finset.card_le_card_of_injOn (fun i => i + l.coord k)
    (fun i hi => (key i hi).1) (fun a _ b _ h => by simpa using h), ?_⟩
  by_cases hA : starts l u = 0
  · exact Or.inl hA
  right
  obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 hA
  rw [Finset.mem_filter, hu] at hj
  have hle : l.coord u.1 ≤ j := by rw [hu]; exact hj.2.1
  have hA0 : AllRight l (l.next (l.rev (u, l.coord k))) := by
    have h := hj.2.2
    rw [next_rev_of_le hle, hu] at h
    rw [next_rev_of_le (by rw [hu]), hu]
    exact h.mono (by omega)
  have hper : (u, l.coord k) ∉ periodicPts l.next := by
    intro h
    obtain ⟨P, hP, hp⟩ := rev_mem_periodicPts.2 h
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
    have h1 := hA0 Q
    rw [← iterate_succ_apply, hp.eq] at h1
    have h2 : (l.rev (u, l.coord k)).2 = -1 := by
      show l.coord u.1 - 1 - l.coord k = -1
      rw [hu]
      ring
    omega
  refine Nat.lt_of_le_of_lt (Finset.card_le_card_of_injOn (fun i => i + l.coord k)
    (t := ((crossesOn l u).filter fun j => l.coord k ≤ j ∧ j < 0).erase (l.coord k))
    (fun i hi => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => (key i hi).2 ?_, (key i hi).1⟩))
    (fun a _ b _ h => by simpa using h)) (Finset.card_erase_lt_of_mem ?_)
  · dsimp only at e; rw [e]
    exact hA0
  · rw [Finset.mem_filter, mem_crossesOn hD]
    exact ⟨⟨hper, not_allRight_of_neg hx,
      not_allRight_of_neg (by show l.coord u.1 - 1 - _ < (0 : ℤ); rw [hu]; omega)⟩, le_rfl, hx⟩

/-- **A flip at a most crossed edge takes crossings from it unless its vertices are neutral.** -/
theorem isNeutral_of_not_lt {u : E × Bool} (hu : u.1 = k) {M : ℕ} (hM : 0 < M)
    (hle : ∀ d, (crossesOn l d).card ≤ M) (h : (crossesOn l u).card = M)
    (hnot : ¬ (crossesOn (flipPoint k l) u).card < M) : IsNeutral l M u := by
  classical
  have hv : (otherEnd u).1 = k := hu
  obtain ⟨a1, a2, a3, m1, m2, m3⟩ := triangle hD u
  obtain ⟨b1, b2, b3, n1, n2, n3⟩ := triangle hD (otherEnd u)
  have hMv := (card_crossesOn_otherEnd hD u).trans h
  have := hle (Γ.rot u)
  have := hle (Γ.rot (Γ.rot u))
  have := hle (Γ.rot (otherEnd u))
  have := hle (Γ.rot (Γ.rot (otherEnd u)))
  have hc' : (flipPoint k l).coord u.1 = -l.coord k := tropXFlip_self Γ k hk u hu
  have hEu := card_filter_le (l := l) u
  have hEv := card_filter_le (l := l) (otherEnd u)
  rw [hu] at hEu
  rw [hv] at hEv
  have o2 := card_new_filter_le hD hk hD' hv
  rw [otherEnd_otherEnd_eq] at o2
  have o1 := card_new_filter_le hD hk hD' hu
  have hsplit : ∀ (S : Finset ℤ) (a b : ℤ), a ≤ b → S.card = (S.filter fun j => j < a).card +
      (S.filter fun j => a ≤ j ∧ j < b).card + (S.filter fun j => b ≤ j).card := by
    intro S a b hab
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun j _ hj => by omega),
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun j h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
        omega)]
    congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      by_cases hja : j < a
      · exact Or.inl (Or.inl ⟨hj, hja⟩)
      by_cases hjb : j < b
      · exact Or.inl (Or.inr ⟨hj, by omega, hjb⟩)
      exact Or.inr ⟨hj, by omega⟩
    · rintro ((⟨hj, -⟩ | ⟨hj, -⟩) | ⟨hj, -⟩) <;> exact hj
  by_cases hx : 0 ≤ l.coord k
  · have hN : (openDiag l u).card = _ := card_openDiag hD u (by omega)
    have hN' := card_openDiag_otherEnd (l := l) u
    rw [hu] at hN
    have s := hsplit (crossesOn l u) 0 (l.coord k) hx
    have r1 := card_filter_rev hD u 0
    rw [hu, sub_zero] at r1
    have s' := hsplit (crossesOn (flipPoint k l) u) (-l.coord k) 0 (by omega)
    have r2 := card_filter_rev hD' u 0
    rw [hc', sub_zero] at r2
    have hmid : ((crossesOn (flipPoint k l) u).filter fun j => -l.coord k ≤ j ∧ j < 0).card +
        ((crossesOn (flipPoint k l) u).filter fun j => 0 ≤ j).card =
        ((crossesOn (flipPoint k l) u).filter fun j => -l.coord k ≤ j).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun j _ hj => by omega)]
      congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hj, h1, -⟩ | ⟨hj, h1⟩) <;> exact ⟨hj, by omega⟩
      · rintro ⟨hj, h1⟩
        by_cases h2 : j < 0
        · exact Or.inl ⟨hj, h1, h2⟩
        · exact Or.inr ⟨hj, by omega⟩
    have hlt0 : ((crossesOn (flipPoint k l) u).filter fun j => j < 0).card =
        ((crossesOn (flipPoint k l) u).filter fun j => j < -l.coord k).card +
        ((crossesOn (flipPoint k l) u).filter fun j => -l.coord k ≤ j ∧ j < 0).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun j _ hj => by omega)]
      congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hj, h1⟩
        by_cases h2 : j < -l.coord k
        · exact Or.inl ⟨hj, h2⟩
        · exact Or.inr ⟨hj, by omega, h1⟩
      · rintro (⟨hj, h1⟩ | ⟨hj, -, h1⟩) <;> exact ⟨hj, by omega⟩
    have hNle : ((crossesOn (flipPoint k l) u).filter fun j => -l.coord k ≤ j ∧ j < 0).card =
        (openDiag l (otherEnd u)).card := by
      refine Finset.card_nbij' (fun i => i + l.coord k) (fun i => i - l.coord k) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD'] at hi
        simp only [openDiag, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico, hv]
        obtain ⟨⟨hp, -⟩, h0, h1⟩ := hi
        refine ⟨by omega, fun h2 => hp ?_⟩
        have e := next_flip_onto (l := l) hk hv (i := i) (by omega)
        rw [otherEnd_otherEnd_eq, show i + max 0 (l.coord k) - l.coord k = i by omega] at e
        obtain ⟨-, -, -, kr, -⟩ := IXFlip.ends_ne Γ k hu hk
        rw [← e, next_mem_periodicPts, mem_periodicPts_shift hk kr, ← next_mem_periodicPts,
          next_of_rot l (rfl : Γ.rot (otherEnd u) = _) rfl, if_pos h1, hv]
        exact h2
      · intro i hi
        simp only [openDiag, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico, hv] at hi
        rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD']
        dsimp only
        refine ⟨⟨?_, not_allRight_of_neg (by show _ < (0 : ℤ); omega),
          not_allRight_of_neg (by show _ - _ - _ < (0 : ℤ); dsimp only; rw [hc']; omega)⟩,
          by omega, by omega⟩
        have e := next_flip_onto (l := l) hk hv (i := i - l.coord k) (by omega)
        rw [otherEnd_otherEnd_eq,
          show i - l.coord k + max 0 (l.coord k) - l.coord k = i - l.coord k by omega] at e
        obtain ⟨-, -, -, kr, -⟩ := IXFlip.ends_ne Γ k hu hk
        rw [← e, next_mem_periodicPts, mem_periodicPts_shift hk kr, ← next_mem_periodicPts,
          next_of_rot l (rfl : Γ.rot (otherEnd u) = _) rfl, if_pos (by omega), hv,
          sub_add_cancel]
        exact hi.2
      all_goals intro i _; simp only; omega
    have cu := corner_le_of_nonneg (a1.symm.trans h) (a2.symm.trans_le (hle _))
      (a3.symm.trans_le (hle _)) m1 m2 m3
    have cv := corner_le_of_nonneg (b1.symm.trans hMv) (b2.symm.trans_le (hle _))
      (b3.symm.trans_le (hle _)) n1 n2 n3
    obtain ⟨e0, e1, e2, e3⟩ := cu.2 (by omega)
    exact ⟨e0, e1, e2, Or.inl (a2.trans e3)⟩
  · have hx' : l.coord k < 0 := not_le.1 hx
    obtain ⟨hmid, hstart⟩ := card_new_mid_le hD hk hD' hu hx'
    have hN0 : openDiag l u = ∅ := by
      rw [openDiag, hu, Finset.Ico_eq_empty (by omega), Finset.filter_empty]
    have hN0' : openDiag l (otherEnd u) = ∅ := by
      rw [openDiag, hv, Finset.Ico_eq_empty (by omega), Finset.filter_empty]
    rw [hN0, Finset.card_empty] at o1
    rw [hN0', Finset.card_empty] at o2
    have s := hsplit (crossesOn l u) (l.coord k) 0 hx'.le
    have r1 := card_filter_lt hD u
    rw [hu] at r1
    have r3 := card_filter_lt hD (otherEnd u)
    rw [hv] at r3
    have r4 := card_filter_rev hD (otherEnd u) (l.coord k)
    rw [otherEnd_otherEnd_eq, hv, sub_self] at r4
    have s' := hsplit (crossesOn (flipPoint k l) u) 0 (-l.coord k) (by omega)
    have r5 := card_filter_rev hD' u 0
    rw [hc', sub_zero] at r5
    have cu := corner_le_of_neg (a1.symm.trans h) (a2.symm.trans_le (hle _))
      (a3.symm.trans_le (hle _)) m1 m2 m3
    have cv := corner_le_of_neg (b1.symm.trans hMv) (b2.symm.trans_le (hle _))
      (b3.symm.trans_le (hle _)) n1 n2 n3
    have e0 : starts l u = 0 := by omega
    obtain ⟨e1, e2, e3⟩ := cu.2 (by omega) e0
    exact ⟨e0, e1, e2, Or.inr (a3.trans e3)⟩

end ConjectureProofs.FGDuality.Straighten
