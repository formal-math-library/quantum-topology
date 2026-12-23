/-
The coupon of a crossing with two bent legs in a band of a front picture.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.GermPatterns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingBand

/-!
# A crossing with two turns in a band

Where the two legs of one diagonal turn once each, the band has a cup, the coupon and a cap: its
value is the coupon turned right or left on the block of the two letters that are left below.

## Main definitions

* `FieldTheoryResults.Orbifold.turnBent`: which legs turn.

## Main results

* `FieldTheoryResults.Orbifold.CrossingBand.exists_hasSlabValue_turnRight`, `exists_hasSlabValue_turnLeft`:
  the values of the two kinds of turns.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT (BookPicture.turnRight BookPicture.turnLeft)
open DefectTQFT.SurgeryHQFT (couponSlab cupPair capPair)
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **The turned legs**, those off the diagonal upwards (`σ`) or downwards on the right. -/
def turnBent (σ : Bool) (k : Bool × Bool) : Bool :=
  k.1 != (σ == k.2)

theorem turnBent_straight (σ r : Bool) : turnBent σ (σ == r, r) = false := by
  cases σ <;> cases r <;> rfl

theorem turnBent_turned (σ r : Bool) : turnBent σ (!(σ == r), r) = true := by
  cases σ <;> cases r <;> rfl

namespace CrossingBand

/-- The stretches of the legs of a crossing with two turns. -/
inductive TurnPart
  /-- The straight leg of one side. -/
  | straight (r : Bool)
  /-- The bent leg of one side, up to its turn. -/
  | inner (r : Bool)
  /-- The bent leg of one side, beyond its turn. -/
  | outer (r : Bool)
  deriving DecidableEq

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {lo up : ℝ} {σ : Bool}
  (S : CrossingBand D lo up (turnBent σ))

/-- The height of the turn of the bent leg of one side. -/
def turnLevel (r : Bool) : ℝ :=
  (D.strand (S.ribbon (!(σ == r), r)) (S.turn (!(σ == r), r))).2.2

/-- A lower turn is under the coupon and an upper one over it. -/
theorem turnLevel_mem (r : Bool) :
    S.turnLevel r ∈ if σ == r then Ioo lo S.below else Ioo S.above up := by
  have h := S.turn_level _ (turnBent_turned σ r)
  cases hu : σ == r <;> simpa [turnLevel, hu] using h

/-- The turn of a bent leg is strictly inside its span. -/
theorem turn_lt (r : Bool) : if σ == r then
      S.reach (!(σ == r), r) < S.turn (!(σ == r), r) ∧ S.turn (!(σ == r), r) < 1
    else 0 < S.turn (!(σ == r), r) ∧ S.turn (!(σ == r), r) < S.reach (!(σ == r), r) := by
  have hm := S.turn_mem _ (turnBent_turned σ r)
  have hl := S.turnLevel_mem r
  have hs := S.start_mem (!(σ == r), r)
  have ho := S.reach_out (!(σ == r), r)
  have := S.below_lt_above
  rw [turnBent_turned] at ho
  simp only [turnLevel] at hl
  cases hu : σ == r <;>
    simp [hu, legSpan, level] at hm hl hs ho ⊢ <;>
    refine ⟨lt_of_le_of_ne hm.1 fun e => ?_, lt_of_le_of_ne hm.2 fun e => ?_⟩
  · rw [← e] at hl; linarith [hl.1, hs.2]
  · rw [e] at hl; linarith [hl.1, S.lo_lt_below, ho]
  · rw [← e] at hl; linarith [hl.2, S.above_lt_up, ho]
  · rw [e] at hl; linarith [hl.2, hs.1]

/-- The part of a bent leg up to its turn. -/
def innerBranch (r : Bool) : Branch D where
  ribbon := S.ribbon (!(σ == r), r)
  start := if σ == r then S.turn (!(σ == r), r) else 0
  stop := if σ == r then 1 else S.turn (!(σ == r), r)
  start_lt_stop := by
    have h := S.turn_lt r
    cases hu : σ == r <;> simp [hu] at h ⊢ <;> linarith [h.1, h.2]
  subset := by
    have h := S.turn_lt r
    obtain ⟨h₀, h₁⟩ := S.reach_mem (!(σ == r), r)
    cases hu : σ == r <;> simp [hu] at h h₀ h₁ ⊢ <;>
      refine Icc_subset_Icc ?_ ?_ <;> linarith [h.1, h.2]
  up := true
  height_deriv s hs := by
    have h := S.rises _ (turnBent_turned σ r) s
    cases hu : σ == r <;> simp [hu, legSpan, outward] at h hs ⊢
    exacts [h hs.1.le hs.2.le hs.2.ne, h hs.1.le hs.2.le hs.1.ne']

/-- The part of a bent leg beyond its turn. -/
def outerBranch (r : Bool) : Branch D where
  ribbon := S.ribbon (!(σ == r), r)
  start := if σ == r then S.reach (!(σ == r), r) else S.turn (!(σ == r), r)
  stop := if σ == r then S.turn (!(σ == r), r) else S.reach (!(σ == r), r)
  start_lt_stop := by
    have h := S.turn_lt r
    cases hu : σ == r <;> simp [hu] at h ⊢ <;> linarith [h.1, h.2]
  subset := by
    have h := S.turn_lt r
    obtain ⟨h₀, h₁⟩ := S.reach_mem (!(σ == r), r)
    cases hu : σ == r <;> simp [hu] at h h₀ h₁ ⊢ <;>
      refine Icc_subset_Icc ?_ ?_ <;> linarith [h.1, h.2]
  up := false
  height_deriv s hs := by
    have h := S.falls _ (turnBent_turned σ r) s
    have ht := S.turn_lt r
    obtain ⟨h₀, h₁⟩ := S.reach_mem (!(σ == r), r)
    cases hu : σ == r <;> simp [hu, legSpan, outward] at h hs ht h₀ h₁ ⊢
    · exact h (by linarith [hs.1, ht.1]) hs.2.le (fun _ => hs.1)
    · exact h hs.1.le (by linarith [hs.2, ht.2]) (fun h' => absurd h' hs.2.not_ge)

/-- The branches of a crossing with two turns. -/
def turnBranch : TurnPart → Branch D
  | .straight r => S.straightBranch (σ == r, r) (turnBent_straight σ r)
  | .inner r => S.innerBranch r
  | .outer r => S.outerBranch r

/-- The leg of a part. -/
def TurnPart.leg (σ : Bool) : TurnPart → Bool × Bool
  | .straight r => (σ == r, r)
  | .inner r | .outer r => (!(σ == r), r)

/-- A part is a stretch of its leg. -/
theorem turnBranch_spec (i : TurnPart) : (S.turnBranch i).ribbon = S.ribbon (i.leg σ) ∧
    Icc (S.turnBranch i).start (S.turnBranch i).stop ⊆ legSpan (i.leg σ) (S.reach (i.leg σ)) := by
  cases i with
  | straight r => exact ⟨rfl, subset_rfl⟩
  | inner r =>
    refine ⟨rfl, ?_⟩
    have h := S.turn_lt r
    cases hu : σ == r <;> simp [turnBranch, innerBranch, TurnPart.leg, legSpan, hu] at h ⊢ <;>
      refine Icc_subset_Icc ?_ ?_ <;> linarith [h.1, h.2]
  | outer r =>
    refine ⟨rfl, ?_⟩
    have h := S.turn_lt r
    cases hu : σ == r <;> simp [turnBranch, outerBranch, TurnPart.leg, legSpan, hu] at h ⊢ <;>
      refine Icc_subset_Icc ?_ ?_ <;> linarith [h.1, h.2]

/-- A bent leg is covered by its two parts. -/
theorem mem_inner_or_outer (r : Bool) {s : ℝ}
    (hs : s ∈ legSpan (!(σ == r), r) (S.reach (!(σ == r), r))) :
    s ∈ Icc (S.innerBranch r).start (S.innerBranch r).stop ∨
      s ∈ Icc (S.outerBranch r).start (S.outerBranch r).stop := by
  rcases le_total s (S.turn (!(σ == r), r)) with h | h <;>
    cases hu : σ == r <;> simp [innerBranch, outerBranch, legSpan, hu] at h hs ⊢ <;>
    first
      | exact Or.inl ⟨by linarith [hs.1], by linarith [hs.2]⟩
      | exact Or.inr ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The germ of a crossing with two turns. -/
def turnGerm : Germ D lo up TurnPart where
  branch := S.turnBranch
  left := S.left
  right := S.right
  covered r s hs hz := by
    rcases S.covered r s hs hz with ⟨β, hβ, hr⟩ | ⟨⟨t, d⟩, hr, hk⟩
    · exact ⟨β, Or.inl hβ, hr⟩
    · rcases Bool.eq_or_eq_not t (σ == d) with rfl | rfl
      · exact ⟨S.turnBranch (.straight d), Or.inr ⟨_, rfl⟩, hr, hk⟩
      · rcases S.mem_inner_or_outer d hk with h | h
        · exact ⟨S.turnBranch (.inner d), Or.inr ⟨_, rfl⟩, hr, h⟩
        · exact ⟨S.turnBranch (.outer d), Or.inr ⟨_, rfl⟩, hr, h⟩
  through := S.through
  ordered := S.ordered
  left_lt _ hβ i := S.leftOn_branch hβ (S.turnBranch_spec i).1 (S.turnBranch_spec i).2
  lt_right _ hβ i := S.branch_leftOn hβ (S.turnBranch_spec i).1 (S.turnBranch_spec i).2

theorem turnGerm_branch (i : TurnPart) : S.turnGerm.branch i = S.turnBranch i :=
  rfl

theorem letter_straight (r : Bool) :
    S.turnGerm.letter (.straight r) = (S.colour (σ == r, r), true) :=
  S.straightBranch_letter _ (turnBent_straight σ r)

theorem letter_inner (r : Bool) :
    S.turnGerm.letter (.inner r) = (S.colour (!(σ == r), r), true) := by
  simp [Germ.letter, turnGerm_branch, turnBranch, innerBranch, Branch.letter, Branch.sign,
    S.dir_eq, colour]

theorem letter_outer (r : Bool) :
    S.turnGerm.letter (.outer r) = (S.colour (!(σ == r), r), false) := by
  simp [Germ.letter, turnGerm_branch, turnBranch, outerBranch, Branch.letter, Branch.sign,
    S.dir_eq, colour]

theorem straight_extent (r : Bool) : if σ == r then
      (S.turnBranch (.straight r)).bottom ∈ Ioo S.below S.above ∧
        up < (S.turnBranch (.straight r)).top
    else (S.turnBranch (.straight r)).bottom < lo ∧
      (S.turnBranch (.straight r)).top ∈ Ioo S.below S.above := by
  have h := S.reach_out (σ == r, r)
  have hs := S.start_mem (σ == r, r)
  rw [turnBent_straight] at h
  cases hu : σ == r <;>
    simp [turnBranch, straightBranch, Branch.bottom, Branch.top, Branch.height, level, hu]
      at h hs ⊢ <;>
    simp [h, hs]

theorem inner_extent (r : Bool) : if σ == r then
      (S.turnBranch (.inner r)).bottom = S.turnLevel r ∧
        (S.turnBranch (.inner r)).top ∈ Ioo S.below S.above
    else (S.turnBranch (.inner r)).bottom ∈ Ioo S.below S.above ∧
      (S.turnBranch (.inner r)).top = S.turnLevel r := by
  have hs := S.start_mem (!(σ == r), r)
  cases hu : σ == r <;>
    simp [turnBranch, innerBranch, turnLevel, Branch.bottom, Branch.top, Branch.height, level,
      hu] at hs ⊢ <;>
    exact hs

theorem outer_extent (r : Bool) : if σ == r then
      (S.turnBranch (.outer r)).bottom = S.turnLevel r ∧ up < (S.turnBranch (.outer r)).top
    else (S.turnBranch (.outer r)).bottom < lo ∧
      (S.turnBranch (.outer r)).top = S.turnLevel r := by
  have h := S.reach_out (!(σ == r), r)
  rw [turnBent_turned] at h
  cases hu : σ == r <;>
    simp [turnBranch, outerBranch, turnLevel, Branch.bottom, Branch.top, Branch.height, hu]
      at h ⊢ <;>
    exact h

/-- The side of a part. -/
def TurnPart.side : TurnPart → Bool
  | .straight r | .inner r | .outer r => r

theorem TurnPart.leg_snd (σ : Bool) (i : TurnPart) : (i.leg σ).2 = i.side := by
  cases i <;> rfl

/-- Parts of the two sides are in this order. -/
theorem opposite_leftOn {i j : TurnPart} (hi : i.side = false) (hj : j.side = true) {z : ℝ}
    (hz : z ∈ Icc lo up) : (S.turnGerm.branch i).LeftOn {z} (S.turnGerm.branch j) :=
  S.leftOn_opposite ((i.leg_snd σ).trans hi) ((j.leg_snd σ).trans hj) (S.turnBranch_spec i).1
    (S.turnBranch_spec i).2 (S.turnBranch_spec j).1 (S.turnBranch_spec j).2 hz

/-- On either side a bent leg beyond its turn is outside the straight one and outside its own
part up to the turn. -/
theorem outer_farther (r : Bool) {i : TurnPart} (hi : i = .straight r ∨ i = .inner r) {z : ℝ}
    (hz : z ∈ Icc lo up) (hzT : z ≠ S.turnLevel r) :
    if r then (S.turnGerm.branch i).LeftOn {z} (S.turnGerm.branch (.outer r))
    else (S.turnGerm.branch (.outer r)).LeftOn {z} (S.turnGerm.branch i) := by
  have hk : i.leg σ = (σ == r, r) ∨ i.leg σ = (!(σ == r), r) := by
    rcases hi with rfl | rfl <;> simp [TurnPart.leg]
  have key : ∀ t ∈ Icc (S.turnBranch i).start (S.turnBranch i).stop,
      ∀ s ∈ Icc (S.outerBranch r).start (S.outerBranch r).stop,
      (D.strand (S.ribbon (!(σ == r), r)) s).2.2 = z →
      (D.strand (S.ribbon (i.leg σ)) t).2.2 = z →
        outward r * (D.strand (S.ribbon (i.leg σ)) t).2.1 <
          outward r * (D.strand (S.ribbon (!(σ == r), r)) s).2.1 := by
    intro t ht s hs hsz htz
    have hne : s ≠ S.turn (!(σ == r), r) := fun e => hzT (by rw [← hsz, e]; rfl)
    have hmem := (S.turnBranch_spec (.outer r)).2 hs
    have ht' : t ∈ legSpan (i.leg σ) (if i.leg σ = (!(σ == r), r)
        then S.turn (!(σ == r), r) else S.reach (i.leg σ)) := by
      rcases hi with rfl | rfl
      · rw [if_neg (by simp [TurnPart.leg])]
        exact ht
      · rw [if_pos (by rfl)]
        cases hu : σ == r <;> simp [turnBranch, innerBranch, TurnPart.leg, legSpan, hu] at ht ⊢ <;>
          exact ht
    have hout : s ∉ legSpan (!(σ == r), r) (S.turn (!(σ == r), r)) := by
      cases hu : σ == r <;> simp [outerBranch, legSpan, hu] at hs hne ⊢
      · exact fun _ => lt_of_le_of_ne hs.1 (Ne.symm hne)
      · exact fun h => absurd (le_antisymm hs.2 h) hne
    exact S.farther _ (turnBent_turned σ r) s hmem hout (i.leg σ)
      (by rcases hk with e | e <;> rw [e]) t ht' (hsz.symm ▸ hz) (htz.trans hsz.symm)
  have hri := (S.turnBranch_spec i).1
  cases r <;> simp only [turnGerm_branch, Bool.false_eq_true, if_false, if_true] <;>
    intro a ha b hb hm e <;>
    simp only [mem_singleton_iff, Branch.height, hri] at hm e ⊢
  · have := key b hb a ha hm (e.trans hm)
    simp [outward] at this
    simpa [turnBranch, outerBranch] using this
  · have := key a ha b hb (e.trans hm) hm
    simp [outward] at this
    simpa [turnBranch, outerBranch] using this

/-- The turn of a bent leg joins its two parts. -/
theorem turn_mem_parts (r : Bool) :
    S.turn (!(σ == r), r) ∈
        Icc (S.turnGerm.branch (.inner r)).start (S.turnGerm.branch (.inner r)).stop ∧
      S.turn (!(σ == r), r) ∈
        Icc (S.turnGerm.branch (.outer r)).start (S.turnGerm.branch (.outer r)).stop := by
  have h := S.turn_lt r
  cases hu : σ == r <;> simp [turnGerm_branch, turnBranch, innerBranch, outerBranch, hu] at h ⊢ <;>
    refine ⟨?_, ?_⟩ <;> linarith [h.1, h.2]

/-- **The horizontal ends in the band** are the turns. -/
theorem end_eq_turn {i : TurnPart} {s : ℝ}
    (hs : s = (S.turnGerm.branch i).start ∨ s = (S.turnGerm.branch i).stop)
    (hm : (S.turnGerm.branch i).height s ∈ Icc lo up)
    (h0 : (deriv (D.strand (S.turnGerm.branch i).ribbon) s).2.2 = 0) :
    ∃ r, (S.turnGerm.branch i).ribbon = S.ribbon (!(σ == r), r) ∧
      s = S.turn (!(σ == r), r) := by
  cases i with
  | straight r =>
    exact absurd h0 (S.straight _ (turnBent_straight σ r) s (hs.elim
      (fun e => e ▸ left_mem_Icc.2 (S.turnBranch (.straight r)).start_lt_stop.le)
      fun e => e ▸ right_mem_Icc.2 (S.turnBranch (.straight r)).start_lt_stop.le)).ne'
  | inner r =>
    refine ⟨r, rfl, by_contra fun hne => ?_⟩
    have h := S.rises _ (turnBent_turned σ r) s ?_ hne
    · exact h.ne' h0
    · have ht := S.turn_lt r
      cases hu : σ == r <;> simp [turnGerm_branch, turnBranch, innerBranch, legSpan, hu]
          at hs ht ⊢ <;>
        rcases hs with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
  | outer r =>
    refine ⟨r, rfl, by_contra fun hne => ?_⟩
    have h := S.reach_notMem (!(σ == r), r)
    cases hu : σ == r <;>
      simp [turnGerm_branch, turnBranch, outerBranch, Branch.height, hu, -mem_Icc]
        at hs hm hne h <;>
      rcases hs with rfl | rfl <;> first | exact hne rfl | exact h hm

/-- **A turn joins** the two parts of its leg, alone between two heights that avoid the other. -/
theorem joins {z z' : ℝ} (r : Bool) (i j : TurnPart)
    (hij : i = .inner r ∧ j = .outer r ∨ i = .outer r ∧ j = .inner r) (hlo : lo ≤ z)
    (hup : z' ≤ up) (hin : S.turnLevel r ∈ Ioo z z') (hout : S.turnLevel (!r) ∉ Icc z z') :
    S.turnGerm.Joins z z' i j (S.turn (!(σ == r), r)) := by
  have hm := S.turn_mem_parts r
  have hr : (S.turnGerm.branch i).ribbon = S.ribbon (!(σ == r), r) ∧
      (S.turnGerm.branch j).ribbon = S.ribbon (!(σ == r), r) := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  refine ⟨hr.1.trans hr.2.symm, ?_, ?_, ?_, ?_, fun k s hs hk h0 => ?_⟩
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hm.1, hm.2]
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hm.2, hm.1]
  · rw [Branch.height, hr.1]
    exact hin
  · show iteratedDeriv 2 (fun t => (D.strand (S.turnGerm.branch i).ribbon t).2.2) _ ≠ 0
    rw [hr.1]
    exact S.turn_second _ (turnBent_turned σ r)
  · obtain ⟨d, hd, rfl⟩ := S.end_eq_turn hs ⟨hlo.trans hk.1, hk.2.trans hup⟩ h0
    rw [Branch.height, hd] at hk
    rcases Bool.eq_or_eq_not d r with rfl | rfl
    · exact ⟨hd.trans hr.1.symm, rfl⟩
    · exact absurd hk hout

/-- Between the levels about the coupon nothing is horizontal. -/
theorem middle_ends {i : TurnPart} {s : ℝ}
    (hs : s = (S.turnGerm.branch i).start ∨ s = (S.turnGerm.branch i).stop)
    (hm : (S.turnGerm.branch i).height s ∈ Icc S.below S.above) :
    (deriv (D.strand (S.turnGerm.branch i).ribbon) s).2.2 ≠ 0 := fun h0 => by
  obtain ⟨d, hd, rfl⟩ :=
    S.end_eq_turn hs ⟨by linarith [hm.1, S.lo_lt_below], by linarith [hm.2, S.above_lt_up]⟩ h0
  have ht := S.turnLevel_mem d
  rw [Branch.height, hd] at hm
  simp only [turnLevel] at ht
  cases hσ : σ == d <;> simp [hσ] at ht hm <;> linarith [ht.1, ht.2, hm.1, hm.2]

/-- The plaques are between the levels about the coupon. -/
theorem plaque_notMem {z z' : ℝ} (hlo : lo ≤ z) (hup : z' ≤ up)
    (h : z' ≤ S.below ∨ S.above ≤ z) (c : Fin D.graph.coupons) :
    ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc z z' := fun q hq hm => by
  obtain rfl := S.only c q hq ⟨hlo.trans hm.1, hm.2.trans hup⟩
  obtain ⟨h₁, h₂⟩ := S.plaque_mem q hq
  rcases h with h | h <;> linarith [hm.1, hm.2]

/-- A list of the parts at a height strictly inside their extents is a row. -/
theorem isRow_of {z : ℝ} {es : List TurnPart} (hz : z ∈ Icc lo up)
    (hin : ∀ i ∈ es, (S.turnBranch i).bottom < z ∧ z < (S.turnBranch i).top)
    (hoff : ∀ i ∉ es, z < (S.turnBranch i).bottom ∨ (S.turnBranch i).top < z)
    (ho : es.Pairwise fun i j => (S.turnGerm.branch i).LeftOn {z} (S.turnGerm.branch j)) :
    S.turnGerm.IsRow z es :=
  ⟨hz, fun i hi => Branch.crosses_of_mem _ (hin i hi), fun i hi hm =>
    (hoff i hi).elim hm.1.not_gt hm.2.not_gt, ho⟩

/-- A part that leaves the coupon downwards ends there at time one. -/
theorem coupon_end {i : TurnPart} {d : Bool}
    (hi : i = .straight d ∧ (σ == d) = false ∨ i = .inner d ∧ (σ == d) = true) :
    ((S.turnGerm.branch i).ribbon, true) ∈ D.graph.legs S.coupon false ∧
      (S.turnGerm.branch i).stop = 1 ∧ (D.strand (S.turnGerm.branch i).ribbon 1).2.2 ∈
        Icc S.below S.above := by
  have hr : (S.turnGerm.branch i).ribbon = S.ribbon (false, d) := by
    rcases hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      exact congrArg (fun t => S.ribbon (t, d)) (by simp [h])
  refine ⟨?_, ?_, ?_⟩
  · rw [hr, S.legs_eq]
    cases d <;> simp
  · rcases hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp [turnGerm_branch, turnBranch, straightBranch, innerBranch, h]
  · rw [hr]
    exact Ioo_subset_Icc_self (S.start_mem (false, d))

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}

/-- The value of a span of a crossing with two turns, in the form of a block. -/
theorem exists_of_hasSpanValue {x y x' y' : V × Bool}
    {g : signedObj x ⊗ signedObj y ⟶ signedObj x' ⊗ signedObj y'} {es es' : List TurnPart}
    (h : S.turnGerm.HasSpanValue hθ W L lo up [] es es' [] (Mc := [x, y]) (Mc' := [x', y']) g) :
    ∃ P Q : D.Row, P.height = lo ∧ Q.height = up ∧
      ∃ (e : P.word = S.leftWord ++ ([x, y] ++ S.rightWord))
        (e' : S.leftWord ++ ([x', y'] ++ S.rightWord) = Q.word),
        HasSlabValue hθ D W L P Q ((castIso signedObj e).hom ≫
          blockOp signedObj S.leftWord (pairOp signedObj g) S.rightWord ≫
            (castIso signedObj e').hom) := by
  obtain ⟨hP, hQ, he, he', h⟩ := h
  have eP : hP.isRowOf.row.word = S.leftWord ++ ([x, y] ++ S.rightWord) :=
    hP.row_word.trans (by simp only [List.nil_append, List.append_nil, he]; rfl)
  have eQ : S.leftWord ++ ([x', y'] ++ S.rightWord) = hQ.isRowOf.row.word :=
    (hQ.row_word.trans (by simp only [List.nil_append, List.append_nil, he']; rfl)).symm
  refine ⟨hP.isRowOf.row, hQ.isRowOf.row, rfl, rfl, eP, eQ, ?_⟩
  refine (?_ : _ = (castIso signedObj eP).hom ≫
    blockOp signedObj S.leftWord (pairOp signedObj g) S.rightWord ≫
      (castIso signedObj eQ).hom) ▸ h
  erw [couponSlab_eq_blockOp]
  exact castIso_blockOp_congr signedObj _ (List.append_nil _) (List.nil_append _) _
    (by simp only [List.append_nil, List.nil_append]; exact eQ) _ _

section Right

variable (S : CrossingBand D lo up (turnBent true))

/-- **A crossing turning up on the right is the coupon turned right.** -/
theorem exists_hasSlabValue_turnRight (hW : ∀ x ∈ Icc lo up, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hL : L ⊆ Ioo 0 1) (hlo : lo ∈ insert 0 L) (h₁ : S.below ∈ L)
    (h₂ : S.above ∈ L) (hup : up ∈ insert 1 L)
    (g : S.colour (false, false) ⊗ S.colour (false, true) ⟶
      S.colour (true, false) ⊗ S.colour (true, true))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon S.coupon)) :
    ∃ P Q : D.Row, P.height = lo ∧ Q.height = up ∧
      ∃ (e : P.word = S.leftWord ++
          ([(S.colour (true, false), false), (S.colour (false, false), true)] ++ S.rightWord))
        (e' : S.leftWord ++
          ([(S.colour (true, true), true), (S.colour (false, true), false)] ++ S.rightWord) =
            Q.word),
        HasSlabValue hθ D W L P Q ((castIso signedObj e).hom ≫
          blockOp signedObj S.leftWord (pairOp signedObj
            (x := (S.colour (true, false), false)) (y := (S.colour (false, false), true))
            (x' := (S.colour (true, true), true)) (y' := (S.colour (false, true), false))
            (BookPicture.turnRight g (cupPair θ (S.colour (false, true)) true)
              (capPair θ (S.colour (true, false)) true))) S.rightWord ≫
            (castIso signedObj e').hom) := by
  have l₀ := S.turnLevel_mem true
  have l₁ := S.turnLevel_mem false
  simp only [show (true == true) = true from rfl,
    show (true == false) = false from rfl, Bool.false_eq_true, if_false,
    if_true, mem_Ioo] at l₀ l₁
  obtain ⟨l₀, l₂⟩ := l₀
  obtain ⟨l₃, l₄⟩ := l₁
  have l₅ := S.below_lt_above
  have extents := fun r => (⟨S.straight_extent r, S.inner_extent r, S.outer_extent r⟩ : _ ∧ _ ∧ _)
  have hF := extents false
  have hT := extents true
  simp only [show (true == false) = false from rfl, show (true == true) = true from rfl,
    Bool.false_eq_true, if_false, if_true, mem_Ioo] at hF hT
  obtain ⟨⟨sL₀, sL₁⟩, ⟨iL₀, iL₁⟩, oL₀, oL₁⟩ := hF
  obtain ⟨⟨sR₀, sR₁⟩, ⟨iR₀, iR₁⟩, oR₀, oR₁⟩ := hT
  have hoL : ∀ {i : TurnPart}, (i = .straight false ∨ i = .inner false) → ∀ {z : ℝ},
      z ∈ Icc lo up → z ≠ S.turnLevel false →
      (S.turnGerm.branch (.outer false)).LeftOn {z} (S.turnGerm.branch i) := fun hi _ hz hne => by
    simpa using S.outer_farther false hi hz hne
  have hsR : ∀ {i : TurnPart}, (i = .straight true ∨ i = .inner true) → ∀ {z : ℝ},
      z ∈ Icc lo up → z ≠ S.turnLevel true →
      (S.turnGerm.branch i).LeftOn {z} (S.turnGerm.branch (.outer true)) := fun hi _ hz hne => by
    simpa using S.outer_farther true hi hz hne
  have r₀ : S.turnGerm.IsRow lo ([] ++ ([.outer false, .straight false] ++ [])) := by
    refine S.isRow_of ⟨le_rfl, by linarith⟩ ?_ ?_
      (by simpa using hoL (Or.inl rfl) ⟨le_rfl, by linarith⟩ (ne_of_lt (by linarith)))
    · simp [-one_div]; constructor <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;>
        left <;> linarith
  have r₁ : S.turnGerm.IsRow S.below
      (([] ++ [.outer false]) ++ ([.straight false, .inner true] ++ [.outer true])) := by
    refine S.isRow_of ⟨by linarith, by linarith⟩ ?_ ?_ ?_
    · simp [-one_div]; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;>
        left <;> linarith
    · have hm : S.below ∈ Icc lo up := ⟨by linarith, by linarith⟩
      have hneF : S.below ≠ S.turnLevel false := ne_of_lt (by linarith)
      have hneT : S.below ≠ S.turnLevel true := ne_of_gt (by linarith)
      simp [-one_div]
      exact ⟨⟨hoL (by simp) hm hneF, S.opposite_leftOn rfl rfl hm, S.opposite_leftOn rfl rfl hm⟩,
        ⟨S.opposite_leftOn rfl rfl hm, S.opposite_leftOn rfl rfl hm⟩, hsR (by simp) hm hneT⟩
  have r₂ : S.turnGerm.IsRow S.above
      (([] ++ [.outer false]) ++ ([.inner false, .straight true] ++ [.outer true])) := by
    refine S.isRow_of ⟨by linarith, by linarith⟩ ?_ ?_ ?_
    · simp [-one_div]; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;>
        right <;> linarith
    · have hm : S.above ∈ Icc lo up := ⟨by linarith, by linarith⟩
      have hneF : S.above ≠ S.turnLevel false := ne_of_lt (by linarith)
      have hneT : S.above ≠ S.turnLevel true := ne_of_gt (by linarith)
      simp [-one_div]
      exact ⟨⟨hoL (by simp) hm hneF, S.opposite_leftOn rfl rfl hm, S.opposite_leftOn rfl rfl hm⟩,
        ⟨S.opposite_leftOn rfl rfl hm, S.opposite_leftOn rfl rfl hm⟩, hsR (by simp) hm hneT⟩
  have r₃ : S.turnGerm.IsRow up ([] ++ ([.straight true, .outer true] ++ [])) := by
    refine S.isRow_of ⟨by linarith, le_rfl⟩ ?_ ?_
      (by simpa using hsR (Or.inl rfl) ⟨by linarith, le_rfl⟩ (ne_of_gt (by linarith)))
    · simp [-one_div]; constructor <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;>
        right <;> linarith
  have h := Germ.hasSpanValue_coupon (G := S.turnGerm) (hθ := hθ) (W := W) (L := L) r₁ r₂
    l₅ (fun x hx => hW x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun _ _ hs hm => S.middle_ends hs hm) (c₀ := S.coupon) (fun r e t h => S.legs_out h)
    (fun q hq => S.plaque_mem q hq)
    (fun c q hq h => S.only c q hq ⟨by linarith [h.1], by linarith [h.2]⟩)
    (Mc := [(S.colour (false, false), true), (S.colour (false, true), true)])
    (Mc' := [(S.colour (true, false), true), (S.colour (true, true), true)]) g hg S.legs_map
    (by simp) (by simp [letter_straight, letter_inner]) (by simp [letter_straight, letter_inner])
    (fun i hi => by
      simp at hi
      rcases hi with rfl | rfl
      exacts [S.coupon_end (d := false) (Or.inl ⟨rfl, rfl⟩),
        S.coupon_end (d := true) (Or.inr ⟨rfl, rfl⟩)])
  exact S.exists_of_hasSpanValue (Germ.HasSpanValue.turnRight (e := true) (f := true) h
    (S.letter_outer false) (S.letter_outer true) r₀ r₃
    (S.joins true _ _ (Or.inl ⟨rfl, rfl⟩) le_rfl (by linarith)
      ⟨l₀, l₂⟩
      (show S.turnLevel false ∉ Icc _ _ from fun h => by linarith [h.2]))
    (S.joins false _ _ (Or.inr ⟨rfl, rfl⟩) (by linarith) le_rfl
      ⟨l₃, l₄⟩
      (show S.turnLevel true ∉ Icc _ _ from fun h => by linarith [h.1]))
    (fun x hx => hW x ⟨hx.1, by linarith [hx.2]⟩) (fun x hx => hW x ⟨by linarith [hx.1], hx.2⟩)
    (fun c => S.plaque_notMem le_rfl (by linarith) (Or.inl le_rfl) c)
    (fun c => S.plaque_notMem (by linarith) le_rfl (Or.inr le_rfl) c)
    hL hlo h₁ h₂ hup (by linarith) (by linarith) (by linarith))

end Right

section Left

variable (S : CrossingBand D lo up (turnBent false))

/-- **A crossing turning down on the right is the coupon turned left.** -/
theorem exists_hasSlabValue_turnLeft (hW : ∀ x ∈ Icc lo up, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hL : L ⊆ Ioo 0 1) (hlo : lo ∈ insert 0 L) (h₁ : S.below ∈ L)
    (h₂ : S.above ∈ L) (hup : up ∈ insert 1 L)
    (g : S.colour (false, false) ⊗ S.colour (false, true) ⟶
      S.colour (true, false) ⊗ S.colour (true, true))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon S.coupon)) :
    ∃ P Q : D.Row, P.height = lo ∧ Q.height = up ∧
      ∃ (e : P.word = S.leftWord ++
          ([(S.colour (false, true), true), (S.colour (true, true), false)] ++ S.rightWord))
        (e' : S.leftWord ++
          ([(S.colour (false, false), false), (S.colour (true, false), true)] ++ S.rightWord) =
            Q.word),
        HasSlabValue hθ D W L P Q ((castIso signedObj e).hom ≫
          blockOp signedObj S.leftWord (pairOp signedObj
            (x := (S.colour (false, true), true)) (y := (S.colour (true, true), false))
            (x' := (S.colour (false, false), false)) (y' := (S.colour (true, false), true))
            (BookPicture.turnLeft g (cupPair θ (S.colour (false, false)) false)
              (capPair θ (S.colour (true, true)) false))) S.rightWord ≫
            (castIso signedObj e').hom) := by
  have l₀ := S.turnLevel_mem false
  have l₁ := S.turnLevel_mem true
  simp only [show (false == false) = true from rfl,
    show (false == true) = false from rfl, Bool.false_eq_true, if_false,
    if_true, mem_Ioo] at l₀ l₁
  obtain ⟨l₀, l₂⟩ := l₀
  obtain ⟨l₃, l₄⟩ := l₁
  have l₅ := S.below_lt_above
  have extents := fun r => (⟨S.straight_extent r, S.inner_extent r, S.outer_extent r⟩ : _ ∧ _ ∧ _)
  have hF := extents false
  have hT := extents true
  simp only [show (false == false) = true from rfl, show (false == true) = false from rfl,
    Bool.false_eq_true, if_false, if_true, mem_Ioo] at hF hT
  obtain ⟨⟨sL₀, sL₁⟩, ⟨iL₀, iL₁⟩, oL₀, oL₁⟩ := hF
  obtain ⟨⟨sR₀, sR₁⟩, ⟨iR₀, iR₁⟩, oR₀, oR₁⟩ := hT
  have hoL : ∀ {i : TurnPart}, (i = .straight false ∨ i = .inner false) → ∀ {z : ℝ},
      z ∈ Icc lo up → z ≠ S.turnLevel false →
      (S.turnGerm.branch (.outer false)).LeftOn {z} (S.turnGerm.branch i) := fun hi _ hz hne => by
    simpa using S.outer_farther false hi hz hne
  have hsR : ∀ {i : TurnPart}, (i = .straight true ∨ i = .inner true) → ∀ {z : ℝ},
      z ∈ Icc lo up → z ≠ S.turnLevel true →
      (S.turnGerm.branch i).LeftOn {z} (S.turnGerm.branch (.outer true)) := fun hi _ hz hne => by
    simpa using S.outer_farther true hi hz hne
  have r₀ : S.turnGerm.IsRow lo ([] ++ ([.straight true, .outer true] ++ [])) := by
    refine S.isRow_of ⟨le_rfl, by linarith⟩ ?_ ?_
      (by simpa using hsR (Or.inl rfl) ⟨le_rfl, by linarith⟩ (ne_of_lt (by linarith)))
    · simp [-one_div]; constructor <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;>
        left <;> linarith
  have r₁ : S.turnGerm.IsRow S.below
      (([] ++ [.outer false]) ++ ([.inner false, .straight true] ++ [.outer true])) := by
    refine S.isRow_of ⟨by linarith, by linarith⟩ ?_ ?_ ?_
    · simp [-one_div]; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;>
        left <;> linarith
    · have hm : S.below ∈ Icc lo up := ⟨by linarith, by linarith⟩
      have hneF : S.below ≠ S.turnLevel false := ne_of_gt (by linarith)
      have hneT : S.below ≠ S.turnLevel true := ne_of_lt (by linarith)
      simp [-one_div]
      exact ⟨⟨hoL (by simp) hm hneF, S.opposite_leftOn rfl rfl hm, S.opposite_leftOn rfl rfl hm⟩,
        ⟨S.opposite_leftOn rfl rfl hm, S.opposite_leftOn rfl rfl hm⟩, hsR (by simp) hm hneT⟩
  have r₂ : S.turnGerm.IsRow S.above
      (([] ++ [.outer false]) ++ ([.straight false, .inner true] ++ [.outer true])) := by
    refine S.isRow_of ⟨by linarith, by linarith⟩ ?_ ?_ ?_
    · simp [-one_div]; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;>
        right <;> linarith
    · have hm : S.above ∈ Icc lo up := ⟨by linarith, by linarith⟩
      have hneF : S.above ≠ S.turnLevel false := ne_of_gt (by linarith)
      have hneT : S.above ≠ S.turnLevel true := ne_of_lt (by linarith)
      simp [-one_div]
      exact ⟨⟨hoL (by simp) hm hneF, S.opposite_leftOn rfl rfl hm, S.opposite_leftOn rfl rfl hm⟩,
        ⟨S.opposite_leftOn rfl rfl hm, S.opposite_leftOn rfl rfl hm⟩, hsR (by simp) hm hneT⟩
  have r₃ : S.turnGerm.IsRow up ([] ++ ([.outer false, .straight false] ++ [])) := by
    refine S.isRow_of ⟨by linarith, le_rfl⟩ ?_ ?_
      (by simpa using hoL (Or.inl rfl) ⟨by linarith, le_rfl⟩ (ne_of_gt (by linarith)))
    · simp [-one_div]; constructor <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;>
        right <;> linarith
  have h := Germ.hasSpanValue_coupon (G := S.turnGerm) (hθ := hθ) (W := W) (L := L) r₁ r₂
    l₅ (fun x hx => hW x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun _ _ hs hm => S.middle_ends hs hm) (c₀ := S.coupon) (fun r e t h => S.legs_out h)
    (fun q hq => S.plaque_mem q hq)
    (fun c q hq h => S.only c q hq ⟨by linarith [h.1], by linarith [h.2]⟩)
    (Mc := [(S.colour (false, false), true), (S.colour (false, true), true)])
    (Mc' := [(S.colour (true, false), true), (S.colour (true, true), true)]) g hg S.legs_map
    (by simp) (by simp [letter_straight, letter_inner]) (by simp [letter_straight, letter_inner])
    (fun i hi => by
      simp at hi
      rcases hi with rfl | rfl
      exacts [S.coupon_end (d := false) (Or.inr ⟨rfl, rfl⟩),
        S.coupon_end (d := true) (Or.inl ⟨rfl, rfl⟩)])
  exact S.exists_of_hasSpanValue (Germ.HasSpanValue.turnLeft (e := false) (f := false) h
    (S.letter_outer false) (S.letter_outer true) r₀ r₃
    (S.joins false _ _ (Or.inr ⟨rfl, rfl⟩) le_rfl (by linarith)
      ⟨l₀, l₂⟩
      (show S.turnLevel true ∉ Icc _ _ from fun h => by linarith [h.2]))
    (S.joins true _ _ (Or.inl ⟨rfl, rfl⟩) (by linarith) le_rfl
      ⟨l₃, l₄⟩
      (show S.turnLevel false ∉ Icc _ _ from fun h => by linarith [h.1]))
    (fun x hx => hW x ⟨hx.1, by linarith [hx.2]⟩) (fun x hx => hW x ⟨by linarith [hx.1], hx.2⟩)
    (fun c => S.plaque_notMem le_rfl (by linarith) (Or.inl le_rfl) c)
    (fun c => S.plaque_notMem (by linarith) le_rfl (Or.inr le_rfl) c)
    hL hlo h₁ h₂ hup (by linarith) (by linarith) (by linarith))

end Left

end CrossingBand

end FieldTheoryResults.Orbifold

end
