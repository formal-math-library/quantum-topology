/-
A coupon of a crossing in a band of a front picture.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.GermLeg
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.SlabStairs

/-!
# A crossing coupon in a band

In a band of heights a front picture shows the piece of a crossing: four legs run from a coupon
to beyond the band, each with monotone height or with one nondegenerate turn, and spectators pass
on both sides.  Where no leg turns the band has the value of the coupon on the block of its two
letters.

## Main definitions

* `FieldTheoryResults.Orbifold.CrossingBand`: such a band.

## Main results

* `FieldTheoryResults.Orbifold.CrossingBand.exists_hasSlabValue_plain`: its value where no leg turns.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.SurgeryHQFT (couponSlab)
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The times of the leg in the quadrant `k` (upper, right) between its coupon and the time `r`:
an upper leg leaves the coupon at time zero and a lower one arrives at time one. -/
def legSpan (k : Bool × Bool) (r : ℝ) : Set ℝ :=
  Icc (if k.1 then 0 else r) (if k.1 then r else 1)

/-- The coupon end of a leg. -/
theorem level_mem_legSpan (k : Bool × Bool) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    level (!k.1) ∈ legSpan k r := by
  obtain ⟨_ | _, d⟩ := k <;> simp [legSpan, level, hr.1, hr.2]

/-- The other end of a leg. -/
theorem self_mem_legSpan (k : Bool × Bool) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r ∈ legSpan k r := by
  obtain ⟨_ | _, d⟩ := k <;> simp [legSpan, hr.1, hr.2]

/-- A shorter stretch of a leg. -/
theorem legSpan_subset {k : Bool × Bool} {r r' : ℝ} (h : r ∈ legSpan k r') :
    legSpan k r ⊆ legSpan k r' := by
  obtain ⟨_ | _, d⟩ := k <;> simp only [legSpan, Bool.false_eq_true, if_false, if_true] at h ⊢
  exacts [Icc_subset_Icc h.1 le_rfl, Icc_subset_Icc le_rfl h.2]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V}

/-- **A crossing in a band**: four legs from a coupon to beyond the band, those of `bent` with one
turn, beyond which they are the farther ones on their side, and nothing else in the band but
spectators on the two sides. -/
structure CrossingBand (D : Diagram A B) (lo up : ℝ) (bent : Bool × Bool → Bool) where
  /-- The ribbons of the legs. -/
  ribbon : Bool × Bool → Fin D.graph.ribbons
  /-- The time to which each leg is followed. -/
  reach : Bool × Bool → ℝ
  /-- The time of the turn of a bent leg. -/
  turn : Bool × Bool → ℝ
  /-- A level under the coupon. -/
  below : ℝ
  /-- A level over the coupon. -/
  above : ℝ
  lo_lt_below : lo < below
  below_lt_above : below < above
  above_lt_up : above < up
  reach_mem : ∀ k, reach k ∈ Icc (0 : ℝ) 1
  start_mem : ∀ k, (D.strand (ribbon k) (level (!k.1))).2.2 ∈ Ioo below above
  reach_out : ∀ k, if k.1 == bent k then (D.strand (ribbon k) (reach k)).2.2 < lo
    else up < (D.strand (ribbon k) (reach k)).2.2
  straight : ∀ k, bent k = false → ∀ s ∈ legSpan k (reach k),
    0 < (deriv (D.strand (ribbon k)) s).2.2
  turn_mem : ∀ k, bent k = true → turn k ∈ legSpan k (reach k)
  turn_level : ∀ k, bent k = true → (D.strand (ribbon k) (turn k)).2.2 ∈
    if k.1 then Ioo above up else Ioo lo below
  rises : ∀ k, bent k = true → ∀ s ∈ legSpan k (turn k), s ≠ turn k →
    0 < (deriv (D.strand (ribbon k)) s).2.2
  falls : ∀ k, bent k = true → ∀ s ∈ legSpan k (reach k), s ∉ legSpan k (turn k) →
    (deriv (D.strand (ribbon k)) s).2.2 < 0
  turn_second : ∀ k, bent k = true →
    iteratedDeriv 2 (fun t => (D.strand (ribbon k) t).2.2) (turn k) ≠ 0
  across : ∀ k k', k.2 = false → k'.2 = true →
    ∀ s ∈ legSpan k (reach k), ∀ s' ∈ legSpan k' (reach k'),
      (D.strand (ribbon k) s).2.2 ∈ Icc lo up →
        (D.strand (ribbon k') s').2.2 = (D.strand (ribbon k) s).2.2 →
          (D.strand (ribbon k) s).2.1 < (D.strand (ribbon k') s').2.1
  farther : ∀ k, bent k = true → ∀ s ∈ legSpan k (reach k), s ∉ legSpan k (turn k) →
    ∀ k', k'.2 = k.2 → ∀ s' ∈ legSpan k' (if k' = k then turn k else reach k'),
      (D.strand (ribbon k) s).2.2 ∈ Icc lo up →
        (D.strand (ribbon k') s').2.2 = (D.strand (ribbon k) s).2.2 →
          outward k.2 * (D.strand (ribbon k') s').2.1 < outward k.2 * (D.strand (ribbon k) s).2.1
  /-- The spectators on the left. -/
  left : List (Branch D)
  /-- The spectators on the right. -/
  right : List (Branch D)
  through : ∀ β ∈ left ++ right, β.bottom < lo ∧ up < β.top
  ordered : (left ++ right).Pairwise (Branch.LeftOn (Icc lo up))
  covered : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc lo up →
    (∃ β ∈ left ++ right, β.ribbon = r ∧ s ∈ Icc β.start β.stop) ∨
      ∃ k, ribbon k = r ∧ s ∈ legSpan k (reach k)
  left_lt : ∀ β ∈ left, ∀ k, ∀ t ∈ Icc β.start β.stop, β.height t ∈ Icc lo up →
    ∀ s ∈ legSpan k (reach k), (D.strand (ribbon k) s).2.2 = β.height t →
      (D.strand β.ribbon t).2.1 < (D.strand (ribbon k) s).2.1
  lt_right : ∀ β ∈ right, ∀ k, ∀ t ∈ Icc β.start β.stop, β.height t ∈ Icc lo up →
    ∀ s ∈ legSpan k (reach k), (D.strand (ribbon k) s).2.2 = β.height t →
      (D.strand (ribbon k) s).2.1 < (D.strand β.ribbon t).2.1
  /-- The coupon. -/
  coupon : Fin D.graph.coupons
  legs_eq : ∀ t, D.graph.legs coupon t = [(ribbon (t, false), !t), (ribbon (t, true), !t)]
  dir_eq : ∀ k, D.graph.dir (ribbon k) = true
  plaque_mem : ∀ q ∈ unitSquare, (D.plaque coupon q).2.2 ∈ Ioo below above
  only : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc lo up → c = coupon

namespace CrossingBand

variable {D : Diagram A B} {lo up : ℝ} {bent : Bool × Bool → Bool}
  (S : CrossingBand D lo up bent)

/-- The colour of a leg. -/
def colour (k : Bool × Bool) : V :=
  D.colouring.ribbon (S.ribbon k)

/-- The word of the spectators on the left. -/
def leftWord : List (V × Bool) :=
  S.left.map Branch.letter

/-- The word of the spectators on the right. -/
def rightWord : List (V × Bool) :=
  S.right.map Branch.letter

/-- The band is an interval. -/
theorem lo_lt_up (S : CrossingBand D lo up bent) : lo < up :=
  S.lo_lt_below.trans (S.below_lt_above.trans S.above_lt_up)

/-- A leg ends apart from its coupon, outside the band. -/
theorem reach_notMem (k : Bool × Bool) : (D.strand (S.ribbon k) (S.reach k)).2.2 ∉ Icc lo up :=
  fun h => by
    have hr := S.reach_out k
    cases hb : k.1 == bent k <;> rw [hb] at hr
    · exact h.2.not_gt hr
    · exact h.1.not_gt hr

/-- The coupon ends are in the band. -/
theorem start_mem_Ioo (k : Bool × Bool) :
    (D.strand (S.ribbon k) (level (!k.1))).2.2 ∈ Ioo lo up :=
  ⟨S.lo_lt_below.trans (S.start_mem k).1, (S.start_mem k).2.trans S.above_lt_up⟩

/-- The time of the other end of a leg is not that of the coupon. -/
theorem reach_ne_level (k : Bool × Bool) : S.reach k ≠ level (!k.1) := fun e =>
  S.reach_notMem k (e ▸ Ioo_subset_Icc_self (S.start_mem_Ioo k))

/-- A leg with monotone height as a branch. -/
def straightBranch (k : Bool × Bool) (hk : bent k = false) : Branch D where
  ribbon := S.ribbon k
  start := if k.1 then 0 else S.reach k
  stop := if k.1 then S.reach k else 1
  start_lt_stop := by
    have h := S.reach_ne_level k
    obtain ⟨h₀, h₁⟩ := S.reach_mem k
    obtain ⟨_ | _, d⟩ := k <;> simp [level] at h ⊢
    exacts [lt_of_le_of_ne h₁ h, lt_of_le_of_ne h₀ (Ne.symm h)]
  subset := by
    obtain ⟨h₀, h₁⟩ := S.reach_mem k
    obtain ⟨_ | _, d⟩ := k <;> simp
    exacts [Icc_subset_Icc h₀ le_rfl, Icc_subset_Icc le_rfl h₁]
  up := true
  height_deriv s hs := by
    simpa [outward] using S.straight k hk s (Ioo_subset_Icc_self hs)

theorem straightBranch_letter (k : Bool × Bool) (hk : bent k = false) :
    (S.straightBranch k hk).letter = (S.colour k, true) := by
  simp [straightBranch, Branch.letter, Branch.sign, S.dir_eq, colour]

/-- A spectator on the left is left of a part of a leg. -/
theorem leftOn_branch {β β' : Branch D} (hβ : β ∈ S.left) {k : Bool × Bool}
    (hr : β'.ribbon = S.ribbon k) (hs : Icc β'.start β'.stop ⊆ legSpan k (S.reach k)) :
    β.LeftOn (Icc lo up) β' := fun t ht t' ht' hm e => by
  simp only [Branch.height, hr] at e ⊢
  exact S.left_lt β hβ k t ht hm t' (hs ht') e

/-- A part of a leg is left of a spectator on the right. -/
theorem branch_leftOn {β β' : Branch D} (hβ : β ∈ S.right) {k : Bool × Bool}
    (hr : β'.ribbon = S.ribbon k) (hs : Icc β'.start β'.stop ⊆ legSpan k (S.reach k)) :
    β'.LeftOn (Icc lo up) β := fun t' ht' t ht hm e => by
  simp only [Branch.height, hr] at hm e ⊢
  refine S.lt_right β hβ k t ht ?_ t' (hs ht') e.symm
  show (D.strand β.ribbon t).2.2 ∈ _
  rw [e]
  exact hm

/-- Parts of a left and of a right leg are in this order in the band. -/
theorem leftOn_opposite {β β' : Branch D} {k k' : Bool × Bool} (hk : k.2 = false)
    (hk' : k'.2 = true) (hr : β.ribbon = S.ribbon k)
    (hs : Icc β.start β.stop ⊆ legSpan k (S.reach k)) (hr' : β'.ribbon = S.ribbon k')
    (hs' : Icc β'.start β'.stop ⊆ legSpan k' (S.reach k')) {z : ℝ} (hz : z ∈ Icc lo up) :
    β.LeftOn {z} β' := fun t ht t' ht' hm e => by
  simp only [Branch.height, hr, hr', mem_singleton_iff] at hm e ⊢
  exact S.across k k' hk hk' t (hs ht) t' (hs' ht') (hm.symm ▸ hz) e

/-- The legs of the coupon, as the slab of a coupon wants them. -/
theorem legs_out {r : Fin D.graph.ribbons} {e t : Bool} (h : (r, e) ∈ D.graph.legs S.coupon t) :
    e = !t ∧ D.graph.dir r = true := by
  rw [S.legs_eq] at h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, S.dir_eq _⟩

theorem legs_map (t : Bool) :
    (D.graph.legs S.coupon t).map (fun p => (D.colouring.ribbon p.1, true)) =
      if t then [(S.colour (true, false), true), (S.colour (true, true), true)]
      else [(S.colour (false, false), true), (S.colour (false, true), true)] := by
  rw [S.legs_eq]
  cases t <;> rfl

/-! ### Without a turn -/

section Plain

variable (S : CrossingBand D lo up fun _ => false)

/-- The germ of a crossing without a turn. -/
def plainGerm : Germ D lo up (Bool × Bool) where
  branch k := S.straightBranch k rfl
  left := S.left
  right := S.right
  covered r s hs hz := by
    rcases S.covered r s hs hz with ⟨β, hβ, hr⟩ | ⟨k, hr, hk⟩
    · exact ⟨β, Or.inl hβ, hr⟩
    · exact ⟨S.straightBranch k rfl, Or.inr ⟨k, rfl⟩, hr, hk⟩
  through := S.through
  ordered := S.ordered
  left_lt _ hβ _ := S.leftOn_branch hβ rfl subset_rfl
  lt_right _ hβ _ := S.branch_leftOn hβ rfl subset_rfl

/-- A leg without a turn leaves the band on its side, and the coupon end is its other one. -/
theorem plain_extent (k : Bool × Bool) : if k.1 then
      (S.plainGerm.branch k).bottom = (D.strand (S.ribbon k) (level false)).2.2 ∧
        up < (S.plainGerm.branch k).top
    else (S.plainGerm.branch k).bottom < lo ∧
      (S.plainGerm.branch k).top = (D.strand (S.ribbon k) (level true)).2.2 := by
  have h := S.reach_out k
  obtain ⟨_ | _, d⟩ := k <;>
    simp [plainGerm, straightBranch, Branch.bottom, Branch.top, Branch.height, level] at h ⊢ <;>
    exact h

/-- The rows of a crossing without a turn at the two edges of the band. -/
theorem plain_isRow (t : Bool) :
    S.plainGerm.IsRow (if t then up else lo) ([] ++ ([(t, false), (t, true)] ++ [])) := by
  refine ⟨by cases t <;> simp [S.lo_lt_up.le], fun k hk => Branch.crosses_of_mem _ ?_,
    fun k hk hm => ?_, ?_⟩
  · have he := S.plain_extent k
    obtain ⟨h₀, h₁⟩ := S.start_mem_Ioo k
    have := S.lo_lt_up
    obtain ⟨t', d⟩ := k
    cases t <;> cases t' <;> cases d <;> simp [level] at hk he h₀ h₁ ⊢ <;>
      constructor <;> linarith [he.1, he.2]
  · have he := S.plain_extent k
    obtain ⟨h₀, h₁⟩ := S.start_mem_Ioo k
    obtain ⟨t', d⟩ := k
    cases t <;> cases t' <;> cases d <;> simp [level] at hk he h₀ h₁ hm <;>
      linarith [he.1, he.2, hm.1, hm.2]
  · simp only [List.nil_append, List.append_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true, false_imp_iff,
      implies_true]
    exact S.leftOn_opposite (k := (t, false)) (k' := (t, true)) rfl rfl rfl subset_rfl rfl
      subset_rfl (by cases t <;> simp [S.lo_lt_up.le])

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}

/-- **A crossing without a turn is the coupon on the block of its two letters.** -/
theorem exists_hasSlabValue_plain (hW : ∀ x ∈ Icc lo up, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (g : S.colour (false, false) ⊗ S.colour (false, true) ⟶
      S.colour (true, false) ⊗ S.colour (true, true))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon S.coupon)) :
    ∃ P Q : D.Row, P.height = lo ∧ Q.height = up ∧
      ∃ (e : P.word = S.leftWord ++
          ([(S.colour (false, false), true), (S.colour (false, true), true)] ++ S.rightWord))
        (e' : S.leftWord ++
          ([(S.colour (true, false), true), (S.colour (true, true), true)] ++ S.rightWord) =
            Q.word),
        HasSlabValue hθ D W L P Q ((castIso signedObj e).hom ≫
          blockOp signedObj S.leftWord (pairOp signedObj (x := (S.colour (false, false), true))
            (y := (S.colour (false, true), true)) (x' := (S.colour (true, false), true))
            (y' := (S.colour (true, true), true)) g) S.rightWord ≫
            (castIso signedObj e').hom) := by
  have hletter : ∀ k, S.plainGerm.letter k = (S.colour k, true) := fun k =>
    S.straightBranch_letter k rfl
  have h := Germ.hasSpanValue_coupon (G := S.plainGerm) (hθ := hθ) (W := W) (L := L)
    (l := []) (r := []) (S.plain_isRow false) (S.plain_isRow true) S.lo_lt_up hW ?_
    (c₀ := S.coupon) (fun r e t h => S.legs_out h) ?_ (fun c q hq h => S.only c q hq h)
    (Mc := [(S.colour (false, false), true), (S.colour (false, true), true)])
    (Mc' := [(S.colour (true, false), true), (S.colour (true, true), true)]) g hg S.legs_map
    (by simp) (by simp [hletter]) (by simp [hletter]) ?_
  · obtain ⟨hP, hQ, he, he', h⟩ := h
    have eP : hP.isRowOf.row.word = S.leftWord ++
        ([(S.colour (false, false), true), (S.colour (false, true), true)] ++ S.rightWord) :=
      hP.row_word.trans
        (by simp [hletter]; rfl)
    have eQ : S.leftWord ++
        ([(S.colour (true, false), true), (S.colour (true, true), true)] ++ S.rightWord) =
          hQ.isRowOf.row.word :=
      (hQ.row_word.trans
        (by simp [hletter]; rfl)).symm
    refine ⟨hP.isRowOf.row, hQ.isRowOf.row, rfl, rfl, eP, eQ, ?_⟩
    refine (?_ : _ = (castIso signedObj eP).hom ≫
      blockOp signedObj S.leftWord (pairOp signedObj (x := (S.colour (false, false), true))
        (y := (S.colour (false, true), true)) (x' := (S.colour (true, false), true))
        (y' := (S.colour (true, true), true)) g) S.rightWord ≫
        (castIso signedObj eQ).hom) ▸ h
    erw [couponSlab_eq_blockOp]
    exact castIso_blockOp_congr signedObj _ (List.append_nil _) (List.nil_append _) _
      (by simp only [List.append_nil, List.nil_append]; exact eQ) _ _
  · exact fun k s hs _ => (S.straight k rfl s (hs.elim
      (fun e => e ▸ left_mem_Icc.2 (S.straightBranch k rfl).start_lt_stop.le)
      fun e => e ▸ right_mem_Icc.2 (S.straightBranch k rfl).start_lt_stop.le)).ne'
  · exact fun q hq =>
      ⟨S.lo_lt_below.trans (S.plaque_mem q hq).1, (S.plaque_mem q hq).2.trans S.above_lt_up⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    obtain ⟨r, rfl⟩ : ∃ r, k = (false, r) := by rcases hk with rfl | rfl <;> exact ⟨_, rfl⟩
    refine ⟨?_, rfl, Ioo_subset_Icc_self (S.start_mem_Ioo (false, r))⟩
    show (S.ribbon (false, r), true) ∈ _
    rw [S.legs_eq]
    cases r <;> simp

end Plain

end CrossingBand

end FieldTheoryResults.Orbifold

end
