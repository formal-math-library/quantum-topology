/-
The slices of a picture made of the branches of the pairing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.StageRows
import Canon.Homfly.GraphBasis.Proofs.Pairing.Tilt
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.BranchSlices

/-!
# The slices of the picture of the pairing

A picture made of the branches of the tilted drawing, scaled into the cube, and of the two flat
coupons shows the word of the pairing: the lower coupon, four blocks of one slice for each hole
and the upper coupon.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.drawPoint`, `drawnBranch`, `drawnSquare`: the picture.
* `SkeinStructure.GraphBasis.Pairing.slabLevel`: the levels between the events of one kind.

## Main results

* `SkeinStructure.GraphBasis.Pairing.isWordPicture_linksWord`: the picture shows the word.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set
open DGGPR.Spanning (legPlace)
open Canon (TangleEnd CouponLabel)
open Canon.Skein (SpacePicture IsBranched IsSlice IsWordPicture Branch IsSlab flatCoupon)
open Canon.SlicedTangle (Slice)

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

universe u w

variable {C : Type u} {Coupon : List (TangleEnd C) → List (TangleEnd C) → Type w}
  {G n : ℕ} {c : ℝ}

/-- The point of the drawing at a point of space. -/
def drawPoint (G : ℕ) (c : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1 / tiltScale G, (p.2.1 + c * p.2.2) / tiltScale G, p.2.2 / tiltScale G]

/-- The lower coupon in the drawing, for `false`, or the upper one, as a flat coupon. -/
def drawnSquare (G : ℕ) (c : ℝ) (top : Bool) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  flatCoupon (drawPoint G c (-(3 / 4), if top then upperLevel G else -(8 / 5), 0))
    ((couponRight G + 3 / 4) / tiltScale G) ((1 / 10) / tiltScale G) q

/-- The lower coupon in the drawing. -/
theorem drawnSquare_false (q : ℝ × ℝ) :
    drawnSquare G c false q = drawPoint G c (lowerSquare G q) := by
  ext i
  fin_cases i <;> simp [drawnSquare, flatCoupon, drawPoint, lowerSquare] <;> ring

/-- The upper coupon in the drawing. -/
theorem drawnSquare_true (q : ℝ × ℝ) :
    drawnSquare G c true q = drawPoint G c (upperSquare G q) := by
  ext i
  fin_cases i <;> simp [drawnSquare, flatCoupon, drawPoint, upperSquare] <;> ring

variable (hc : IsSmallTilt G c) (row : List (TangleEnd C)) (l m : Fin G → C)

/-- A branch of the pairing in the drawing. -/
def drawnBranch (x : PairingBranch G row.length) : Branch C :=
  ⟨branchTip row l m x, x.lo hc / tiltScale G, x.hi / tiltScale G,
    fun y => drawPoint G c (x.path hc (tiltScale G * y))⟩

/-- The abscissa of a drawn branch. -/
theorem drawnBranch_point_zero (x : PairingBranch G row.length) (y : ℝ) :
    (drawnBranch hc row l m x).point y 0 = x.abscissa hc (tiltScale G * y) / tiltScale G := by
  simp [drawnBranch, drawPoint, PairingBranch.abscissa]

/-- A scaled height lies between the scaled bounds. -/
theorem scaled_mem {a b y : ℝ} (hy : y ∈ Icc (a / tiltScale G) (b / tiltScale G)) :
    tiltScale G * y ∈ Icc a b := by
  have hK := tiltScale_pos G
  obtain ⟨h0, h1⟩ := hy
  rw [div_le_iff₀ hK] at h0
  rw [le_div_iff₀ hK] at h1
  constructor <;> linarith

/-- Drawn branches keep the order of the branches. -/
theorem point_lt_of_isBefore {x z : PairingBranch G row.length} {y : ℝ}
    (h : IsBefore hc (tiltScale G * y) x z) :
    (drawnBranch hc row l m x).point y 0 < (drawnBranch hc row l m z).point y 0 := by
  rw [drawnBranch_point_zero, drawnBranch_point_zero]
  exact div_lt_div_of_pos_right h (tiltScale_pos G)

/-! ### Rows of all legs and holes -/

/-- The legs from the left. -/
def legBranches (G n : ℕ) : List (PairingBranch G n) := List.ofFn .leg

/-- The ends of the legs are the row. -/
theorem map_branchTip_legBranches :
    (legBranches G row.length).map (branchTip row l m) = row := by
  rw [legBranches, List.map_ofFn]
  exact List.ofFn_get row

/-- A leg reaches from one coupon to the other. -/
theorem lo_hi_leg (i : Fin n) {y : ℝ} (hy : y ∈ Icc (-(3 / 2)) (upperLevel G)) :
    y ∈ Icc ((PairingBranch.leg i : PairingBranch G n).lo hc)
      (PairingBranch.leg i : PairingBranch G n).hi := hy

/-- Rows at the holes in their order, after the legs, are in order. -/
theorem pairwise_legBranches_append {f : Fin G → List (PairingBranch G n)} {y : ℝ}
    (hy : y ∈ Icc (-(3 / 2)) (upperLevel G))
    (hgroup : ∀ j, ∀ x ∈ f j, x.group = n + j) (hspan : ∀ j, ∀ x ∈ f j, y ∈ Icc (x.lo hc) x.hi)
    (hsort : ∀ j, (f j).Pairwise (IsBefore hc y)) :
    (legBranches G n ++ (List.finRange G).flatMap f).Pairwise (IsBefore hc y) := by
  refine List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun i i' h => ?_, ?_, ?_⟩
  · exact abscissa_lt_of_group_lt hc (a := .leg i) (b := .leg i') h (lo_hi_leg hc i hy)
      (lo_hi_leg hc i' hy)
  · rw [List.pairwise_flatMap]
    refine ⟨fun j _ => hsort j, (List.pairwise_lt_finRange G).imp fun {i j} h a ha b hb => ?_⟩
    refine abscissa_lt_of_group_lt hc ?_ (hspan i a ha) (hspan j b hb)
    rw [hgroup i a ha, hgroup j b hb]
    exact Nat.add_lt_add_left h n
  · intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨j, -, hb⟩ := List.mem_flatMap.1 hb
    refine abscissa_lt_of_group_lt hc ?_ (lo_hi_leg hc i hy) (hspan j b hb)
    rw [hgroup j b hb]
    exact Nat.lt_add_right j.1 i.2

/-- A branch is a leg or is at a hole. -/
theorem group_cases (x : PairingBranch G n) :
    x ∈ legBranches G n ∨ ∃ j : Fin G, x.group = n + j := by
  cases x with
  | leg i => exact .inl (List.mem_ofFn.2 ⟨i, rfl⟩)
  | loop j e => exact .inr ⟨j, rfl⟩
  | hook j e => exact .inr ⟨j, rfl⟩

/-! ### The levels of a block -/

/-- The level below the event `k + 1` of the hole `t`, or above all of them. -/
def slabLevel (k t : ℕ) : ℝ :=
  if t = 0 then cutLevel G k
  else if h : t < G then
    (event hc (k + 1) ⟨t - 1, by omega⟩ + event hc (k + 1) ⟨t, h⟩) / 2
  else cutLevel G (k + 1)

/-- The last slab of a kind ends at the level after it. -/
theorem slabLevel_genus (k : ℕ) : slabLevel hc k G = cutLevel G (k + 1) := by
  rcases eq_or_ne G 0 with h | h
  · simp [slabLevel, cutLevel, h]
  · simp [slabLevel, h]

/-- A slab contains exactly the event of its hole. -/
theorem slabLevel_spec {k : ℕ} (hk : k < 4) (j : Fin G) :
    (cutLevel G k ≤ slabLevel hc k j ∧ slabLevel hc k j < event hc (k + 1) j) ∧
      (event hc (k + 1) j < slabLevel hc k (j + 1) ∧
        slabLevel hc k (j + 1) ≤ cutLevel G (k + 1)) ∧
      (∀ i < j, event hc (k + 1) i < slabLevel hc k j) ∧
      ∀ i, j < i → slabLevel hc k (j + 1) < event hc (k + 1) i := by
  have hmono := strictMono_event hc (k := k + 1) ⟨Nat.le_add_left 1 k, hk⟩
  have hlo := cutLevel_lt_event hc hk
  have hhi := event_lt_cutLevel hc hk
  refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold slabLevel
    split_ifs with h0 hG
    · exact ⟨le_rfl, hlo j⟩
    · have h := hmono
        (show (⟨(j : ℕ) - 1, by omega⟩ : Fin G) < j from Nat.sub_lt (by omega) one_pos)
      constructor <;> linarith [hlo j, hlo ⟨(j : ℕ) - 1, by omega⟩]
    · exact absurd j.2 hG
  · unfold slabLevel
    rw [if_neg (Nat.succ_ne_zero _)]
    simp only [Nat.add_sub_cancel, Fin.eta]
    split_ifs with hG
    · have h := hmono (show j < (⟨(j : ℕ) + 1, hG⟩ : Fin G) from Nat.lt_succ_self _)
      constructor <;> linarith [hhi j, hhi ⟨(j : ℕ) + 1, hG⟩]
    · exact ⟨hhi j, le_rfl⟩
  · unfold slabLevel
    rw [if_neg (show (j : ℕ) ≠ 0 from fun h => by omega), dif_pos j.2]
    have h1 : i ≤ ⟨(j : ℕ) - 1, by omega⟩ := Nat.le_sub_one_of_lt hi
    have h := hmono.monotone h1
    have h' := hmono (show (⟨(j : ℕ) - 1, by omega⟩ : Fin G) < j from Nat.sub_lt (by omega) one_pos)
    simp only [Fin.eta] at h ⊢
    linarith
  · unfold slabLevel
    rw [if_neg (Nat.succ_ne_zero _), dif_pos (show (j : ℕ) + 1 < G by omega)]
    simp only [Nat.add_sub_cancel, Fin.eta]
    have h1 : (⟨(j : ℕ) + 1, by omega⟩ : Fin G) ≤ i := hi
    linarith [hmono.monotone h1, hmono (show j < (⟨(j : ℕ) + 1, by omega⟩ : Fin G) from
      Nat.lt_succ_self _)]

/-- After its event a hole is in the next stage. -/
theorem isStage_succ {k : ℕ} (hk : k < 4) {i : Fin G} {y : ℝ}
    (hy : y ∈ Icc (cutLevel G k) (cutLevel G (k + 1))) (h : event hc (k + 1) i < y) :
    IsStage hc (k + 1) i y := by
  have h0 := (cutLevel_mem (G := G) k).1
  have h1 := (cutLevel_mem (G := G) (k + 1)).2
  have hY := four_le_upperLevel G
  refine ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, h, ?_⟩
  rcases Nat.lt_or_ge (k + 1) 4 with h4 | h4
  · exact hy.2.trans_lt (cutLevel_lt_event hc h4 i)
  · obtain rfl : k = 3 := by omega
    simp only [event]
    linarith [hy.2]

/-- Before its event a hole is in the stage of before. -/
theorem isStage_self {k : ℕ} (hk : k < 4) {i : Fin G} {y : ℝ}
    (hy : y ∈ Icc (cutLevel G k) (cutLevel G (k + 1))) (h : y < event hc (k + 1) i) :
    IsStage hc k i y := by
  have h0 := (cutLevel_mem (G := G) k).1
  have h1 := (cutLevel_mem (G := G) (k + 1)).2
  have hY := four_le_upperLevel G
  refine ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, lt_of_lt_of_le ?_ hy.1, h⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact event_zero_lt_cutLevel hc i
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hk0
    exact event_lt_cutLevel hc (by omega) i

/-- The row of the hole `i` in the slab of the event `k + 1` of the hole `j`, without its pair. -/
def slabRow (k : ℕ) (j i : Fin G) : List (PairingBranch G n) :=
  if i < j then stageRow (k + 1) i else if i = j then linkLeft k j ++ linkRight k j
  else stageRow k i

/-- The branches beside the pair of a slab are the rows of the other holes and its two sides. -/
theorem flatMap_slabRow (k : ℕ) (j : Fin G) :
    (List.finRange G).flatMap (slabRow (n := n) k j) =
      ((List.finRange G).take j).flatMap (stageRow (k + 1)) ++ linkLeft k j ++
        (linkRight k j ++ ((List.finRange G).drop (j + 1)).flatMap (stageRow k)) := by
  have hlen : (j : ℕ) < (List.finRange G).length := by simp
  conv_lhs => rw [← List.take_append_drop (j : ℕ) (List.finRange G),
    List.drop_eq_getElem_cons hlen]
  have hl : ∀ i ∈ (List.finRange G).take j, slabRow (n := n) k j i = stageRow (k + 1) i := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hi
    simp only [List.length_take] at hp
    rw [slabRow, if_pos]
    simp [Fin.lt_def]
    omega
  have hr : ∀ i ∈ (List.finRange G).drop (j + 1), slabRow (n := n) k j i = stageRow k i := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hi
    rw [slabRow, if_neg, if_neg] <;> simp [Fin.lt_def, Fin.ext_iff] <;> omega
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_congr hl, List.flatMap_congr hr]
  simp [slabRow, List.append_assoc]

/-- Over a slab the row of a hole and the pair are all its branches, in their order. -/
theorem slabRow_spec {k : ℕ} (hk : k < 4) (j i : Fin G) {y : ℝ}
    (hy : y ∈ Icc (slabLevel hc k j) (slabLevel hc k (j + 1))) :
    (∀ x ∈ slabRow (n := n) k j i, x.group = n + i ∧ y ∈ Icc (x.lo hc) x.hi) ∧
      (slabRow (n := n) k j i).Pairwise (IsBefore hc y) ∧
      ∀ x : PairingBranch G n, x.group = n + i → y ∈ Icc (x.lo hc) x.hi →
        x ∈ slabRow k j i ∨ x ∈ [(linkPair k j).1, (linkPair k j).2] := by
  obtain ⟨⟨ha, -⟩, ⟨-, hb⟩, hbefore, hafter⟩ := slabLevel_spec hc hk j
  have hy' : y ∈ Icc (cutLevel G k) (cutLevel G (k + 1)) := ⟨ha.trans hy.1, hy.2.trans hb⟩
  unfold slabRow
  split_ifs with h1 h2
  · have hs := isStage_succ hc hk hy' ((hbefore i h1).trans_le hy.1)
    exact ⟨fun x hx => ⟨group_of_mem_stageRow hx, spans_stageRow hc hk hs hx⟩,
      pairwise_stageRow hc hk hs, fun x hx hxy => .inl (mem_stageRow_of_mem hc hk hs hx hxy)⟩
  · subst h2
    obtain ⟨hsort, hspan, -⟩ := linkParts_spec (n := n) hc hk i hy'
    refine ⟨fun x hx => ⟨group_of_mem_linkMembers (k := k) ?_, hspan x hx⟩, hsort, fun x hx _ => ?_⟩
    · simp only [linkMembers, List.mem_append] at hx ⊢
      tauto
    · have : x ∈ linkMembers k i := by
        cases x with
        | leg p => exact absurd hx (by simp only [PairingBranch.group]; omega)
        | loop p e =>
          obtain rfl : p = i := Fin.ext (by simp only [PairingBranch.group] at hx; omega)
          exact (mem_linkMembers k p e).1
        | hook p e =>
          obtain rfl : p = i := Fin.ext (by simp only [PairingBranch.group] at hx; omega)
          exact (mem_linkMembers k p e).2
      simp only [linkMembers, List.mem_append] at this ⊢
      tauto
  · have h3 : j < i := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
    have hs := isStage_self hc hk hy' (hy.2.trans_lt (hafter i h3))
    exact ⟨fun x hx => ⟨group_of_mem_stageRow hx, spans_stageRow hc hk.le hs hx⟩,
      pairwise_stageRow hc hk.le hs, fun x hx hxy => .inl (mem_stageRow_of_mem hc hk.le hs hx hxy)⟩

/-- The slab of an event is in order. -/
theorem isSlab_event {k : ℕ} (hk : k < 4) (j : Fin G) :
    IsSlab (drawnBranch hc row l m)
      (legBranches G row.length ++ ((List.finRange G).take j).flatMap (stageRow (k + 1)) ++
        linkLeft k j)
      [(linkPair k j).1, (linkPair k j).2]
      (linkRight k j ++ ((List.finRange G).drop (j + 1)).flatMap (stageRow k))
      (slabLevel hc k j / tiltScale G) (slabLevel hc k (j + 1) / tiltScale G) := by
  obtain ⟨⟨ha, ha'⟩, ⟨hb', hb⟩, hbefore, hafter⟩ := slabLevel_spec hc hk j
  have hcut : ∀ y ∈ Icc (slabLevel hc k j) (slabLevel hc k (j + 1)),
      y ∈ Icc (cutLevel G k) (cutLevel G (k + 1)) ∧ y ∈ Icc (-(3 / 2)) (upperLevel G) := by
    intro y hy
    have h0 := (cutLevel_mem (G := G) k).1
    have h1 := (cutLevel_mem (G := G) (k + 1)).2
    have hY := four_le_upperLevel G
    exact ⟨⟨ha.trans hy.1, hy.2.trans hb⟩, by linarith [hy.1], by linarith [hy.2]⟩
  set L := legBranches G row.length ++ ((List.finRange G).take j).flatMap (stageRow (k + 1)) ++
    linkLeft k j
  set R := linkRight k j ++ ((List.finRange G).drop (j + 1)).flatMap (stageRow k)
  have hLR : L ++ R = legBranches G row.length ++ (List.finRange G).flatMap (slabRow k j) := by
    rw [flatMap_slabRow]
    simp [L, R, List.append_assoc]
  have hsort : ∀ y ∈ Icc (slabLevel hc k j) (slabLevel hc k (j + 1)),
      (L ++ R).Pairwise (IsBefore hc y) := fun y hy => by
    rw [hLR]
    exact pairwise_legBranches_append hc (hcut y hy).2
      (fun i x hx => ((slabRow_spec hc hk j i hy).1 x hx).1)
      (fun i x hx => ((slabRow_spec hc hk j i hy).1 x hx).2)
      fun i => (slabRow_spec hc hk j i hy).2.1
  have hspan : ∀ x ∈ L ++ R, ∀ y ∈ Icc (slabLevel hc k j) (slabLevel hc k (j + 1)),
      y ∈ Icc (x.lo hc) x.hi := fun x hx y hy => by
    rw [hLR, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact lo_hi_leg hc i (hcut y hy).2
    · obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
      exact ((slabRow_spec hc hk j i hy).1 x hx).2
  have hab : slabLevel hc k j ≤ slabLevel hc k (j + 1) := ha'.le.trans hb'.le
  have hK := tiltScale_pos G
  have hspan' : ∀ x ∈ L ++ R, (drawnBranch hc row l m x).lo ≤ slabLevel hc k j / tiltScale G ∧
      slabLevel hc k (j + 1) / tiltScale G ≤ (drawnBranch hc row l m x).hi := fun x hx =>
    ⟨div_le_div_of_nonneg_right (hspan x hx _ (left_mem_Icc.2 hab)).1 hK.le,
      div_le_div_of_nonneg_right (hspan x hx _ (right_mem_Icc.2 hab)).2 hK.le⟩
  have hmid : ∀ z ∈ [(linkPair (n := row.length) k j).1, (linkPair k j).2],
      z.group = row.length + j := fun z hz => group_of_mem_linkMembers (k := k) (by
    simp only [linkMembers, List.mem_append]; tauto)
  refine ⟨fun x hx => hspan' x (List.mem_append_left _ hx),
    fun x hx => hspan' x (List.mem_append_right _ hx), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.Pairwise.imp_of_mem (R := fun a b => ∀ y ∈ Icc (slabLevel hc k j)
      (slabLevel hc k (j + 1)), IsBefore hc y a b)
      (fun {a b} _ _ h y hy => point_lt_of_isBefore hc row l m (h _ (scaled_mem hy)))
      (List.pairwise_iff_getElem.2 fun p q hp hq hpq y hy =>
        List.pairwise_iff_getElem.1 (List.pairwise_append.1 (hsort y hy)).1 p q hp hq hpq)
  · exact List.Pairwise.imp_of_mem (R := fun a b => ∀ y ∈ Icc (slabLevel hc k j)
      (slabLevel hc k (j + 1)), IsBefore hc y a b)
      (fun {a b} _ _ h y hy => point_lt_of_isBefore hc row l m (h _ (scaled_mem hy)))
      (List.pairwise_iff_getElem.2 fun p q hp hq hpq y hy =>
        List.pairwise_iff_getElem.1 (List.pairwise_append.1 (hsort y hy)).2.1 p q hp hq hpq)
  · intro x hx z hz y hy hyz
    refine point_lt_of_isBefore hc row l m ?_
    have hy' := scaled_mem hy
    have hzy := scaled_mem (a := z.lo hc) (b := z.hi) hyz
    rw [List.mem_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      refine abscissa_lt_of_group_lt hc ?_ (lo_hi_leg hc i (hcut _ hy').2) hzy
      rw [hmid z hz]
      exact Nat.lt_add_right j.1 i.2
    · refine abscissa_lt_of_group_lt hc ?_ (hspan x (List.mem_append_left _ (by
        simp only [L, List.mem_append]; tauto)) _ hy') hzy
      obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hi
      rw [group_of_mem_stageRow hx, hmid z hz]
      simp only [List.length_take] at hp
      simp
      omega
    · exact (linkParts_spec hc hk j (hcut _ hy').1).2.2.1 x hx z hz hzy
  · intro z hz x hx y hy hyz
    refine point_lt_of_isBefore hc row l m ?_
    have hy' := scaled_mem hy
    have hzy := scaled_mem (a := z.lo hc) (b := z.hi) hyz
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact (linkParts_spec hc hk j (hcut _ hy').1).2.2.2 z hz x hx hzy
    · refine abscissa_lt_of_group_lt hc ?_ hzy (hspan x (List.mem_append_right _ (by
        simp only [R, List.mem_append]; tauto)) _ hy')
      obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hi
      rw [group_of_mem_stageRow hx, hmid z hz]
      simp
      omega
  · intro x hx z hz y hy
    exact point_lt_of_isBefore hc row l m
      ((List.pairwise_append.1 (hsort _ (scaled_mem hy))).2.2 x hx z hz)
  · intro x y hy hxy
    have hy' := scaled_mem hy
    have hxy' := scaled_mem (a := x.lo hc) (b := x.hi) hxy
    rcases group_cases x with hx | ⟨i, hx⟩
    · exact .inl (by simp only [L, List.mem_append]; tauto)
    · rcases (slabRow_spec hc hk j i hy').2.2 x hx hxy' with h | h
      · have : x ∈ L ++ R := by
          rw [hLR]
          exact List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, h⟩)
        rcases List.mem_append.1 this with h | h
        exacts [.inl h, .inr (.inr h)]
      · exact .inr (.inl h)

end SkeinStructure.GraphBasis.Pairing

end
