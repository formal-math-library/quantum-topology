/-
Blocks of staples given by a pattern of depths and layers.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Layout.Shadow

/-!
# Blocks of staples from a pattern

A pattern gives each of the ten arcs of a block its two ends, a depth and a layer, so that an arc
has an end between those of another one only if it is deeper and in another layer, or if it is the
shallower one. Its staples are the arcs of a block, and two of their shadows come near each other
only where the course of the shallower passes an upright part of the deeper.

## Main definitions

* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern`: the patterns, with their arcs
  `BlockPattern.arcs`;
* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern.IsPlanarOn`: among some of the arcs no end
  is between those of a shallower one;
* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern.turn`: some arcs run backwards.

## Main results

* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern.exists_meet`: where two shadows come
  near each other;
* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern.IsPlanarOn.groundPoint_ribbonTube_inj`:
  the ribbons of planar arcs have disjoint shadows.
-/

open Set
open Canon.CraneYetter
open Canon (groundPoint)

noncomputable section

namespace Geometry.SimplicialComplex.ShadowPicture

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An end of the arc `j` is between the ends of the arc `i`. -/
abbrev IsEndBetween (endAt : Fin 10 → Bool → Fin 5 × Fin 4) (i j : Fin 10) (e : Bool) : Prop :=
  min (slotRank (endAt i false)) (slotRank (endAt i true)) < slotRank (endAt j e) ∧
    slotRank (endAt j e) < max (slotRank (endAt i false)) (slotRank (endAt i true))

/-- A pattern for the ten arcs of a block: their ends, the ranks of their depths and their
layers. -/
structure BlockPattern where
  /-- The finger and the strand of an end, the first at `false`. -/
  endAt : Fin 10 → Bool → Fin 5 × Fin 4
  /-- The rank of the depth of an arc. -/
  rank : Fin 10 → ℕ
  /-- The layer of an arc. -/
  layer : Fin 10 → ℤ
  bijective_endAt : Function.Bijective fun p : Fin 10 × Bool => endAt p.1 p.2
  finger_ne : ∀ j, (endAt j false).1 ≠ (endAt j true).1
  rank_le : ∀ j, rank j ≤ 9
  abs_layer_le : ∀ j, |layer j| ≤ 2
  apart : ∀ i j e, i ≠ j → rank i ≤ rank j → IsEndBetween endAt i j e →
    rank i < rank j ∧ layer i ≠ layer j

namespace BlockPattern

variable (P : BlockPattern)

/-- No end of an arc of `J` is between those of another arc of `J` that is not deeper. -/
def IsPlanarOn (J : Set (Fin 10)) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, ∀ e, i ≠ j → P.rank i ≤ P.rank j → ¬IsEndBetween P.endAt i j e

theorem slotRank_min_max_xor (P : BlockPattern) (i : Fin 10) (b : Bool) :
    min (slotRank (P.endAt i (xor false b))) (slotRank (P.endAt i (xor true b))) =
        min (slotRank (P.endAt i false)) (slotRank (P.endAt i true)) ∧
      max (slotRank (P.endAt i (xor false b))) (slotRank (P.endAt i (xor true b))) =
        max (slotRank (P.endAt i false)) (slotRank (P.endAt i true)) := by
  cases b <;> simp [min_comm, max_comm]

/-- The pattern with the arcs at which `b` holds run backwards. -/
def turn (b : Fin 10 → Bool) : BlockPattern where
  endAt j e := P.endAt j (xor e (b j))
  rank := P.rank
  layer := P.layer
  bijective_endAt := P.bijective_endAt.comp
    (f := fun p : Fin 10 × Bool => (p.1, xor p.2 (b p.1)))
    (Function.Involutive.bijective fun p => by simp)
  finger_ne j := by
    cases b j
    · exact P.finger_ne j
    · exact (P.finger_ne j).symm
  rank_le := P.rank_le
  abs_layer_le := P.abs_layer_le
  apart i j e hij h hb := P.apart i j _ hij h (by
    obtain ⟨h1, h2⟩ := P.slotRank_min_max_xor i (b i)
    simpa only [IsEndBetween, h1, h2] using hb)

theorem turn_isEndBetween_iff (b : Fin 10 → Bool) (i j : Fin 10) (e : Bool) :
    IsEndBetween (P.turn b).endAt i j e ↔ IsEndBetween P.endAt i j (xor e (b j)) := by
  obtain ⟨h1, h2⟩ := P.slotRank_min_max_xor i (b i)
  simp only [IsEndBetween, turn, h1, h2]

theorem IsPlanarOn.turn {P : BlockPattern} {J : Set (Fin 10)} (h : P.IsPlanarOn J)
    (b : Fin 10 → Bool) : (P.turn b).IsPlanarOn J := fun i hi j hj e hij hr hb =>
  h i hi j hj _ hij hr ((P.turn_isEndBetween_iff b i j e).1 hb)

/-- Whether an arc runs to the right. -/
def right (j : Fin 10) : Bool :=
  decide (slotRank (P.endAt j false) < slotRank (P.endAt j true))

theorem slotRank_end_ne {i j : Fin 10} (h : i ≠ j) (e e' : Bool) :
    slotRank (P.endAt i e) ≠ slotRank (P.endAt j e') := fun heq => h <| by
  have hs : Function.Injective slotRank := by decide
  exact congrArg Prod.fst (P.bijective_endAt.1 (a₁ := (i, e)) (a₂ := (j, e')) (hs heq))

theorem two_le_width (j : Fin 10) :
    2 ≤ sideSign (P.right j) * (slotPlace (P.endAt j true) - slotPlace (P.endAt j false)) := by
  have hlt : ∀ p q : Fin 5 × Fin 4, (p.1 : ℕ) < q.1 → slotPlace p + 2 ≤ slotPlace q := by
    intro p q h
    have : ((p.1 : ℕ) : ℝ) + 1 ≤ (q.1 : ℕ) := by exact_mod_cast h
    have a := abs_le.1 (abs_strandPlace_le p.2).1
    have b := abs_le.1 (abs_strandPlace_le q.2).1
    simp only [slotPlace]
    linarith
  have hr : ∀ p q : Fin 5 × Fin 4, (p.1 : ℕ) < q.1 → slotRank p < slotRank q := fun p q h => by
    have := p.2.isLt
    simp only [slotRank]
    omega
  rcases (Fin.val_ne_of_ne (P.finger_ne j)).lt_or_gt with h | h
  · have := hlt _ _ h
    simp only [right, decide_eq_true (hr _ _ h), sideSign, cond_true]
    linarith
  · have := hlt _ _ h
    simp only [right, decide_eq_false (hr _ _ h).le.not_gt, sideSign, cond_false]
    linarith

/-- The staple of an arc. -/
def staple (j : Fin 10) : Staple where
  start := slotPlace (P.endAt j false)
  right := P.right j
  width := sideSign (P.right j) * (slotPlace (P.endAt j true) - slotPlace (P.endAt j false))
  depth := 3 + 3 * P.rank j
  first := (strandPlace (P.endAt j false).2).2
  last := (strandPlace (P.endAt j true).2).2
  layer := P.layer j
  two_le_width := P.two_le_width j
  three_le_depth := by simp

theorem staple_start (j : Fin 10) : (P.staple j).start = slotPlace (P.endAt j false) := rfl

theorem staple_finish (j : Fin 10) : (P.staple j).finish = slotPlace (P.endAt j true) := by
  simp [Staple.finish, staple]
  cases P.right j <;> simp [sideSign]

theorem staple_depth_add {i j : Fin 10} (h : P.rank i < P.rank j) :
    (P.staple i).depth + 3 ≤ (P.staple j).depth := by
  have : (P.rank i : ℝ) + 1 ≤ P.rank j := by exact_mod_cast h
  simp only [staple]
  linarith

theorem posX_eq_slotPlace (j : Fin 10) {t : ℝ}
    (h : t ≤ (P.staple j).depth ∨ (P.staple j).depth + (P.staple j).width + 1 / 2 ≤ t) :
    ∃ e, (P.staple j).posX t = slotPlace (P.endAt j e) := by
  rcases h with h | h
  · exact ⟨false, by rw [Staple.posX_of_le _ h, P.staple_start]⟩
  · exact ⟨true, by rw [Staple.posX_of_ge _ h, P.staple_finish]⟩

theorem posX_mem_uIcc (j : Fin 10) (t : ℝ) :
    (P.staple j).posX t ∈ uIcc (slotPlace (P.endAt j false)) (slotPlace (P.endAt j true)) := by
  simpa only [P.staple_start, P.staple_finish] using (P.staple j).posX_mem t

/-- The times at which the shallower arc `i` is on its course and the deeper arc `j` on its upright
part at the end `e`. -/
structure Meet (i j : Fin 10) (e : Bool) (t t' : ℝ) : Prop where
  ne : i ≠ j
  rank_lt : P.rank i < P.rank j
  between : IsEndBetween P.endAt i j e
  layer_ne : P.layer i ≠ P.layer j
  course : t ∈ Ioo (P.staple i).depth ((P.staple i).depth + (P.staple i).width + 1 / 2)
  upright : if e then
      (P.staple j).depth + (P.staple j).width + 1 / 2 < t' ∧ t' ≤ (P.staple j).length - 1 / 2
    else 1 / 2 ≤ t' ∧ t' < (P.staple j).depth

/-- Two shadows come within the width of a ribbon of each other only where they meet. -/
theorem exists_meet {i j : Fin 10} (hij : i ≠ j) (h : P.rank i ≤ P.rank j) {t t' : ℝ}
    (hX : |(P.staple i).posX t - (P.staple j).posX t'| ≤ 12 / 1000)
    (hY : |(P.staple i).posY t - (P.staple j).posY t'| ≤ 12 / 1000) :
    ∃ e, P.Meet i j e t t' := by
  have hmi := P.posX_mem_uIcc i t
  have hmj := P.posX_mem_uIcc j t'
  obtain ⟨x1, x2⟩ := abs_le.1 hX
  rcases h.eq_or_lt with heq | hlt
  · exfalso
    have a := fun e hb => (P.apart i j e hij h hb).1.ne heq
    have b := fun e hb => (P.apart j i e hij.symm heq.ge hb).1.ne heq.symm
    have a0 := a false; have a1 := a true; have b0 := b false; have b1 := b true
    have n00 := P.slotRank_end_ne hij false false; have n01 := P.slotRank_end_ne hij false true
    have n10 := P.slotRank_end_ne hij true false; have n11 := P.slotRank_end_ne hij true true
    simp only [IsEndBetween, imp_false, not_and_or, not_lt] at a0 a1 b0 b1
    rw [mem_uIcc] at hmi hmj
    rcases (show max (slotRank (P.endAt i false)) (slotRank (P.endAt i true)) <
          min (slotRank (P.endAt j false)) (slotRank (P.endAt j true)) ∨
        max (slotRank (P.endAt j false)) (slotRank (P.endAt j true)) <
          min (slotRank (P.endAt i false)) (slotRank (P.endAt i true)) by omega) with c | c <;>
      simp only [max_lt_iff, lt_min_iff] at c <;>
      (have := slotPlace_add_le c.1.1; have := slotPlace_add_le c.1.2
       have := slotPlace_add_le c.2.1; have := slotPlace_add_le c.2.2
       rcases hmi with hmi | hmi <;> rcases hmj with hmj | hmj <;> linarith)
  set S := P.staple i
  set T := P.staple j
  have hd : S.depth + 3 ≤ T.depth := P.staple_depth_add hlt
  obtain ⟨y1, y2⟩ := abs_le.1 hY
  have wS := S.two_le_width
  have wT := T.two_le_width
  have hl := turnLoss_mem
  have low := S.posY_ge t
  have hT : t' < T.depth ∨ T.depth + T.width + 1 / 2 < t' := by
    by_contra! c
    linarith [(T.posY_mem_band c.1 c.2).2]
  obtain ⟨e, he⟩ := P.posX_eq_slotPlace j (t := t') (hT.imp le_of_lt le_of_lt)
  rw [he] at hX x1 x2
  have hS : t ∈ Ioo S.depth (S.depth + S.width + 1 / 2) := by
    by_contra c
    obtain ⟨e', he'⟩ := P.posX_eq_slotPlace i (t := t) <| by
      rcases not_and_or.1 c with c | c
      exacts [.inl (le_of_not_gt c), .inr (le_of_not_gt c)]
    rw [he'] at hX
    linarith [abs_slotPlace_sub (P.slotRank_end_ne hij e' e)]
  have hb : IsEndBetween P.endAt i j e := by
    rw [mem_uIcc] at hmi
    constructor
    · by_contra! c
      obtain ⟨c1, c2⟩ := le_min_iff.1 c
      have a := slotPlace_add_le (c1.lt_of_ne (P.slotRank_end_ne hij.symm e false))
      have b := slotPlace_add_le (c2.lt_of_ne (P.slotRank_end_ne hij.symm e true))
      rcases hmi with hm | hm <;> linarith
    · by_contra! c
      obtain ⟨c1, c2⟩ := max_le_iff.1 c
      have a := slotPlace_add_le (c1.lt_of_ne (P.slotRank_end_ne hij false e))
      have b := slotPlace_add_le (c2.lt_of_ne (P.slotRank_end_ne hij true e))
      rcases hmi with hm | hm <;> linarith
  refine ⟨e, hij, hlt, hb, (P.apart i j e hij h hb).2, hS, ?_⟩
  have high := (S.posY_mem_band hS.1.le hS.2.le).2
  have hdepth := S.three_le_depth
  have hne : slotPlace (P.endAt j false) ≠ slotPlace (P.endAt j true) := fun h0 => by
    have := P.two_le_width j
    rw [h0, sub_self, mul_zero] at this
    linarith
  rcases hT with hT | hT
  · have e1 := T.posX_of_le hT.le
    have e2 := T.posY_of_le hT.le
    cases e
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨by linarith, hT⟩
    · rw [he] at e1
      exact absurd e1.symm hne
  · have e1 := T.posX_of_ge hT.le
    have e2 := T.posY_of_ge hT.le
    cases e
    · rw [he, P.staple_finish] at e1
      exact absurd e1 hne
    · simp only [if_true]
      exact ⟨hT, by linarith⟩

/-- Where two arcs meet they are in their layers. -/
theorem Meet.posZ_eq {P : BlockPattern} {i j : Fin 10} {e : Bool} {t t' : ℝ}
    (h : P.Meet i j e t t') :
    (P.staple i).posZ t = P.layer i ∧ (P.staple j).posZ t' = P.layer j := by
  set S := P.staple i
  set T := P.staple j
  obtain ⟨hl, -⟩ := turnLoss_mem
  have hS : S.length = 2 * S.depth + S.width + 2 * turnLoss := rfl
  have hT : T.length = 2 * T.depth + T.width + 2 * turnLoss := rfl
  have := S.three_le_depth
  have := T.three_le_depth
  have := T.two_le_width
  obtain ⟨a, b⟩ := h.course
  have u := h.upright
  refine ⟨S.posZ_middle (by linarith) (by linarith), ?_⟩
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at u <;>
    exact T.posZ_middle (by linarith [u.1, u.2]) (by linarith [u.1, u.2])

/-- Where the ribbons of two arcs have one shadow the arcs meet. -/
theorem exists_meet_of_ribbon {i j : Fin 10} (hij : i ≠ j) (h : P.rank i ≤ P.rank j)
    {p p' : ℝ × ℂ} (hp : ‖p.2‖ ≤ 3 / 2) (hp' : ‖p'.2‖ ≤ 3 / 2)
    (e0 : (P.staple i).ribbon p 0 = (P.staple j).ribbon p' 0)
    (e1 : (P.staple i).ribbon p 1 = (P.staple j).ribbon p' 1) :
    ∃ e, P.Meet i j e p.1 p'.1 := by
  have bd : ∀ {a n : ℝ}, |a| ≤ 3 / 500 → |n| ≤ 1 → |a * n| ≤ 3 / 500 := fun {a n} ha hn => by
    rw [abs_mul]; exact (mul_le_mul ha hn (abs_nonneg n) (by norm_num)).trans (by norm_num)
  simp [Staple.ribbon] at e0 e1
  obtain ⟨a0, a1⟩ := abs_le.1 (bd (Staple.abs_tubeRadius_mul hp) ((P.staple i).norm_abs_le p.1).1)
  obtain ⟨b0, b1⟩ := abs_le.1 (bd (Staple.abs_tubeRadius_mul hp) ((P.staple i).norm_abs_le p.1).2)
  obtain ⟨c0, c1⟩ :=
    abs_le.1 (bd (Staple.abs_tubeRadius_mul hp') ((P.staple j).norm_abs_le p'.1).1)
  obtain ⟨d0, d1⟩ :=
    abs_le.1 (bd (Staple.abs_tubeRadius_mul hp') ((P.staple j).norm_abs_le p'.1).2)
  exact P.exists_meet hij h (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)

/-- The ribbons of two arcs are disjoint. -/
theorem ribbon_ne {i j : Fin 10} (hij : i ≠ j) {p p' : ℝ × ℂ} (hp : ‖p.2‖ ≤ 3 / 2)
    (hp' : ‖p'.2‖ ≤ 3 / 2) : (P.staple i).ribbon p ≠ (P.staple j).ribbon p' := by
  wlog hle : P.rank i ≤ P.rank j generalizing i j p p'
  · exact (this hij.symm hp' hp (le_of_not_ge hle)).symm
  intro e
  obtain ⟨b, hc⟩ :=
    P.exists_meet_of_ribbon hij hle hp hp' (by rw [e]) (by rw [e])
  have e2 := congrArg (fun q : E => q 2) e
  simp [Staple.ribbon] at e2
  rw [hc.posZ_eq.1, hc.posZ_eq.2] at e2
  have i1 := abs_le.1 ((Complex.abs_im_le_norm p.2).trans hp)
  have i2 := abs_le.1 ((Complex.abs_im_le_norm p'.2).trans hp')
  simp only [tubeRadius] at e2
  rcases hc.layer_ne.lt_or_gt with hl | hl
  · have : (P.layer i : ℝ) + 1 ≤ P.layer j := by exact_mod_cast hl
    linarith
  · have : (P.layer j : ℝ) + 1 ≤ P.layer i := by exact_mod_cast hl
    linarith

/-- The arcs of a pattern. -/
def arcs : BlockArcs where
  arc j := (P.staple j).curve
  endAt := P.endAt
  bijective_endAt := P.bijective_endAt
  contDiff_arc j := (P.staple j).contDiff_curve
  shadow_regular j := (P.staple j).shadow_regular
  arc_before j s hs := by
    have := (P.staple j).three_le_depth
    have ht := (P.staple j).time_of_nonpos hs
    simp only [Staple.curve, Staple.point, ht, Staple.posX_of_le _ (show s ≤ _ by linarith),
      Staple.posY_of_le _ (show s ≤ _ by linarith), Staple.posZ_of_nonpos _ hs]
    simp [staple, slotPlace]
  arc_after j s hs := by
    obtain ⟨hl, -⟩ := turnLoss_mem
    have hd := (P.staple j).three_le_depth
    have ht := (P.staple j).time_of_one_le hs
    have hL : (P.staple j).length =
        2 * (P.staple j).depth + (P.staple j).width + 2 * turnLoss := rfl
    have h1 : (P.staple j).depth + (P.staple j).width + 1 / 2 ≤
        (P.staple j).length + (s - 1) := by linarith
    simp only [Staple.curve, Staple.point, ht, Staple.posX_of_ge _ h1, Staple.posY_of_ge _ h1,
      Staple.posZ_of_length_le _ (show _ ≤ (P.staple j).length + (s - 1) by linarith),
      P.staple_finish]
    simp [staple, slotPlace]
  arc_mem j s hs := by
    obtain ⟨t0, t1⟩ := (P.staple j).time_mem hs
    simp only [Staple.curve, Staple.point, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    set t := (P.staple j).time s
    refine ⟨?_, ?_, ?_⟩
    · have hp : ∀ q, slotPlace q ∈ Icc (-5 : ℝ) 69 := fun q => by
        obtain ⟨a, b⟩ := abs_le.1 (abs_strandPlace_le q.2).1
        have c : ((q.1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ q.1.isLt
        have d : (0 : ℝ) ≤ ((q.1 : ℕ) : ℝ) := Nat.cast_nonneg _
        constructor <;> simp only [slotPlace] <;> linarith
      exact uIcc_subset_Icc (hp _) (hp _) (P.posX_mem_uIcc j t)
    · have hd : (P.staple j).depth ≤ 30 := by
        have : (P.rank j : ℝ) ≤ 9 := by exact_mod_cast P.rank_le j
        simp only [staple]
        linarith
      have hd3 := (P.staple j).three_le_depth
      refine ⟨by linarith [(P.staple j).posY_ge t], ?_⟩
      rcases le_total t (P.staple j).depth with h | h
      · linarith [(P.staple j).posY_of_le h]
      rcases le_total ((P.staple j).depth + (P.staple j).width + 1 / 2) t with h' | h'
      · linarith [(P.staple j).posY_of_ge h']
      · linarith [((P.staple j).posY_mem_band h h').2]
    · have hz := (P.staple j).abs_posZ_le t
      have a := (abs_strandPlace_le (P.endAt j false).2).2
      have b := (abs_strandPlace_le (P.endAt j true).2).2
      have c : |((P.layer j : ℤ) : ℝ)| ≤ 2 := by exact_mod_cast P.abs_layer_le j
      simp only [staple] at hz
      exact abs_le.1 (le_trans hz (by linarith))
  ribbonTube_inj i j p p' hp hp' e := by
    simp only [Staple.ribbonTube_curve] at e
    rcases eq_or_ne i j with rfl | hij
    · have e0 := congrArg (fun q : E => q 0) e
      have e1 := congrArg (fun q : E => q 1) e
      have e2 := congrArg (fun q : E => q 2) e
      simp [Staple.ribbon] at e0 e1 e2
      obtain ⟨ht, hu⟩ := (P.staple i).shadowOffset_inj (Staple.abs_tubeRadius_mul hp)
        (Staple.abs_tubeRadius_mul hp') e0 e1
      rw [ht] at e2
      simp only [tubeRadius] at e2 hu
      exact ⟨rfl, Prod.ext ((P.staple i).strictMono_time.injective ht)
        (Complex.ext (by linarith) (by linarith))⟩
    · exact absurd e (P.ribbon_ne hij (p := ((P.staple i).time p.1, p.2))
        (p' := ((P.staple j).time p'.1, p'.2)) hp hp')
  deriv_bijective_ribbonTube j := (P.staple j).bijective_fderiv_ribbonTube

theorem arcs_endAt : P.arcs.endAt = P.endAt := rfl

theorem arcs_arc (j : Fin 10) : P.arcs.arc j = (P.staple j).curve := rfl

/-- The ribbons of planar arcs have disjoint shadows, and each is the shadow of one strip. -/
theorem IsPlanarOn.groundPoint_ribbonTube_inj {P : BlockPattern} {J : Set (Fin 10)}
    (hP : P.IsPlanarOn J) {i j : Fin 10} (hi : i ∈ J) (hj : j ∈ J) {p p' : ℝ × ℂ} (hp : ‖p.2‖ ≤ 3 / 2) (hp' : ‖p'.2‖ ≤ 3 / 2)
    (e : groundPoint (ribbonTube (P.arcs.arc i) p) = groundPoint (ribbonTube (P.arcs.arc j) p')) :
    i = j ∧ p.1 = p'.1 ∧ p.2.re = p'.2.re := by
  simp only [arcs_arc, Staple.ribbonTube_curve, groundPoint, Prod.ext_iff] at e
  obtain ⟨e0, e1⟩ := e
  rcases eq_or_ne i j with rfl | hij
  · simp [Staple.ribbon] at e0 e1
    obtain ⟨ht, hu⟩ := (P.staple i).shadowOffset_inj (Staple.abs_tubeRadius_mul hp)
      (Staple.abs_tubeRadius_mul hp') e0 e1
    exact ⟨rfl, (P.staple i).strictMono_time.injective ht, by simpa [tubeRadius] using hu⟩
  · exfalso
    rcases le_total (P.rank i) (P.rank j) with h | h
    · obtain ⟨b, hb⟩ := P.exists_meet_of_ribbon hij h (p := ((P.staple i).time p.1, p.2))
        (p' := ((P.staple j).time p'.1, p'.2)) hp hp' e0 e1
      exact hP i hi j hj b hij h hb.between
    · obtain ⟨b, hb⟩ := P.exists_meet_of_ribbon hij.symm h (p := ((P.staple j).time p'.1, p'.2))
        (p' := ((P.staple i).time p.1, p.2)) hp' hp e0.symm e1.symm
      exact hP j hj i hi b hij.symm h hb.between

end BlockPattern

end Geometry.SimplicialComplex.ShadowPicture

end
