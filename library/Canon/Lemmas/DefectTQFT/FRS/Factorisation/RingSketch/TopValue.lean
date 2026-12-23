/-
The value of the top of the ring column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Top
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DrawnPiece

/-!
# The value of the top

Below the level between the coupon and the cap all ribbons of the top are straight; one of the
legs of the coupon runs downwards into it, so the piece there is drawn again with that leg
starting at the coupon.  Above the level there is the cap.

## Main results

* `DefectTQFT.FRS.exists_ringMid`: the straight piece with the coupon, and its value.
* `DefectTQFT.FRS.planarValue_ringTop`: the value of the top, the coupon followed by the cap.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB.RibbonCat Autonomous
  Autonomous.WordCat
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue planarValue_glue scaleHeight CouponLanes
  IsUprightDiagram endOf ribbonHeight)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The legs of the coupon in the straight piece. -/
def ringMidLegs : Fin 1 → Bool → List (Fin 5 × Bool) :=
  ![fun top => bif top then [(2, false)] else [(1, true)]]

/-- The graph of the straight piece: the leg above is directed against the heights. -/
def ringMidGraph : RibbonGraphB where
  ribbons := 5
  coupons := 1
  dir := ![true, true, false, true, true]
  annular _ := false
  legs := ringMidLegs
  legs_nodup := by decide
  legs_disjoint c top c' top' h b hb hb' := by
    have key : ∀ c top c' top', (c, top) ≠ (c', top') →
        ∀ b ∈ ringMidLegs c top, b ∉ ringMidLegs c' top' := by decide
    exact key c top c' top' h b hb hb'
  annular_not_leg _ _ _ _ h := by simp at h

/-- The places of the straight piece, in fortieths. -/
def ringMidAcross : Fin 5 → ℝ
  | 0 => 10
  | 1 => 16
  | 2 => 16
  | 3 => 20
  | 4 => 30

/-- The heights of the straight piece, in fortieths. -/
def ringMidHeight : Fin 5 → ℝ → ℝ
  | 0 => quadHeight 0 40 0
  | 1 => quadHeight 0 (2176 / 95) 0
  | 2 => quadHeight (640 / 19) (128 / 19) (-8 / 19)
  | 3 => quadHeight 0 (960 / 19) (-200 / 19)
  | 4 => quadHeight 0 40 0

/-- The rectangle of the straight piece. -/
def ringMidBox : Fin 1 → GridBox
  | 0 => ⟨14, 2176 / 95, 18 / 5, 1024 / 95⟩

theorem ringMid_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ringMidHeight 0 t = 40 * t ∧ ringMidHeight 4 t = 40 * t ∧
      ringMidHeight 1 t = 2176 / 95 * t ∧ ringMidHeight 2 t ∈ Icc (640 / 19 : ℝ) 40 ∧
      ringMidHeight 3 t ∈ Icc (0 : ℝ) 40 ∧ (ringMidHeight 2 t = 640 / 19 → t = 0) ∧
      (ringMidHeight 2 t = 40 → t = 1) ∧ (ringMidHeight 3 t = 0 → t = 0) ∧
      (ringMidHeight 3 t = 40 → t = 1) ∧ ∀ r, 0 < deriv (ringMidHeight r) t := by
  obtain ⟨h0, h1⟩ := ht
  simp only [ringMidHeight, quadHeight, mem_Icc]
  refine ⟨by ring, by ring, by ring, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
    fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun r => ?_⟩
  · have : t * (128 - 8 * t) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  · have : (1 - t) * (120 - 8 * t) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
  · have : t * (960 - 200 * t) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  · have : (1 - t) * (760 - 200 * t) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
  · fin_cases r <;> simp only [deriv_quadHeight] <;> linarith

theorem ringMid_isFree_iff (b : Fin 5 × Bool) :
    ringMidGraph.IsFree b ↔ b ≠ (1, true) ∧ b ≠ (2, false) := by
  have key : ∀ b : Fin 5 × Bool, (∀ c top, b ∉ ringMidLegs c top) ↔
      b ≠ (1, true) ∧ b ≠ (2, false) := by decide
  exact (and_iff_right rfl).trans (key b)

theorem ringMid_free (b : Fin 5 × Bool) (h : b ≠ (1, true) ∧ b ≠ (2, false)) :
    ringMidGraph.IsFree b :=
  (ringMid_isFree_iff b).2 h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] (V V' : C)

open FrobeniusNetwork.Standard (up)

/-- The points at the level between the coupon and the cap. -/
def ringMidPoints : List ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
  [((1 / 2, 1 / 4), (1, 0), A, true), ((1 / 2, 2 / 5), (1, 0), V', false),
    ((1 / 2, 1 / 2), (1, 0), V', true), ((1 / 2, 3 / 4), (1, 0), A, true)]

/-- The level between the coupon and the cap. -/
theorem exists_section_ringTop (h : V ⟶ (V'ᘁ : C)) :
    (ringTop A V V' h).toSurface.IsCut (475 / 1232) ∧
      ∃ Z, (ringTop A V V' h).IsLevelSection (475 / 1232) Z
        [(2 : Fin 4), (1 : Fin 4), (1 : Fin 4), (3 : Fin 4)]
        [(A, true), (V', false), (V', true), (A, true)] ∧ Z.pointList = ringMidPoints A V' := by
  have G := ringTop_isGridDrawing A V V' h
  have hu : ringTopAcross 1 (19 / 20) = 16 ∧ ringTopAcross 1 (1 / 4) = 20 := by
    norm_num [ringTopAcross, smoothStep_of_le, smoothStep_of_ge]
  obtain ⟨hu1, hu2⟩ := hu
  have hw : ∀ r : Fin 4, ∀ s, (deriv ((ringTop A V V' h).strand r) s).2.2 =
      deriv (ringTopHeight r) s / 40 := G.deriv_height
  have hlist : (ringTop A V V' h).IsCrossingList (475 / 1232)
      [((2 : Fin 4), 475 / 1232), ((1 : Fin 4), 19 / 20), ((1 : Fin 4), 1 / 4),
        ((3 : Fin 4), 475 / 1232)] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl)
      · refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, Eventually.of_forall fun _ => rfl⟩
        · show ringTopHeight 2 (475 / 1232) / 40 = 475 / 1232
          norm_num [ringTopHeight, quadHeight]
        · rw [hw]
          norm_num [ringTopHeight, deriv_quadHeight]
      · refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, eventually_nhdsWithin_of_eventually_nhds
          ((eventually_gt_nhds (show (9 / 10 : ℝ) < 19 / 20 by norm_num)).mono fun s hs => ?_)⟩
        · show ringTopHeight 1 (19 / 20) / 40 = 475 / 1232
          norm_num [ringTopHeight, quadHeight]
        · rw [hw]
          norm_num [ringTopHeight, deriv_quadHeight]
        · show ringTopAcross 1 s / 40 = ringTopAcross 1 (19 / 20) / 40
          rw [hu1]
          simp only [ringTopAcross,
            smoothStep_of_ge (show (3 / 10 : ℝ) < 9 / 10 by norm_num) hs.le]
          norm_num
      · refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, eventually_nhdsWithin_of_eventually_nhds
          ((eventually_lt_nhds (show (1 / 4 : ℝ) < 3 / 10 by norm_num)).mono fun s hs => ?_)⟩
        · show ringTopHeight 1 (1 / 4) / 40 = 475 / 1232
          norm_num [ringTopHeight, quadHeight]
        · rw [hw]
          norm_num [ringTopHeight, deriv_quadHeight]
        · show ringTopAcross 1 s / 40 = ringTopAcross 1 (1 / 4) / 40
          rw [hu2]
          simp only [ringTopAcross,
            smoothStep_of_le (show (3 / 10 : ℝ) < 9 / 10 by norm_num) hs.le]
          norm_num
      · refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, Eventually.of_forall fun _ => rfl⟩
        · show ringTopHeight 3 (475 / 1232) / 40 = 475 / 1232
          norm_num [ringTopHeight, quadHeight]
        · rw [hw]
          norm_num [ringTopHeight, deriv_quadHeight]
    · show ∀ r : Fin 4, _
      intro r t ht e
      change ringTopHeight r t / 40 = 475 / 1232 at e
      fin_cases r <;> simp only [ringTopHeight, quadHeight] at e
      · exfalso
        linarith [ht.2]
      · have e' : (t - 1 / 4) * (t - 19 / 20) = 0 := by linarith
        rcases mul_eq_zero.1 e' with h' | h'
        · obtain rfl : t = 1 / 4 := by linarith
          simp
        · obtain rfl : t = 19 / 20 := by linarith
          simp
      · obtain rfl : t = 475 / 1232 := by linarith
        simp
      · obtain rfl : t = 475 / 1232 := by linarith
        simp
    · have hst : ∀ (r : Fin 4) s, ((ringTop A V V' h).strand r s).2.1 = ringTopAcross r s / 40 :=
        fun _ _ => rfl
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        forall_eq_or_imp, forall_eq, hst, hu1, hu2]
      norm_num [ringTopAcross]
    · intro c q hq
      have := G.avoid (a := 2375 / 154)
        (by show ∀ c : Fin 1, _; intro c; fin_cases c; norm_num [ringTopBox]) c q hq
      norm_num at this ⊢
      exact this
  obtain ⟨hcut, Z, hZ, hsec, hpts⟩ := hlist.exists_section (ringTop_isFlat A V V' h)
    ⟨by norm_num, by norm_num⟩
  have hend : ∀ (r : Fin 4) (s : ℝ) (b : Bool),
      decide (0 < deriv (ringTopHeight r) s / 40) = b →
      (ringTop A V V' h).crossEnd (r, s) = ((ringTopColouring A V V' h).ribbon r, b) :=
    fun r s b e => Prod.ext rfl (by rw [← e]; simp only [Diagram.crossEnd, hw])
  have hl : Z.pointList = ringMidPoints A V' := by
    refine hpts.trans (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
      (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))))
    · refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (hend 2 _ true ?_))
      · show ringTopAcross 2 (475 / 1232) / 40 = 1 / 4
        norm_num [ringTopAcross]
      · norm_num [ringTopHeight, deriv_quadHeight]
    · refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (hend 1 _ false ?_))
      · show ringTopAcross 1 (19 / 20) / 40 = 2 / 5
        rw [hu1]
        norm_num
      · norm_num [ringTopHeight, deriv_quadHeight]
    · refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (hend 1 _ true ?_))
      · show ringTopAcross 1 (1 / 4) / 40 = 1 / 2
        rw [hu2]
        norm_num
      · norm_num [ringTopHeight, deriv_quadHeight]
    · refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (hend 3 _ true ?_))
      · show ringTopAcross 3 (475 / 1232) / 40 = 3 / 4
        norm_num [ringTopAcross]
      · norm_num [ringTopHeight, deriv_quadHeight]
  exact ⟨hcut, Z, ⟨hZ, hsec, _, hlist, hpts, rfl, by rw [Boundary.colWord, hl]; rfl⟩, hl⟩

/-- The colours of the straight piece. -/
def ringMidColouring (h : V ⟶ (V'ᘁ : C)) : ringMidGraph.Colouring C where
  ribbon := ![A, V, V', V', A]
  coupon := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => h

theorem ringMidCurves_isGood (h : V ⟶ (V'ᘁ : C)) {Z : Boundary C}
    (hZ : Z.pointList = ringMidPoints A V') :
    (gridCurves ringMidGraph (fun r _ => ringMidAcross r) ringMidHeight ringMidBox).IsGood
      (ringMidColouring A V V' h) (ringTopRow A V V') Z := by
  have hw : ∀ r, ContDiff ℝ ∞ (ringMidHeight r) := fun r => by
    fin_cases r <;> exact contDiff_quadHeight _ _ _
  have hmemZ : ∀ a, a ∈ Z.pts ↔ a ∈ ringMidPoints A V' := fun a => by
    rw [← Boundary.mem_pointList, hZ]
  refine isGood_gridCurves (fun _ => rfl) (fun _ => contDiff_const) hw
    (fun r t ht h0 => absurd h0 ((ringMid_bounds ht).2.2.2.2.2.2.2.2.2 r).ne')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ∀ r r' : Fin 5, _
    intro r r' t ht t' ht' e1 e2
    obtain ⟨a0, a4, a1, a2, a3, -, -, -, -, -⟩ := ringMid_bounds ht
    obtain ⟨b0, b4, b1, b2, b3, -, -, -, -, -⟩ := ringMid_bounds ht'
    have m2 : StrictMonoOn (ringMidHeight 2) (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (hw 2).continuous.continuousOn fun x hx =>
        (ringMid_bounds (interior_subset hx)).2.2.2.2.2.2.2.2.2 2
    have m3 : StrictMonoOn (ringMidHeight 3) (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (hw 3).continuous.continuousOn fun x hx =>
        (ringMid_bounds (interior_subset hx)).2.2.2.2.2.2.2.2.2 3
    simp only [mem_Icc] at a2 b2
    suffices key : (r : ℕ) = r' ∧ t = t' from ⟨Fin.ext key.1, key.2⟩
    fin_cases r <;> fin_cases r' <;> simp [ringMidAcross] at e1 e2 ⊢
    all_goals first
      | exact m2.injOn ht ht' e2
      | exact m3.injOn ht ht' e2
      | linarith
      | (linarith [ht.2, ht'.2])
  · show ∀ c : Fin 1, _
    intro c
    fin_cases c
    norm_num [ringMidBox]
  · show ∀ c c' : Fin 1, _
    intro c c' hne
    exact absurd (Subsingleton.elim c c') hne
  · show ∀ (r : Fin 5) (c : Fin 1), _
    intro r c t ht h1 h2
    obtain ⟨-, -, a1, a2, -, a5, -, -, -, -⟩ := ringMid_bounds ht
    fin_cases c
    fin_cases r <;> simp [ringMidAcross, ringMidBox] at h1 h2
    · exfalso
      norm_num at h1
    · obtain rfl : t = 1 := le_antisymm ht.2 (by
        have e : ringMidHeight 1 t = 2176 / 95 * t := a1
        linarith [h2.1])
      exact ⟨true, false, by decide, by simp [level],
        by norm_num [ringMidHeight, quadHeight, GridBox.base, ringMidBox, level]⟩
    · obtain rfl : t = 0 := a5 (le_antisymm (by linarith [h2.2]) a2.1)
      exact ⟨false, true, by decide, by simp [level],
        by norm_num [ringMidHeight, quadHeight, GridBox.base, ringMidBox, level]⟩
    · exfalso
      norm_num at h1
    · exfalso
      norm_num at h1
  · show ∀ (c : Fin 1) (top : Bool), _
    intro c top
    fin_cases c
    cases top
    all_goals
      refine ⟨[16], List.Pairwise.sortedLT (by simp), by norm_num [ringMidBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [ringMidAcross, ringMidBox, GridBox.base, level, outward, ringMidHeight,
          deriv_quadHeight, quadHeight]
  · show ∀ r : Fin 5, _
    intro r t ht
    refine ⟨by fin_cases r <;> norm_num [ringMidAcross], ?_⟩
    obtain ⟨a0, a4, a1, a2, a3, a5, a6, a7, a8, -⟩ := ringMid_bounds ht
    obtain ⟨h0, h1⟩ := ht
    simp only [mem_Icc] at a2 a3
    have free0 : (r : ℕ) ≠ 2 → t = 0 → ∃ e, ringMidGraph.IsFree (r, e) ∧ t = level e := fun hr e =>
      ⟨false, (ringMid_isFree_iff _).2 ⟨fun h' => Bool.false_ne_true (Prod.mk.inj h').2,
        fun h' => hr (congrArg Fin.val (Prod.mk.inj h').1)⟩, by simp [level, e]⟩
    have free1 : (r : ℕ) ≠ 1 → t = 1 → ∃ e, ringMidGraph.IsFree (r, e) ∧ t = level e := fun hr e =>
      ⟨true, (ringMid_isFree_iff _).2 ⟨fun h' => hr (congrArg Fin.val (Prod.mk.inj h').1),
        fun h' => Bool.false_ne_true (Prod.mk.inj h').2.symm⟩, by simp [level, e]⟩
    fin_cases r
    · rcases h0.eq_or_lt with e | e
      · exact Or.inr (free0 (by decide) e.symm)
      rcases h1.eq_or_lt with e' | e'
      · exact Or.inr (free1 (by decide) e')
      · exact Or.inl ⟨show 0 < ringMidHeight 0 t by linarith,
          show ringMidHeight 0 t < 40 by linarith⟩
    · rcases h0.eq_or_lt with e | e
      · exact Or.inr (free0 (by decide) e.symm)
      · exact Or.inl ⟨show 0 < ringMidHeight 1 t by linarith,
          show ringMidHeight 1 t < 40 by linarith⟩
    · rcases a2.2.eq_or_lt with e' | e'
      · exact Or.inr (free1 (by decide) (a6 e'))
      · exact Or.inl ⟨show 0 < ringMidHeight 2 t by linarith, e'⟩
    · rcases a3.1.eq_or_lt with e | e
      · exact Or.inr (free0 (by decide) (a7 e.symm))
      rcases a3.2.eq_or_lt with e' | e'
      · exact Or.inr (free1 (by decide) (a8 e'))
      · exact Or.inl ⟨e, e'⟩
    · rcases h0.eq_or_lt with e | e
      · exact Or.inr (free0 (by decide) e.symm)
      rcases h1.eq_or_lt with e' | e'
      · exact Or.inr (free1 (by decide) e')
      · exact Or.inl ⟨show 0 < ringMidHeight 4 t by linarith,
          show ringMidHeight 4 t < 40 by linarith⟩
  · show ∀ b : Fin 5 × Bool, _
    rintro ⟨r, e⟩ hb
    obtain ⟨hb1, hb2⟩ := (ringMid_isFree_iff _).1 hb
    cases e <;> fin_cases r
    all_goals first
      | exact absurd rfl hb1
      | exact absurd rfl hb2
      | (refine ⟨false, _, (mem_ringTopRow A V V').2 (Or.inl rfl), rfl, rfl, ?_, ?_,
          Eventually.of_forall fun _ => ?_⟩ <;>
          norm_num [ringMidAcross, ringMidHeight, quadHeight, level] <;> done)
      | (refine ⟨false, _, (mem_ringTopRow A V V').2 (Or.inr (Or.inl rfl)), rfl, rfl, ?_, ?_,
          Eventually.of_forall fun _ => ?_⟩ <;>
          norm_num [ringMidAcross, ringMidHeight, quadHeight, level])
      | (refine ⟨false, _, (mem_ringTopRow A V V').2 (Or.inr (Or.inr (Or.inl rfl))), rfl, rfl,
          ?_, ?_, Eventually.of_forall fun _ => ?_⟩ <;>
          norm_num [ringMidAcross, ringMidHeight, quadHeight, level] <;> done)
      | (refine ⟨false, _, (mem_ringTopRow A V V').2 (Or.inr (Or.inr (Or.inr rfl))), rfl, rfl,
          ?_, ?_, Eventually.of_forall fun _ => ?_⟩ <;>
          norm_num [ringMidAcross, ringMidHeight, quadHeight, level])
      | (refine ⟨true, _, (hmemZ _).2 (List.mem_cons_self), rfl, rfl, ?_, ?_,
          Eventually.of_forall fun _ => ?_⟩ <;>
          norm_num [ringMidAcross, ringMidHeight, quadHeight, level] <;> done)
      | (refine ⟨true, _, (hmemZ _).2 (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl,
          ?_, ?_, Eventually.of_forall fun _ => ?_⟩ <;>
          norm_num [ringMidAcross, ringMidHeight, quadHeight, level])
      | (refine ⟨true, _, (hmemZ _).2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)), rfl, rfl, ?_, ?_, Eventually.of_forall fun _ => ?_⟩ <;>
          norm_num [ringMidAcross, ringMidHeight, quadHeight, level])
      | (refine ⟨true, _, (hmemZ _).2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))), rfl, rfl, ?_, ?_,
          Eventually.of_forall fun _ => ?_⟩ <;>
          norm_num [ringMidAcross, ringMidHeight, quadHeight, level])
  · intro top a ha
    cases top
    · rcases (mem_ringTopRow A V V').1 ha with rfl | rfl | rfl | rfl
      · exact ⟨((0 : Fin 5), false), ringMid_free ((0 : Fin 5), false) (by decide),
          by norm_num [ringMidAcross], by norm_num [ringMidHeight, quadHeight, level]⟩
      · exact ⟨((1 : Fin 5), false), ringMid_free ((1 : Fin 5), false) (by decide),
          by norm_num [ringMidAcross], by norm_num [ringMidHeight, quadHeight, level]⟩
      · exact ⟨((3 : Fin 5), false), ringMid_free ((3 : Fin 5), false) (by decide),
          by norm_num [ringMidAcross], by norm_num [ringMidHeight, quadHeight, level]⟩
      · exact ⟨((4 : Fin 5), false), ringMid_free ((4 : Fin 5), false) (by decide),
          by norm_num [ringMidAcross], by norm_num [ringMidHeight, quadHeight, level]⟩
    · have ha' := (hmemZ a).1 ha
      simp only [ringMidPoints, List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl | rfl
      · exact ⟨((0 : Fin 5), true), ringMid_free ((0 : Fin 5), true) (by decide),
          by norm_num [ringMidAcross], by norm_num [ringMidHeight, quadHeight, level]⟩
      · exact ⟨((2 : Fin 5), true), ringMid_free ((2 : Fin 5), true) (by decide),
          by norm_num [ringMidAcross], by norm_num [ringMidHeight, quadHeight, level]⟩
      · exact ⟨((3 : Fin 5), true), ringMid_free ((3 : Fin 5), true) (by decide),
          by norm_num [ringMidAcross], by norm_num [ringMidHeight, quadHeight, level]⟩
      · exact ⟨((4 : Fin 5), true), ringMid_free ((4 : Fin 5), true) (by decide),
          by norm_num [ringMidAcross], by norm_num [ringMidHeight, quadHeight, level]⟩

/-- Where a ribbon of the top stands still it moves vertically. -/
theorem deriv_ringTop {h : V ⟶ (V'ᘁ : C)} (r : Fin 4) {s u : ℝ}
    (hu : ∀ᶠ x in 𝓝 s, ringTopAcross r x = u) :
    (ringTop A V V' h).strand r s = (1 / 2, u / 40, ringTopHeight r s / 40) ∧
      deriv ((ringTop A V V' h).strand r) s = (0, 0, deriv (ringTopHeight r) s / 40) := by
  refine ⟨?_, ?_⟩
  · show ((1 / 2 : ℝ), ringTopAcross r s / 40, ringTopHeight r s / 40) = _
    rw [hu.self_of_nhds]
  have he : (ringTop A V V' h).strand r =ᶠ[𝓝 s]
      fun x => ((1 / 2 : ℝ), u / 40, ringTopHeight r x / 40) :=
    hu.mono fun x hx => by
      show ((1 / 2 : ℝ), ringTopAcross r x / 40, ringTopHeight r x / 40) = _
      rw [hx]
  rw [he.deriv_eq]
  exact ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk ((hasDerivAt_const s (u / 40)).prodMk
    (((contDiff_ringTopHeight r).differentiable (by simp) s).hasDerivAt.div_const 40))).deriv

/-- The straight piece at a parameter: the ribbon of the top and its parameter there. -/
def ringMidSource : Fin 5 → Fin 4 × (ℝ → ℝ)
  | 0 => (2, fun t => 475 / 1232 * t)
  | 1 => (0, fun t => t)
  | 2 => (1, fun t => 1 - t / 20)
  | 3 => (1, fun t => t / 4)
  | 4 => (3, fun t => 475 / 1232 * t)

/-- **The straight piece**, with its value. -/
theorem exists_ringMid [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (h : V ⟶ (V'ᘁ : C)) {Z : Boundary C}
    (hZc : Z.IsCentred) (hZ : Z.pointList = ringMidPoints A V')
    (wX : (ringTopRow A V V').colWord = [(A, true), (V, true), (V', true), (A, true)])
    (wZ : Z.colWord = [(A, true), (V', false), (V', true), (A, true)]) :
    ∃ E : Diagram (ringTopRow A V V') Z, IsPiece E (ringTop A V V' h) 0 (475 / 1232) ∧
      planarValue hθ E (isCentred_ringTopRow A V V') hZc = (castIso signedObj wX).hom ≫
        listWhiskerLeft signedObj [(A, true)]
          ((appIso signedObj [(V, true)] [(V', true), (A, true)]).hom ≫
            ((tensorListIso signedObj [(V, true)]).inv ≫ h ≫
              (tensorListIso signedObj [(V', false)]).hom) ▷
                listObj signedObj [(V', true), (A, true)] ≫
            (appIso signedObj [(V', false)] [(V', true), (A, true)]).inv) ≫
          (castIso signedObj wZ).inv := by
  have hX := isCentred_ringTopRow A V V'
  obtain ⟨E₀, hE₀⟩ := (ringMidCurves_isGood A V V' h hZ).exists_diagram hX hZc
  set E := E₀.ofShape _ hE₀
  set D := ringTop A V V' h
  have hst : ∀ (r : Fin 5) t, E.strand r t =
      ((1 / 2 : ℝ), ringMidAcross r / 40, ringMidHeight r t / 40) := fun _ _ => rfl
  have hsd : ∀ (r : Fin 5) t, deriv (E.strand r) t = (0, 0, deriv (ringMidHeight r) t / 40) := by
    intro r t
    exact ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk ((hasDerivAt_const t _).prodMk
      ((((show ∀ r : Fin 5, ContDiff ℝ ∞ (ringMidHeight r) by
        intro r; fin_cases r <;> exact contDiff_quadHeight _ _ _) r).differentiable
          (by simp) t).hasDerivAt.div_const 40))).deriv
  -- the source of a point
  have hsrc : ∀ (r : Fin 5), ∀ t ∈ Icc (0 : ℝ) 1,
      (ringMidSource r).2 t ∈ Icc (0 : ℝ) 1 ∧
      ringTopHeight (ringMidSource r).1 ((ringMidSource r).2 t) =
        475 / 1232 * ringMidHeight r t ∧
      deriv (ringTopHeight (ringMidSource r).1) ((ringMidSource r).2 t) * (if r = 2 then -1 / 20
        else if r = 3 then 1 / 4 else if r = 1 then 1 else 475 / 1232) =
        475 / 1232 * deriv (ringMidHeight r) t ∧
      ∀ᶠ x in 𝓝 ((ringMidSource r).2 t),
        ringTopAcross (ringMidSource r).1 x = ringMidAcross r := by
    intro r t ht
    obtain ⟨h0, h1⟩ := ht
    fin_cases r <;> simp only [ringMidSource, ringMidHeight, ringTopHeight, quadHeight,
      deriv_quadHeight, Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta]
    · exact ⟨⟨by linarith, by linarith⟩, by ring, by norm_num [Fin.ext_iff],
        Eventually.of_forall fun _ => rfl⟩
    · exact ⟨⟨h0, h1⟩, by ring, by norm_num [Fin.ext_iff], Eventually.of_forall fun _ => rfl⟩
    · refine ⟨⟨by linarith, by linarith⟩, by ring, by norm_num [Fin.ext_iff]; ring,
        (eventually_gt_nhds (show (9 / 10 : ℝ) < 1 - t / 20 by linarith)).mono fun x hx => ?_⟩
      simp only [ringTopAcross, ringMidAcross,
        smoothStep_of_ge (show (3 / 10 : ℝ) < 9 / 10 by norm_num) hx.le]
      norm_num
    · refine ⟨⟨by linarith, by linarith⟩, by ring, by norm_num [Fin.ext_iff]; ring,
        (eventually_lt_nhds (show t / 4 < (3 / 10 : ℝ) by linarith)).mono fun x hx => ?_⟩
      simp only [ringTopAcross, ringMidAcross,
        smoothStep_of_le (show (3 / 10 : ℝ) < 9 / 10 by norm_num) hx.le]
      norm_num
    · exact ⟨⟨by linarith, by linarith⟩, by ring, by norm_num [Fin.ext_iff],
        Eventually.of_forall fun _ => rfl⟩
  have hscale : ∀ x y v : ℝ, scaleHeight 0 (475 / 1232) (x, y, 475 / 1232 * v / 40) =
      (x, y, v / 40) := fun x y v => by
    simp only [scaleHeight, Prod.mk.injEq, true_and]
    ring
  have hpiece : IsPiece E D 0 (475 / 1232) := by
    refine FrobeniusNetwork.isPiece_of_points (by norm_num) (fun _ => rfl) ?_ ?_ ?_ ?_
    · show ∀ r : Fin 5, _
      intro r t ht
      obtain ⟨hs, hw, hdw, hu⟩ := hsrc r t ht
      obtain ⟨hp, hd⟩ := deriv_ringTop A V V' (h := h) _ hu
      refine ⟨(ringMidSource r).1, _, hs, ?_, ?_, ?_, ?_, ?_⟩
      · show (D.strand _ _).2.2 ∈ _
        rw [hp]
        have hb := ringMid_bounds ht
        have hm : ringMidHeight r t ∈ Icc (0 : ℝ) 40 := by
          obtain ⟨a0, a4, a1, a2, a3, -⟩ := hb
          fin_cases r
          · exact ⟨show (0 : ℝ) ≤ ringMidHeight 0 t by linarith [ht.1],
              show ringMidHeight 0 t ≤ 40 by linarith [ht.2]⟩
          · exact ⟨show (0 : ℝ) ≤ ringMidHeight 1 t by linarith [ht.1],
              show ringMidHeight 1 t ≤ 40 by linarith [ht.2]⟩
          · exact ⟨show (0 : ℝ) ≤ ringMidHeight 2 t by linarith [a2.1], a2.2⟩
          · exact a3
          · exact ⟨show (0 : ℝ) ≤ ringMidHeight 4 t by linarith [ht.1],
              show ringMidHeight 4 t ≤ 40 by linarith [ht.2]⟩
        exact ⟨by rw [hw]; linarith [hm.1], by rw [hw]; linarith [hm.2]⟩
      · rw [hst, hp, hw, hscale]
      · fin_cases r <;> rfl
      · show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = _
        show _ = slabDeriv 0 (475 / 1232) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
        simp [slabDeriv_apply]
      · have hdpos := (ringMid_bounds ht).2.2.2.2.2.2.2.2.2 r
        refine ⟨if r = 2 then 1 / 20 else if r = 3 then 1 / 4 else if r = 1 then 1
          else 475 / 1232, by split_ifs <;> norm_num, ?_⟩
        rw [hsd, hd, slabDeriv_apply]
        rw [show E.graph.dir r = ringMidGraph.dir r from rfl,
          show D.graph.dir (ringMidSource r).1 = true from rfl]
        fin_cases r <;> simp [ringMidGraph, outward] at hdw ⊢ <;>
          linarith
    · show ∀ r : Fin 4, _
      intro r s hs hm
      have hm' : ringTopHeight r s ≤ 2375 / 154 := by
        have : ringTopHeight r s / 40 ≤ 475 / 1232 := hm.2
        linarith
      obtain ⟨h0, h1⟩ := hs
      have key : ∀ (r' : Fin 5), ∀ t ∈ Icc (0 : ℝ) 1, (ringMidSource r').1 = r →
          (ringMidSource r').2 t = s →
          ∃ r₁, ∃ t₁ ∈ Icc (0 : ℝ) 1, E.strand r₁ t₁ =
            scaleHeight 0 (475 / 1232) (D.strand r s) := by
        rintro r' t ht rfl rfl
        obtain ⟨-, hw, -, hu⟩ := hsrc r' t ht
        obtain ⟨hp, -⟩ := deriv_ringTop A V V' (h := h) _ hu
        exact ⟨r', t, ht, by rw [hst, hp, hw, hscale]⟩
      fin_cases r <;> simp [ringTopHeight, quadHeight] at hm'
      · exact key 1 s ⟨h0, h1⟩ rfl rfl
      · have e : 0 ≤ (s - 1 / 4) * (s - 19 / 20) := by linarith
        rcases le_or_gt s (3 / 5) with h' | h'
        · have : s ≤ 1 / 4 := by
            by_contra hc
            nlinarith [not_le.1 hc]
          exact key 3 (4 * s) ⟨by linarith, by linarith⟩ rfl
            (show 4 * s / 4 = s by ring)
        · have : 19 / 20 ≤ s := by
            by_contra hc
            nlinarith [not_le.1 hc]
          exact key 2 (20 * (1 - s)) ⟨by linarith, by linarith⟩ rfl
            (show 1 - 20 * (1 - s) / 20 = s by ring)
      · exact key 0 (1232 / 475 * s) ⟨by linarith, by linarith⟩ rfl
          (show 475 / 1232 * (1232 / 475 * s) = s by ring)
      · exact key 4 (1232 / 475 * s) ⟨by linarith, by linarith⟩ rfl
          (show 475 / 1232 * (1232 / 475 * s) = s by ring)
    all_goals
      have hsq : ∀ q : ℝ × ℝ, E.plaque (0 : Fin 1) q =
          scaleHeight 0 (475 / 1232) (D.plaque (0 : Fin 1) q) := fun q => by
        show ((1 / 2 : ℝ), (gridCurves ringMidGraph _ _ ringMidBox).square (0 : Fin 1) q) =
          scaleHeight 0 (475 / 1232) (1 / 2, ringTopCurves.square (0 : Fin 1) q)
        erw [square_gridCurves, show ringTopCurves.square (0 : Fin 1) q = _ from
          square_gridCurves _ _]
        simp only [scaleHeight, ringMidBox, ringTopBox, Prod.mk.injEq, true_and]
        ring
    · show ∀ c : Fin 1, _
      intro c
      fin_cases c
      refine ⟨(0 : Fin 1), ⟨(0, 0), by simp [unitSquare], ?_⟩, fun q _ => hsq q, rfl⟩
      show (ringTopCurves.square (0 : Fin 1) (0, 0)).2 ∈ _
      rw [show ringTopCurves.square (0 : Fin 1) (0, 0) = _ from square_gridCurves _ _]
      norm_num [ringTopBox]
    · show ∀ c' : Fin 1, _
      intro c' q _ _
      fin_cases c'
      exact ⟨(0 : Fin 1), fun q _ => hsq q, rfl⟩
  refine ⟨E, hpiece, ?_⟩
  have hH : ∀ (r : Fin 5) t, ribbonHeight E r t = ringMidHeight r t / 40 := fun _ _ => rfl
  have hu : IsUprightDiagram E :=
    { annular := fun _ => rfl
      ends := by
        show ∀ (r : Fin 5) e (c : Fin 1) top, (r, e) ∈ ringMidLegs c top → e = !top
        decide
      inPlane := fun r s _ => ⟨rfl, one_pos⟩
      upright := by
        show ∀ c : Fin 1, _
        intro c
        fin_cases c
        refine ⟨14 / 40, 11 / 25, 2176 / 95 / 40, 640 / 19 / 40, by norm_num, by norm_num,
          fun q _ => ?_⟩
        show ((1 / 2 : ℝ), (gridCurves ringMidGraph _ _ ringMidBox).square (0 : Fin 1) q) = _
        erw [square_gridCurves]
        simp only [ringMidBox, Prod.mk.injEq, true_and]
        constructor <;> ring
      legs_ne := by
        show ∀ c : Fin 1, ∃ top, ringMidLegs c top ≠ []
        decide }
  let L : CouponLanes E :=
    { coupon := (0 : Fin 1)
      left := 14 / 40
      right := 11 / 25
      bot := 2176 / 95 / 40
      top := 640 / 19 / 40
      pos := fun r _ => ringMidAcross r / 40
      lefts := [(0 : Fin 5)]
      rights := [(3 : Fin 5), (4 : Fin 5)]
      below := [(1 : Fin 5)]
      above := [(2 : Fin 5)]
      unique := fun c => Subsingleton.elim (α := Fin 1) c 0
      left_lt_right := by norm_num
      bot_lt_top := by norm_num
      left_pos := by norm_num
      right_lt_one := by norm_num
      bot_pos := by norm_num
      top_lt_one := by norm_num
      plaque_eq := fun q _ => by
        show ((1 / 2 : ℝ), (gridCurves ringMidGraph _ _ ringMidBox).square (0 : Fin 1) q) = _
        erw [square_gridCurves]
        simp only [ringMidBox, Prod.mk.injEq, true_and]
        constructor <;> ring
      continuous_pos := fun _ => continuous_const
      strand_eq := fun _ _ _ => rfl
      nodup := by
        show ([(0 : Fin 5)] ++ [1] ++ [3, 4] ++ [2]).Nodup
        decide
      mem_all := by
        intro r
        have key : ∀ r : Fin 5, r ∈ [(0 : Fin 5), 1, 3, 4, 2] := by decide
        exact key r
      legs_false := rfl
      legs_true := rfl
      through_ends := by
        show ∀ r : Fin 5, r ∈ [(0 : Fin 5), 3, 4] → _
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil,
          or_false] at hr
        rcases hr with rfl | rfl | rfl <;> refine Or.inl ⟨?_, ?_⟩ <;> rw [hH] <;>
          norm_num [ringMidHeight, quadHeight]
      below_ends := by
        intro r hr
        obtain rfl := List.mem_singleton.1 hr
        constructor <;> rw [hH] <;> norm_num [ringMidHeight, quadHeight]
      above_ends := by
        intro r hr
        obtain rfl := List.mem_singleton.1 hr
        constructor <;> rw [hH] <;> norm_num [ringMidHeight, quadHeight]
      low_order := fun _ _ => by
        show List.Pairwise (fun r r' : Fin 5 => ringMidAcross r / 40 < ringMidAcross r' / 40)
          [0, 1, 3, 4]
        norm_num [ringMidAcross]
      high_order := fun _ _ => by
        show List.Pairwise (fun r r' : Fin 5 => ringMidAcross r / 40 < ringMidAcross r' / 40)
          [0, 2, 3, 4]
        norm_num [ringMidAcross]
      mid_left := by
        intro r hr _ _
        obtain rfl := List.mem_singleton.1 hr
        show ringMidAcross 0 / 40 < _
        norm_num [ringMidAcross]
      mid_right := by
        show ∀ r : Fin 5, r ∈ [(3 : Fin 5), 4] → _
        intro r hr _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · show _ < ringMidAcross 3 / 40
          norm_num [ringMidAcross]
        · show _ < ringMidAcross 4 / 40
          norm_num [ringMidAcross]
      through_order := fun _ _ => by
        refine ⟨List.pairwise_singleton _ _, ?_⟩
        show List.Pairwise (fun r r' : Fin 5 => ringMidAcross r / 40 < ringMidAcross r' / 40)
          [3, 4]
        norm_num [ringMidAcross]
      below_mem := by
        intro r hr
        obtain rfl := List.mem_singleton.1 hr
        show ringMidAcross 1 / 40 ∈ _
        norm_num [ringMidAcross]
      above_mem := by
        intro r hr
        obtain rfl := List.mem_singleton.1 hr
        show ringMidAcross 2 / 40 ∈ _
        norm_num [ringMidAcross] }
  have hend : ∀ r : Fin 5, endOf E r =
      ((ringMidColouring A V V' h).ribbon r, ringMidGraph.dir r) := fun r => by
    refine Prod.ext rfl ?_
    show (if ribbonHeight E r 0 < ribbonHeight E r 1 then _ else _) = _
    rw [if_pos (by fin_cases r <;> norm_num [hH, ringMidHeight, quadHeight])]
    rfl
  have eL : L.lefts.map (endOf E) = [(A, true)] := by
    show [endOf E (0 : Fin 5)] = _
    rw [hend]
    rfl
  have eR : L.rights.map (endOf E) = [(V', true), (A, true)] := by
    show [endOf E (3 : Fin 5), endOf E (4 : Fin 5)] = _
    rw [hend, hend]
    rfl
  have eB : L.below.map (endOf E) = [(V, true)] := by
    show [endOf E (1 : Fin 5)] = _
    rw [hend]
    rfl
  have eA : L.above.map (endOf E) = [(V', false)] := by
    show [endOf E (2 : Fin 5)] = _
    rw [hend]
    rfl
  have hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (E.strand r) s).2.2 ≠ 0 := by
    show ∀ r : Fin 5, _
    intro r s hs
    rw [hsd]
    exact (div_pos ((ringMid_bounds hs).2.2.2.2.2.2.2.2.2 r) (by norm_num)).ne'
  have key : ∀ {P P' Q Q' : C} (eP : P' = P) (eQ : Q = Q') (f : P ⟶ Q),
      Arrow.mk (eqToHom eP ≫ f ≫ eqToHom eQ) = Arrow.mk f := by
    intro P P' Q Q' eP eQ f
    subst eP eQ
    simp
  have eP := congrArg (fun w : List (C × Bool) => tensorList (w.map signedObj)) eB
  have eQ := congrArg (fun w : List (C × Bool) => tensorList (w.map signedObj)) eA.symm
  refine (L.planarValue_eq hθ hu hX hZc hmono (eqToHom eP ≫ h ≫ eqToHom eQ)
    (key eP eQ h)).trans ?_
  exact FrobeniusNetwork.whiskered_congr _ h eL eB eA eR (key eP eQ h) _ _ _ _

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

omit [Preadditive C] [MonoidalPreadditive C] [FrobeniusObj A] in
/-- The composite of the two bands. -/
theorem ringTop_bands (h : V ⟶ (V'ᘁ : C)) :
    listWhiskerLeft signedObj [(A, true)]
      ((appIso signedObj [(V, true)] [(V', true), (A, true)]).hom ≫
        ((tensorListIso signedObj [(V, true)]).inv ≫ h ≫
          (tensorListIso signedObj [(V', false)]).hom) ▷
            listObj signedObj [(V', true), (A, true)] ≫
          (appIso signedObj [(V', false)] [(V', true), (A, true)]).inv) ≫
    listWhiskerLeft signedObj [(A, true)]
      ((appIso signedObj [(V', false), (V', true)] [(A, true)]).hom ≫
        (valuation θ V').gen (.cap true) ▷ listObj signedObj [(A, true)] ≫
          (appIso signedObj [] [(A, true)]).inv) =
      (A ◁ ((α_ V V' _).inv ≫ (h ▷ V' ≫ ε_ V' (V'ᘁ : C)) ▷ (A ⊗ 𝟙_ C) ≫ (λ_ _).hom) :
        A ⊗ (V ⊗ (V' ⊗ (A ⊗ 𝟙_ C))) ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  have hε : (valuation θ V').gen (.cap true) = (V'ᘁ : C) ◁ (ρ_ _).hom ≫ ε_ V' (V'ᘁ : C) := rfl
  rw [hε, tensorListIso_singleton_hom]
  simp only [listWhiskerLeft, appIso_cons, appIso_nil, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  dsimp only [signedObj, valuationObj, listObj, List.nil_append, List.cons_append]
  have e1 : (tensorListIso signedObj [(V, true)]).inv = (ρ_ V).hom := by
    refine Iso.inv_ext ?_
    rw [tensorListIso_singleton_hom]
    exact Iso.inv_hom_id _
  rw [e1]
  monoidal

/-- **The value of the top.** -/
theorem planarValue_ringTop (h : V ⟶ (V'ᘁ : C)) :
    ∃ (eX : (ringTopRow A V V').colWord = [(A, true), (V, true), (V', true), (A, true)])
      (eY : (RibbonDiagramB.boundary (up A ⊗ up A)).colWord = [(A, true), (A, true)]),
      planarValue hθ (ringTop A V V' h) (isCentred_ringTopRow A V V')
          (RibbonDiagramB.isCentred_boundary _) =
        (castIso signedObj eX).hom ≫
          (A ◁ ((α_ V V' _).inv ≫ (h ▷ V' ≫ ε_ V' (V'ᘁ : C)) ▷ (A ⊗ 𝟙_ C) ≫ (λ_ _).hom) :
            A ⊗ (V ⊗ (V' ⊗ (A ⊗ 𝟙_ C))) ⟶ A ⊗ (A ⊗ 𝟙_ C)) ≫
          (castIso signedObj eY).inv := by
  set D := ringTop A V V' h
  have G := ringTop_isGridDrawing A V V' h
  have hX := isCentred_ringTopRow A V V'
  have hY := RibbonDiagramB.isCentred_boundary (up A ⊗ up A)
  obtain ⟨cutm, Zm, hZm, hpts⟩ := exists_section_ringTop A V V' h
  obtain ⟨-, -, wX⟩ := isCrossingList_ringTop A V V' h
  have wm := hZm.2.2.choose_spec.2.2.2
  have wY : (RibbonDiagramB.boundary (up A ⊗ up A)).colWord = [(A, true), (A, true)] := by
    rw [Boundary.colWord, ← Boundary.eq_pointList _
      (l := [((((1 : ℝ) / 2), (1 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), A, true),
        (((1 / 2), 3 / 4), (1, 0), A, true)]) (by simp [Boundary.Before]; norm_num)
      (fun a => by simp [mem_ringTopRow_out])]
    rfl
  obtain ⟨T0, hT0, v0⟩ := exists_ringMid A V V' hθ h hZm.1 hpts wX wm
  have cut1 : D.toSurface.IsCut 1 := by simpa [level] using D.toSurface.isCut_level true
  have sec1 : (RibbonDiagramB.boundary (up A ⊗ up A)).toSurface.IsSection D.toSurface.figure 1 := by
    simpa [level] using D.toSurface.isSection_level true
  have hD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  obtain ⟨T1, hT1⟩ := D.exists_piece cutm cut1 (by norm_num) (by norm_num) le_rfl hZm.2.1 sec1
  have e40 : (475 / 1232 : ℝ) = 2375 / 154 / 40 := by norm_num
  have v1 := G.value_cap hθ (T := T1) (a := 2375 / 154) (b := 40)
    (by simpa [e40] using hT1)
    (by norm_num) (by show ∀ c : Fin 1, _; intro c; fin_cases c; norm_num [ringTopBox])
    (G.hasOneHorizontal (r₀ := (1 : Fin 4)) (s₀ := 3 / 5) rfl (by norm_num)
      (by norm_num [quadHeight])
      (by
        show ∀ r : Fin 4, _
        intro r t _ _ hd
        obtain ⟨rfl, rfl, -⟩ := deriv_ringTopHeight_eq_zero hd
        exact ⟨rfl, rfl⟩))
    (e40 ▸ hZm) hY [(A, true)] [(A, true)] V' true wm wY
    (Diagram.index_of_pair (l := [(2 : Fin 4), 1, 1, 3]) (n := 1) (by decide))
  refine ⟨wX, wY, ?_⟩
  rw [planarValue_glue hθ (b := 475 / 1232) (by norm_num) (by norm_num) hT0 hT1 hD hX hZm.1 hY,
    v0, v1]
  have key : ∀ {a a₁ a₂ b b₁ b₂ : C} (i : a ≅ b) (i₁ : a₁ ≅ b₁) (i₂ : a₂ ≅ b₂)
      (x₁ : b ⟶ b₁) (x₂ : b₁ ⟶ b₂),
      (i.hom ≫ x₁ ≫ i₁.inv) ≫ i₁.hom ≫ x₂ ≫ i₂.inv = i.hom ≫ (x₁ ≫ x₂) ≫ i₂.inv := by
    intros
    simp
  exact (key _ _ _ _ _).trans
    (congrArg (fun x => (castIso signedObj wX).hom ≫ x ≫ (castIso signedObj wY).inv)
      (ringTop_bands A V V' h))

end DefectTQFT.FRS

end
