/-
The filling moved by the turn about a gap, read in a column.
-/
import Canon.DGGPR.StateSpace.Proofs.Twists.FeetColumn

/-!
# The turn about a gap in a column

The two feet beside a gap can be taken as the middle part of the row on the coupon of a filling,
and then the turn about the gap is, near the graph, the turn of their block in a column.  So the
filling moved by the twist about the gap oval shows the coupon followed by the turn of the feet.

## Main results

* `FieldTheoryResults.DGGPR.exists_figure_movedFilling_gap`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function DGGPR
open DGGPR.StateSpace DGGPR.Spanning
open DefectTQFT.RT (IsRestingAngle)
open DefectTQFT.HandlebodyModel (HandlebodyDiffeo gapTurn gapMiddle gapMiddle_pos gapMiddle_le
  graphPoints graphPoints_gap IsTurnNearGraph differentiableAt_of_isTurnNearGraph cubeToSpace cubeToSpace_xinv footAbscissa
  footAbscissa_lt footAbscissa_two_mul footAbscissa_two_mul_add_one footLabel
  footRow_eq_map)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ}

/-- Left of `1` the turn is the identity. -/
theorem gapTurn_eventuallyEq_of_left (j : ℕ) {q : ℝ × ℝ × ℝ} (h : q.1 < 1) :
    gapTurn j =ᶠ[𝓝 q] id := by
  refine slabTurn_eventuallyEq (m := gapMiddle j) (Or.inl ?_)
  rw [lt_abs]
  right
  simp only [gapMiddle]
  linarith [Nat.cast_nonneg (α := ℝ) j]

variable {C : Type u} {s : Shrink}

/-- The abscissa of an end on the coupon is that of a foot beside the gap or far from it. -/
theorem abs_fillingLeg_sub {row : List (C × Bool)} {X : Fin (g + 1) → C} (j : Fin g)
    {a : ℝ × C × Bool} (ha : a ∈ fillingLegs g s row X) :
    |a.1 - gapMiddle j| = 1 / 20 ∨ 1 / 10 < |a.1 - gapMiddle j| := by
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    refine Or.inr (lt_abs.2 (Or.inr ?_))
    have := (abs_le.1 (abs_rowSpot_le (s := s) row.length i)).2
    simp only [gapMiddle]
    linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
    have el := footAbscissa_two_mul_add_one (j : ℕ)
    have er := footAbscissa_two_mul ((j : ℕ) + 1)
    push_cast at er
    rcases lt_trichotomy n (2 * (j : ℕ) + 1) with h | rfl | h
    · refine Or.inr (lt_abs.2 (Or.inr ?_))
      have : footAbscissa n ≤ footAbscissa (2 * j) := by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with rfl | h'
        · exact le_rfl
        · exact (footAbscissa_lt h').le
      rw [footAbscissa_two_mul] at this
      simp only [gapMiddle]
      linarith
    · refine Or.inl ?_
      rw [el, gapMiddle, show 3 * ((j : ℕ) + 1 : ℝ) + 29 / 20 - (3 * ((j : ℕ) + 1 : ℝ) + 3 / 2) =
        -(1 / 20) by ring]
      norm_num
    rcases eq_or_lt_of_le (show 2 * ((j : ℕ) + 1) ≤ n by omega) with rfl | h'
    · refine Or.inl ?_
      rw [er, gapMiddle, show 3 * ((j : ℕ) + 1 + 1 : ℝ) - 29 / 20 -
        (3 * ((j : ℕ) + 1 : ℝ) + 3 / 2) = 1 / 20 by ring]
      norm_num
    · refine Or.inr (lt_abs.2 (Or.inl ?_))
      have : footAbscissa (2 * ((j : ℕ) + 1) + 1) ≤ footAbscissa n := by
        rcases eq_or_lt_of_le (show 2 * ((j : ℕ) + 1) + 1 ≤ n by omega) with rfl | h''
        · exact le_rfl
        · exact (footAbscissa_lt h'').le
      rw [footAbscissa_two_mul_add_one] at this
      push_cast at this
      simp only [gapMiddle]
      linarith

/-- **The bracketing and the column at a gap**: the two feet beside the gap in the middle. -/
theorem exists_gapColumn (row : List (C × Bool)) (X : Fin (g + 1) → C) (j : Fin g) :
    ∃ (L P R : FreeMonoidalCategory (C × Bool)) (A h : ℝ → ℝ),
      RibbonDiagramB.ends (L.tensor (P.tensor R)) = row ++ (List.range (2 * (g + 1))).map
          (footLabel X) ∧
      (RibbonDiagramB.ends L).length = row.length + (2 * j + 1) ∧
      (RibbonDiagramB.ends P).length = 2 ∧
      (∀ b ∈ rowSpots P, b.1 ∈ Icc (1 / 5 : ℝ) (4 / 5)) ∧ IsColumn g A h ∧
      (∀ y ∈ Icc (11 / 20 : ℝ) (7 / 10), A y = gapMiddle j + 4 / 5 * (y - 5 / 8)) ∧
      (rowSpots (L.tensor (P.tensor R))).map (fun b => (A b.1, b.2)) =
        fillingLegs g s row X := by
  have hj := j.2
  let P : FreeMonoidalCategory (C × Bool) :=
    (FreeMonoidalCategory.of (footLabel X (2 * j + 1))).tensor (.of (footLabel X (2 * j + 2)))
  have hPs : rowSpots P =
      [(1 / 4, footLabel X (2 * j + 1)), (3 / 4, footLabel X (2 * j + 2))] := by
    simp [P, rowSpots, RibbonDiagramB.places, RibbonDiagramB.ends, Block.app, Block.one,
      Block.comp, Block.lHalf, Block.rHalf, Block.rect, Block.lin]
    norm_num
  have hPb : ∀ c ∈ rowSpots P, c.1 ∈ Icc (1 / 5 : ℝ) (4 / 5) := by
    rw [hPs]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    norm_num
  have el := footAbscissa_two_mul_add_one (j : ℕ)
  have er := footAbscissa_two_mul ((j : ℕ) + 1)
  push_cast at er
  rw [show 2 * ((j : ℕ) + 1) = 2 * (j : ℕ) + 2 by ring] at er
  obtain ⟨L, R, A, h, hends, hL, hc, haff, hlegs⟩ := exists_feetColumn (s := s) row X
    (n₀ := 2 * (j : ℕ) + 1) (len := 2) (by omega) P (gapMiddle j)
    (by
      rw [hPs, show List.range' (2 * (j : ℕ) + 1) 2 = [2 * (j : ℕ) + 1, 2 * (j : ℕ) + 2] from rfl]
      simp only [List.map_cons, List.map_nil, el, er, gapMiddle]
      norm_num
      constructor <;> ring)
    hPb ⟨by simp only [gapMiddle]; linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)],
      by linarith [gapMiddle_le j]⟩
    (fun n hn => by
      have := footAbscissa_le (Nat.lt_succ_iff.1 hn)
      rw [footAbscissa_two_mul] at this
      simp only [gapMiddle]
      linarith)
    (fun n hn => by
      have := footAbscissa_le (show 2 * ((j : ℕ) + 1) + 1 ≤ n by omega)
      rw [footAbscissa_two_mul_add_one] at this
      push_cast at this
      simp only [gapMiddle]
      linarith)
  exact ⟨L, P, R, A, h, hends, hL, rfl, hPb, hc, haff, hlegs⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {row : List (C × Bool)} {X : Fin (g + 1) → C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends on the coupon of a filling. -/
theorem fillingRow_eq_map :
    fillingRow g row X = row ++ (List.range (2 * (g + 1))).map (footLabel X) :=
  congrArg (row ++ ·) (footRow_eq_map X)

omit C in
/-- The ribbons to the points of a row lie left of `1`. -/
theorem rowMap_rowStrand_fst (n : ℕ) (i : Fin n) (t : ℝ) :
    (rowMap g s (Handlebody.rowStrand g n i t)).1 < 1 := by
  have e : (rowMap g s (Handlebody.rowStrand g n i t)).1 =
      s.extend (Handlebody.rowPlace n i) := by
    show s.extend ((3 * g + 6) * Handlebody.xinv g (Handlebody.rowPlace n i) - 3 / 2) = _
    congr 1
    rw [Handlebody.xinv]
    field_simp
    ring
  rw [e, s.extend_of_abs_le (abs_rowPlace_lt n i).le]
  exact rowSpot_fst_lt_one (s := s) n i

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The coupon of a filling is the coupon of the loops, as a set. -/
theorem rowMap_handleSquare_mem_graphPoints (q : unitSquare) :
    rowMap g s (Handlebody.handleSquare g q) ∈ graphPoints g := by
  have hq := q.2
  have hW : (0 : ℝ) < 3 * g + 567 / 100 := by positivity
  set x := s.extend ((3 * g + 6) * (Handlebody.handleSquare g q).1 - 3 / 2)
  have hx : x ∈ Icc (-(6 / 5) : ℝ) (3 * g + 447 / 100) := by
    have e : (3 * (g : ℝ) + 6) * (Handlebody.handleSquare g q).1 - 3 / 2 =
        -(6 / 5) + (q : ℝ × ℝ).1 * (3 * g + 567 / 100) := by
      simp only [Handlebody.handleSquare, Handlebody.xinv]
      field_simp
      ring
    have hm := s.strictMono_extend.monotone
    constructor
    · refine le_trans (le_of_eq ?_) (hm (show -(6 / 5 : ℝ) ≤ _ by rw [e]; nlinarith [hq.1.1]))
      rw [s.extend_of_le_abs (by norm_num)]
    · refine le_trans (hm (show _ ≤ 3 * (g : ℝ) + 447 / 100 by rw [e]; nlinarith [hq.1.2]))
        (le_of_eq ?_)
      rw [s.extend_of_le_abs (le_abs.2 (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) g])))]
  refine ⟨Handlebody.handleSquare g ((x + 6 / 5) / (3 * g + 567 / 100), (q : ℝ × ℝ).2),
    Or.inr ⟨((x + 6 / 5) / (3 * g + 567 / 100), (q : ℝ × ℝ).2),
      ⟨⟨div_nonneg (by linarith [hx.1]) hW.le, (div_le_one hW).2 (by linarith [hx.2])⟩, hq.2⟩,
      rfl⟩, ?_⟩
  rw [rowMap_of_le g s (p := Handlebody.handleSquare g q) rfl
    (by simp only [Handlebody.handleSquare]; linarith [hq.2.2])]
  simp only [Handlebody.handleSquare, cubeToSpace_xinv]
  refine Prod.ext ?_ rfl
  show -(6 / 5) + _ = x
  rw [div_mul_cancel₀ _ hW.ne']
  ring

/-- Where a turn near the graph applies, the diffeomorphism is the turn. -/
theorem apply_ofSpace_of_turn {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ψ : HandlebodyDiffeo g}
    {q : ℝ × ℝ × ℝ} (hq : q ∈ Handlebody.openSolid g)
    (h : Handlebody.toSpace g (ψ (Handlebody.ofSpace g q)) =
      T (Handlebody.toSpace g (Handlebody.ofSpace g q))) :
    ψ (Handlebody.ofSpace g q) = Handlebody.ofSpace g (T q) := by
  rw [Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hq)] at h
  rw [← h, Handlebody.ofSpace_toSpace]

/-- **The filling moved by the turn about a gap** shows, in a column, the coupon followed by the
turn of the two feet beside the gap. -/
theorem exists_figure_movedFilling_gap (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) (j : Fin g)
    {ψ : HandlebodyDiffeo g}
    (hψ : (Handlebody.bordism g).orientation.Preserves (Handlebody.bordism g).orientation ψ)
    (hfix : ∀ w, (Handlebody.toSpace g w).1 < 3 / 2 → ψ w = w)
    (hT : IsTurnNearGraph g (gapTurn j) ψ) :
    ∃ (L P R : FreeMonoidalCategory (C × Bool))
      (hY : RibbonDiagramB.ends (L.tensor (P.tensor R)) = fillingRow g row X)
      (A h : ℝ → ℝ) (ang : ℝ → ℝ),
      (RibbonDiagramB.ends L).length = row.length + (2 * j + 1) ∧
      (RibbonDiagramB.ends P).length = 2 ∧ IsColumn g A h ∧
      (rowSpots (L.tensor (P.tensor R))).map (fun b => (A b.1, b.2)) = fillingLegs g s row X ∧
      IsRestingAngle ang ∧ ang 0 = 0 ∧ ang 1 = 2 * Real.pi ∧
      (movedFilling g s row X φ ψ hψ hfix).graph.figure =
        Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (columnRest g s row X φ A h) ⊔
          Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
            ((turnedColumn L P R (φ ≫ (rowObjIso _ hY).hom) ang).map (couponColumn A h)) := by
  obtain ⟨L, P, R, A, h, hends, hL, hPl, hP, hc, haff, hA⟩ := exists_gapColumn (s := s) row X j
  obtain ⟨hang, ha0, ha1⟩ := layerAngle_resting hc
  have hY := hends.trans fillingRow_eq_map.symm
  refine ⟨L, P, R, hY, A, h, _, hL, hPl, hc, hA, hang, ha0, ha1,
    figure_movedFilling_eq_turnedColumn hc L P R hY hA hP hang (T := gapTurn j) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun q hq => slabTurn_eventuallyEq (m := gapMiddle j)
      (Or.inr (hq.imp (fun h => h.trans_lt (by norm_num)) fun h => lt_of_lt_of_le (by norm_num) h))
  · rintro z ⟨⟨z₀, hz₀, rfl⟩, hnot⟩
    rcases mem_rowCubeFigure.1 hz₀ with ⟨i, t, -, a, -, b, -, c, rfl⟩ |
      ⟨i, t, ht, a, -, b, -, c, rfl⟩
    · exact gapTurn_eventuallyEq_of_left j (rowMap_rowStrand_fst _ i t)
    have e := (rowMap_loopStrand (s := s) (g := g) i t).eq_of_nhds
    dsimp only at hnot ⊢
    rw [e] at hnot ⊢
    have hmem : cubeToSpace g (Handlebody.loopStrand g i t) ∈ graphPoints g :=
      ⟨_, Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), rfl⟩
    set q := cubeToSpace g (Handlebody.loopStrand g i t)
    by_cases h1 : q.2.1 < -(17 / 10)
    · exact slabTurn_eventuallyEq (m := gapMiddle j) (Or.inr (Or.inl h1))
    by_cases h2 : -(13 / 10) < q.2.1
    · exact slabTurn_eventuallyEq (m := gapMiddle j) (Or.inr (Or.inr h2))
    push Not at h1 h2
    obtain ⟨hz, h3 | h3 | h3 | ⟨-, h3⟩⟩ := graphPoints_gap j hmem
    · linarith
    · linarith
    · exact slabTurn_eventuallyEq (m := gapMiddle j) (Or.inl (lt_trans (by norm_num) h3))
    · refine absurd ?_ hnot
      obtain ⟨k1, k2⟩ := abs_lt.1 (h3 h2)
      rw [show q = (q.1, q.2.1, 0) from Prod.ext rfl (Prod.ext rfl hz)]
      exact hc.mem_image_slab ⟨by linarith [gapMiddle_pos (j : ℕ)], by linarith [gapMiddle_le j]⟩
        ⟨by linarith, by linarith⟩
  · intro b hb t ht
    refine slabTurn_couponColumn_eventuallyEq hc haff ?_ (by linarith [ht.1])
    rcases abs_fillingLeg_sub j (hA ▸ List.mem_map.2 ⟨b, hb, rfl⟩ :
        (A b.1, b.2) ∈ fillingLegs g s row X) with hnear | hfar
    · -- one of the two feet
      refine Or.inl ?_
      have key : ∀ y : ℝ, y ∈ Icc (11 / 20 : ℝ) (7 / 10) →
          A b.1 = gapMiddle j + 4 / 5 * (y - 5 / 8) → b.1 = y := fun y hy e =>
        hc.strictMono_abscissa.injective (e.trans (haff y hy).symm)
      rcases (abs_eq (by norm_num)).1 hnear with e | e
      · rw [key (11 / 16) ⟨by norm_num, by norm_num⟩ (by linarith)]; norm_num
      · rw [key (9 / 16) ⟨by norm_num, by norm_num⟩ (by linarith)]; norm_num
    · -- another end
      refine Or.inr ⟨?_, hfar⟩
      rcases abs_rowSpot_sub hP hb with h' | h'
      · obtain ⟨k1, k2⟩ := abs_le.1 h'
        rw [haff _ ⟨by linarith, by linarith⟩, add_sub_cancel_left, abs_mul] at hfar
        norm_num at hfar
        linarith
      · exact h'
  all_goals
    obtain ⟨V, hV, hsub, hTV⟩ := id hT
  · rintro _ ⟨z₀, hz₀, rfl⟩
    have hs := ((mem_rowNhd_of_mem_rowCubeFigure s).1 z₀ hz₀).2
    rcases mem_rowCubeFigure.1 hz₀ with ⟨i, t, -, a, -, b, -, c, rfl⟩ |
      ⟨i, t, ht, a, -, b, -, c, rfl⟩
    · exact differentiableAt_id.congr_of_eventuallyEq
        (gapTurn_eventuallyEq_of_left j (rowMap_rowStrand_fst _ i t))
    · have e := (rowMap_loopStrand (s := s) (g := g) i t).eq_of_nhds
      dsimp only at hs ⊢
      rw [mem_preimage, e] at hs
      rw [e]
      exact differentiableAt_of_isTurnNearGraph hT
        ⟨_, Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), rfl⟩ hs
  · rintro _ ⟨z₀, hz₀, rfl⟩
    have hs := ((mem_rowNhd_of_mem_rowCubeFigure s).1 z₀ hz₀).2
    rcases mem_rowCubeFigure.1 hz₀ with ⟨i, t, -, a, -, b, -, c, rfl⟩ |
      ⟨i, t, ht, a, -, b, -, c, rfl⟩
    · have hl := rowMap_rowStrand_fst (g := g) (s := s) row.length i t
      filter_upwards [gapTurn_eventuallyEq_of_left j hl,
        (Handlebody.isOpen_openSolid g).mem_nhds hs,
        (isOpen_lt continuous_fst continuous_const).mem_nhds (show _ < (3 / 2 : ℝ) from
          hl.trans (by norm_num))] with q hq hq' hq''
      show ψ (Handlebody.ofSpace g q) = Handlebody.ofSpace g (gapTurn j q)
      rw [hq, hfix _ (by
        rwa [Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hq')])]
      rfl
    · have e := (rowMap_loopStrand (s := s) (g := g) i t).eq_of_nhds
      dsimp only at hs ⊢
      rw [mem_preimage, e] at hs
      rw [e]
      filter_upwards [(Handlebody.isOpen_openSolid g).mem_nhds hs,
        hV.mem_nhds (hsub ⟨_, Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), rfl⟩)] with q hq hq'
      exact apply_ofSpace_of_turn hq (hTV _ (by
        rwa [Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hq)]))
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ q
    have hmem := rowMap_handleSquare_mem_graphPoints (g := g) (s := s) q
    have hs : rowMap g s (Handlebody.handleSquare g q) ∈ Handlebody.openSolid g :=
      ((mem_rowNhd_of_mem_rowCubeFigure s (φ := φ)).2 _ ⟨c, rfl⟩ q).2
    exact apply_ofSpace_of_turn hs (hTV _ (by
      show Handlebody.toSpace g (Handlebody.ofSpace g
        (rowMap g s (Handlebody.handleSquare g q))) ∈ V
      rw [Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hs)]
      exact hsub hmem))

end FieldTheoryResults.DGGPR

end
