/-
Rounding arcs and the rest of a rounded chain: the arcs of the example bigons do not meet, and
two chords of the monogon that cross.
-/
import Canon.Lemmas.CurveDiagram.ArcMeets
import Canon.Lemmas.CurveDiagram.LensBigon

/-!
# Rounding arcs and the rest of a rounded chain

An arc that rounds a corner of a chain is asked to meet the rest of the rounded chain, the
stretches of the weak segments between the arcs and the arcs at the other corners, in as few
points as can be.  This file proves that an arc which meets the diagram at its two ends only
and misses the other arcs does so, that the arcs of the example bigons are disjoint, and gives a
pair of arcs that cross although one of them can be replaced by an arc that meets nothing.

* `CurveDiagram.encard_range_arc_inter_rest_le`: an arc which meets the curves of the diagram at
  its two ends only and misses the arcs at the other corners meets the rest of the rounded chain
  in as few points as any arc between the same two points.
* `CurveDiagram.range_strandPath`, `Path.range_eq_iUnion_of_pieces`: a path along a component of
  the diagram runs over the stretch between its two parameters, and a loop that runs through `k`
  paths in equal times is, as a set, their union.
* `CurveDiagram.pairwise_disjoint_range_lensArc`,
  `CurveDiagram.pairwise_disjoint_range_puncturedArc`,
  `CurveDiagram.pairwise_disjoint_range_weakBigonArc`: the two chords of the bigon of the lens, of
  the bigon of the punctured lens and of the weak bigon on the monogon do not meet.
* `CurveDiagram.crossedArc`: two chords of the circle of the monogon, both through its centre
  (`CurveDiagram.crossedArc_half`), at the two corners of the arc of the monogon run forwards and
  then backwards; `CurveDiagram.crossedChain` is this weak `2`-chain with the turns of these
  chords, and `CurveDiagram.crossedLoop` the closed curve along them.  Each chord, by itself,
  rounds its corner: the lemmas on `CurveDiagram.crossedArc` below give every condition of a
  rounding but the last.
* `CurveDiagram.squareArc`: an arc between the two ends of the first of these chords, along
  three sides of a square round the circle of the monogon.  It represents the same turn
  (`CurveDiagram.mk_squareArc_eq_mk_crossedArc`) and meets the closed disc of the monogon at its
  two ends only (`CurveDiagram.eq_of_mem_range_squareArc`).
-/

open Set Topology

namespace CurveDiagram

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P} {k : ℕ}

/-- An arc at a corner of a circuit of weak segments which meets the curves of the diagram at its
two ends only and misses the arcs at the other corners meets the rest of the rounded circuit, the
stretches of the weak segments between the arcs together with the arcs at the other corners, in
as few points as any arc between the same two points does. -/
theorem encard_range_arc_inter_rest_le {seg : Fin k → D.WeakSegment}
    (arc : ∀ i, (seg i).TurnArc (seg (finRotate k i)) true false) (i : Fin k)
    (T : (seg i).TurnArc (seg (finRotate k i)) true false) (hf : T.fst = (arc i).fst)
    (hs : T.snd = (arc i).snd)
    (hd : ∀ j, j ≠ i → Disjoint (range (arc i).arc) (range (arc j).arc))
    (h : ∀ c, ∀ s ∈ dom c, D.curve c s ∈ range (arc i).arc →
      D.curve c s = D.curve (seg i).comp (arc i).fst ∨
        D.curve c s = D.curve (seg (finRotate k i)).comp (arc i).snd) :
    (range (arc i).arc ∩
      ((⋃ j, D.curve (seg j).comp '' uIcc (arc ((finRotate k).symm j)).snd (arc j).fst) ∪
        ⋃ (j) (_ : j ≠ i), range (arc j).arc)).encard ≤
    (range T.arc ∩
      ((⋃ j, D.curve (seg j).comp '' uIcc (arc ((finRotate k).symm j)).snd (arc j).fst) ∪
        ⋃ (j) (_ : j ≠ i), range (arc j).arc)).encard := by
  refine (arc i).encard_range_arc_inter_le T hf hs
    (.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ right_mem_uIcc⟩)) (.inl (mem_iUnion.2
      ⟨finRotate k i, (arc i).snd, ?_, rfl⟩)) ?_
  · rw [Equiv.symm_apply_apply]
    exact left_mem_uIcc
  · rintro z ⟨hz, hz' | hz'⟩
    · obtain ⟨j, s, -, rfl⟩ := mem_iUnion.1 hz'
      obtain ⟨c, s', hs', e⟩ := mem_iUnion.1 (curve_apply_mem_support D (seg j).comp s)
      rw [← curve_of_mem_dom D hs'] at e
      rw [← e] at hz ⊢
      exact h c s' hs' hz
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz'
      exact absurd hzj (disjoint_left.1 (hd j hj) hz)

/-- The path along a component of a curve diagram between two parameters runs over the stretch
of the component between them. -/
theorem range_strandPath (c : Fin D.nA ⊕ Fin D.nL) (a b : ℝ) :
    range (D.strandPath c a b) = D.curve c '' uIcc a b := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨AffineMap.lineMap a b (t : ℝ), mem_image_of_mem _ t.2, ?_⟩
    rw [AffineMap.lineMap_apply_ring', add_comm]
    rfl
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [AffineMap.lineMap_apply_ring', add_comm]
    rfl

/-- A loop which runs through `k` paths one after the other, each in one of `k` equal parts of
its time, is, as a set, the union of these paths. -/
theorem _root_.Path.range_eq_iUnion_of_pieces {X : Type*} [TopologicalSpace X] {n : ℕ}
    (hn : n ≠ 0) {x : X} (γ : Path x x) {a b : Fin n → X} (p : ∀ i, Path (a i) (b i))
    (h : ∀ (i : Fin n) (t s : unitInterval), (s : ℝ) = (i + t) / n → γ s = p i t) :
    range γ = ⋃ i, range (p i) := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨i, t, hs⟩ := unitInterval.exists_fin_add_div hn s
    exact mem_iUnion.2 ⟨i, t, (h i t s hs).symm⟩
  · intro hz
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    have hn' : (0 : ℝ) < n := by positivity
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    exact ⟨⟨(i + t) / n, div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) hn'.le,
      (div_le_one hn').2 (by linarith [t.2.2])⟩, h i t _ rfl⟩

end General

/-- A relation on `Fin 2` that holds between `0` and `1`, both ways, holds between any two
different indices. -/
theorem pairwise_fin_two {r : Fin 2 → Fin 2 → Prop} (h : r 0 1) (h' : r 1 0) : Pairwise r := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h
  · exact h'
  · exact absurd rfl hij

/-! ### The arcs of the example bigons -/

/-- The two chords of the bigon of the lens do not meet: they lie on the lines `re z = 1 / 2`
and `re z = -1 / 2`. -/
theorem pairwise_disjoint_range_lensArc :
    Pairwise fun i j ↦ Disjoint (range (lensArc i).arc) (range (lensArc j).arc) := by
  have h : Disjoint (range (lensArc 0).arc) (range (lensArc 1).arc) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have h1 := (lensLoop_right u).1
    have h2 := (lensLoop_left v).1
    rw [hv, h1] at h2
    norm_num at h2
  exact pairwise_fin_two h h.symm

/-- The two chords of the bigon of the punctured lens, those of the lens, do not meet. -/
theorem pairwise_disjoint_range_puncturedArc :
    Pairwise fun i j ↦ Disjoint (range (puncturedArc i).arc) (range (puncturedArc j).arc) :=
  pairwise_fin_two (pairwise_disjoint_range_lensArc (by decide : (0 : Fin 2) ≠ 1))
    (pairwise_disjoint_range_lensArc (by decide : (1 : Fin 2) ≠ 0))

/-- The two chords of the weak bigon on the monogon do not meet: the first lies below the real
axis and the second above it. -/
theorem pairwise_disjoint_range_weakBigonArc :
    Pairwise fun i j ↦ Disjoint (range (weakBigonArc i).arc) (range (weakBigonArc j).arc) := by
  have h : Disjoint (range (weakBigonArc 0).arc) (range (weakBigonArc 1).arc) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have h1 : ((weakBigonArc 0).arc u).im < 0 :=
      linePath_mem (convex_halfSpace_im_lt 0)
        (im_curve_monogonArc_neg _ (s := 5 / 6) ⟨by norm_num, by norm_num⟩)
        (im_curve_monogonArc_neg _ (s := 11 / 12) ⟨by norm_num, by norm_num⟩) u
    have h2 : 0 < ((weakBigonArc 1).arc v).im :=
      linePath_mem (convex_halfSpace_im_gt 0)
        (im_curve_monogonArc_pos _ (s := 1 / 6) ⟨by norm_num, by norm_num⟩)
        (im_curve_monogonArc_pos _ (s := 1 / 12) ⟨by norm_num, by norm_num⟩) v
    rw [hv] at h2
    exact lt_asymm h1 h2
  exact pairwise_fin_two h h.symm

/-! ### Two chords of the monogon that cross -/

/-- Two points of the circle of the monogon half a turn apart are opposite: their sum is twice
the centre `1`. -/
theorem curve_monogonArc_add_half (c c' : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    monogonArc.curve c s + monogonArc.curve c' (s + 1 / 2) = 2 := by
  rw [curve_monogonArc c ⟨hs.1, by linarith [hs.2]⟩,
    curve_monogonArc c' ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((s + 1 / 2 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * s + Real.pi * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- The middle of a straight path is the middle of its two ends. -/
theorem linePath_half (p q : ℂ) :
    linePath p q ⟨1 / 2, by norm_num, by norm_num⟩ = (p + q) / 2 := by
  change p + ((1 / 2 : ℝ) : ℂ) • (q - p) = _
  rw [smul_eq_mul]
  push_cast
  ring

/-- Two arcs at the marked point of the monogon along chords of its circle that cross, at the
two corners of the arc of the monogon run forwards and then backwards.  Where the arc run
forwards ends, the chord leads from the point of parameter `3 / 4` to the point of parameter
`1 / 4`; where the arc run backwards ends, the chord leads from the point of parameter `1 / 8`
to the point of parameter `5 / 8`.  Both chords are diameters of the circle. -/
noncomputable def crossedArc (i : Fin 2) :
    (weakBigonSeg i).TurnArc (weakBigonSeg (finRotate 2 i)) true false :=
  chordTurnArc _ _ true false (![3 / 4, 1 / 8] i) (![1 / 4, 5 / 8] i)
    (by fin_cases i <;> constructor <;> norm_num) (by fin_cases i <;> constructor <;> norm_num)

/-- The arc of the monogon run forwards and then backwards, as a weak `2`-chain, with the turns
of the two chords `CurveDiagram.crossedArc` at its two corners. -/
noncomputable def crossedChain : monogonArc.WeakKChain 2 where
  seg := weakBigonSeg
  loop h := absurd h two_ne_zero
  junction i := (curve_endpoint_weakSegment_monogonArc (weakBigonSeg i) true).trans
    (curve_endpoint_weakSegment_monogonArc (weakBigonSeg (finRotate 2 i)) false).symm
  turn i _ := Quot.mk _ (crossedArc i)

/-- The two chords `CurveDiagram.crossedArc` cross: each of them passes through the centre `1`
of the circle of the monogon at the middle of its time. -/
theorem crossedArc_half (i : Fin 2) :
    (crossedArc i).arc ⟨1 / 2, by norm_num, by norm_num⟩ = 1 := by
  fin_cases i
  · change linePath (monogonArc.curve _ (3 / 4)) (monogonArc.curve _ (1 / 4)) _ = 1
    rw [linePath_half, add_comm, show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num,
      curve_monogonArc_add_half _ _ ⟨by norm_num, by norm_num⟩]
    norm_num
  · change linePath (monogonArc.curve _ (1 / 8)) (monogonArc.curve _ (5 / 8)) _ = 1
    rw [linePath_half, show (5 / 8 : ℝ) = 1 / 8 + 1 / 2 by norm_num,
      curve_monogonArc_add_half _ _ ⟨by norm_num, by norm_num⟩]
    norm_num

/-- Along each weak segment of the chain `CurveDiagram.crossedChain`, the chord of the previous
corner arrives before the point where the chord of the next corner leaves. -/
theorem snd_crossedArc_mem (i : Fin 2) :
    (crossedArc ((finRotate 2).symm i)).snd ∈
      uIcc (weakBigonSeg i).src (crossedArc i).fst \ {(crossedArc i).fst} := by
  fin_cases i
  · change (5 / 8 : ℝ) ∈ uIcc (0 : ℝ) (3 / 4) \ {3 / 4}
    rw [uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · change (1 / 4 : ℝ) ∈ uIcc (1 : ℝ) (1 / 8) \ {1 / 8}
    rw [uIcc_of_ge (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Each of the two corners of the chain `CurveDiagram.crossedChain` is rounded along its chord
without double point. -/
theorem exists_injective_corner_crossedArc (i : Fin 2) :
    ∃ c ∈ uIcc (crossedArc ((finRotate 2).symm i)).snd (crossedArc i).fst \
        {(crossedArc i).fst},
      ∃ d ∈ uIcc (crossedArc i).snd (crossedArc (finRotate 2 i)).fst \
          {(crossedArc i).snd},
        Function.Injective
          ((monogonArc.strandPath (weakBigonSeg i).comp c (crossedArc i).fst).trans
            ((crossedArc i).arc.trans (monogonArc.strandPath
              (weakBigonSeg (finRotate 2 i)).comp (crossedArc i).snd d))) := by
  fin_cases i
  · refine ⟨11 / 16, ?_, 3 / 16, ?_, injective_corner_chord _ _ (a := 3 / 4) (b := 1 / 4)
      (a₀ := 11 / 16) (b₀ := 3 / 16) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ?_⟩
    · change (11 / 16 : ℝ) ∈ uIcc (5 / 8 : ℝ) (3 / 4) \ {3 / 4}
      rw [uIcc_of_le (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · change (3 / 16 : ℝ) ∈ uIcc (1 / 4 : ℝ) (1 / 8) \ {1 / 4}
      rw [uIcc_of_ge (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · rw [uIcc_of_le (by norm_num), uIcc_of_ge (by norm_num)]
      exact disjoint_left.2 fun x hx hx' ↦ by
        have h1 := hx.1
        have h2 := hx'.2
        norm_num at h1 h2
        linarith
  · refine ⟨3 / 16, ?_, 11 / 16, ?_, injective_corner_chord _ _ (a := 1 / 8) (b := 5 / 8)
      (a₀ := 3 / 16) (b₀ := 11 / 16) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ?_⟩
    · change (3 / 16 : ℝ) ∈ uIcc (1 / 4 : ℝ) (1 / 8) \ {1 / 8}
      rw [uIcc_of_ge (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · change (11 / 16 : ℝ) ∈ uIcc (5 / 8 : ℝ) (3 / 4) \ {5 / 8}
      rw [uIcc_of_le (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · rw [uIcc_of_ge (by norm_num), uIcc_of_le (by norm_num)]
      exact disjoint_left.2 fun x hx hx' ↦ by
        have h1 := hx.2
        have h2 := hx'.1
        norm_num at h1 h2
        linarith

/-- The discs of the chords `CurveDiagram.crossedArc` contain no crossing: the monogon has
none. -/
theorem cross_inter_nhd_crossedArc (i : Fin 2) :
    monogonArc.cross ∩ (crossedArc i).nhd ⊆
      {monogonArc.curve (weakBigonSeg i).comp (weakBigonSeg i).tgt} := by
  rw [cross_monogonArc, empty_inter]
  exact empty_subset _

/-- A point of the arc of the monogon on one of the chords `CurveDiagram.crossedArc` is one of
the two ends of this chord. -/
theorem curve_monogonArc_eq_of_mem_range_crossedArc (i : Fin 2)
    (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (h : monogonArc.curve c s ∈ range (crossedArc i).arc) :
    monogonArc.curve c s = monogonArc.curve (weakBigonSeg i).comp (crossedArc i).fst ∨
      monogonArc.curve c s =
        monogonArc.curve (weakBigonSeg (finRotate 2 i)).comp (crossedArc i).snd :=
  curve_monogonArc_eq_of_mem_range (crossedArc i) (fun _ ht ↦
    eq_zero_or_eq_one_of_norm_chordTurnArc _ _ _ _ _ _ (by fin_cases i <;> norm_num) ht) c h

/-! ### An arc round the circle of the monogon -/

/-- The part of the closed disc of centre `2` and radius `4` on the left of the line
`re z = 3 / 2`: a convex set which misses the marked point `2`. -/
def wideLeftDisc : Set ℂ := Metric.closedBall 2 4 ∩ {z | z.re ≤ 3 / 2}

/-- The set `CurveDiagram.wideLeftDisc` is convex. -/
theorem convex_wideLeftDisc : Convex ℝ wideLeftDisc :=
  (convex_closedBall 2 4).inter (convex_halfSpace_re_le _)

/-- A criterion for a point to lie in `CurveDiagram.wideLeftDisc`. -/
theorem mem_wideLeftDisc {z : ℂ} (h : |z.re - 2| + |z.im| ≤ 4) (h' : z.re ≤ 3 / 2) :
    z ∈ wideLeftDisc := by
  refine ⟨mem_closedBall_iff_norm.2 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_), h'⟩
  simpa using h

/-- The set `CurveDiagram.wideLeftDisc` lies in the closed disc of centre `2` and radius `4`,
away from its centre. -/
theorem mem_closedBall_of_mem_wideLeftDisc {z : ℂ} (h : z ∈ wideLeftDisc) :
    z ∈ Metric.closedBall (2 : ℂ) 4 ∧ z ≠ 2 :=
  ⟨h.1, fun e ↦ by
    have h2 : z.re ≤ 3 / 2 := h.2
    rw [e] at h2
    norm_num at h2⟩

/-- A path from `1 - i` to `1 + i` along three sides of the square with corners `±1 ± i`, round
the left of the circle of the monogon. -/
noncomputable def squarePath : Path (1 - Complex.I) (1 + Complex.I) :=
  (linePath (1 - Complex.I) (-1 - Complex.I)).trans
    ((linePath (-1 - Complex.I) (-1 + Complex.I)).trans (linePath (-1 + Complex.I) (1 + Complex.I)))

/-- The path along the square stays in `CurveDiagram.wideLeftDisc`. -/
theorem squarePath_mem (t : unitInterval) : squarePath t ∈ wideLeftDisc := by
  have h1 : (1 - Complex.I : ℂ) ∈ wideLeftDisc :=
    mem_wideLeftDisc (by norm_num [abs_of_neg]) (by norm_num)
  have h2 : (-1 - Complex.I : ℂ) ∈ wideLeftDisc :=
    mem_wideLeftDisc (by norm_num [abs_of_neg]) (by norm_num)
  have h3 : (-1 + Complex.I : ℂ) ∈ wideLeftDisc :=
    mem_wideLeftDisc (by norm_num [abs_of_neg]) (by norm_num)
  have h4 : (1 + Complex.I : ℂ) ∈ wideLeftDisc :=
    mem_wideLeftDisc (by norm_num [abs_of_neg]) (by norm_num)
  exact Path.trans_mem (linePath_mem convex_wideLeftDisc h1 h2)
    (Path.trans_mem (linePath_mem convex_wideLeftDisc h2 h3)
      (linePath_mem convex_wideLeftDisc h3 h4)) t

/-- The path along the square meets the closed disc of the monogon, of centre `1` and radius
`1`, at its two ends only. -/
theorem eq_of_mem_range_squarePath {z : ℂ} (hz : z ∈ range squarePath) (h : ‖z - 1‖ ≤ 1) :
    z = 1 - Complex.I ∨ z = 1 + Complex.I := by
  have key : ∀ w : ℂ, ‖w - 1‖ ≤ 1 → (w.re - 1) ^ 2 + w.im ^ 2 ≤ 1 := fun w hw ↦ by
    have h1 := pow_le_one₀ (norm_nonneg _) hw (n := 2)
    rwa [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero, ← sq, ← sq] at h1
  rw [squarePath, Path.trans_range, Path.trans_range] at hz
  rcases hz with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have h1 := key _ h
    rw [re_linePath, im_linePath] at h1
    norm_num at h1
    exact .inl (by rw [h1, Path.source])
  · have h1 := key _ h
    rw [re_linePath, im_linePath] at h1
    norm_num at h1
    nlinarith [sq_nonneg (-1 + (u : ℝ) * 2)]
  · have h1 := key _ h
    rw [re_linePath, im_linePath] at h1
    norm_num at h1
    have hu : u = 1 := Subtype.ext (by
      change (u : ℝ) = 1
      linarith)
    exact .inr (by rw [hu, Path.target])

/-- The arc at the marked point of the monogon along three sides of the square with corners
`±1 ± i`, between the two ends of the first of the chords `CurveDiagram.crossedArc`: it leaves
the arc of the monogon run forwards at the parameter `3 / 4` and reaches the arc run backwards
at the parameter `1 / 4`, inside the closed disc of centre `2` and radius `4`. -/
noncomputable def squareArc :
    (weakBigonSeg 0).TurnArc (weakBigonSeg (finRotate 2 0)) true false :=
  .mk (Metric.closedBall 2 4) (3 / 4) (1 / 4)
    (squarePath.cast (curve_monogonArc_three_quarters _) (curve_monogonArc_quarter _))
    ⟨isClosedDisc_closedBall 2 (by norm_num), by
      rw [curve_endpoint_weakSegment_monogonArc]
      exact Metric.closedBall_mem_nhds _ (by norm_num), by
      rw [curve_endpoint_weakSegment_monogonArc]
      exact fun x hx ↦ Finset.mem_singleton.1 hx.1,
      (curve_endpoint_weakSegment_monogonArc _ false).trans
        (curve_endpoint_weakSegment_monogonArc _ true).symm, by
      change (3 / 4 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {1}
      rw [uIcc_of_le zero_le_one]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by
      change (1 / 4 : ℝ) ∈ uIcc (1 : ℝ) 0 \ {1}
      rw [uIcc_of_ge zero_le_one]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
      image_subset_iff.2 fun s _ ↦ Metric.closedBall_subset_closedBall (by norm_num)
        (curve_monogonArc_mem_closedBall _ s),
      image_subset_iff.2 fun s _ ↦ Metric.closedBall_subset_closedBall (by norm_num)
        (curve_monogonArc_mem_closedBall _ s), by
      rintro _ ⟨t, rfl⟩
      exact ⟨(mem_closedBall_of_mem_wideLeftDisc (squarePath_mem t)).1, fun h ↦
        (mem_closedBall_of_mem_wideLeftDisc (squarePath_mem t)).2 (Finset.mem_singleton.1 h)⟩⟩

/-- A point of the arc along the square in the closed disc of the monogon is one of its two
ends. -/
theorem eq_of_mem_range_squareArc {z : ℂ} (hz : z ∈ range squareArc.arc) (h : ‖z - 1‖ ≤ 1) :
    z = squareArc.arc 0 ∨ z = squareArc.arc 1 := by
  obtain ⟨t, rfl⟩ := hz
  rcases eq_of_mem_range_squarePath ⟨t, rfl⟩ h with e | e
  · exact .inl (e.trans squarePath.source.symm)
  · exact .inr (e.trans squarePath.target.symm)

/-- The arc along the square represents the same turn as the first of the chords
`CurveDiagram.crossedArc`: the two arcs have the same ends and lie in a convex part of the disc
of the first which misses the marked point. -/
theorem mk_squareArc_eq_mk_crossedArc :
    Quot.mk WeakSegment.TurnArc.Slides squareArc = Quot.mk _ (crossedArc 0) := by
  have h1 : (1 - Complex.I : ℂ) ∈ wideLeftDisc :=
    mem_wideLeftDisc (by norm_num [abs_of_neg]) (by norm_num)
  have h4 : (1 + Complex.I : ℂ) ∈ wideLeftDisc :=
    mem_wideLeftDisc (by norm_num [abs_of_neg]) (by norm_num)
  have ha : ∀ t, monogonArc.strandPath (weakBigonSeg 0).comp squareArc.fst (crossedArc 0).fst t ∈
      wideLeftDisc := by
    intro t
    change monogonArc.curve (weakBigonSeg 0).comp ((3 / 4 : ℝ) + t * (3 / 4 - 3 / 4)) ∈
      wideLeftDisc
    rw [sub_self, mul_zero, add_zero, curve_monogonArc_three_quarters]
    exact h1
  have hb : ∀ t, monogonArc.strandPath (weakBigonSeg (finRotate 2 0)).comp (crossedArc 0).snd
      squareArc.snd t ∈ wideLeftDisc := by
    intro t
    change monogonArc.curve (weakBigonSeg (finRotate 2 0)).comp
      ((1 / 4 : ℝ) + t * (1 / 4 - 1 / 4)) ∈ wideLeftDisc
    rw [sub_self, mul_zero, add_zero, curve_monogonArc_quarter]
    exact h4
  have hc : ∀ t, (crossedArc 0).arc t ∈ wideLeftDisc := by
    intro t
    change linePath (monogonArc.curve _ (3 / 4)) (monogonArc.curve _ (1 / 4)) t ∈ wideLeftDisc
    rw [curve_monogonArc_three_quarters, curve_monogonArc_quarter]
    exact linePath_mem convex_wideLeftDisc h1 h4 t
  obtain ⟨F, hF⟩ := exists_homotopy_of_convex convex_wideLeftDisc squareArc.arc
    ((monogonArc.strandPath (weakBigonSeg 0).comp squareArc.fst (crossedArc 0).fst).trans
      ((crossedArc 0).arc.trans (monogonArc.strandPath (weakBigonSeg (finRotate 2 0)).comp
        (crossedArc 0).snd squareArc.snd))) (fun t ↦ squarePath_mem t)
    (Path.trans_mem ha (Path.trans_mem hc hb))
  exact Quot.sound ⟨Metric.closedBall_subset_closedBall (by norm_num), F, fun x ↦
    ⟨(mem_closedBall_of_mem_wideLeftDisc (hF x)).1, fun h ↦
      (mem_closedBall_of_mem_wideLeftDisc (hF x)).2 (Finset.mem_singleton.1 h)⟩⟩

/-- An arc at the marked point of the monogon which meets the circle of the monogon at its two
ends only meets every part of the circle that contains these two ends in as few points as any
arc between the same two points. -/
theorem encard_range_inter_le_of_subset_sphere {σ τ : monogonArc.WeakSegment} {e₁ e₂ : Bool}
    (T T' : σ.TurnArc τ e₁ e₂) (hT : ∀ t : unitInterval, ‖T.arc t - 1‖ = 1 → t = 0 ∨ t = 1)
    (hf : T'.fst = T.fst) (hs : T'.snd = T.snd) {X : Set ℂ} (hX : X ⊆ Metric.sphere 1 1)
    (h0 : monogonArc.curve σ.comp T.fst ∈ X) (h1 : monogonArc.curve τ.comp T.snd ∈ X) :
    (range T.arc ∩ X).encard ≤ (range T'.arc ∩ X).encard := by
  refine WeakSegment.TurnArc.encard_range_arc_inter_le T T' hf hs h0 h1 ?_
  rintro _ ⟨⟨t, rfl⟩, hz⟩
  rcases hT t (mem_sphere_iff_norm.1 (hX hz)) with rfl | rfl
  · exact .inl T.arc.source
  · exact .inr T.arc.target

/-- The chords `CurveDiagram.crossedArc` lie in the closed disc of the monogon, of centre `1`
and radius `1`. -/
theorem norm_crossedArc_sub_le (i : Fin 2) (t : unitInterval) :
    ‖(crossedArc i).arc t - 1‖ ≤ 1 :=
  mem_closedBall_iff_norm.1 (linePath_mem (convex_closedBall (1 : ℂ) 1)
    (mem_closedBall_iff_norm.2 (norm_curve_monogonArc_sub _ _).le)
    (mem_closedBall_iff_norm.2 (norm_curve_monogonArc_sub _ _).le) t)

/-- An arc at the marked point of the monogon, between any two of its weak segments, leaves the
first and reaches the second strictly between the two ends of the arc of the monogon. -/
theorem fst_mem_Ioo_and_snd_mem_Ioo {σ τ : monogonArc.WeakSegment} {e₁ e₂ : Bool}
    (T : σ.TurnArc τ e₁ e₂) : T.fst ∈ Ioo (0 : ℝ) 1 ∧ T.snd ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ {ρ : monogonArc.WeakSegment} {s : ℝ}, s ∈ uIcc ρ.src ρ.tgt →
      monogonArc.curve ρ.comp s ∉ ({2} : Finset ℂ) → s ∈ Ioo (0 : ℝ) 1 := by
    intro ρ s hs hP
    rw [uIcc_weakSegment_monogonArc] at hs
    refine ⟨lt_of_le_of_ne hs.1 fun h0 ↦ hP ?_, lt_of_le_of_ne hs.2 fun h1 ↦ hP ?_⟩
    · rw [← h0, curve_monogonArc_zero]
      exact Finset.mem_singleton_self _
    · rw [h1, curve_monogonArc_one]
      exact Finset.mem_singleton_self _
  exact ⟨key T.fst_mem.1 T.curve_fst_notMem, key T.snd_mem.1 T.curve_snd_notMem⟩

/-- The closed curve along the chords `CurveDiagram.crossedArc`: forwards along the circle of
the monogon from the parameter `5 / 8` to the parameter `3 / 4`, along a diameter to the point
of parameter `1 / 4`, backwards along the circle to the parameter `1 / 8`, and along a diameter
back to the point of parameter `5 / 8`. -/
noncomputable def crossedLoop :
    Path (monogonArc.curve (weakBigonSeg 0).comp (crossedArc 1).snd)
      (monogonArc.curve (weakBigonSeg 0).comp (crossedArc 1).snd) :=
  ((monogonArc.strandPath (weakBigonSeg 0).comp (crossedArc 1).snd (crossedArc 0).fst).trans
    (crossedArc 0).arc).trans
      (((monogonArc.strandPath (weakBigonSeg 1).comp (crossedArc 0).snd
        (crossedArc 1).fst).trans (crossedArc 1).arc).cast rfl rfl)

end CurveDiagram
