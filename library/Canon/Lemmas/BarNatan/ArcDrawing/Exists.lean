/-
Every planar arc diagram has a picture.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.InDisc
import Canon.Lemmas.BarNatan.ArcDrawing.Regions

/-!
# Every planar arc diagram has a picture

The closed arcs of a diagram are first drawn as holes with two marked points, joined to each other
outside the hole.  Then the marked points are joined inside too.

## Main results

* `RefinedNotions.nonempty_pictureOf`: the picture.
-/

open Set Metric BarNatan ArcDiagram CylinderCobordism
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ}

/-! ### Holes with two marked points -/

/-- The marked points of a hole with two marked points. -/
theorem markedPoint_two_eq (j : Fin 2) :
    markedPoint 2 j = if j = 0 then -Complex.I else Complex.I := by
  have h : ((lineHeight 2 j * Real.pi : ℝ) : ℂ) =
      if j = 0 then -(Real.pi / 2 : ℂ) else Real.pi / 2 := by
    fin_cases j <;> norm_num [lineHeight] <;> ring
  rw [markedPoint_eq, h]
  split_ifs
  · rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  · exact Complex.exp_pi_div_two_mul_I

/-- The rays of a hole with two marked points lie on a line. -/
theorem mem_spokes_two_iff {w : ℂ} : w ∈ spokes 2 ↔ w.re = 0 ∧ 2 ≤ ‖w‖ := by
  refine ⟨fun h => ⟨?_, two_le_norm_of_mem_spokes h⟩, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨j, r, -, rfl⟩ := h
    rw [markedPoint_two_eq]
    split_ifs <;> simp
  · have h3 : ‖w‖ = |w.im| := (Complex.abs_im_eq_norm.2 h1).symm
    rcases le_total 0 w.im with h4 | h4
    · refine ⟨1, ‖w‖, h2, Complex.ext ?_ ?_⟩ <;> simp [markedPoint_two_eq, h1, h3, abs_of_nonneg h4]
    · refine ⟨0, ‖w‖, h2, Complex.ext ?_ ?_⟩ <;> simp [markedPoint_two_eq, h1, h3, abs_of_nonpos h4]

/-! ### The strands -/

/-- The components of a finite union of closed connected sets, any two of which are equal or
disjoint. -/
theorem connectedComponentIn_iUnion {κ : Type*} [Finite κ] {F : κ → Set ℂ}
    (hc : ∀ i, IsClosed (F i)) (hF : ∀ i, IsPreconnected (F i))
    (hd : ∀ i j, F i = F j ∨ Disjoint (F i) (F j)) {i : κ} {z : ℂ} (hz : z ∈ F i) :
    connectedComponentIn (⋃ j, F j) z = F i := by
  have h1 : ⋃ j, F j = F i ∪ ⋃ j : {j // Disjoint (F i) (F j)}, F j := by
    ext y
    simp only [mem_iUnion, mem_union, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨j, hj⟩
      rcases hd i j with h | h
      exacts [Or.inl (h ▸ hj), Or.inr ⟨j, h, hj⟩]
    · rintro (h | ⟨j, -, hj⟩)
      exacts [⟨i, h⟩, ⟨j, hj⟩]
  rw [h1, FurtherNotions.connectedComponentIn_union_left (hc i)
    (isClosed_iUnion_of_finite fun j : {j // Disjoint (F i) (F j)} => hc j)
    (disjoint_iUnion_right.2 fun j => j.2) hz]
  exact (hF i).connectedComponentIn hz

section Picture

variable {D : ArcDiagram (Fin d) ks k} {c a : Fin d ⊕ Fin D.loops → ℂ}
  {A : ArcEnd (Fin d ⊕ Fin D.loops) (Sum.elim ks fun _ => 2) k → Set ℂ}

/-- The segment between the marked points of the hole for a closed arc. -/
def loopSegment (c a : Fin d ⊕ Fin D.loops → ℂ) (l : Fin D.loops) : Set ℂ :=
  (fun w => c (Sum.inr l) + a (Sum.inr l) * w) '' (closedBall 0 2 ∩ {w | w.re = 0})

/-- The segment is compact. -/
theorem isCompact_loopSegment (l : Fin D.loops) : IsCompact (loopSegment c a l) :=
  ((isCompact_closedBall _ _).inter_right
    (isClosed_eq Complex.continuous_re continuous_const)).image (by fun_prop)

/-- The segment is connected. -/
theorem isPreconnected_loopSegment (l : Fin D.loops) : IsPreconnected (loopSegment c a l) :=
  ((convex_closedBall _ _).inter (convex_hyperplane Complex.reLm.isLinear 0)).isPreconnected.image _
    (by fun_prop)

variable (hA : IsInDisc (openLoops D) p c a A)

/-- The points of a hole lie in its disc. -/
theorem add_mul_mem_closedBall {c a w : ℂ} (hw : ‖w‖ ≤ 3) : c + a * w ∈ closedBall c (3 * ‖a‖) := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

/-- A smooth curve in the open disc is neat. -/
theorem isNeatAt_of_isCurveAt {S : Set ℂ} {z : ℂ} (h : PlaneCurve.IsCurveAt S z) (hz : ‖z‖ < 1) :
    IsNeatAt S z := by
  obtain ⟨U, f, hU, hzU, hf, hd, hS⟩ := h
  refine ⟨U ∩ ball 0 1, f, hU.inter isOpen_ball, ⟨hzU, mem_ball_zero_iff.2 hz⟩,
    hf.mono inter_subset_left, hd, fun h => absurd h hz.ne, fun q hq => ?_⟩
  have h1 := Set.ext_iff.1 hS q
  simp only [mem_inter_iff, hq.1, and_true] at h1
  exact h1.trans ⟨fun h => ⟨(mem_ball_zero_iff.1 hq.2).le, h⟩, fun h => h.2⟩

include hA

/-- Different holes have no points in common. -/
theorem IsInDisc.eq_of_mem {i j : Fin d ⊕ Fin D.loops} {w v : ℂ} (hw : ‖w‖ ≤ 3) (hv : ‖v‖ ≤ 3)
    (h : c i + a i * w = c j + a j * v) : i = j := by
  by_contra hij
  exact disjoint_left.1 (hA.hole_disjoint hij) (add_mul_mem_closedBall hw)
    (h ▸ add_mul_mem_closedBall hv)

/-- The strands near a hole of the diagram. -/
theorem IsInDisc.mem_strands_inl_iff {i : Fin d} {w : ℂ} (hw : ‖w‖ ≤ 3) :
    c (Sum.inl i) + a (Sum.inl i) * w ∈ (⋃ e, A e) ∪ ⋃ l, loopSegment c a l ↔
      w ∈ RefinedNotions.spokes (ks i) := by
  refine Iff.trans ?_ (hA.spokes (Sum.inl i) w hw)
  rw [mem_union, mem_iUnion]
  refine or_iff_left fun h => ?_
  obtain ⟨l, v, hv, h1⟩ := mem_iUnion.1 h
  exact Sum.inl_ne_inr (hA.eq_of_mem hw (by linarith [mem_closedBall_zero_iff.1 hv.1]) h1.symm)

/-- The strands near a hole for a closed arc. -/
theorem IsInDisc.mem_strands_inr_iff {l : Fin D.loops} {w : ℂ} (hw : ‖w‖ ≤ 3) :
    c (Sum.inr l) + a (Sum.inr l) * w ∈ (⋃ e, A e) ∪ ⋃ l, loopSegment c a l ↔ w.re = 0 := by
  constructor
  · rintro (h | h)
    · exact (mem_spokes_two_iff.1 ((hA.spokes (Sum.inr l) w hw).1 (mem_iUnion.1 h))).1
    · obtain ⟨l', v, hv, h1⟩ := mem_iUnion.1 h
      obtain rfl : l' = l := Sum.inr_injective
        (hA.eq_of_mem (by linarith [mem_closedBall_zero_iff.1 hv.1]) hw h1)
      rw [← mul_left_cancel₀ (hA.axis_ne _) (add_left_cancel h1)]
      exact hv.2
  · intro h
    rcases le_total ‖w‖ 2 with h1 | h1
    · exact Or.inr (mem_iUnion.2 ⟨l, w, ⟨mem_closedBall_zero_iff.2 h1, h⟩, rfl⟩)
    · exact Or.inl (mem_iUnion.2 ((hA.spokes (Sum.inr l) w hw).2 (mem_spokes_two_iff.2 ⟨h, h1⟩)))

/-- Outside the holes the strands are smooth. -/
theorem IsInDisc.isNeatCurve : IsNeatCurve (((⋃ e, A e) ∪ ⋃ l, loopSegment c a l) \
    ⋃ i, closedBall (c (Sum.inl i)) (2 * ‖a (Sum.inl i)‖)) := by
  refine isNeatCurve_of_isNeatAt fun z hz => ?_
  by_cases hl : ∃ l, ‖z - c (Sum.inr l)‖ ≤ 2 * ‖a (Sum.inr l)‖
  · -- inside a hole for a closed arc the strand is a line
    obtain ⟨l, hl⟩ := hl
    have ha := hA.axis_ne (Sum.inr l)
    have ha' := norm_pos_iff.2 ha
    set φ : ℂ → ℂ := fun q => (q - c (Sum.inr l)) / a (Sum.inr l) with hφ
    have hq (q : ℂ) : q = c (Sum.inr l) + a (Sum.inr l) * φ q := by
      simp only [hφ]
      rw [mul_div_cancel₀ _ ha, add_sub_cancel]
    have hφz : ‖φ z‖ ≤ 2 := by
      simp only [hφ]
      rwa [norm_div, div_le_iff₀ ha']
    have hz1 : z ∈ closedBall (c (Sum.inr l)) (3 * ‖a (Sum.inr l)‖) :=
      mem_closedBall_iff_norm.2 (by linarith)
    refine (isNeatAt_of_isCurveAt (isCurveAt_preimage ha (isCurveAt_ray (u := 0) (t := -4)
      (z := φ z) (by linarith [neg_abs_le (φ z).im, Complex.abs_im_le_norm (φ z)])))
      (mem_ball_zero_iff.1 (hA.hole_subset _ hz1))).congr isOpen_ball
      (mem_ball_iff_norm.2 (show ‖z - c (Sum.inr l)‖ < 3 * ‖a (Sum.inr l)‖ by linarith))
      fun q hqV => ?_
    have hφq : ‖φ q‖ < 3 := by
      simp only [hφ]
      rwa [norm_div, div_lt_iff₀ ha', ← mem_ball_iff_norm]
    have h1 := hA.mem_strands_inr_iff (l := l) hφq.le
    rw [← hq] at h1
    rw [Set.mem_sdiff, h1]
    constructor
    · exact fun h => ⟨h.1, by linarith [neg_abs_le (φ q).im, Complex.abs_im_le_norm (φ q)]⟩
    · refine fun h => ⟨h.1, fun h2 => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h2
      exact disjoint_left.1 (hA.hole_disjoint Sum.inl_ne_inr)
        (closedBall_subset_closedBall (by linarith [norm_nonneg (a (Sum.inl i))]) hi)
        (ball_subset_closedBall hqV)
  · push Not at hl
    have hzC (i) : 2 * ‖a i‖ < ‖z - c i‖ := by
      rcases i with i | l
      · by_contra! h
        exact hz.2 (mem_iUnion.2 ⟨i, mem_closedBall_iff_norm.2 h⟩)
      · exact hl l
    have hzl (l) : z ∉ loopSegment c a l := by
      rintro ⟨w, hw, rfl⟩
      have h1 := hl l
      rw [add_sub_cancel_left, norm_mul, mul_comm] at h1
      exact (lt_of_mul_lt_mul_left h1 (norm_nonneg _)).not_ge (mem_closedBall_zero_iff.1 hw.1)
    obtain ⟨e, he⟩ := mem_iUnion.1 (hz.1.resolve_right fun h =>
      let ⟨l, h⟩ := mem_iUnion.1 h
      hzl l h)
    have h1 : IsClosed (⋃ f : {f // f ≠ e ∧ f ≠ (openLoops D).pair e}, A f) :=
      isClosed_iUnion_of_finite fun f => hA.isClosed f
    have h2 : IsClosed (⋃ l, loopSegment c a l) :=
      isClosed_iUnion_of_finite fun l => (isCompact_loopSegment l).isClosed
    have h3 : IsClosed (⋃ i, closedBall (c (Sum.inl i)) (2 * ‖a (Sum.inl i)‖)) :=
      isClosed_iUnion_of_finite fun i => isClosed_closedBall
    refine (hA.curve e z he hzC).congr ((h1.union (h2.union h3)).isOpen_compl) ?_ fun q hq => ?_
    · rintro (h | h | h)
      · obtain ⟨f, hf⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hA.disjoint e f f.2.1 f.2.2) he hf
      · obtain ⟨l, h⟩ := mem_iUnion.1 h
        exact hzl l h
      · exact hz.2 h
    · simp only [mem_compl_iff, mem_union, not_or] at hq
      constructor
      · rintro ⟨h | h, -⟩
        · obtain ⟨f, hf⟩ := mem_iUnion.1 h
          by_cases hfe : f = e
          · exact hfe ▸ hf
          by_cases hfe' : f = (openLoops D).pair e
          · rwa [hfe', hA.pair_eq] at hf
          · exact absurd (mem_iUnion.2 ⟨⟨f, hfe, hfe'⟩, hf⟩) hq.1
        · exact absurd h hq.2.1
      · exact fun h => ⟨Or.inl (mem_iUnion.2 ⟨e, h⟩), hq.2.2⟩

/-- The picture of a diagram. -/
def IsInDisc.picture (hp : ∀ j, ‖p j‖ = 1) (hmono : StrictMono fun j => (p j).arg) :
    ArcPicture ks p where
  center i := c (Sum.inl i)
  axis i := a (Sum.inl i)
  strands := (⋃ e, A e) ∪ ⋃ l, loopSegment c a l
  strictMono_arg := hmono
  axis_ne_zero i := hA.axis_ne _
  closedBall_subset i := hA.hole_subset _
  disjoint i j h := hA.hole_disjoint fun h' => h (Sum.inl_injective h')
  mem_strands_iff i w hw := hA.mem_strands_inl_iff hw
  isClosed_strands := (isClosed_iUnion_of_finite hA.isClosed).union
    (isClosed_iUnion_of_finite fun l => (isCompact_loopSegment l).isClosed)
  isNeatCurve := hA.isNeatCurve
  strands_inter_sphere := by
    ext z
    constructor
    · rintro ⟨hz | hz, hz1⟩ <;> rw [mem_sphere_zero_iff_norm] at hz1
      · obtain ⟨e, he⟩ := mem_iUnion.1 hz
        exact hA.mem_range e z he hz1
      · obtain ⟨l, v, hv, rfl⟩ := mem_iUnion.1 hz
        exact absurd hz1 (mem_ball_zero_iff.1 (hA.hole_subset _ (add_mul_mem_closedBall
          (by linarith [mem_closedBall_zero_iff.1 hv.1])))).ne
    · rintro ⟨j, rfl⟩
      exact ⟨Or.inl (mem_iUnion.2 ⟨_, hA.mem_outer j⟩), mem_sphere_zero_iff_norm.2 (hp j)⟩

/-- The strand of a closed arc. -/
def loopStrand (c a : Fin d ⊕ Fin D.loops → ℂ)
    (A : ArcEnd (Fin d ⊕ Fin D.loops) (Sum.elim ks fun _ => 2) k → Set ℂ) (l : Fin D.loops) :
    Set ℂ :=
  A (Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩) ∪ loopSegment c a l

omit hA in
/-- The marked points of a diagram and those on the holes for its closed arcs. -/
theorem exists_eq_liftEnd (e : ArcEnd (Fin d ⊕ Fin D.loops) (Sum.elim ks fun _ => 2) k) :
    (∃ f, e = liftEnd _ f) ∨ ∃ l, e = Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩ ∨
      e = (openLoops D).pair (Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩) := by
  rcases e with q | ⟨i | l, j⟩
  · exact Or.inl ⟨Sum.inl q, rfl⟩
  · exact Or.inl ⟨Sum.inr ⟨i, j⟩, rfl⟩
  · refine Or.inr ⟨l, ?_⟩
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h]; rfl)

/-- The marked points are joined by two curves, which meet in these points. -/
theorem IsInDisc.eq_or_of_mem_loopSegment
    {e : ArcEnd (Fin d ⊕ Fin D.loops) (Sum.elim ks fun _ => 2) k} {l : Fin D.loops} {z : ℂ}
    (hz : z ∈ A e) (hzl : z ∈ loopSegment c a l) :
    e = Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩ ∨
      e = (openLoops D).pair (Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩) := by
  obtain ⟨w, hw, rfl⟩ := hzl
  have h1 := mem_closedBall_zero_iff.1 hw.1
  obtain ⟨j, r, hr, rfl⟩ := (hA.spokes (Sum.inr l) w (by linarith)).1 ⟨e, hz⟩
  rw [norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)] at h1
  obtain rfl : r = 2 := le_antisymm h1 hr
  have h2 : c (Sum.inr l) + a (Sum.inr l) * ((2 : ℝ) * markedPoint 2 j) ∈
      A (Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩) := by
    have h3 := hA.mark (Sum.inr l) j
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with h | h
    · subst h
      exact_mod_cast h3
    · subst h
      rw [← hA.pair_eq]
      exact_mod_cast h3
  by_contra! h
  exact disjoint_left.1 (hA.disjoint _ e h.1 h.2) h2 hz

/-- The picture shows the diagram, and its closed strands are the curves above. -/
theorem IsInDisc.isPictureOf (hp : ∀ j, ‖p j‖ = 1) (hmono : StrictMono fun j => (p j).arg) :
    (hA.picture hp hmono).IsPictureOf D ∧ (loopStrand c a A).Injective ∧
      range (loopStrand c a A) =
        {K ∈ connectedComponentIn (hA.picture hp hmono).strands '' (hA.picture hp hmono).strands |
          ∀ x, (hA.picture hp hmono).point x ∉ K} := by
  set P := hA.picture hp hmono with hP
  set F : ArcEnd (Fin d) ks k ⊕ Fin D.loops → Set ℂ :=
    Sum.elim (fun e => A (liftEnd _ e)) (loopStrand c a A) with hF
  have hU : P.strands = ⋃ i, F i := by
    ext z
    constructor
    · rintro (h | h)
      · obtain ⟨e, he⟩ := mem_iUnion.1 h
        rcases exists_eq_liftEnd e with ⟨f, rfl⟩ | ⟨l, rfl | rfl⟩
        · exact mem_iUnion.2 ⟨Sum.inl f, he⟩
        · exact mem_iUnion.2 ⟨Sum.inr l, Or.inl he⟩
        · exact mem_iUnion.2 ⟨Sum.inr l, Or.inl (hA.pair_eq _ ▸ he)⟩
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨Sum.inr l, Or.inr hl⟩
    · intro h
      obtain ⟨e | l, h⟩ := mem_iUnion.1 h
      · exact Or.inl (mem_iUnion.2 ⟨_, h⟩)
      · exact h.imp (fun h => mem_iUnion.2 ⟨_, h⟩) fun h => mem_iUnion.2 ⟨_, h⟩
  have hFc (i) : IsClosed (F i) := by
    rcases i with e | l
    exacts [hA.isClosed _, (hA.isClosed _).union (isCompact_loopSegment l).isClosed]
  have hmark (l : Fin D.loops) : c (Sum.inr l) + a (Sum.inr l) * (2 * markedPoint 2 0) ∈
      loopSegment c a l :=
    ⟨_, ⟨mem_closedBall_zero_iff.2 (by rw [norm_mul, norm_markedPoint]; norm_num), by
      simp [markedPoint_two_eq]⟩, rfl⟩
  have hFp (i) : IsPreconnected (F i) := by
    rcases i with e | l
    · exact hA.isPreconnected _
    · exact (hA.isPreconnected _).union _ (hA.mark (Sum.inr l) (0 : Fin 2)) (hmark l)
        (isPreconnected_loopSegment l)
  have hne (e : ArcEnd (Fin d) ks k) (l : Fin D.loops) (j : Fin 2) :
      liftEnd (fun _ => 2) e ≠ Sum.inr ⟨Sum.inr l, j⟩ := by
    rcases e with q | ⟨i, j'⟩
    · exact Sum.inl_ne_inr
    · exact fun h => Sum.inl_ne_inr (congrArg Sigma.fst (Sum.inr_injective h))
  have hll {l l' : Fin D.loops} (h : l ≠ l') (j j' : Fin 2) :
      (Sum.inr ⟨Sum.inr l, j⟩ : ArcEnd (Fin d ⊕ Fin D.loops) (Sum.elim ks fun _ => 2) k) ≠
        Sum.inr ⟨Sum.inr l', j'⟩ :=
    fun h' => h (Sum.inr_injective (congrArg Sigma.fst (Sum.inr_injective h')))
  have hAO (e l) : Disjoint (A (liftEnd _ e)) (loopStrand c a A l) := by
    refine disjoint_union_right.2 ⟨(hA.disjoint _ _ (hne e l 0) (hne e l 1)).symm,
      disjoint_left.2 fun z hz hzl => ?_⟩
    exact (hA.eq_or_of_mem_loopSegment hz hzl).elim (hne e l 0) (hne e l 1)
  have hOd {l l' : Fin D.loops} (h : l ≠ l') :
      Disjoint (loopStrand c a A l) (loopStrand c a A l') := by
    refine disjoint_union_left.2 ⟨disjoint_union_right.2
      ⟨hA.disjoint _ _ (hll h.symm 0 0) (hll h.symm 0 1), disjoint_left.2 fun z hz hzl => ?_⟩,
      disjoint_union_right.2 ⟨disjoint_left.2 fun z hzl hz => ?_, disjoint_left.2 ?_⟩⟩
    · exact (hA.eq_or_of_mem_loopSegment hz hzl).elim (hll h 0 0) (hll h 0 1)
    · exact (hA.eq_or_of_mem_loopSegment hz hzl).elim (hll h.symm 0 0) (hll h.symm 0 1)
    · rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, h1⟩
      exact h.symm (Sum.inr_injective (hA.eq_of_mem (by linarith [mem_closedBall_zero_iff.1 hv.1])
        (by linarith [mem_closedBall_zero_iff.1 hw.1]) h1))
  have hFd (i j) : F i = F j ∨ Disjoint (F i) (F j) := by
    rcases i with e | l <;> rcases j with f | l'
    · by_cases h1 : f = e
      · exact Or.inl (by rw [h1])
      by_cases h2 : f = D.pair e
      · refine Or.inl ?_
        rw [h2]
        change A _ = A _
        rw [← openLoops_pair_liftEnd, hA.pair_eq]
      · exact Or.inr (hA.disjoint _ _ (fun h => h1 (liftEnd_injective h)) fun h =>
          h2 (liftEnd_injective (h.trans (openLoops_pair_liftEnd D e))))
    · exact Or.inr (hAO e l')
    · exact Or.inr (hAO f l).symm
    · by_cases h1 : l = l'
      · exact Or.inl (by rw [h1])
      · exact Or.inr (hOd h1)
  have hcomp {i} {z : ℂ} (hz : z ∈ F i) : connectedComponentIn P.strands z = F i :=
    hU ▸ connectedComponentIn_iUnion hFc hFp hFd hz
  have hpt (x) : P.point x ∈ F (Sum.inl x) := by
    rcases x with j | ⟨i, j⟩
    exacts [hA.mem_outer j, hA.mark (Sum.inl i) j]
  have hOn (l) : (loopStrand c a A l).Nonempty := ⟨_, Or.inr (hmark l)⟩
  have h1 : range (loopStrand c a A) =
      {K ∈ connectedComponentIn P.strands '' P.strands | ∀ x, P.point x ∉ K} := by
    ext K
    constructor
    · rintro ⟨l, rfl⟩
      obtain ⟨z, hz⟩ := hOn l
      exact ⟨⟨z, hU ▸ mem_iUnion.2 ⟨Sum.inr l, hz⟩, hcomp (i := Sum.inr l) hz⟩,
        fun x hx => disjoint_left.1 (hAO x l) (hpt x) hx⟩
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      rw [hU] at hz
      obtain ⟨x | l, hi⟩ := mem_iUnion.1 hz
      · have h2 := h x
        rw [hcomp hi] at h2
        exact absurd (hpt x) h2
      · exact ⟨l, (hcomp hi).symm⟩
  have h2 : (loopStrand c a A).Injective := fun l l' h => by
    by_contra h3
    obtain ⟨z, hz⟩ := hOn l
    exact disjoint_left.1 (hOd h3) hz (h ▸ hz)
  refine ⟨⟨fun x y => ?_, ?_⟩, h2, h1⟩
  · rw [hcomp (hpt x)]
    constructor
    · intro h
      by_contra! h3
      exact disjoint_left.1 (hA.disjoint _ _ (fun h4 => h3.1 (liftEnd_injective h4)) fun h4 =>
        h3.2 (liftEnd_injective (h4.trans (openLoops_pair_liftEnd D x)))) h (hpt y)
    · rintro (rfl | rfl)
      · exact hpt y
      · have h3 := hpt (D.pair x)
        change _ ∈ A _ at h3
        rwa [← openLoops_pair_liftEnd, hA.pair_eq] at h3
  · rw [← h1, ← image_univ, h2.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]

end Picture

/-- The labels on the two sides of a closed strand. -/
theorem IsDiscLabelling.apply_side {ι : Type} {ks : ι → ℕ} {g : ArcEnd ι ks k → ℚ} {s : ι → ℚ}
    {o : ℚ} {c a : ι → ℂ} {A : ArcEnd ι ks k → Set ℂ} {F : ℂ → ℚ}
    (hF : IsDiscLabelling g s o p c a A F) {i : ι} (hi : ks i = 2) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    (w.re < 0 → F (c i + a i * w) = g (Sum.inr ⟨i, Fin.cast hi.symm 0⟩)) ∧
      (0 < w.re → F (c i + a i * w) = g (Sum.inr ⟨i, Fin.cast hi.symm 1⟩)) := by
  have key {v : ℂ} (hv : 0 < v.re) : v.arg / Real.pi ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hv))
    rw [mem_Ioo, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
    constructor <;> linarith [h1.1, h1.2]
  have hn {v : ℂ} (hv : 0 < v.re) : 0 < ‖v‖ := hv.trans_le ((le_abs_self _).trans
    (Complex.abs_re_le_norm v))
  constructor
  · intro h
    have h0 : 0 < (-w).re := by simpa using h
    have h1 := key h0
    have h2 := hF.sector i (Fin.cast hi.symm 0) ‖w‖ ⟨norm_neg w ▸ hn h0, hw⟩
      ((-w).arg / Real.pi - 1) (by
        simp only [lineHeight, Fin.val_cast, hi]
        norm_num
        constructor <;> linarith [h1.1, h1.2])
    rw [← h2]
    congr 2
    have h3 := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [norm_neg] at h3
    rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero, one_mul, Complex.ofReal_sub, sub_mul,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, mul_neg, h3, neg_neg]
  · intro h
    have h1 := key h
    have h2 := hF.sector i (Fin.cast hi.symm 1) ‖w‖ ⟨hn h, hw⟩ (w.arg / Real.pi) (by
        simp only [lineHeight, Fin.val_cast, hi]
        norm_num
        constructor <;> linarith [h1.1, h1.2])
    rw [← h2]
    congr 2
    rw [div_mul_cancel₀ _ Real.pi_ne_zero, Complex.norm_mul_exp_arg_mul_I]

/-- **Every planar arc diagram has a picture**, with given marked points on the unit circle. -/
theorem nonempty_pictureOf (D : PlanarArcDiagram (Fin d) ks k) (hp : ∀ j, ‖p j‖ = 1)
    (hmono : StrictMono fun j => (p j).arg) : Nonempty (PictureOf D p) := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  obtain ⟨g, hg, hgl, ho, hD⟩ := exists_isLabelledSwept D
  obtain ⟨c, a, A, F, hA, hF⟩ : ∃ c a A F, IsInDisc (openLoops D.toArcDiagram) p c a A ∧
      IsDiscLabelling g (Sum.elim (fun i => ((D.base (some i) : ℕ) : ℚ)) 0)
        (D.base none : ℕ) p c a A F := by
    obtain ⟨c, a, A, F, hA, hF⟩ := exists_isBelow hD (isLine_univ _)
      (Sum.elim (fun j => -lineHeight k j) fun _ => 0) 2 (List.pairwise_reverse.2
        (List.pairwise_ofFn.2 fun i j hij => neg_lt_neg (strictMono_lineHeight k hij)))
    exact exists_isInDisc hA hF ho (fun _ => rfl) hp hmono
  obtain ⟨hP, hLi, hL⟩ := hA.isPictureOf hp hmono
  set P := hA.picture hp hmono with hPd
  have : Nonempty (Fin D.regions) := ⟨D.base none⟩
  set κ : ℚ → Fin D.regions := Function.invFun fun r => ((r : ℕ) : ℚ) with hκd
  have hκ (r : Fin D.regions) : κ ((r : ℕ) : ℚ) = r := Function.leftInverse_invFun
    (f := fun r : Fin D.regions => ((r : ℕ) : ℚ)) (fun r r' h => Fin.ext (Nat.cast_injective h)) r
  have hfield {z : ℂ} (hz : z ∈ P.field) : ∀ᶠ y in 𝓝 z, F y = F z := by
    have h1 : z ∉ P.strands := fun h => hz.2 (Or.inl h)
    refine hF.eventually_eq z (mem_closedBall_zero_iff.1 hz.1)
      (fun e he => h1 (Or.inl (mem_iUnion.2 ⟨e, he⟩))) fun i j r hr h => ?_
    have h2 : ‖r * markedPoint (Sum.elim ks (fun _ => 2) i) j‖ = r := by
      rw [norm_mul, norm_markedPoint, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
    rcases i with i | l
    · rcases hr.2.lt_or_eq with h3 | rfl
      · exact hz.2 (Or.inr (mem_iUnion.2 ⟨i, _, mem_ball_zero_iff.2 (h2.trans_lt h3), h.symm⟩))
      · refine h1 (Or.inl (mem_iUnion.2 ⟨Sum.inr ⟨Sum.inl i, j⟩, ?_⟩))
        rw [h]
        exact_mod_cast hA.mark (Sum.inl i) j
    · have h3 (j : Fin 2) : (r * markedPoint 2 j).re = 0 := by
        rw [markedPoint_two_eq]
        split_ifs <;> simp
      exact h1 (Or.inr (mem_iUnion.2 ⟨l, _, ⟨mem_closedBall_zero_iff.2 (h2.trans_le hr.2), h3 j⟩,
        h.symm⟩))
  refine ⟨⟨P, ArcPicture.shows_of_continuousOn (F := fun z => κ (F z)) hP (fun z hz => ?_)
    (fun x => ?_) hL (fun l => ?_) hLi ?_ fun i => ?_⟩⟩
  · refine ((continuousAt_const (y := κ (F z))).congr
      ((hfield hz).mono fun y hy => ?_)).continuousWithinAt
    rw [hy]
  · rcases x with j | ⟨i, j⟩
    · filter_upwards [hF.outer j] with ε hε
      have h1 : F (P.nextTo ε (Sum.inl j)) = g (liftEnd _ (Sum.inl j)) := hε
      rw [h1, hg, hκ]
    · have hn : (0 : ℝ) < ks i := Nat.cast_pos.2 j.pos
      have hpi := Real.pi_pos
      filter_upwards [Ioo_mem_nhdsGT (show 0 < 2 / ks i * Real.pi by positivity)] with ε hε
      have h1 := hF.sector (Sum.inl i) j 2 ⟨two_pos, by norm_num⟩
        (lineHeight (ks i) j - ε / Real.pi)
        ⟨sub_lt_sub_left ((div_lt_iff₀ hpi).2 hε.2) _, sub_lt_self _ (div_pos hε.1 hpi)⟩
      have h2 : P.nextTo ε (Sum.inr ⟨i, j⟩) = c (Sum.inl i) + a (Sum.inl i) * ((2 : ℝ) *
          Complex.exp (((lineHeight (ks i) j - ε / Real.pi) * Real.pi : ℝ) * Complex.I)) := by
        change c (Sum.inl i) + a (Sum.inl i) * (2 * markedPoint (ks i) j *
          Complex.exp (-ε * Complex.I)) = _
        rw [sub_mul, div_mul_cancel₀ _ hpi.ne', Complex.ofReal_sub, sub_mul, Complex.exp_sub,
          markedPoint_eq, neg_mul, Complex.exp_neg]
        push_cast
        ring
      rw [h2, h1]
      exact (congrArg κ (hg (Sum.inr ⟨i, j⟩))).trans (hκ _)
  · obtain ⟨x, y, hxy, hgx, hgy⟩ := hgl l
    have hside {w : ℂ} (hw : ‖w‖ ≤ 3) := hF.apply_side (i := Sum.inr l) rfl hw
    have hin {w : ℂ} (hw : ‖w‖ ≤ 3) (hw0 : w.re ≠ 0) :
        c (Sum.inr l) + a (Sum.inr l) * w ∈ P.field := by
      refine ⟨ball_subset_closedBall (hA.hole_subset _ (add_mul_mem_closedBall hw)), ?_⟩
      rintro (h | h)
      · exact hw0 ((hA.mem_strands_inr_iff hw).1 h)
      · obtain ⟨i, v, hv, h⟩ := mem_iUnion.1 h
        exact Sum.inl_ne_inr (hA.eq_of_mem (by linarith [mem_ball_zero_iff.1 hv]) hw h)
    have hcl {v : ℝ} {b : Fin D.regions} (hv : |v| = 1)
        (hb : ∀ ε : ℝ, 0 < ε → ‖((ε * v : ℝ) : ℂ)‖ ≤ 3 →
          F (c (Sum.inr l) + a (Sum.inr l) * (ε * v : ℝ)) = (b : ℕ)) :
        b ∈ valuesAt P.field (fun z => κ (F z)) (c (Sum.inr l)) := by
      refine mem_closure_of_tendsto (f := fun ε : ℝ => c (Sum.inr l) + a (Sum.inr l) * (ε * v : ℝ))
        (b := 𝓝[>] 0) ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT three_pos] with ε hε
      have h1 : ‖((ε * v : ℝ) : ℂ)‖ = ε := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hv, mul_one, abs_of_pos hε.1]
      refine ⟨hin (h1.trans_le hε.2.le) ?_,
        (congrArg κ (hb ε hε.1 (h1.trans_le hε.2.le))).trans (hκ b)⟩
      rw [Complex.ofReal_re]
      exact mul_ne_zero hε.1.ne' (abs_ne_zero.1 (by rw [hv]; exact one_ne_zero))
    refine ⟨c (Sum.inr l), Or.inr ⟨0, ⟨mem_closedBall_self zero_le_two, rfl⟩, by simp⟩, ?_⟩
    ext b
    rw [mem_ofPred_eq, hxy, Sym2.mem_iff]
    constructor
    · intro h
      have ha := norm_pos_iff.2 (hA.axis_ne (Sum.inr l))
      obtain ⟨q, hqb, hqf, hqF⟩ := mem_closure_iff.1 h (ball (c (Sum.inr l)) (3 * ‖a (Sum.inr l)‖))
        isOpen_ball (mem_ball_self (by positivity))
      have h1 : q = c (Sum.inr l) + a (Sum.inr l) * ((q - c (Sum.inr l)) / a (Sum.inr l)) := by
        rw [mul_div_cancel₀ _ (hA.axis_ne _), add_sub_cancel]
      set w := (q - c (Sum.inr l)) / a (Sum.inr l) with hw
      have hw3 : ‖w‖ ≤ 3 := by
        rw [hw, norm_div, div_le_iff₀ ha]
        exact (mem_ball_iff_norm.1 hqb).le
      have hqF : κ (F q) = b := hqF
      have hw0 : w.re ≠ 0 := fun h2 => hqf.2 (Or.inl (h1 ▸ (hA.mem_strands_inr_iff hw3).2 h2))
      rcases hw0.lt_or_gt with h2 | h2
      · left
        rw [← hqF, h1, (hside hw3).1 h2, ← hκ x]
        exact congrArg κ hgx
      · right
        rw [← hqF, h1, (hside hw3).2 h2, ← hκ y]
        exact congrArg κ hgy
    · rintro (rfl | rfl)
      · refine hcl (v := -1) (by simp) fun ε hε h => ((hside h).1 ?_).trans hgx
        rw [Complex.ofReal_re]
        linarith
      · refine hcl (v := 1) (by simp) fun ε hε h => ((hside h).2 ?_).trans hgy
        rw [Complex.ofReal_re]
        linarith
  · filter_upwards [hF.base] with ε hε
    rw [hε, hκ]
  · by_cases h0 : ks i = 0
    · have h1 := hF.bare (Sum.inl i) h0 (-2) (by norm_num)
      exact (congrArg κ h1).trans (hκ _)
    · have hn : (0 : ℝ) < ks i := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
      have h1 := hF.sector (Sum.inl i) ⟨0, Nat.pos_of_ne_zero h0⟩ 2 ⟨two_pos, by norm_num⟩ (-1) (by
        change -1 ∈ Ioo (lineHeight (ks i) ⟨0, Nat.pos_of_ne_zero h0⟩ - 2 / ks i) _
        rw [lineHeight_sub]
        change -1 ∈ Ioo _ (lineHeight (ks i) ⟨0, Nat.pos_of_ne_zero h0⟩)
        rw [lineHeight]
        have h1 := inv_pos.2 hn
        constructor
        · simp [neg_div]
          linarith
        · simp [hn])
      have h2 : P.hole i (-2) = c (Sum.inl i) + a (Sum.inl i) * ((2 : ℝ) *
          Complex.exp ((-1 * Real.pi : ℝ) * Complex.I)) := by
        rw [neg_one_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num [ArcPicture.hole]
        rfl
      rw [h2, h1]
      refine (congrArg κ (hg (Sum.inr ⟨i, _⟩))).trans ((hκ _).trans ?_)
      exact D.region_base.2 i _ rfl

end RefinedNotions
