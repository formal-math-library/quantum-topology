/-
Cutting the collar with the tunnel into a ball.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.StabilisedDiscs

/-!
# Cutting the collar with the tunnel into a ball

The disc across the tunnel cuts it into two halves.  They can be pushed up and down out of the
inner solid torus, so the disc and the two annuli of the collar cut the collar with the tunnel into
the ball that the annuli leave of the collar alone.

## Main results

* `BorderedFloer.BorderedDiagramTest.stabilised_exists_cut`: the disc and the annuli.
* `BorderedFloer.BorderedDiagramTest.stabilisedAlpha_bounds_no_disc`: the α-circle bounds no disc on
  the other side.
-/

open Set Topology Metric

namespace BorderedFloer.BorderedDiagramTest

open SolidTorus

noncomputable section

/-! ### Moving points of the tunnel up and down -/

/-- The abscissa of points in the closed tunnel. -/
theorem abscissa_tunnel {p : Space} (h : ‖ringCoord p - 1‖ ≤ 1 / 4) : |abscissa p| < 1 := by
  have h1 := norm_sub_norm_le 1 (ringCoord p)
  rw [norm_sub_rev, norm_one, norm_ringCoord] at h1
  have hx : -1 ≤ abscissa p := by
    by_contra! hx
    rw [ringRadius, max_eq_left (by linarith)] at h1
    linarith
  rw [ringRadius_eq hx] at h1
  exact abs_lt.2 ⟨by linarith, (near_tunnel (by linarith)).1.trans one_pos⟩

/-- A point at another height. -/
def atHeight (p : Space) (y : ℝ) : Space := boxPoint (abscissa p) y p.2

theorem coords_atHeight (p : Space) {y : ℝ} (hy : |y| ≤ 2) :
    abscissa (atHeight p y) = abscissa p ∧ ordinate (atHeight p y) = y ∧
      ringCoord (atHeight p y) = ringCoord p := by
  have h := norm_eq_max p ▸ mem_closedBall_zero_iff.1 p.1.2
  obtain ⟨h1, h2⟩ := coords_boxPoint ((le_max_left _ _).trans h) hy p.2
  exact ⟨h1, h2, by rw [ringCoord, atHeight, h1]; rfl⟩

theorem atHeight_atHeight (p : Space) {y y' : ℝ} (hy : |y| ≤ 2) :
    atHeight (atHeight p y) y' = atHeight p y' := by
  rw [atHeight, (coords_atHeight p hy).1]
  rfl

theorem atHeight_ordinate (p : Space) : atHeight p (ordinate p) = p := boxPoint_coords p

/-- The height `t` in `(0, 1 + δ]`, with its sign, carried linearly to `(1, 1 + δ]`. -/
def rise (δ y : ℝ) : ℝ := y * (1 / |y| + δ / (1 + δ))

/-- The inverse of `BorderedFloer.BorderedDiagramTest.rise`. -/
def sink (δ y : ℝ) : ℝ := y * ((1 - 1 / |y|) * ((1 + δ) / δ))

theorem abs_rise {δ y : ℝ} (hδ : 0 < δ) (hy : y ≠ 0) : |rise δ y| = 1 + δ / (1 + δ) * |y| := by
  have h := abs_pos.2 hy
  rw [rise, abs_mul, abs_of_pos (a := 1 / |y| + δ / (1 + δ)) (by positivity)]
  field_simp

theorem abs_sink {δ y : ℝ} (hδ : 0 < δ) (hy : 1 < |y|) :
    |sink δ y| = (|y| - 1) * ((1 + δ) / δ) := by
  have h : 0 < 1 - 1 / |y| := sub_pos.2 ((div_lt_one (by linarith)).2 hy)
  rw [sink, abs_mul, abs_of_pos (a := (1 - 1 / |y|) * ((1 + δ) / δ)) (by positivity)]
  field_simp

theorem sink_rise {δ y : ℝ} (hδ : 0 < δ) (hy : y ≠ 0) : sink δ (rise δ y) = y := by
  have h := abs_pos.2 hy
  rw [sink, abs_rise hδ hy, rise]
  field_simp
  ring

theorem rise_sink {δ y : ℝ} (hδ : 0 < δ) (hy : 1 < |y|) : rise δ (sink δ y) = y := by
  have h := sub_pos.2 hy
  have h0 : 0 < |y| := by linarith
  rw [rise, abs_sink hδ hy, sink]
  field_simp
  ring

/-! ### The ball -/

/-- The annuli keep away from the tunnel. -/
theorem far_annulus (s : Fin 2) (x : Circle × Icc (0 : ℝ) 1) :
    5 / 8 ≤ ‖ringCoord (annulus s x) - 1‖ := by
  by_contra! h
  obtain ⟨h1, h2⟩ := near_tunnel h
  refine absurd (abscissa_nonneg ?_) (not_le.2 h1)
  fin_cases s
  · simp only [annulus, polar, radius, Fin.zero_eta, if_true, Circle.coe_one, mul_one,
      Complex.ofReal_re]
    linarith [x.2.2.1]
  · simp only [annulus, polar, radius, Fin.mk_one, one_ne_zero, if_false, Complex.re_ofReal_mul,
      Circle.coe_inv_eq_conj, Complex.conj_re] at h2 ⊢
    exact mul_nonneg (by linarith [x.2.2.1]) h2.le

/-- What the collar with the tunnel keeps off the pieces, the disc across the tunnel and the
annuli. -/
def bumpedCell : Set Space :=
  joinedCollar \ (drilledCore ∪ edge ∪ (⋃ _i : Fin 1, range tunnelDisc) ∪ ⋃ s, range (annulus s))

/-- In the closed tunnel and above and below it, the cell is where the height is between one and
two. -/
theorem mem_cell_near {p : Space} (h : ‖ringCoord p - 1‖ ≤ 1 / 4) :
    p ∈ cell ↔ 1 < |ordinate p| ∧ |ordinate p| < 2 := by
  have hx := abscissa_tunnel h
  have hs : p ∉ ⋃ s, range (annulus s) := fun hp => by
    obtain ⟨s, x, rfl⟩ := mem_iUnion.1 hp
    linarith [far_annulus s x]
  rw [cell_eq]
  simp only [mem_sdiff, mem_union, hs, or_false, (mem_core_iff p).1, (mem_core_iff p).2, edge,
    mem_ofPred_eq, norm_eq_max]
  have h2 := norm_eq_max p ▸ mem_closedBall_zero_iff.1 p.1.2
  constructor
  · rintro ⟨-, h3⟩
    rw [not_or, not_and, not_le] at h3
    have h4 := h3.1 hx.le
    rw [max_eq_right (by linarith)] at h2 h3
    exact ⟨h4, lt_of_le_of_ne h2 h3.2⟩
  · rintro ⟨h3, h4⟩
    refine ⟨Or.inr h3.le, ?_⟩
    rw [max_eq_right (by linarith)]
    rintro (h | h) <;> linarith

/-- In the open tunnel and above and below it, only the disc and the boundary are missing. -/
theorem mem_bumpedCell_near {p : Space} (h : ‖ringCoord p - 1‖ < 1 / 4) :
    p ∈ bumpedCell ↔ ordinate p ≠ 0 ∧ |ordinate p| < 2 := by
  have hx := abscissa_tunnel h.le
  have hs : p ∉ ⋃ s, range (annulus s) := fun hp => by
    obtain ⟨s, x, rfl⟩ := mem_iUnion.1 hp
    linarith [far_annulus s x]
  have hd : p ∈ range tunnelDisc ↔ ordinate p = 0 := by
    constructor
    · rintro ⟨z, rfl⟩
      exact (coords_tunnelDisc (mem_closedBall_zero_iff.1 z.2)).2.1
    · intro h0
      have hz : ‖4 * (ringCoord p - 1)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_ofNat]
        linarith
      refine ⟨⟨4 * (ringCoord p - 1), mem_closedBall_zero_iff.2 hz⟩, ?_⟩
      rw [tunnelDisc, ← h0, show 1 + 4 * (ringCoord p - 1) / 4 = ringCoord p by ring,
        ringPoint_ringCoord (abs_lt.1 hx).1.le]
  have h2 := norm_eq_max p ▸ mem_closedBall_zero_iff.1 p.1.2
  simp only [bumpedCell, joinedCollar, drilledCore, mem_sdiff, mem_union, mem_iUnion, exists_const,
    hd, hs, or_false, mem_ofPred_eq, h.le, or_true, not_le.2 h, and_false, false_or, true_and, edge,
    norm_eq_max]
  constructor
  · intro h3
    rw [not_or] at h3
    refine ⟨h3.2, lt_of_le_of_ne ((le_max_right _ _).trans h2) fun h4 => h3.1 ?_⟩
    rw [h4, max_eq_right (by linarith)]
  · rintro ⟨h3, h4⟩ (h5 | h5)
    · rcases max_choice |abscissa p| |ordinate p| with h | h <;> linarith
    · exact h3 h5

/-- Away from the open tunnel nothing is added. -/
theorem mem_bumpedCell_far {p : Space} (h : 1 / 4 ≤ ‖ringCoord p - 1‖) :
    p ∈ bumpedCell ↔ p ∈ cell := by
  have hd : p ∈ range tunnelDisc → p ∈ core := by
    rintro ⟨z, rfl⟩
    obtain ⟨-, h0, h1⟩ := coords_tunnelDisc (mem_closedBall_zero_iff.1 z.2)
    exact (mem_core_iff _).1.2 ⟨h1.le, by rw [tunnelDisc, h0]; norm_num⟩
  have hc : p ∉ core → p ∈ collar := fun h => (le_total ‖(p.1 : ℂ)‖ 1).resolve_left h
  rw [cell_eq]
  simp only [bumpedCell, joinedCollar, drilledCore, mem_sdiff, mem_union, mem_iUnion, exists_const,
    mem_ofPred_eq, h, and_true]
  tauto

/-- The depth of a point in the tunnel, positive inside. -/
def depth (p : Space) : ℝ := 1 / 4 - ‖ringCoord p - 1‖

theorem continuous_depth : Continuous depth :=
  continuous_const.sub (continuous_ringCoord.sub continuous_const).norm

/-- Where points are moved: in the tunnel, up to the height of one and the depth. -/
def moves (p : Space) : ℝ := min (depth p) (1 + depth p - |ordinate p|)

theorem continuous_moves : Continuous moves :=
  continuous_depth.min ((continuous_const.add continuous_depth).sub continuous_ordinate.abs)

theorem depth_pos {p : Space} (hp : p ∈ bumpedCell ∨ p ∈ cell) (h : 0 ≤ moves p) :
    0 < depth p ∧ |ordinate p| ≤ 1 + depth p := by
  obtain ⟨h1, h2⟩ := le_min_iff.1 h
  refine ⟨h1.lt_of_ne fun h0 => ?_, by linarith⟩
  have hn : ‖ringCoord p - 1‖ = 1 / 4 := by rw [depth] at h0; linarith
  rw [mem_bumpedCell_far hn.ge, or_self, mem_cell_near hn.le] at hp
  linarith

theorem coords_moved (p : Space) {y : ℝ} (hy : |y| ≤ 2) :
    depth (atHeight p y) = depth p ∧
      moves (atHeight p y) = min (depth p) (1 + depth p - |y|) := by
  obtain ⟨-, h1, h2⟩ := coords_atHeight p hy
  have h3 : depth (atHeight p y) = depth p := by rw [depth, h2, depth]
  exact ⟨h3, by rw [moves, h3, h1]⟩

theorem continuous_atHeight : Continuous fun q : Space × ℝ => atHeight q.1 q.2 :=
  continuous_boxPoint.comp (f := fun q : Space × ℝ => (abscissa q.1, q.2, q.1.2))
    ((continuous_abscissa.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))

theorem continuousOn_moved {s : Set Space} (hs : ∀ p ∈ s, 0 < depth p ∧ ordinate p ≠ 0) :
    ContinuousOn (fun p => atHeight p (rise (depth p) (ordinate p))) s ∧
      ContinuousOn (fun p => atHeight p (sink (depth p) (ordinate p))) s := by
  have hy := continuous_ordinate.continuousOn (s := s)
  have hd := continuous_depth.continuousOn (s := s)
  have h1 : ContinuousOn (fun p => 1 / |ordinate p|) s :=
    continuousOn_const.div hy.abs fun p hp => abs_ne_zero.2 (hs p hp).2
  have h2 : ContinuousOn (fun p => depth p / (1 + depth p)) s :=
    hd.div (continuousOn_const.add hd) fun p hp => by linarith [(hs p hp).1]
  have h3 : ContinuousOn (fun p => (1 + depth p) / depth p) s :=
    (continuousOn_const.add hd).div hd fun p hp => (hs p hp).1.ne'
  have h4 : ContinuousOn (fun p => rise (depth p) (ordinate p)) s := hy.mul (h1.add h2)
  have h5 : ContinuousOn (fun p => sink (depth p) (ordinate p)) s :=
    hy.mul ((continuousOn_const.sub h1).mul h3)
  exact ⟨continuous_atHeight.comp_continuousOn (f := fun p => (p, rise (depth p) (ordinate p)))
      (continuousOn_id.prodMk h4),
    continuous_atHeight.comp_continuousOn (f := fun p => (p, sink (depth p) (ordinate p)))
      (continuousOn_id.prodMk h5)⟩

/-- At the upper end of the motion points stay. -/
theorem moved_eq {p : Space} (hp : p ∈ bumpedCell ∨ p ∈ cell) (h : moves p = 0) :
    atHeight p (rise (depth p) (ordinate p)) = p ∧
      atHeight p (sink (depth p) (ordinate p)) = p := by
  have h1 := (depth_pos hp h.ge).1
  have h2 : |ordinate p| = 1 + depth p := by
    rcases min_choice (depth p) (1 + depth p - |ordinate p|) with h3 | h3 <;>
      rw [← moves, h] at h3 <;> linarith
  have h3 : rise (depth p) (ordinate p) = ordinate p := by
    rw [rise, h2]
    field_simp
  have h4 : ordinate p ≠ 0 := fun h0 => by rw [h0, abs_zero] at h2; linarith
  refine ⟨by rw [h3, atHeight_ordinate], ?_⟩
  have h5 := sink_rise h1 h4
  rw [h3] at h5
  rw [h5, atHeight_ordinate]

open Classical in
/-- The two halves of the tunnel can be pushed out of the cell. -/
theorem nonempty_homeomorph_bumpedCell : Nonempty (bumpedCell ≃ₜ cell) := by
  have hdepth : ∀ p, depth p ≤ 1 / 4 := fun p => by
    rw [depth]; linarith [norm_nonneg (ringCoord p - 1)]
  -- points that stay
  have hstay : ∀ p, moves p ≤ 0 → (p ∈ bumpedCell ↔ p ∈ cell) := fun p h => by
    rcases le_or_gt (depth p) 0 with h0 | h0
    · exact mem_bumpedCell_far (by rw [depth] at h0; linarith)
    · have h1 : 1 + depth p ≤ |ordinate p| := by
        rcases min_le_iff.1 h with h | h <;> linarith
      have h2 : ‖ringCoord p - 1‖ < 1 / 4 := by rw [depth] at h0; linarith
      rw [mem_bumpedCell_near h2, mem_cell_near h2.le]
      exact ⟨fun h => ⟨by linarith, h.2⟩, fun h => ⟨fun h3 => by
        rw [h3, abs_zero] at h1; linarith, h.2⟩⟩
  -- points that move
  have hpos : ∀ p, 0 < moves p → 0 < depth p ∧ |ordinate p| < 1 + depth p ∧
      ‖ringCoord p - 1‖ < 1 / 4 := fun p h => by
    obtain ⟨h1, h2⟩ := lt_min_iff.1 h
    exact ⟨h1, by linarith, by rw [depth] at h1; linarith⟩
  have hup : ∀ p ∈ bumpedCell, 0 < moves p → |rise (depth p) (ordinate p)| < 1 + depth p ∧
      1 < |rise (depth p) (ordinate p)| := fun p hp h => by
    obtain ⟨h1, h2, h3⟩ := hpos p h
    have h4 := ((mem_bumpedCell_near h3).1 hp).1
    have h5 := abs_pos.2 h4
    rw [abs_rise h1 h4]
    constructor
    · rw [add_lt_add_iff_left, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      exact mul_lt_mul_of_pos_left h2 h1
    · have : 0 < depth p / (1 + depth p) * |ordinate p| := by positivity
      linarith
  have hdown : ∀ p ∈ cell, 0 < moves p → |sink (depth p) (ordinate p)| < 1 + depth p ∧
      0 < |sink (depth p) (ordinate p)| := fun p hp h => by
    obtain ⟨h1, h2, h3⟩ := hpos p h
    have h4 := ((mem_cell_near h3.le).1 hp).1
    rw [abs_sink h1 h4]
    constructor
    · rw [mul_div_assoc', div_lt_iff₀ h1, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by positivity)
  let f : bumpedCell → Space := fun p =>
    if moves p ≤ 0 then p else atHeight p (rise (depth p) (ordinate p))
  let g : cell → Space := fun p =>
    if moves p ≤ 0 then p else atHeight p (sink (depth p) (ordinate p))
  have hf : ∀ p, f p ∈ cell := fun p => by
    by_cases h : moves p ≤ 0
    · simp only [f, if_pos h]
      exact (hstay p h).1 p.2
    · simp only [f, if_neg h]
      obtain ⟨h1, h2⟩ := hup p p.2 (not_le.1 h)
      have h3 := hdepth p
      obtain ⟨-, h4, h5⟩ := coords_atHeight p.1 (y := rise (depth p) (ordinate p)) (by linarith)
      rw [mem_cell_near (by rw [h5]; exact (hpos p (not_le.1 h)).2.2.le), h4]
      exact ⟨h2, by linarith⟩
  have hg : ∀ p, g p ∈ bumpedCell := fun p => by
    by_cases h : moves p ≤ 0
    · simp only [g, if_pos h]
      exact (hstay p h).2 p.2
    · simp only [g, if_neg h]
      obtain ⟨h1, h2⟩ := hdown p p.2 (not_le.1 h)
      have h3 := hdepth p
      obtain ⟨-, h4, h5⟩ := coords_atHeight p.1 (y := sink (depth p) (ordinate p)) (by linarith)
      rw [mem_bumpedCell_near (by rw [h5]; exact (hpos p (not_le.1 h)).2.2), h4]
      exact ⟨abs_pos.1 h2, by linarith⟩
  refine ⟨{
    toFun := fun p => ⟨f p, hf p⟩
    invFun := fun p => ⟨g p, hg p⟩
    left_inv := fun p => Subtype.ext ?_
    right_inv := fun p => Subtype.ext ?_
    continuous_toFun := Continuous.subtype_mk ?_ _
    continuous_invFun := Continuous.subtype_mk ?_ _ }⟩
  · by_cases h : moves p ≤ 0
    · simp only [g, f, if_pos h]
    · obtain ⟨h1, h2⟩ := hup p p.2 (not_le.1 h)
      have h3 := hdepth p
      have hle : |rise (depth p) (ordinate p)| ≤ 2 := by linarith
      obtain ⟨-, h4, -⟩ := coords_atHeight p.1 hle
      obtain ⟨h5, h6⟩ := coords_moved p.1 hle
      have h7 : ¬ moves (atHeight p (rise (depth p) (ordinate p))) ≤ 0 := by
        rw [h6, not_le, lt_min_iff]
        exact ⟨(hpos p (not_le.1 h)).1, by linarith⟩
      simp only [g, f, if_neg h, if_neg h7]
      have h8 := hpos p (not_le.1 h)
      rw [h4, h5, atHeight_atHeight _ hle,
        sink_rise h8.1 ((mem_bumpedCell_near h8.2.2).1 p.2).1, atHeight_ordinate]
  · by_cases h : moves p ≤ 0
    · simp only [g, f, if_pos h]
    · obtain ⟨h1, h2⟩ := hdown p p.2 (not_le.1 h)
      have h3 := hdepth p
      have hle : |sink (depth p) (ordinate p)| ≤ 2 := by linarith
      obtain ⟨-, h4, -⟩ := coords_atHeight p.1 hle
      obtain ⟨h5, h6⟩ := coords_moved p.1 hle
      have h7 : ¬ moves (atHeight p (sink (depth p) (ordinate p))) ≤ 0 := by
        rw [h6, not_le, lt_min_iff]
        exact ⟨(hpos p (not_le.1 h)).1, by linarith⟩
      simp only [g, f, if_neg h, if_neg h7]
      have h8 := hpos p (not_le.1 h)
      rw [h4, h5, atHeight_atHeight _ hle,
        rise_sink h8.1 ((mem_cell_near h8.2.2.le).1 p.2).1, atHeight_ordinate]
  · have hs : ∀ p ∈ {p | p ∈ bumpedCell ∧ 0 ≤ moves p}, 0 < depth p ∧ ordinate p ≠ 0 :=
      fun p hp => by
        have h1 := (depth_pos (Or.inl hp.1) hp.2).1
        exact ⟨h1, ((mem_bumpedCell_near (by rw [depth] at h1; linarith)).1 hp.1).1⟩
    exact continuous_if_le (continuous_moves.comp continuous_subtype_val) continuous_const
      continuous_subtype_val.continuousOn ((continuousOn_moved hs).1.comp
        continuous_subtype_val.continuousOn fun p hp => ⟨p.2, hp⟩)
      fun p hp => (moved_eq (Or.inl p.2) hp).1.symm
  · have hs : ∀ p ∈ {p | p ∈ cell ∧ 0 ≤ moves p}, 0 < depth p ∧ ordinate p ≠ 0 :=
      fun p hp => by
        have h1 := (depth_pos (Or.inr hp.1) hp.2).1
        have h2 := ((mem_cell_near (by rw [depth] at h1; linarith)).1 hp.1).1
        exact ⟨h1, abs_pos.1 (by linarith)⟩
    exact continuous_if_le (continuous_moves.comp continuous_subtype_val) continuous_const
      continuous_subtype_val.continuousOn ((continuousOn_moved hs).2.comp
        continuous_subtype_val.continuousOn fun p hp => ⟨p.2, hp⟩)
      fun p hp => (moved_eq (Or.inr p.2) hp).2.symm

/-- **The disc across the tunnel and two annuli cut the collar with the tunnel into a ball.** -/
theorem stabilised_exists_cut : ∃ (D : Fin 1 → closedBall (0 : ℂ) 1 → Space)
    (G : Fin 2 → Circle × Icc (0 : ℝ) 1 → Space),
    (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ joinedCollar ∧ Disjoint (range (D i)) edge ∧
      (∀ z : closedBall (0 : ℂ) 1, D i z ∈ drilledCore ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D i z = stabilisedAlpha i u) ∧
    (Pairwise fun i i' => Disjoint (range (D i)) (range (D i'))) ∧
    (∀ i s, Disjoint (range (D i)) (range (G s))) ∧
    (∀ s, IsEmbedding (G s) ∧ range (G s) ⊆ joinedCollar ∧
      (∀ u r, G s (u, r) ∈ drilledCore ↔ r = 0) ∧ (∀ u r, G s (u, r) ∈ edge ↔ r = 1) ∧
      (∀ u, G s (u, 0) = solidLoop s u) ∧
      ∀ t : ℝ, G s (Circle.exp (2 * Real.pi * t), 1) =
        solidParam (if s = 0 then (0, t) else (t, 0))) ∧
    (∀ x y, G 0 x = G 1 y ↔ x.1 = 1 ∧ y.1 = 1 ∧ x.2 = y.2) ∧
    Nonempty (↥(joinedCollar \ (drilledCore ∪ edge ∪ (⋃ i, range (D i)) ∪ ⋃ s, range (G s))) ≃ₜ
      ball (0 : ℂ × ℝ) 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tunnelDisc_spec
  refine ⟨fun _ => tunnelDisc, annulus, fun i => ⟨h1, h2, h3, h4, h5 i⟩,
    fun i i' h => (h (Subsingleton.elim i i')).elim, fun i s => ?_, fun s => ⟨isEmbedding_annulus s,
      ?_, fun u r => ?_, fun u r => ?_, fun u => rfl, fun t => ?_⟩, annulus_eq_iff, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨x, hx⟩
    have h6 := far_annulus s x
    rw [show annulus s x = tunnelDisc z from hx, norm_tunnelDisc] at h6
    linarith [mem_closedBall_zero_iff.1 z.2]
  · rintro _ ⟨x, rfl⟩
    exact Or.inl (by simp [collar, norm_annulus, x.2.2.1])
  · simp only [drilledCore, core, mem_ofPred_eq, norm_annulus, add_le_iff_nonpos_right]
    exact ⟨fun h => Subtype.ext (le_antisymm h.1 r.2.1),
      fun h => ⟨by simp [h], by linarith [far_annulus s (u, r)]⟩⟩
  · simp only [edge, mem_ofPred_eq, norm_annulus]
    exact ⟨fun h => Subtype.ext (by linarith : (r : ℝ) = 1), fun h => by simp [h]; norm_num⟩
  · have h2 : radius 1 = ⟨2, zero_le_two, le_rfl⟩ := Subtype.ext (by norm_num [radius])
    fin_cases s <;> simp [annulus, solidParam, h2, ← Circle.exp_neg]
  · obtain ⟨e⟩ := nonempty_homeomorph_bumpedCell
    obtain ⟨e'⟩ := nonempty_homeomorph_cell
    exact ⟨e.trans e'⟩

/-- The α-circle bounds no disc in the drilled solid torus: it goes round the tunnel. -/
theorem stabilisedAlpha_bounds_no_disc {F : closedBall (0 : ℂ) 1 → Space} (hF : Continuous F)
    (hU : range F ⊆ drilledCore) :
    ¬ ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = stabilisedAlpha 0 u := by
  intro h
  have h0 : ∀ z, ringCoord (F z) - 1 ≠ 0 := fun z hz => by
    have := (hU ⟨z, rfl⟩).2
    rw [hz, norm_zero] at this
    linarith
  refine no_retraction (fun z => ⟨(ringCoord (F z) - 1) / ‖ringCoord (F z) - 1‖,
    mem_sphere_zero_iff_norm.2 (by simp [h0 z])⟩) (Continuous.subtype_mk ?_ _) fun z u hu => ?_
  · have hc := (continuous_ringCoord.comp hF).sub (continuous_const (y := (1 : ℂ)))
    exact hc.div (Complex.continuous_ofReal.comp hc.norm) fun z => by simpa using h0 z
  · refine Circle.ext ?_
    change (ringCoord (F z) - 1) / ‖ringCoord (F z) - 1‖ = u
    rw [h z u hu, stabilisedAlpha, (coords_tunnelDisc (Circle.norm_coe u).le).1,
      add_sub_cancel_left, norm_div, Circle.norm_coe, Complex.norm_ofNat]
    push_cast
    ring

end

end BorderedFloer.BorderedDiagramTest
