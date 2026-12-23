/-
The tube along a chain of gaps.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.GapChains
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.ReflectingTube
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.WallFamilies
import Canon.Lemmas.TopManifold.DomainImage

/-!
# The tube of a chain of gaps

Along a chain of gaps the walls and the slabs over the chords make a tube, one step for each gap:
the wall, then the slab, through whose middle disc it goes at unit speed in the angle round the
chain.  The tube is injective up to the period, so if it came back with its ends turned the
manifold would not be orientable.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.Mating.Chain.band`: the walls and the slabs of a chain.
* `SkeinStructure.Guts.DiscSystem.Mating.Chain.tube`: the tube.

## Main results

* `SkeinStructure.Guts.DiscSystem.Mating.Chain.tube_inj`
* `SkeinStructure.Guts.DiscSystem.Mating.Chain.twist_eq_false`: it does not come back turned.
-/

open Set Metric Topology Filter Function
open scoped unitInterval Real ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

section Chord

/-- The ends of a chord at one parameter differ. -/
private theorem ends_ne (hD : D.IsPrime) (q : D.gaps) {t : ℝ} (ht : |t| ≤ 1) :
    D.rimAt q.1.1.1 (D.gapStart q.1.2.1 t q.1.2.2) ≠
      D.rimAt q.1.1.1 (D.gapStop q.1.2.1 t q.1.2.2) :=
  rimAt_gapStart_ne hD q.2.1.1 q.2.2.1 (q.2.1.2 _ q.2.2.1) ht

/-- The ends of a chord are on two different edges. -/
theorem gapPoint_ends_mem_edges (hD : D.IsPrime) (q : D.gaps) {t : ℝ} (ht : |t| ≤ 1) :
    D.gapPoint q t 0 ∈ D.edges q.1.1.1 ∧ D.gapPoint q t 1 ∈ D.edges q.1.1.1 ∧
      D.gapPoint q t 1 ∉ connectedComponentIn (D.edges q.1.1.1) (D.gapPoint q t 0) := by
  obtain ⟨⟨⟨i, b⟩, V, s⟩, ⟨hV, hVi⟩, hs, hh⟩ := q
  obtain ⟨hy, hne, -⟩ := cellNext_spec hD hV s
  have h0 := cellPoint_mem_edgeArc hD hV hs ht (r := 1) (by simp)
  have h1 := cellPoint_mem_edgeArc hD hV hy ht (r := -1) (by simp)
  rw [gapPoint_zero, gapPoint_one hD]
  dsimp only at h0 h1 ⊢
  have hyi := hVi _ hy
  generalize D.cellNext V s = y at hne h1 hyi ⊢
  obtain ⟨j, f⟩ := s
  obtain ⟨j', g⟩ := y
  obtain rfl : j = i := hVi _ hs
  obtain rfl : j' = j := hyi
  refine ⟨edgeArc_subset_edges _ _ h0, edgeArc_subset_edges _ _ h1, fun h => hne ?_⟩
  have hc := connectedComponentIn_eq (x := D.edgePoint j' f) (y := D.cellPoint V ⟨j', f⟩ t 1)
    (by rw [connectedComponentIn_edgePoint]; exact h0)
  rw [← hc, connectedComponentIn_edgePoint] at h
  exact congrArg (Sigma.mk j') (eq_of_mem_edgeArc h1 h)

/-- A point of a chord at one parameter belongs to that chord only. -/
theorem eq_of_gapPoint_eq (hX : IsPared P) (hD : D.IsPrime) {q q' : D.gaps}
    (hi : q'.1.1.1 = q.1.1.1) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) {u u' : I}
    (h : D.gapPoint q t u = D.gapPoint q' t' u') :
    (q' = q ∨ q' = D.flipGap q) ∧ t' = t ∧ u' = u := by
  obtain ⟨hq, rfl⟩ : q'.1.2 = q.1.2 ∧ t' = t := Prod.mk.inj (by_contra fun hne =>
    disjoint_gapPoint hX hD hi ht ht' hne u u' h)
  have hq' := eq_or_eq_flipGap hi hq
  refine ⟨hq', rfl, ?_⟩
  have hv : (D.gapPoint q t' u : ℂ) = D.gapPoint q t' u' := by
    rw [h]
    rcases hq' with rfl | rfl <;> rfl
  exact (Subtype.ext (AffineMap.lineMap_injective ℝ (ends_ne hD q ht) hv)).symm

/-- Being parabolic does not depend on the height in a slab. -/
private theorem slab_mem_parabolic_iff (i : Fin m) (z : closedBall (0 : ℂ) 1) (t s : ℝ) :
    D.slab i (z, t) ∈ parabolic P ↔ D.slab i (z, s) ∈ parabolic P := by
  have h : D.slab i ⁻¹' parabolic P =
      closure {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ z ∉ D.edges i} ×ˢ univ := by
    rw [parabolic, (D.isOpenEmbedding_slab i).isOpenMap.preimage_closure_eq_closure_preimage
      (D.isOpenEmbedding_slab i).continuous, ← closure_univ, ← closure_prod_eq]
    congr 1
    ext ⟨w, r⟩
    simp [D.slab_mem_boundary_iff, D.slab_mem_iff, edges]
  rw [← mem_preimage (f := D.slab i), h, ← mem_preimage (f := D.slab i), h]
  simp

end Chord

/-- An odd increasing map of `[-1/2, 1/2]` onto `[-1, 1]`, of slope `l` about `0`. -/
def ramp (l y : ℝ) : ℝ :=
  (8 - l) / 3 * y + (l - (8 - l) / 3) * max (-1 / 8) (min (1 / 8) y)

private theorem continuous_ramp (l : ℝ) : Continuous (ramp l) := by
  unfold ramp
  fun_prop

/-- The ramp increases strictly. -/
theorem strictMono_ramp {l : ℝ} (h0 : 0 < l) (h8 : l < 8) : StrictMono (ramp l) := by
  intro y y' h
  have hm : max (-1 / 8 : ℝ) (min (1 / 8) y) ≤ max (-1 / 8) (min (1 / 8) y') :=
    max_le_max le_rfl (min_le_min le_rfl h.le)
  have hd : max (-1 / 8 : ℝ) (min (1 / 8) y') - max (-1 / 8) (min (1 / 8) y) ≤ y' - y := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  unfold ramp
  rcases hm.lt_or_eq with hlt | he
  · nlinarith
  · rw [he]
    nlinarith

/-- About `0` the ramp is linear. -/
theorem ramp_of_abs_le {l y : ℝ} (h : |y| ≤ 1 / 8) : ramp l y = l * y := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [ramp, min_eq_right h2, max_eq_right (by linarith)]
  ring

private theorem ramp_half (l : ℝ) : ramp l (1 / 2) = 1 ∧ ramp l (-1 / 2) = -1 := by
  constructor <;> norm_num [ramp] <;> ring

namespace Mating.Chain

variable {M : Mating D} {W : WallFamily M} (C : M.Chain)

variable (W) in
/-- The middles of the walls of a chain and the slabs over its chords. -/
def band : Set X :=
  ⋃ j : ℤ, range (fun a => W.wall (C.gap j) (a, 0)) ∪
    D.slab (C.gap j).1.1.1 '' (range (D.gapPoint (C.gap j) 0) ×ˢ Icc (-1) 1)

/-- The wall and the slab at each gap of a chain are in its band. -/
theorem subset_band (j : ℤ) : range (fun a => W.wall (C.gap j) (a, 0)) ∪
    D.slab (C.gap j).1.1.1 '' (range (D.gapPoint (C.gap j) 0) ×ˢ Icc (-1) 1) ⊆ C.band W :=
  subset_iUnion (fun k : ℤ => range (fun a => W.wall (C.gap k) (a, 0)) ∪
    D.slab (C.gap k).1.1.1 '' (range (D.gapPoint (C.gap k) 0) ×ˢ Icc (-1) 1)) j

variable (W) in
/-- The wall and the slab after the gap `j`, for the parameters in `[0, 1]`. -/
def piece (j : ℤ) (p : ℝ × I × ℝ) : X :=
  if p.1 ≤ 1 / 2 then
    W.wall (C.gap j) ((projIcc 0 1 zero_le_one (2 * p.1), turn (C.turnAt j) p.2.1), p.2.2)
  else D.slab (C.gap (j + 1)).1.1.1
    (D.gapPoint (C.gap (j + 1)) (W.width p.2.2) (turn (C.turnAt (j + 1)) p.2.1),
      height (C.gap (j + 1)).1.1.2 * ramp (π / C.period) (2 * p.1 - 3 / 2))

variable (W) in
/-- The pieces one after another. -/
def tube (p : ℝ × I × ℝ) : X :=
  C.piece W ⌊p.1⌋ (Int.fract p.1, p.2)

/-- Whether the ends come back turned. -/
def twist : Bool :=
  xor (C.turnAt C.period) (C.turnAt 0)

/-- The slope of the ramp of a chain is positive. -/
theorem slope_pos : 0 < π / (C.period : ℝ) :=
  div_pos Real.pi_pos (by exact_mod_cast C.period_pos)

/-- The slope of the ramp of a chain is small enough. -/
theorem slope_lt : π / (C.period : ℝ) < 8 := by
  have hk : (1 : ℝ) ≤ C.period := by exact_mod_cast C.period_pos
  calc π / (C.period : ℝ) ≤ π := div_le_self Real.pi_pos.le hk
    _ < 8 := by linarith [Real.pi_le_four]

/-- The wall after a gap ends on the slab where the chord of the next one starts. -/
theorem piece_of_mem_slab {j : ℤ} {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 1) (r : I × ℝ) :
    C.piece W j (x, r) = D.slab (C.gap (j + 1)).1.1.1
      (D.gapPoint (C.gap (j + 1)) (W.width r.2) (turn (C.turnAt (j + 1)) r.1),
        height (C.gap (j + 1)).1.1.2 * ramp (π / C.period) (2 * x - 3 / 2)) := by
  unfold piece
  rcases hx.1.eq_or_lt with rfl | h
  · rw [if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right, Icc.mk_one,
      W.wall_right, turn_xor, ← C.turnAt_succ,
      show (1 : ℝ) - 3 / 2 = -1 / 2 by norm_num, (ramp_half _).2, C.gap_succ]
    simp only [gapSide, side, flipGap]
    refine congrArg (D.slab _) (Prod.ext rfl ?_)
    cases (M.mate (C.gap j)).1.1.2 <;> simp [height]
  · rw [if_neg h.not_ge]

private theorem piece_one (j : ℤ) (r : I × ℝ) :
    C.piece W j (1, r) = C.piece W (j + 1) (0, r) := by
  rw [C.piece_of_mem_slab ⟨by norm_num, le_rfl⟩, piece, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mul_zero, projIcc_left, Icc.mk_zero, W.wall_left, show (2 : ℝ) * 1 - 3 / 2 = 1 / 2 by norm_num,
    (ramp_half _).1, mul_one]
  rfl

private theorem continuous_piece (j : ℤ) : Continuous (C.piece W j) := by
  have hg : Continuous fun p : ℝ × I × ℝ =>
      D.gapPoint (C.gap (j + 1)) (W.width p.2.2) (turn (C.turnAt (j + 1)) p.2.1) :=
    continuous_gapPoint _ (W.continuous_width.comp' (continuous_snd.comp' continuous_snd))
      ((continuous_turn _).comp' (continuous_fst.comp' continuous_snd))
  refine Continuous.if_le ?_ ?_ continuous_fst continuous_const fun p hp => ?_
  · exact (W.isEmbedding_wall _).continuous.comp
      (((continuous_projIcc.comp (by fun_prop)).prodMk
        ((continuous_turn _).comp (by fun_prop))).prodMk (by fun_prop))
  · exact (D.isOpenEmbedding_slab _).continuous.comp (hg.prodMk
      (continuous_const.mul ((continuous_ramp _).comp (by fun_prop))))
  · have h := C.piece_of_mem_slab (W := W) (j := j) (x := p.1) ⟨hp.ge, by linarith⟩ p.2
    rwa [piece, if_pos hp.le] at h

/-- On a step the tube is its piece. -/
theorem tube_eq_piece (j : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (r : I × ℝ) :
    C.tube W (j + x, r) = C.piece W j (x, r) := by
  rcases hx.2.lt_or_eq with h | rfl
  · rw [tube, show ⌊(j : ℝ) + x⌋ = j from Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith⟩,
      Int.fract_intCast_add, Int.fract_eq_self.2 ⟨hx.1, h⟩]
  · rw [tube, piece_one, show (j : ℝ) + 1 = ((j + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast, Int.fract_intCast]

/-- The tube is continuous. -/
theorem continuous_tube : Continuous (C.tube W) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  set j := ⌊p.1⌋
  have hon : ∀ i : ℤ, ContinuousOn (C.tube W) (Prod.fst ⁻¹' Icc (i : ℝ) (i + 1)) := fun i => by
    refine ((C.continuous_piece i).comp (g := C.piece W i)
      (f := fun q : ℝ × I × ℝ => (q.1 - i, q.2)) (by fun_prop)).continuousOn.congr fun q hq => ?_
    have h := C.tube_eq_piece (W := W) i (x := q.1 - i)
      ⟨sub_nonneg.2 hq.1, by linarith [hq.2]⟩ q.2
    rwa [add_sub_cancel] at h
  refine ((hon (j - 1)).union_of_isClosed (hon j) (isClosed_Icc.preimage continuous_fst)
    (isClosed_Icc.preimage continuous_fst)).continuousAt ?_
  refine mem_of_superset ((isOpen_Ioo (a := ((j - 1 : ℤ) : ℝ)) (b := (j : ℝ) + 1)).preimage
    continuous_fst |>.mem_nhds ⟨?_, Int.lt_floor_add_one _⟩) fun q hq => ?_
  · push_cast
    linarith [Int.floor_le p.1]
  · rcases le_total q.1 (j : ℝ) with h | h
    · exact Or.inl ⟨hq.1.le, by push_cast; linarith⟩
    · exact Or.inr ⟨h, hq.2.le⟩

/-- The tube repeats after the period, its lines turned by the twist. -/
theorem tube_add_period (x : ℝ) (u : I) (t : ℝ) :
    C.tube W (x + C.period, u, t) = C.tube W (x, turn C.twist u, t) := by
  have hg : ∀ i : ℤ, C.gap (i + C.period) = C.gap i := fun i => by
    simpa using C.gap_add_mul_period i 1
  have hr : ∀ i : ℤ, turn (C.turnAt (i + C.period)) u = turn (C.turnAt i) (turn C.twist u) :=
    fun i => by rw [C.turnAt_add_period, turn_xor]; rfl
  simp only [tube, piece, Int.floor_add_natCast, Int.fract_add_natCast,
    add_right_comm ⌊x⌋ (C.period : ℤ) 1, hg, hr]

private theorem turnAt_succ_injective {j j' : ℤ} (hg : C.gap j' = C.gap j) {u u' : I}
    (h : turn (C.turnAt (j' + 1)) u' = turn (C.turnAt (j + 1)) u) :
    turn (C.turnAt j') u' = turn (C.turnAt j) u := by
  refine turn_injective (M.rev (C.gap j)) ?_
  rw [turn_xor, turn_xor, ← C.turnAt_succ]
  conv_lhs => rw [← hg, ← C.turnAt_succ]
  exact h

variable (hX : IsPared P) (hD : D.IsPrime)
include hX hD

private theorem piece_inj {j j' : ℤ} {x x' : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hx' : x' ∈ Ico (0 : ℝ) 1)
    {r r' : I × ℝ} (h : C.piece W j (x, r) = C.piece W j' (x', r')) :
    C.gap j' = C.gap j ∧ x' = x ∧ r'.2 = r.2 ∧
      turn (C.turnAt j') r'.1 = turn (C.turnAt j) r.1 := by
  have hoff : ∀ {i i' : ℤ} {y y' : ℝ} {a a' : I × ℝ}, y ≤ 1 / 2 → 1 / 2 < y' → y' < 1 →
      C.piece W i (y, a) ≠ C.piece W i' (y', a') := by
    intro i i' y y' a a' hy hy' hy1 he
    rw [piece, piece, if_pos hy, if_neg hy'.not_ge] at he
    have hc := connectedComponentIn_subset _ _ (W.range_wall_subset (C.gap i)
      (mem_range_self ((projIcc 0 1 zero_le_one (2 * y), turn (C.turnAt i) a.1), a.2)))
    rw [he] at hc
    refine (slab_mem_cut_iff _ _).1 hc ?_
    have hm := strictMono_ramp C.slope_pos C.slope_lt
    have h1 := hm (show -1 / 2 < 2 * y' - 3 / 2 by linarith)
    have h2 := hm (show 2 * y' - 3 / 2 < 1 / 2 by linarith)
    rw [(ramp_half _).1] at h2
    rw [(ramp_half _).2] at h1
    cases (C.gap (i' + 1)).1.1.2 <;> simp [height] <;> constructor <;> linarith
  rcases le_or_gt x (1 / 2) with h1 | h1 <;> rcases le_or_gt x' (1 / 2) with h2 | h2
  · rw [piece, piece, if_pos h1, if_pos h2] at h
    have hg : C.gap j' = C.gap j := by
      by_contra hne
      exact disjoint_left.1 (W.disjoint_wall (C.gap j) (C.gap j') hne
        fun e => C.mate_gap_ne j j' e.symm) ⟨_, rfl⟩ ⟨_, h.symm⟩
    rw [hg] at h
    obtain ⟨⟨hp, hu⟩, ht⟩ := Prod.ext_iff.1 ((W.isEmbedding_wall _).injective h) |>.imp_left
      Prod.ext_iff.1
    dsimp only at hp hu ht
    have hmem : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 / 2 → 2 * y ∈ Icc (0 : ℝ) 1 :=
      fun h h' => ⟨by linarith, by linarith⟩
    rw [projIcc_of_mem _ (hmem hx.1 h1), projIcc_of_mem _ (hmem hx'.1 h2), Subtype.mk.injEq] at hp
    exact ⟨hg, by linarith, ht.symm, hu.symm⟩
  · exact absurd h (hoff h1 h2 hx'.2)
  · exact absurd h.symm (hoff h2 h1 hx.2)
  · rw [piece, piece, if_neg h1.not_ge, if_neg h2.not_ge] at h
    have hi : (C.gap (j' + 1)).1.1.1 = (C.gap (j + 1)).1.1.1 := by
      by_contra hne
      exact disjoint_left.1 (D.disjoint_range hne) ⟨_, h.symm⟩ ⟨_, rfl⟩
    rw [hi] at h
    obtain ⟨hz, hh⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab _).injective h)
    obtain ⟨hq, ht, hu⟩ := eq_of_gapPoint_eq hX hD hi (W.abs_width_le _) (W.abs_width_le _) hz
    have hq' : C.gap (j' + 1) = C.gap (j + 1) :=
      hq.resolve_right fun e => C.mate_gap_ne j (j' + 1) (by rw [e, C.mate_gap_succ])
    have hg : C.gap j' = C.gap j := by
      rw [C.gap_succ, C.gap_succ] at hq'
      simpa only [flipGap_flipGap, M.mate_mate] using
        congrArg (fun q => M.mate (D.flipGap q)) hq'
    refine ⟨hg, ?_, W.strictMono_width.injective ht, C.turnAt_succ_injective hg hu⟩
    rw [hq'] at hh
    have := (strictMono_ramp C.slope_pos C.slope_lt).injective
      (mul_left_cancel₀ (by cases (C.gap (j + 1)).1.1.2 <;> simp [height]) hh)
    linarith

/-- The tube is injective up to the period. -/
theorem tube_inj {p p' : ℝ × I × ℝ} (h : C.tube W p = C.tube W p') :
    ∃ l : ℤ, p'.1 = p.1 + l * C.period ∧ p'.2.2 = p.2.2 ∧
      (l = 0 ∨ C.twist = false → p'.2.1 = p.2.1) := by
  obtain ⟨x, u, t⟩ := p
  obtain ⟨x', u', t'⟩ := p'
  obtain ⟨hg, hx, ht, hu⟩ := C.piece_inj hX hD (mem_Ico.2 ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)
    (mem_Ico.2 ⟨Int.fract_nonneg x', Int.fract_lt_one x'⟩) h
  obtain ⟨l, hl⟩ := (C.gap_eq_iff _ _).1 hg.symm
  have hj : ⌊x'⌋ = ⌊x⌋ + l * C.period := by linarith
  refine ⟨l, ?_, ht, fun h0 => turn_injective (C.turnAt ⌊x⌋) ?_⟩
  · have := congrArg (fun a : ℤ => (a : ℝ)) hj
    push_cast at this
    dsimp only
    linarith [Int.self_sub_floor x, Int.self_sub_floor x']
  · have e : C.turnAt ⌊x'⌋ = C.turnAt ⌊x⌋ := by
      rcases h0 with rfl | h0
      · rw [hj, zero_mul, add_zero]
      · have hper : Periodic C.turnAt (C.period : ℤ) := fun i => by
          rw [C.turnAt_add_period, ← twist, h0, Bool.xor_false]
        rw [hj]
        exact hper.int_mul l ⌊x⌋
    rw [e] at hu
    exact hu

omit hX in
/-- The tube meets the boundary of the manifold on the lines of the ends. -/
theorem tube_mem_boundary_iff (p : ℝ × I × ℝ) :
    C.tube W p ∈ TopManifold.boundary 3 X ↔ p.2.1 = 0 ∨ p.2.1 = 1 := by
  unfold tube piece
  split_ifs
  · rw [W.mem_boundary_iff]
    exact turn_eq_end_iff _ _
  · rw [D.slab_mem_boundary_iff, norm_gapPoint_eq_one_iff hD _ (W.abs_width_le _)]
    exact turn_eq_end_iff _ _

omit hX in
/-- The ends of the middle of the tube are in `P` off the parabolic part. -/
theorem tube_end_mem (x : ℝ) {e : I} (he : e = 0 ∨ e = 1) :
    C.tube W (x, e, 0) ∈ P \ parabolic P := by
  simp only [tube, piece]
  split_ifs
  · exact ⟨(W.mem_iff _ _).2 ((turn_eq_end_iff _ _).2 he), W.notMem_parabolic _ _⟩
  · set q := C.gap (⌊x⌋ + 1)
    obtain ⟨h0, h1, -⟩ := gapPoint_ends_mem_edges hD q (t := 0) (by simp)
    have hw := W.notMem_parabolic q ((0, turn (C.turnAt (⌊x⌋ + 1)) e), 0)
    rw [W.wall_left, gapSide, side, W.width_zero] at hw
    rw [W.width_zero]
    refine ⟨(D.slab_mem_iff _ _).2 ?_, fun h => hw ((slab_mem_parabolic_iff _ _ _ _).1 h)⟩
    rcases (turn_eq_end_iff (C.turnAt (⌊x⌋ + 1)) e).2 he with e' | e' <;> rw [e']
    exacts [h0, h1]

omit hX hD in
/-- The tube meets the middle discs three quarters into each step. -/
theorem tube_mem_middle_iff (p : ℝ × I × ℝ) :
    C.tube W p ∈ D.middle ↔ ∃ j : ℤ, p.1 = j + 3 / 4 := by
  have hcut : ∀ y ∈ D.cut, y ∉ D.middle := fun y hy hm => by
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hm
    obtain rfl : t = 0 := ht
    exact (slab_mem_cut_iff i _).1 hy ⟨by norm_num, by norm_num⟩
  have hfr : (∃ j : ℤ, p.1 = j + 3 / 4) ↔ Int.fract p.1 = 3 / 4 := by
    refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨⌊p.1⌋, by rw [← h]; exact (Int.floor_add_fract _).symm⟩⟩
    rw [hj, Int.fract_intCast_add]
    exact Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  rw [hfr]
  unfold tube piece
  split_ifs with h
  · refine iff_of_false (hcut _ ?_) (by linarith)
    exact connectedComponentIn_subset _ _ (W.range_wall_subset _ (mem_range_self _))
  · refine ⟨fun hm => ?_, fun hx => mem_iUnion.2 ⟨_, _, ?_, rfl⟩⟩
    · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 hm
      obtain rfl : t = 0 := ht
      have hi : i = (C.gap (⌊p.1⌋ + 1)).1.1.1 := by
        by_contra hne
        exact disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, he.symm⟩
      subst hi
      have h0 := (Prod.mk.inj ((D.isOpenEmbedding_slab _).injective he)).2
      have := (strictMono_ramp C.slope_pos C.slope_lt).injective (a₁ := 2 * Int.fract p.1 - 3 / 2)
        (a₂ := 0) (by
          rw [ramp_of_abs_le (y := 0) (by norm_num), mul_zero]
          exact (mul_eq_zero.1 h0.symm).resolve_left
            (by cases (C.gap (⌊p.1⌋ + 1)).1.1.2 <;> simp [height]))
      linarith
    · show height _ * ramp _ (2 * Int.fract p.1 - 3 / 2) = 0
      rw [hx, ramp_of_abs_le (by norm_num)]
      ring

omit hX hD in
/-- The middle of the tube runs over the band of the chain. -/
theorem range_tube : range (fun p : ℝ × I => C.tube W (p.1, p.2, 0)) = C.band W := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, u⟩, rfl⟩
    simp only [tube, piece]
    split_ifs
    · exact mem_iUnion.2 ⟨⌊x⌋, Or.inl (mem_range_self _)⟩
    · refine mem_iUnion.2 ⟨⌊x⌋ + 1, Or.inr ⟨_, ⟨⟨_, rfl⟩, ?_⟩, by rw [W.width_zero]⟩⟩
      have hm := strictMono_ramp C.slope_pos C.slope_lt
      have h1 := hm.monotone (show -1 / 2 ≤ 2 * Int.fract x - 3 / 2 by linarith)
      have h2 := hm.monotone (show 2 * Int.fract x - 3 / 2 ≤ 1 / 2 by
        linarith [Int.fract_lt_one x])
      rw [(ramp_half _).1] at h2
      rw [(ramp_half _).2] at h1
      cases (C.gap (⌊x⌋ + 1)).1.1.2 <;> simp [height] <;> constructor <;> linarith
  · refine iUnion_subset fun j => union_subset ?_ ?_
    · rintro _ ⟨⟨a, v⟩, rfl⟩
      refine ⟨(j + (a : ℝ) / 2, turn (C.turnAt j) v), ?_⟩
      have ha : (a : ℝ) / 2 ≤ 1 / 2 := by linarith [a.2.2]
      show C.tube W _ = _
      rw [C.tube_eq_piece j ⟨by linarith [a.2.1], by linarith⟩, piece, if_pos ha, turn_xor,
        mul_div_cancel₀ _ two_ne_zero, projIcc_val]
      simp [turn]
    · rintro _ ⟨⟨z, h⟩, ⟨⟨v, rfl⟩, hh⟩, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
      have hl : ∃ y ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          height (C.gap (i + 1)).1.1.2 * ramp (π / C.period) y = h := by
        obtain ⟨y, hy, he⟩ := intermediate_value_Icc (f := ramp (π / C.period))
          (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) (continuous_ramp _).continuousOn
          (show height (C.gap (i + 1)).1.1.2 * h ∈ _ by
            rw [(ramp_half _).1, (ramp_half _).2]
            cases (C.gap (i + 1)).1.1.2 <;> simp [height] <;> constructor <;>
              linarith [hh.1, hh.2])
        refine ⟨y, hy, ?_⟩
        rw [he, ← mul_assoc]
        cases (C.gap (i + 1)).1.1.2 <;> simp [height]
      obtain ⟨y, hy, he⟩ := hl
      refine ⟨(i + (y / 2 + 3 / 4), turn (C.turnAt (i + 1)) v), ?_⟩
      show C.tube W _ = _
      rw [C.tube_eq_piece i ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        C.piece_of_mem_slab ⟨by linarith [hy.1], by linarith [hy.2]⟩, turn_xor,
        show 2 * (y / 2 + 3 / 4) - 3 / 2 = y by ring, he, W.width_zero]
      simp [turn]

/-- **No chain comes back with its ends turned.** -/
theorem twist_eq_false (W : WallFamily M) (o : Nonempty (TopManifold.Orientation 3 X)) :
    C.twist = false := by
  by_contra htw
  rw [Bool.not_eq_false] at htw
  have hk : (0 : ℝ) < C.period := by exact_mod_cast C.period_pos
  let υ : ℝ → I := fun y => ⟨1 / 2 + Real.arctan y / π, by
    have h1 : -(1 / 2) < Real.arctan y / π := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.neg_pi_div_two_lt_arctan y]
    have h2 : Real.arctan y / π < 1 / 2 := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two y]
    constructor <;> linarith⟩
  have hυ : Injective υ := fun y y' h => Real.arctan_injective
    ((div_left_inj' Real.pi_pos.ne').1 (add_left_cancel (congrArg Subtype.val h :)))
  let h : ℂ × ℝ → X := fun p => C.tube W (C.period * p.2, υ p.1.im, p.1.re)
  have hc : Continuous h := C.continuous_tube.comp (by fun_prop)
  refine TopManifold.false_of_reflecting_tube hX.isManifold o h (fun z τ => ?_) fun a => ?_
  · simp only [h]
    rw [mul_add, mul_one, tube_add_period, htw, Complex.conj_re, Complex.conj_im]
    refine congrArg (fun u => C.tube W (_, u, _)) (Subtype.ext ?_)
    simp [turn, υ, Real.arctan_neg]
    ring
  have hinj : InjOn h {p | p.2 ∈ Ioo a (a + 1)} := by
    intro p hp p' hp' e
    obtain ⟨l, hl, ht, hu⟩ := C.tube_inj hX hD e
    dsimp only at hl ht hu
    have hl0 : l = 0 := by
      have h1 : p'.2 = p.2 + l := mul_left_cancel₀ hk.ne' (by rw [hl]; ring)
      have h2 : (l : ℝ) < 1 := by linarith [hp.1, hp'.2]
      have h3 : (-1 : ℝ) < l := by linarith [hp.2, hp'.1]
      norm_cast at h2 h3
      omega
    subst hl0
    refine Prod.ext (Complex.ext ht.symm (hυ (hu (Or.inl rfl))).symm) ?_
    simpa [hk.ne', eq_comm] using hl
  refine .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val)
    (fun p p' e => Subtype.ext (hinj p.2 p'.2 e)) fun O hO => ?_
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hU : IsOpen (e ⁻¹' (Subtype.val '' O)) :=
    ((isOpen_Ioo.preimage continuous_snd).isOpenMap_subtype_val O hO).preimage e.continuous
  have himg := (TopManifold.isOpen_image_and_exists_chart_of_injOn hX.isManifold hU
    (f := fun v => h (e v)) (hc.comp e.continuous).continuousOn (fun v hv v' hv' he =>
      e.injective (hinj (by obtain ⟨w, -, hw⟩ := hv; exact hw ▸ w.2)
        (by obtain ⟨w, -, hw⟩ := hv'; exact hw ▸ w.2) he))).1
  rwa [show (fun v => h (e v)) = h ∘ e from rfl, image_comp,
    image_preimage_eq _ e.surjective, image_image] at himg

end Mating.Chain

end SkeinStructure.Guts.DiscSystem

end
