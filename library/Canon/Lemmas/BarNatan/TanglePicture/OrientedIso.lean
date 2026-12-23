/-
Records of one oriented tangle diagram draw isotopic pictures.
-/
import Canon.Lemmas.BarNatan.TanglePicture.Isotopic
import Canon.Lemmas.BarNatan.TanglePicture.Straightness

/-!
# Records of one oriented tangle diagram draw isotopic pictures

## Main results

* `BarNatan.OrientedTangleDiagram.Draws.isotopic`
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan

variable {s : List Bool}

namespace TangleDiagram.Drawing

variable {T : TangleDiagram s.length} {P : T.Drawing} {D : OrientedTanglePicture s}

/-- Near a crossing the first parts of the strands are the darts that run away from it. -/
theorem eventually_coord_mem_starts_iff (hD : P.picture = D.toTanglePicture) (c : T.Crossing) :
    ∀ᶠ w in 𝓝 (0 : ℂ), P.coord c w ∈ D.starts ↔ ∃ q : Fin 4,
      (∀ᶠ z in P.tip (.inr ⟨c, q⟩), z ∈ D.starts) ∧
        ∃ r : ℝ, 0 < r ∧ w = r * Circle.exp (markAngle 4 q) := by
  obtain ⟨δ, h⟩ := P.exists_hasCollar
  have hcurve : D.curve = P.curve := congrArg TanglePicture.curve hD.symm
  have hcross : D.crossings = range P.centre := congrArg TanglePicture.crossings hD.symm
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q : Fin 4, P.coord c (r * Circle.exp (markAngle 4 q)) ∈
      D.starts ↔ ∀ᶠ z in P.tip (.inr ⟨c, q⟩), z ∈ D.starts := eventually_all.2 fun q => by
    rcases tip_opp hD c q with ⟨h2, -⟩ | ⟨h2, -⟩
    · filter_upwards [eventually_map.1 h2] with r hr using iff_of_true hr h2
    · filter_upwards [eventually_map.1 h2] with r hr using
        iff_of_false hr fun h3 => (h2.and h3).exists.elim fun z hz => hz.1 hz.2
  obtain ⟨ε, hε, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  obtain ⟨e, he1, he2, he⟩ := D.exists_directed_axes (P.centre c) (hcross ▸ mem_range_self c)
  have h2 : P.coord c 0 = P.centre c := by simp [HoledDisc.coord]
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), P.coord c w ∈ e.source :=
    (P.coordHomeo c).continuous.continuousAt (e.open_source.mem_nhds (by
      rwa [HoledDisc.coordHomeo_apply, h2]))
  have hn : ∀ (r : ℝ) (q : Fin 4), ‖(r * Circle.exp (markAngle 4 q) : ℂ)‖ = |r| := fun r q => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  filter_upwards [h3, ball_mem_nhds 0 (lt_min hε one_pos)] with w hw hwε
  rw [mem_ball_zero_iff, lt_min_iff] at hwε
  constructor
  · intro hs
    obtain ⟨h4, h5⟩ := (he _ hw).2.2.1 hs
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [h2, he2] at h5
      simp at h5
    rw [hcurve, coord_mem_curve_iff h (by linarith [h.pos]),
      ← div_norm_mem_circlePoints_four hw0] at h4
    obtain ⟨q, hq⟩ := h4
    have h6 : w = ‖w‖ * Circle.exp (markAngle 4 q) := by
      refine Eq.trans ?_ (congrArg _ hq.symm)
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))]
    exact ⟨q, (h1 ⟨norm_pos_iff.2 hw0, hwε.1⟩ q).1 (h6 ▸ hs), ‖w‖, norm_pos_iff.2 hw0, h6⟩
  · rintro ⟨q, hq, r, hr, rfl⟩
    rw [hn, abs_of_pos hr] at hwε
    exact (h1 ⟨hr, hwε.1⟩ q).2 hq

/-- The pieces of strands are the arcs of a drawing, prolonged to the crossings. -/
theorem mem_pieces_iff {k : ℕ} {T : TangleDiagram k} {P : T.Drawing} {A : Set ℂ} :
    A ∈ P.picture.pieces ↔ ∃ B ∈ P.arcs, P.spread B = A := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : z ∈ P.spread (⋃₀ P.arcs) := P.curve_sdiff ▸ hz
    obtain ⟨B, hB, hzB⟩ := hz'.2.2
    exact ⟨B, hB, (connectedComponentIn_of_mem_arcs hB ⟨hz'.1, hz'.2.1, hzB⟩).2.symm⟩
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨z, hz⟩ := ArcPicture.nonempty_of_mem_arcs hB
    exact ⟨z, connectedComponentIn_of_mem_arcs hB (HoledDisc.subset_spread
      ((subset_sUnion_of_mem hB).trans P.sUnion_arcs_subset) hz)⟩

/-- The closed pieces of strands are the closed arcs of a drawing. -/
theorem exists_loop {k : ℕ} {T : TangleDiagram k} {P : T.Drawing}
    {L : Fin T.arcs.loops → Set ℂ} {R : Fin T.regions → Set ℂ} (h : P.IsNumbering T.outside L R)
    {A : Set ℂ} (hA : A ∈ P.picture.pieces) (hJ : IsJordanCurve A) : ∃ l, L l = A := by
  obtain ⟨B, hB, rfl⟩ := mem_pieces_iff.1 hA
  rcases P.closed_or_ends B hB with ⟨hBJ, hBi⟩ | ⟨x, y, hxy, hin⟩
  · obtain ⟨l, -, hl⟩ := h.closed_arcs.surjOn ⟨hB, hBJ⟩
    exact ⟨l, by rw [hl, HoledDisc.spread_eq hBi]⟩
  -- an arc that ends at crossings is not closed when it is prolonged to them
  have h1 : ∀ c q, P.mark (.inr ⟨c, q⟩) ∉ B := fun c q hm => by
    have h2 := centre_mem_closure_spread hm
    rw [hJ.isCompact.isClosed.closure_eq] at h2
    exact h2.2.1 c rfl
  have h2 : P.spread B = B := by
    refine Subset.antisymm (fun w hw => ?_)
      (HoledDisc.subset_spread ((subset_sUnion_of_mem hB).trans P.sUnion_arcs_subset))
    by_cases hs : w ∈ P.surface
    · exact (HoledDisc.mem_spread_iff hs).1 hw
    exfalso
    obtain ⟨c, u, s, h0, rfl⟩ := P.exists_spoke hs hw.2.1
    have hw' := hw.2.2
    rw [P.retract_spoke _ _ h0.le] at hw'
    obtain - | c := c
    · have h3 := hw.1
      rw [P.norm_spoke_none u h0.le] at h3
      linarith
    have h3 : P.circleMap (some c) u ∈ ({P.mark x, P.mark y} : Set ℂ) := by
      by_contra h3
      exact disjoint_left.1 (P.disjoint_inner_range _) (hin ⟨hw', h3⟩) (mem_range_self u)
    have h4 : ∀ x, P.circleMap (some c) u = P.mark x → P.mark x ∉ B := by
      rintro (q | ⟨c', q⟩) h4
      · exact absurd (P.mark_mem (.inl q))
          (disjoint_left.1 (P.disjoint_range (Option.some_ne_none c)) (h4 ▸ mem_range_self u))
      · exact h1 c' q
    exact h3.elim (fun h => h4 x h hxy.left_mem) fun h => h4 y h hxy.right_mem
  exact absurd (h2 ▸ hxy) (hJ.not_isArc _ _)

end TangleDiagram.Drawing

/-- **Records of one oriented tangle diagram draw isotopic pictures.** -/
theorem OrientedTangleDiagram.Draws.isotopic {T T' : OrientedTangleDiagram s}
    {D D' : OrientedTanglePicture s} (h : T.Draws D) (h' : T'.Draws D') (hT : T.Iso T') :
    D.Isotopic D' := by
  obtain ⟨P, hP, hs, L, R, hN, hl⟩ := h
  obtain ⟨P', hP', hs', L', R', hN', hl'⟩ := h'
  obtain ⟨e, r, eL, eR, hpair, hover, hstart, hregion, hbase, hsides, hleft⟩ := hT
  obtain ⟨g, hg, hgc, hgL, hgR⟩ :=
    TangleDiagram.Drawing.exists_isIsotopic hN hN' hpair hover hregion hbase hsides
  have hcross : D.crossings = range P.centre := congrArg TanglePicture.crossings hP.symm
  have hloop : ∀ l, L l ∈ D.counterclockwise ↔ L' (eL l) ∈ D'.counterclockwise := fun l => by
    rw [← hl, ← hl', hleft, hgR]
  refine ⟨g, by rwa [← hP, ← hP'], ?_, Subset.antisymm ?_ fun A hA => ?_⟩
  · rw [hcross]
    rintro _ ⟨c, rfl⟩
    have h1 := TangleDiagram.Drawing.eventually_coord_mem_starts_iff hP c
    have h2 := TangleDiagram.Drawing.eventually_coord_mem_starts_iff hP' (e c)
    let φ : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (quarter (r c) : ℂ) (Circle.coe_ne_zero _)).trans
      (P.coordHomeo c)
    have hφ : ∀ w, φ w = P.coord c (quarter (r c) * w) := fun w => rfl
    have hφ0 : φ 0 = P.centre c := by simp [hφ, HoledDisc.coord]
    have h3 : Tendsto (fun w : ℂ => quarter (r c) * w) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (mul_zero _)
    rw [← hφ0, ← φ.map_nhds_eq, eventually_map]
    filter_upwards [h3.eventually h1, h2, closedBall_mem_nhds (0 : ℂ) one_pos] with w hw hw' hw1
    rw [hφ, hgc c w (mem_closedBall_zero_iff.1 hw1), hw, hw',
      (Equiv.addRight (r c)).surjective.exists]
    refine exists_congr fun q => and_congr ?_ (exists_congr fun ρ => and_congr_right fun _ => ?_)
    · rw [← hs, ← hs', ← hstart]
      rfl
    · rw [← exp_markAngle_mul_quarter q (r c), Circle.coe_mul, mul_left_comm,
        mul_right_inj' (Circle.coe_ne_zero _)]
      rfl
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨h1, h2⟩ := D.counterclockwise_subset hA
    rw [← hP] at h1
    obtain ⟨l, rfl⟩ := TangleDiagram.Drawing.exists_loop hN h1 h2
    exact mem_of_eq_of_mem (hgL l) ((hloop l).1 hA)
  · obtain ⟨h1, h2⟩ := D'.counterclockwise_subset hA
    rw [← hP'] at h1
    obtain ⟨l, rfl⟩ := TangleDiagram.Drawing.exists_loop hN' h1 h2
    obtain ⟨l, rfl⟩ := eL.surjective l
    exact ⟨L l, (hloop l).2 hA, hgL l⟩

end BarNatan
