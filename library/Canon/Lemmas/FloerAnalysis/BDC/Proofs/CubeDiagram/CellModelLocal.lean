/-
Ends, corners, edges and closed discs of a code read on a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeCells
import Canon.Lemmas.FloerAnalysis.LSP.EdgeStrip
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CellsFaceDisc
import Canon.Lemmas.Surface.PolygonSurface.DiscPolygon

/-!
# The cells of crossing families in the charts of a code

Near a crossing the edge of a dart is a ray of a chart with signs against the frame, and a corner
of the frame is a corner of the chart.  On a circle with a crossing every point lies on an edge.
A disc region with a cycle of edges as its boundary is a polygon with these sides.

## Main results

* `FloerAnalysis.CodeCells.eventually_exists_ray`: edges as rays.
* `FloerAnalysis.CodeCells.eventually_mem_cornerSet`: corners.
* `FloerAnalysis.Cells.CurvePair.exists_edgePath_eq`: the edges cover the circles.
* `FloerAnalysis.Cells.CurvePair.exists_cellDisc`: the polygon.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis

namespace Cells.CurvePair

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (P : CurvePair S d)

/-- A point of a circle with a crossing is a crossing or lies on an open edge of that circle. -/
theorem exists_edgePath_eq {c : Bool} {i : Fin d} {θ φ : ℝ} (hθ : P.path c i θ ∉ P.crossings)
    (hφ : P.path c i φ ∈ P.crossings) :
    ∃ e : P.Dart, ∃ t ∈ Ioo (0 : ℝ) 1, P.edgePath e t = P.path c i θ := by
  obtain ⟨hg, hcross, hno⟩ := P.gap_spec (θ := θ) false hφ
  set u := P.gap c i θ false
  set x := θ + sgn false * u with hx
  obtain ⟨hfam, hfor, hind, hexp⟩ := P.endAt_spec c i x true hcross
  set e := P.endAt c i x true hcross
  have hshift : ∀ v, P.path c i (P.angleOf e + v) = P.path c i (θ + sgn false * (u - v)) := fun v =>
    P.path_congr (by
      rw [Circle.exp_add, hexp, ← Circle.exp_add, hx]
      congr 1
      simp
      ring)
  have hlen : u < P.len e := by
    obtain ⟨hl, hend, -⟩ := P.len_spec e
    rw [farAngle, hfam, hfor, hind, sgn_true, one_mul, hshift] at hend
    by_contra! hle
    rcases hle.eq_or_lt with he | he
    · exact hθ (by simpa [he] using hend)
    · exact hno _ ⟨by linarith, by linarith⟩ hend
  refine ⟨e, u / P.len e, ⟨div_pos hg (P.len_spec e).1, (div_lt_one (P.len_spec e).1).2 hlen⟩, ?_⟩
  rw [edgePath, hfam, hfor, hind, sgn_true, one_mul, mul_div_cancel₀ _ (P.len_spec e).1.ne',
    hshift, sub_self, mul_zero, add_zero]

variable {P}

/-- A disc region whose boundary is a cycle of edges from different crossings is the polygon
with these edges as sides. -/
theorem exists_cellDisc [CompactSpace S] [PreconnectedSpace S] {e : P.Dart}
    (hR : Nonempty (P.cornerRegion e ≃ₜ ball (0 : ℂ) 1)) (hinj : (P.face e).InjOn Prod.fst)
    {n : ℕ} [NeZero n] (x : Fin n → P.Dart)
    (hedge : ∀ l, P.edgePath (x l) '' Icc 0 1 ⊆ ⋃ a ∈ P.face e, P.edgePath a '' Icc 0 1)
    (hjoin : ∀ l, (P.flipDart (x l)).1 = (x (l + 1)).1) (hfst : Injective fun l => (x l).1)
    (hne : ∀ l, P.flipDart (x l) ≠ x (l + 1)) :
    ∃ h : ℂ → S, ContinuousOn h (closedBall 0 1) ∧ InjOn h (closedBall 0 1) ∧
      h '' ball 0 1 = P.cornerRegion e ∧
      ∀ (l : Fin n), ∀ t ∈ Icc (0 : ℝ) 1, h (Surface.rim n (l + t)) = P.edgePath (x l) t := by
  classical
  obtain ⟨Φ, hΦ, hΦi, hball, -, hsphere⟩ := exists_faceDisc hR hinj
  set D := Φ '' closedBall 0 1
  set B := Φ '' sphere 0 1
  have hBD : B ⊆ D := image_mono sphere_subset_closedBall
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ D := fun z hz => mem_image_of_mem Φ hz
  let g : closedBall (0 : ℂ) 1 → D := fun z => ⟨Φ z, hmem z z.2⟩
  have hgbij : Bijective g := by
    refine ⟨fun z w h => Subtype.ext (hΦi z.2 w.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  let eD := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgbij)
    (hΦ.domRestrict.subtype_mk fun z => hmem z z.2)
  have hpair : BallCut.IsBallPair ℂ D B := by
    refine ⟨eD.symm, fun q => ?_⟩
    obtain ⟨z, rfl⟩ := eD.surjective q
    rw [eD.symm_apply_apply]
    constructor
    · rintro ⟨w, hw, hwz⟩
      have : w = (z : ℂ) := hΦi (sphere_subset_closedBall hw) z.2 hwz
      exact this ▸ mem_sphere_zero_iff_norm.1 hw
    · exact fun h => ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
  have hB : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, P.edgePath (x l) t ∈ B := fun l t ht =>
    hsphere ▸ hedge l (mem_image_of_mem _ ht)
  set label : S → S ⊕ Set P.Dart := fun q =>
    if q ∈ P.crossings then Sum.inl q else Sum.inr {b | ∃ t ∈ Ioo (0 : ℝ) 1, P.edgePath b t = q}
  set v : Fin n → S ⊕ Set P.Dart := fun l => Sum.inl ((x l).1 : S)
  set f : Fin n → S ⊕ Set P.Dart := fun l => Sum.inr {x l, P.flipDart (x l)}
  have hv : ∀ l, label (P.edgePath (x l) 0) = v l := fun l => by
    simp only [label, v, P.edgePath_zero, if_pos (x l).1.2]
  have hf : ∀ l, ∀ t ∈ Ioo (0 : ℝ) 1, label (P.edgePath (x l) t) = f l := fun l t ht => by
    simp only [label, f, if_neg (P.edgePath_not_mem_crossings _ ht)]
    congr 1
    ext b
    constructor
    · rintro ⟨s, hs, h⟩
      rcases P.eq_or_eq_flipDart_of_edgePath_eq ht hs h.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨t, ht, rfl⟩
      · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
          rw [P.edgePath_flipDart, sub_sub_cancel]⟩
  have hlab : Injective (Sum.elim v f) := by
    rintro (k | k) (l | l) h <;> simp only [Sum.elim_inl, Sum.elim_inr, v, f, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg _ (hfst (Subtype.ext h))
    · rcases (h ▸ mem_insert _ _ : x k ∈ ({x l, P.flipDart (x l)} : Set P.Dart)) with hk | hk
      · exact congrArg _ (hfst (congrArg Prod.fst hk))
      · have : k = l + 1 := hfst ((congrArg Prod.fst hk).trans (hjoin l))
        exact absurd (hk.symm.trans (congrArg x this)) (hne l)
  obtain ⟨h, hc, hi, hD, hnB, hrim⟩ := Surface.exists_polygon_of_arcs hpair
    (fun l => P.edgePath (x l)) (fun l => (P.continuous_edgePath _).continuousOn)
    (fun l t ht t' ht' => P.eq_of_edgePath_eq _ ht ht')
    (fun l t ht => ⟨hBD (hB l t ht), hB l t ht⟩)
    (fun l => by rw [P.edgePath_one, P.edgePath_zero, hjoin]) label v f hv hf hlab
  refine ⟨h, hc, hi, Subset.antisymm ?_ fun q hq => ?_, hrim⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ : h z ∈ D := hD ▸ mem_image_of_mem h (ball_subset_closedBall hz)
    rcases (mem_closedBall_zero_iff.1 hw).eq_or_lt with h1 | h1
    · exact absurd ⟨w, mem_sphere_zero_iff_norm.2 h1, hwz⟩ (hnB z hz)
    · exact hball ▸ ⟨w, mem_ball_zero_iff.2 h1, hwz⟩
  · obtain ⟨w, hw, rfl⟩ := hball ▸ hq
    obtain ⟨z, hz, hzw⟩ := hD.symm ▸ hmem w (ball_subset_closedBall hw)
    refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 => ?_), hzw⟩
    obtain ⟨t, ht, rfl⟩ := Surface.exists_rim_eq (NeZero.ne n) h1
    have hl : ⌊t⌋₊ < n := (Nat.floor_lt ht.1).2 ht.2
    have hu : t - ⌊t⌋₊ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Nat.floor_le ht.1], by linarith [Nat.lt_floor_add_one t]⟩
    have e1 := hrim ⟨_, hl⟩ _ hu
    rw [add_sub_cancel] at e1
    obtain ⟨w', hw', hww⟩ := hB ⟨_, hl⟩ _ hu
    have := hΦi (sphere_subset_closedBall hw') (ball_subset_closedBall hw)
      (hww.trans (e1.symm.trans hzw))
    exact (mem_ball_zero_iff.1 hw).ne (this ▸ mem_sphere_zero_iff_norm.1 hw')

end Cells.CurvePair

namespace CodeCells

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {P : Cells.CurvePair S g} {p : P.Crossing} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
  {r : ℝ} {e₁ e₂ : ℤ}

/-- Different directions give different rays. -/
theorem eq_of_mul_dir_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {i j : ZMod 4}
    (h : (s : ℂ) * Cells.dir i = t * Cells.dir j) : i = j := by
  have hn := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le,
    Cells.dir, norm_pow, Complex.norm_I, one_pow, mul_one] at hn
  subst hn
  have hd := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') h
  rcases Manifold3.quarter_cases i with rfl | rfl | rfl | rfl <;>
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso; simp [Cells.dir, show (1 : ZMod 4).val = 1 from rfl,
          show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_succ,
          Complex.ext_iff] at hd <;> norm_num at hd)

variable (hc : Manifold3.IsCrossingChart univ (P.union false) (P.union true) (p : S) c)
  (hr : 0 < r) (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
  (hs : HasSigns P p c r e₁ e₂)

omit [RiemannSurface S] in
include hc hr in
/-- A point near the crossing has coordinates in the disc of the signs. -/
theorem eventually_exists_preimage :
    ∀ᶠ y in 𝓝 (p : S), ∃ z ∈ ball (0 : ℂ) (min r 1), y = (c.symm z : S) := by
  have h0 : (0 : ℂ) ∈ c.target := hc.1 ▸ mem_ball_self one_pos
  have hsrc : c.symm 0 ∈ c.source := c.map_target h0
  have hp : (⟨(p : S), mem_univ _⟩ : (univ : Set S)) = c.symm 0 := Subtype.ext hc.2.1.symm
  have h1 : ∀ᶠ y : (univ : Set S) in 𝓝 (c.symm 0), y ∈ c.source ∧ c y ∈ ball (0 : ℂ) (min r 1) := by
    refine (c.open_source.eventually_mem hsrc).and ((c.continuousAt hsrc).eventually ?_)
    rw [c.right_inv h0]
    exact ball_mem_nhds _ (lt_min hr one_pos)
  rw [← hp] at h1
  have h2 : ContinuousAt (fun y : S => (⟨y, mem_univ y⟩ : (univ : Set S))) p := by fun_prop
  filter_upwards [h2.eventually h1] with y hy
  exact ⟨_, hy.2, (congrArg Subtype.val (c.left_inv hy.1)).symm⟩

include hc hr h₁ h₂ hs

/-- The edge of the flipped dart starts along the end of the chart. -/
theorem eventually_exists_ray (j : ZMod 4) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ s ∈ Ioo (0 : ℝ) 1,
      P.edgePath (p, endFlip e₁ e₂ j) t = (c.symm (s * Complex.I ^ j.val) : S) := by
  set e : P.Dart := (p, endFlip e₁ e₂ j)
  set F := P.frame p
  have hl := (P.len_spec e).1
  have hlim : Tendsto (P.edgePath e) (𝓝[>] 0) (𝓝 (p : S)) := by
    have := ((P.continuous_edgePath e).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [P.edgePath_zero] at this
  filter_upwards [hlim.eventually (eventually_exists_preimage hc hr),
    Ioo_mem_nhdsGT (div_pos F.radius_pos hl)] with t ⟨z, hz, hy⟩ ⟨ht0, ht⟩
  rw [lt_div_iff₀' hl] at ht
  have hσ : 0 < P.len e * t / F.radius := div_pos (mul_pos hl ht0) F.radius_pos
  have hw : F.chart (P.edgePath e t) = ((P.len e * t / F.radius : ℝ) : ℂ) * Cells.dir e.2 := by
    rw [P.edgePath_frameAxis e ht0.le ht, F.chart.right_inv]
    rw [F.target_eq, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    simpa [Cells.dir, div_lt_one F.radius_pos] using ht
  rw [hy] at hw
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (min_le_right _ _) hz
  obtain ⟨hsrc, hre, him⟩ := hs z (ball_subset_ball (min_le_left _ _) hz)
  have hax := hc.2.2 z hz1
  have hfx := F.mem_union_iff _ (F.target_eq ▸ F.chart.map_source hsrc)
  rw [F.chart.left_inv hsrc] at hfx
  have hz0 : z ≠ 0 := fun h => by
    have h0 : F.chart (p : S) = 0 := (congrArg F.chart F.symm_zero).symm.trans
      (F.chart.right_inv (by simp [F.target_eq]))
    rw [h, hc.2.1, h0] at hw
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hσ.ne') (by simp [Cells.dir]) hw.symm
  have hor : z.im = 0 ∨ z.re = 0 := by
    have hu := P.edgePath_mem_union e t
    rw [hy] at hu
    cases hf : P.family e <;> rw [hf] at hu
    exacts [Or.inl (hax.1.1 hu), Or.inr (hax.2.1 hu)]
  obtain ⟨i, s, hs0, hs1, hzi⟩ := Cells.exists_eq_mul_dir hz1 hz0 hor
  obtain ⟨s', hs', -, hw'⟩ := exists_eq_mul_dir h₁ h₂ hs0 hzi
    (fun h => hfx.2.1 (hax.2.2 h)) (fun h => hfx.1.1 (hax.1.2 h)) hre him
  have hij := congrArg (endFlip e₁ e₂) (eq_of_mul_dir_eq hσ hs' (hw.symm.trans hw'))
  rw [endFlip_endFlip, endFlip_endFlip] at hij
  exact ⟨s, ⟨hs0, hs1⟩, hy.trans (by rw [hzi, hij]; rfl)⟩

/-- Near the crossing the flipped corner of the frame is the corner of the chart. -/
theorem eventually_mem_cornerSet (j : ZMod 4) :
    ∀ᶠ y in 𝓝 (p : S), y ∈ P.quarter (p, CornerChart.quarterFlip e₁ e₂ j) →
      y ∈ cornerSet c j := by
  filter_upwards [eventually_exists_preimage hc hr] with y hy hq
  obtain ⟨z, hz, rfl⟩ := hy
  set F := P.frame p
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (min_le_right _ _) hz
  obtain ⟨hsrc, hre, him⟩ := hs z (ball_subset_ball (min_le_left _ _) hz)
  have hoff := P.mem_off_iff.1 (P.quarter_subset_off _ hq)
  obtain ⟨i, hi⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz1)
    (fun h => hoff true ((hc.2.2 z hz1).2.2 h)) fun h => hoff false ((hc.2.2 z hz1).1.2 h)
  obtain ⟨w, hw, hwy⟩ := hq
  have hwi := CornerChart.mem_sector_quarterFlip h₁ h₂ hi
    (mem_ball_zero_iff.1 (F.target_eq ▸ F.chart.map_source hsrc))
    (hre (Manifold3.re_ne_zero_of_mem_sector hi)) (him (Manifold3.im_ne_zero_of_mem_sector hi))
  have hwt : w ∈ F.chart.target := F.target_eq ▸ mem_ball_zero_iff.2 hw.1
  rw [← hwy, F.chart.right_inv hwt] at hwi
  obtain rfl : i = j := (IND.involutive_quarterFlip h₁ h₂).injective
    (Manifold3.sector_eq_of_mem hwi hw)
  exact ⟨z, hi, rfl⟩

end CodeCells

end FloerAnalysis
