/-
Coordinates at the seam of a band and a disc of a state surface.
-/
import Canon.Knot.StateSurface.Proofs.ChartSides
import Canon.Knot.StateSurface.Proofs.FibreModel
import Canon.Knot.StateSurface.Proofs.Injective.Pocket

/-!
# Coordinates at a seam

Over the box of a crossing, near an end of the band, a point has the first band coordinate
measured towards that end, the second one, and its height.  The end is at `1` in the first
coordinate, the disc of the end alone meets the plane there, and only on the end.

## Main definitions

* `SkeinStructure.StateSurface.Drawing.seamPoint`, `SkeinStructure.StateSurface.Drawing.seamHeight`

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_seamWindow`
* `SkeinStructure.StateSurface.exists_preconnected_halves`
* `SkeinStructure.StateSurface.not_eventually_const_sides`: a side function of a flat disc below
  the plane takes both values near each inner point of the disc.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface

/-- A flat set has two connected sides in small neighbourhoods of its points. -/
theorem exists_preconnected_halves {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (ℂ × ℝ)) {p : X} (hp : p ∈ e.source) (hp0 : (e p).2 = 0)
    {O : Set X} (hO : O ∈ 𝓝 p) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ O ∩ e.source ∧
      IsPreconnected (U ∩ {q | 0 < (e q).2}) ∧ IsPreconnected (U ∩ {q | (e q).2 < 0}) ∧
      p ∈ closure (U ∩ {q | 0 < (e q).2}) ∧ p ∈ closure (U ∩ {q | (e q).2 < 0}) := by
  obtain ⟨e', hp', hsub, hconv, heq⟩ := exists_chart_convex hp hO
  have hpos : chartHalf e' 1 = e'.source ∩ {q | 0 < (e q).2} := by
    ext q; simp +contextual [chartHalf, heq]
  have hneg : chartHalf e' (-1) = e'.source ∩ {q | (e q).2 < 0} := by
    ext q; simp +contextual [chartHalf, heq]
  have h0 : (e' p).2 = 0 := by rw [heq p hp', hp0]
  exact ⟨e'.source, e'.open_source, hp', hsub, hpos ▸ isPreconnected_chartHalf hconv 1,
    hneg ▸ isPreconnected_chartHalf hconv (-1), hpos ▸ mem_closure_chartHalf one_ne_zero hp' h0,
    hneg ▸ mem_closure_chartHalf (neg_ne_zero.2 one_ne_zero) hp' h0⟩

/-- A side function of a flat disc below the plane takes both values near each inner point of the
disc. -/
theorem not_eventually_const_sides {Δ : Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}
    {e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (he : IsOpenEmbedding e)
    (heΔ : ∀ z : Metric.closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Δ z)
    (hh : ∀ z, Δ z 2 ≤ 0 ∧ (Δ z 2 = 0 ↔ ‖(z : ℂ)‖ = 1))
    {f : EuclideanSpace ℝ (Fin 3) → ℤˣ}
    (hf : ∀ p ∈ {q | q 2 < 0} \ range Δ, ∀ᶠ q in 𝓝 p, f q = f p)
    (hval : ∀ ε, ∃ p ∈ {q | q 2 < 0} \ range Δ, f p = ε)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ range Δ) (hp2 : p 2 < 0) :
    ∀ v, ¬ ∀ᶠ q in 𝓝 p, q ∉ range Δ → f q = v := by
  set H : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 < 0}
  set K := range Δ
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hHc : Convex ℝ H := convex_halfSpace_lt ((EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear) 0
  have hin : ∀ z ∈ Metric.ball (0 : ℂ) 1, e (z, 0) ∈ H ∩ K := fun z hz => by
    set z' : Metric.closedBall (0 : ℂ) 1 := ⟨z, Metric.ball_subset_closedBall hz⟩
    rw [heΔ z']
    exact ⟨(hh z').1.lt_of_ne fun h => (mem_ball_zero_iff.1 hz).ne ((hh z').2.1 h),
      mem_range_self _⟩
  have hK : ∀ q ∈ K, q ∈ H → ∃ z ∈ Metric.ball (0 : ℂ) 1, e (z, 0) = q := by
    rintro _ ⟨z, rfl⟩ hzH
    exact ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h =>
      (ne_of_lt hzH) ((hh z).2.2 h)), heΔ z⟩
  have hdense : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ N ∈ 𝓝 (e (z, 0)), ∃ q ∈ N, q ∈ H ∧ q ∉ K := by
    intro z hz N hN
    have hg : Continuous fun t : ℝ => e (z, t) := he.continuous.comp (by fun_prop)
    obtain ⟨t, ⟨htN, htH⟩, (ht : 0 < t)⟩ :=
      (((hg.tendsto 0).eventually (eventually_mem_set.2
        (Filter.inter_mem hN (hHo.mem_nhds (hin z hz).1)))).filter_mono
        nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨_, htN, htH, ?_⟩
    rintro ⟨z', hz'⟩
    rw [← heΔ] at hz'
    exact ht.ne (congrArg Prod.snd (he.injective hz'))
  set O : Set ℂ := {z | z ∈ Metric.ball 0 1 ∧ ∃ v, ∀ᶠ q in 𝓝 (e (z, 0)), q ∉ K → f q = v}
  set Oc : Set ℂ := {z | z ∈ Metric.ball 0 1 ∧ ¬ ∃ v, ∀ᶠ q in 𝓝 (e (z, 0)), q ∉ K → f q = v}
  have hec : Continuous fun z : ℂ => e (z, 0) := he.continuous.comp (by fun_prop)
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun z ⟨hz, v, hv⟩ => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz,
      (hec.tendsto z).eventually hv.eventually_nhds] with w hw hw'
    exact ⟨hw, v, hw'⟩
  have hOco : IsOpen Oc := isOpen_iff_mem_nhds.2 fun z ⟨hz, hn⟩ => by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (he.continuous.continuousAt.preimage_mem_nhds (hHo.mem_nhds (hin z hz).1))
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
        (show (z, (0 : ℝ)) ∈ Metric.ball (0 : ℂ) 1 ×ˢ (univ : Set ℝ) from ⟨hz, trivial⟩)))
    set B := Metric.ball ((z, 0) : ℂ × ℝ) r
    have hoff : ∀ w ∈ B, w.2 ≠ 0 → e w ∈ H \ K := fun w hw h0 => ⟨(hball hw).1, by
      rintro ⟨z', hz'⟩
      rw [← heΔ] at hz'
      exact h0 (congrArg Prod.snd (he.injective hz')).symm⟩
    have hT : ∀ T : Set (ℂ × ℝ), Convex ℝ T → (∀ w ∈ T, w.2 ≠ 0) →
        ∀ w ∈ B ∩ T, ∀ w' ∈ B ∩ T, f (e w) = f (e w') := fun T hTc hT0 w hw w' hw' =>
      ((convex_ball _ _).inter hTc).isPreconnected.constant (fun x hx =>
        (continuousAt_const.congr (EventuallyEq.symm (he.continuous.continuousAt.eventually
          (hf _ (hoff x hx.1 (hT0 x hx.2)))))).continuousWithinAt) hw hw'
    have hsgn : ∀ (s : ℝ), 0 < s → s < r → ((z, s) : ℂ × ℝ) ∈ B ∧ ((z, -s) : ℂ × ℝ) ∈ B :=
      fun s h0 h1 => by simp [B, Prod.dist_eq, abs_of_pos h0, h1, hr]
    obtain ⟨hs1, hs2⟩ := hsgn (r / 2) (half_pos hr) (half_lt_self hr)
    have hpos := hT {w | 0 < w.2} (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
      fun w hw => ne_of_gt hw
    have hneg := hT {w | w.2 < 0} (convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
      fun w hw => ne_of_lt hw
    have hab : f (e (z, r / 2)) ≠ f (e (z, -(r / 2))) := fun h => hn ⟨f (e (z, r / 2)), by
      filter_upwards [he.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds _ hr)] with q hq hqK
      obtain ⟨w, hw, rfl⟩ := hq
      rcases lt_trichotomy w.2 0 with h0 | h0 | h0
      · exact (hneg w ⟨hw, h0⟩ _ ⟨hs2, by simpa using hr⟩).trans h.symm
      · exact absurd ⟨⟨w.1, Metric.ball_subset_closedBall (hball hw).2.1⟩, by
          rw [← heΔ, ← h0]⟩ hqK
      · exact hpos w ⟨hw, h0⟩ _ ⟨hs1, half_pos hr⟩⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hz, Metric.ball_mem_nhds z hr] with z' hz' hzr
    refine ⟨hz', ?_⟩
    rintro ⟨v, hv⟩
    have hg : Continuous fun t : ℝ => e (z', t) := he.continuous.comp (by fun_prop)
    have hev := (hg.tendsto 0).eventually hv
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, ((z', t) : ℂ × ℝ) ∈ B :=
      (Continuous.tendsto (f := fun t : ℝ => ((z', t) : ℂ × ℝ)) (by fun_prop) 0).eventually
        (eventually_mem_set.2 (Metric.isOpen_ball.mem_nhds (by simpa [B, Prod.dist_eq] using hzr)))
    obtain ⟨a, ⟨ha1, ha2⟩, (ha : 0 < a)⟩ :=
      (((hev.and hmem).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨b, ⟨hb1, hb2⟩, (hb : b < 0)⟩ :=
      (((hev.and hmem).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    refine hab ?_
    rw [hpos _ ⟨hs1, half_pos hr⟩ (z', a) ⟨ha2, ha⟩,
      hneg _ ⟨hs2, by simpa using hr⟩ (z', b) ⟨hb2, hb⟩,
      ha1 (hoff _ ha2 ha.ne').2, hb1 (hoff _ hb2 hb.ne).2]
  obtain ⟨z₀, hz₀, rfl⟩ := hK p hp hp2
  intro v hv
  have hall : Metric.ball (0 : ℂ) 1 ⊆ O :=
    (convex_ball _ _).isPreconnected.subset_left_of_subset_union
    hOo hOco (disjoint_left.2 fun x hx hx' => hx'.2 hx.2)
    (fun z hz => (em _).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩) ⟨z₀, hz₀, hz₀, v, hv⟩
  classical
  let f' : EuclideanSpace ℝ (Fin 3) → ℤˣ := fun q =>
    if h : ∃ w, (∀ᶠ q' in 𝓝 q, q' ∉ K → f q' = w) then h.choose else 1
  have huniq : ∀ q ∈ H, ∀ w, (∀ᶠ q' in 𝓝 q, q' ∉ K → f q' = w) → f' q = w := by
    intro q hq w hw
    have hex : ∃ w, (∀ᶠ q' in 𝓝 q, q' ∉ K → f q' = w) := ⟨w, hw⟩
    simp only [f', dif_pos hex]
    obtain ⟨q', hq', hq'K⟩ :
        ∃ q', ((q' ∉ K → f q' = hex.choose) ∧ (q' ∉ K → f q' = w)) ∧ q' ∉ K := by
      by_cases hqK : q ∈ K
      · obtain ⟨z, hz, rfl⟩ := hK q hqK hq
        obtain ⟨q', h1, -, h3⟩ := hdense z hz _ (hex.choose_spec.and hw)
        exact ⟨q', h1, h3⟩
      · exact ⟨q, (hex.choose_spec.and hw).self_of_nhds, hqK⟩
    rw [← hq'.1 hq'K, hq'.2 hq'K]
  have hsingle : ∀ q ∈ H, ∃ w, ∀ᶠ q' in 𝓝 q, q' ∉ K → f q' = w := fun q hq => by
    by_cases hqK : q ∈ K
    · obtain ⟨z, hz, rfl⟩ := hK q hqK hq
      exact (hall hz).2
    · exact ⟨f q, (hf q ⟨hq, hqK⟩).mono fun q' h _ => h⟩
  have hconst : ∀ q ∈ H, ∀ q' ∈ H, f' q = f' q' := fun q hq q' hq' =>
    hHc.isPreconnected.constant (fun x hx => by
      obtain ⟨w, hw⟩ := hsingle x hx
      refine ((continuousAt_const (y := w)).congr (EventuallyEq.symm ?_)).continuousWithinAt
      filter_upwards [hw.eventually_nhds, hHo.mem_nhds hx] with x' h h' using huniq x' h' w h)
      hq hq'
  have hoffK : ∀ q ∈ H \ K, f' q = f q := fun q hq =>
    huniq q hq.1 _ ((hf q hq).mono fun q' h _ => h)
  obtain ⟨a, ha, hfa⟩ := hval 1
  obtain ⟨b, hb, hfb⟩ := hval (-1)
  have h := hconst a ha.1 b hb.1
  rw [hoffK a ha, hoffK b hb, hfa, hfb] at h
  exact absurd h (by decide)

namespace Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  (d : Drawing L F V) (c : Fin C.numCrossings) (σ : Bool)

/-- The point with coordinates `((s, v), z)` at the end `σ` of a band: over the band point with
coordinates `(endCoord σ * s, v)`, at the height `z`. -/
def seamPoint (w : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (d.box c (bandBase (endCoord σ * w.1.1) w.1.2), w.2)

/-- The height of the band, or of its continuation, at given coordinates at an end. -/
def seamHeight (a : ℝ × ℝ) : ℝ :=
  (1 - a.2) * d.hi c (endCoord σ * a.1) + a.2 * d.lo c (-(endCoord σ * a.1))

/-- The coordinates at the end `σ` of a band of a point over its box. -/
def seamCoord (p : EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ) × ℝ :=
  ((endCoord σ * ((d.coord c p).1 - (d.coord c p).2),
    -(d.coord c p).2 / ((d.coord c p).1 - (d.coord c p).2)), p 2)

/-- The coordinate of an end is a sign. -/
theorem endCoord_mul_self (σ : Bool) : endCoord σ * endCoord σ = 1 := by
  cases σ <;> norm_num [endCoord]

/-- The coordinates at an end give points continuously. -/
theorem continuous_seamPoint : Continuous (d.seamPoint c σ) := by
  have := d.continuous_box c
  unfold seamPoint bandBase
  fun_prop

/-- The height of the band at an end is continuous. -/
theorem continuous_seamHeight : Continuous (d.seamHeight c σ) := by
  have := d.continuous_hi c
  have := d.continuous_lo c
  unfold seamHeight
  fun_prop

/-- The plane point of given coordinates at an end. -/
theorem groundPoint_seamPoint (w : (ℝ × ℝ) × ℝ) :
    groundPoint (d.seamPoint c σ w) = d.box c (bandBase (endCoord σ * w.1.1) w.1.2) :=
  (groundPoint_planeHeightHomeomorph _).1

/-- The height of a point of given coordinates at an end. -/
theorem seamPoint_height (w : (ℝ × ℝ) × ℝ) : d.seamPoint c σ w 2 = w.2 :=
  (groundPoint_planeHeightHomeomorph _).2

/-- At the height of the band the coordinates give the point of the band. -/
theorem seamPoint_seamHeight (a : ℝ × ℝ) :
    d.seamPoint c σ (a, d.seamHeight c σ a) = d.bandPoint c (endCoord σ * a.1, a.2) := rfl

/-- At its end the band lies in the plane. -/
theorem seamHeight_end (v : ℝ) : d.seamHeight c σ (1, v) = 0 := by
  cases σ <;> simp [seamHeight, endCoord, d.hi_end, d.lo_end]

/-- At its end and height zero the coordinates give the end of the band. -/
theorem seamPoint_end (v : ℝ) :
    d.seamPoint c σ ((1, v), 0) = d.bandPoint c (endCoord σ, v) := by
  rw [bandPoint_end, seamPoint, mul_one]

variable {d c σ}

/-- Over an open box a disc meets the plane only at the ends of the band. -/
theorem exists_end_of_plane_mem_disc {w : ℝ × ℝ} (hw : w ∈ openSquare) {j : Fin d.numDiscs}
    (h : planeHeightHomeomorph (d.box c w, (0 : ℝ)) ∈ range (d.disc j)) :
    ∃ τ : Bool, ∃ v ∈ Icc (0 : ℝ) 1, w = bandBase (endCoord τ) v := by
  obtain ⟨y, e⟩ := h
  have hy : ‖(y : ℂ)‖ = 1 := (d.disc_height j y).2.1 (by
    rw [e]
    exact (groundPoint_planeHeightHomeomorph _).2)
  obtain ⟨q, hq, hqe⟩ := d.rims.subset (mem_iUnion.2 ⟨j, y, hy, e⟩)
  obtain rfl : q = d.box c w := (Prod.ext_iff.1 (planeHeightHomeomorph.injective hqe)).1
  rcases hq with ⟨-, hq⟩ | hq
  · exact (hq (mem_iUnion.2 ⟨c, _, openSquare_subset hw, rfl⟩)).elim
  obtain ⟨c', _, ⟨t, v, ht, hv, rfl⟩, hx⟩ := mem_iUnion.1 hq
  have hxs : ((1 - v) * t, -(v * t)) ∈ square :=
    bandBase_mem_square (by rcases ht with rfl | rfl <;> norm_num) hv
  obtain rfl : c' = c := by_contra fun hc => disjoint_left.1 (d.disjoint_box hc)
    ⟨_, hxs, hx⟩ ⟨_, openSquare_subset hw, rfl⟩
  refine ⟨decide (t = 1), v, hv, (d.injOn_box _ hxs (openSquare_subset hw) hx).symm.trans ?_⟩
  rcases ht with rfl | rfl <;> norm_num [endCoord, bandBase]

/-- Over an open box a point of the surface in the plane is a zero point of the band. -/
theorem exists_zero_of_mem_surface {w : ℝ × ℝ} (hw : w ∈ openSquare)
    (h : planeHeightHomeomorph (d.box c w, (0 : ℝ)) ∈ F) :
    ∃ s ∈ Icc (-1 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, w = bandBase s v ∧
      (1 - v) * d.hi c s + v * d.lo c (-s) = 0 := by
  rcases d.surface_eq.subset h with h | h
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨τ, v, hv, e⟩ := exists_end_of_plane_mem_disc hw hi
    refine ⟨_, ?_, v, hv, e, ?_⟩
    · cases τ <;> norm_num [endCoord]
    · cases τ <;> simp [endCoord, d.hi_end, d.lo_end]
  · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
    obtain ⟨⟨s, v⟩, ⟨hs, hv⟩, e⟩ := hc'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (planeHeightHomeomorph.injective e)
    simp only at e1 e2
    obtain rfl : c' = c := by_contra fun hc => disjoint_left.1 (d.disjoint_box hc)
      ⟨_, bandBase_mem_square hs hv, e1⟩ ⟨_, openSquare_subset hw, rfl⟩
    exact ⟨s, hs, v, hv,
      (d.injOn_box _ (bandBase_mem_square hs hv) (openSquare_subset hw) e1).symm, e2⟩

section

variable {s v z : ℝ} (h : bandBase (endCoord σ * s) v ∈ openSquare)

include h

/-- Coordinates over the open square give points over the box. -/
theorem seamPoint_mem_aboveBox : d.seamPoint c σ ((s, v), z) ∈ d.aboveBox c :=
  ⟨_, h, (groundPoint_seamPoint d c σ ((s, v), z)).symm⟩

/-- The box coordinates of given coordinates at an end. -/
theorem coord_seamPoint : d.coord c (d.seamPoint c σ ((s, v), z)) = bandBase (endCoord σ * s) v :=
  coord_eq (openSquare_subset h) (groundPoint_planeHeightHomeomorph _).1

/-- The form of the band in the coordinates at an end. -/
theorem bandForm_seamPoint : d.bandForm c (d.seamPoint c σ ((s, v), z)) =
    endCoord σ * s * (z - d.seamHeight c σ (s, v)) := by
  rw [bandForm, coord_seamPoint h, seamPoint_height]
  simp only [bandBase, seamHeight]
  rw [show (1 - v) * (endCoord σ * s) - -(v * (endCoord σ * s)) = endCoord σ * s by ring,
    show -(v * (endCoord σ * s)) - (1 - v) * (endCoord σ * s) = -(endCoord σ * s) by ring]
  ring

/-- The band in the coordinates at an end. -/
theorem seamPoint_mem_band_iff (hs : 0 < s) (hv : v ∈ Icc (0 : ℝ) 1) :
    d.seamPoint c σ ((s, v), z) ∈ d.band c ↔ s ≤ 1 ∧ z = d.seamHeight c σ (s, v) := by
  constructor
  · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, e⟩
    have hco := coord_eq (bandBase_mem_square ht hw)
      (groundPoint_bandPoint (d := d) (c := c) (t, w))
    rw [e, coord_seamPoint h] at hco
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hco
    simp only [bandBase] at e1 e2
    have htt : t = endCoord σ * s := by linarith
    subst htt
    have hne : endCoord σ * s ≠ 0 := mul_ne_zero (endCoord_mem σ).2 hs.ne'
    obtain rfl : w = v := mul_right_cancel₀ hne (by linarith)
    refine ⟨?_, ?_⟩
    · cases σ <;> simp [endCoord] at ht <;> linarith [ht.1, ht.2]
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
      simp only [seamPoint_height, bandPoint_height] at this
      exact this.symm
  · rintro ⟨hs1, rfl⟩
    refine ⟨(endCoord σ * s, v), ⟨?_, hv⟩, (seamPoint_seamHeight d c σ (s, v)).symm⟩
    cases σ <;> simp [endCoord] <;> constructor <;> linarith

/-- Another band does not meet the box. -/
theorem seamPoint_notMem_band_of_ne {c' : Fin C.numCrossings} (hc : c' ≠ c) :
    d.seamPoint c σ ((s, v), z) ∉ d.band c' := by
  rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, e⟩
  exact disjoint_left.1 (d.disjoint_box hc)
    ⟨_, bandBase_mem_square ht hw, (groundPoint_bandPoint (d := d) (c := c') (t, w)).symm⟩
    ⟨_, openSquare_subset h, by rw [e]; exact (groundPoint_seamPoint d c σ ((s, v), z)).symm⟩

/-- The discs avoid the points above the plane and those in it off the end. -/
theorem seamPoint_notMem_disc (hs : 0 < s) (hz : 0 < z ∨ z = 0 ∧ s ≠ 1) (j : Fin d.numDiscs) :
    d.seamPoint c σ ((s, v), z) ∉ range (d.disc j) := by
  intro hm
  rcases hz with hz | ⟨rfl, hs1⟩
  · obtain ⟨y, e⟩ := hm
    have hy := (d.disc_height j y).1
    rw [e, seamPoint_height] at hy
    linarith
  obtain ⟨τ, t, -, e⟩ := exists_end_of_plane_mem_disc h hm
  simp only [bandBase, Prod.mk.injEq] at e
  cases σ <;> cases τ <;> simp [endCoord] at e <;> first | linarith | exact hs1 (by linarith)

/-- The coordinates at an end of a point given by them. -/
theorem seamCoord_seamPoint (hs : 0 < s) :
    d.seamCoord c σ (d.seamPoint c σ ((s, v), z)) = ((s, v), z) := by
  have hne : endCoord σ * s ≠ 0 := mul_ne_zero (endCoord_mem σ).2 hs.ne'
  rw [seamCoord, coord_seamPoint h, seamPoint_height]
  simp only [bandBase]
  rw [show (1 - v) * (endCoord σ * s) - -(v * (endCoord σ * s)) = endCoord σ * s by ring]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · rw [← mul_assoc, endCoord_mul_self, one_mul]
  · have := (endCoord_mem σ).2
    simp only [neg_neg]
    field_simp

end

/-- A point over the box is given by its coordinates at an end. -/
theorem seamPoint_seamCoord {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.aboveBox c)
    (hs : 0 < (d.seamCoord c σ p).1.1) : d.seamPoint c σ (d.seamCoord c σ p) = p := by
  have hne : (d.coord c p).1 - (d.coord c p).2 ≠ 0 := fun h0 => by
    simp [seamCoord, h0] at hs
  conv_rhs => rw [eq_lift_coord hp]
  simp only [seamPoint, seamCoord, ← mul_assoc, endCoord_mul_self, one_mul]
  congr 3
  ext <;> simp only [bandBase] <;> (field_simp; try ring)

/-- The coordinates at an end are continuous. -/
theorem continuousAt_seamCoord {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.aboveBox c)
    (hne : (d.coord c p).1 - (d.coord c p).2 ≠ 0) : ContinuousAt (d.seamCoord c σ) p := by
  have hc := continuousAt_coord hp
  have h : ContinuousAt (fun r => (d.coord c r, r 2)) p := hc.prodMk (by fun_prop)
  exact ContinuousAt.comp (g := fun u : (ℝ × ℝ) × ℝ =>
    ((endCoord σ * (u.1.1 - u.1.2), -u.1.2 / (u.1.1 - u.1.2)), u.2))
    (by fun_prop (disch := exact hne)) h

/-- Coordinates near a point of an open end of a band. -/
theorem exists_seamWindow (d : Drawing L F V) (c : Fin C.numCrossings) (σ : Bool) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) {N : Set (EuclideanSpace ℝ (Fin 3))}
    (hN : N ∈ 𝓝 (d.bandPoint c (endCoord σ, u))) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ δ < 1 ∧
      IsOpen (d.seamPoint c σ ''
        ((Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) ×ˢ Ioo (-η) η)) ∧
      ∀ a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ),
        bandBase (endCoord σ * a.1) a.2 ∈ openSquare ∧ a.2 ∈ Ioo (0 : ℝ) 1 ∧
          |d.seamHeight c σ a| < η / 2 ∧ ∀ z ∈ Ioo (-η) η, d.seamPoint c σ (a, z) ∈ N := by
  have hsq : bandBase (endCoord σ) u ∈ openSquare := by
    obtain ⟨u0, u1⟩ := hu
    cases σ <;> simp only [endCoord, bandBase, if_true, Bool.false_eq_true, if_false] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hev : ∀ᶠ w : (ℝ × ℝ) × ℝ in 𝓝 ((1, u), 0), d.seamPoint c σ w ∈ N ∧
      bandBase (endCoord σ * w.1.1) w.1.2 ∈ openSquare ∧ w.1.2 ∈ Ioo (0 : ℝ) 1 := by
    have h1 := (d.continuous_seamPoint c σ).tendsto ((1, u), 0)
    rw [seamPoint_end] at h1
    refine (h1.eventually (eventually_mem_set.2 hN)).and (.and ?_ ?_)
    · refine (Continuous.tendsto (f := fun w : (ℝ × ℝ) × ℝ =>
        bandBase (endCoord σ * w.1.1) w.1.2) (by unfold bandBase; fun_prop) _).eventually
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ?_)
      simpa using hsq
    · exact (Continuous.tendsto (f := fun w : (ℝ × ℝ) × ℝ => w.1.2) (by fun_prop) _).eventually
        (isOpen_Ioo.mem_nhds hu)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ, hδ, hballH⟩ := Metric.eventually_nhds_iff.1
    (((d.continuous_seamHeight c σ).abs.tendsto (1, u)).eventually
      (eventually_lt_nhds (show |d.seamHeight c σ (1, u)| < η / 2 by
        rw [seamHeight_end, abs_zero]; exact half_pos hη)))
  set δ' := min δ (min η (1 / 2))
  have hδ' : 0 < δ' := lt_min hδ (lt_min hη (by norm_num))
  have hd1 : δ' ≤ δ := min_le_left _ _
  have hd2 : δ' ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : δ' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have key : ∀ a ∈ Ioo (1 - δ') (1 + δ') ×ˢ Ioo (u - δ') (u + δ'), ∀ z ∈ Ioo (-η) η,
      d.seamPoint c σ (a, z) ∈ N ∧ bandBase (endCoord σ * a.1) a.2 ∈ openSquare ∧
        a.2 ∈ Ioo (0 : ℝ) 1 := by
    rintro ⟨s, v⟩ ⟨⟨s0, s1⟩, v0, v1⟩ z ⟨z0, z1⟩
    refine hball ?_
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, sub_zero]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine ⟨δ', η, hδ', hη, by linarith, ?_, fun a ha => ?_⟩
  · set W := (Ioo (1 - δ') (1 + δ') ×ˢ Ioo (u - δ') (u + δ')) ×ˢ Ioo (-η) η
    have hWo : IsOpen W := (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨⟨s, v⟩, z⟩, hw, rfl⟩
    obtain ⟨-, hsq', -⟩ := key (s, v) hw.1 z hw.2
    have hs : 0 < s := by linarith [hw.1.1.1]
    have hp := seamPoint_mem_aboveBox (d := d) (c := c) (z := z) hsq'
    have hne : (d.coord c (d.seamPoint c σ ((s, v), z))).1 -
        (d.coord c (d.seamPoint c σ ((s, v), z))).2 ≠ 0 := by
      rw [coord_seamPoint hsq']
      simp only [bandBase]
      rw [show (1 - v) * (endCoord σ * s) - -(v * (endCoord σ * s)) = endCoord σ * s by ring]
      exact mul_ne_zero (endCoord_mem σ).2 hs.ne'
    filter_upwards [isOpen_aboveBox.mem_nhds hp,
      (continuousAt_seamCoord (σ := σ) hp hne).preimage_mem_nhds
        (hWo.mem_nhds (by rw [seamCoord_seamPoint hsq' hs]; exact hw))] with q hq hqW
    exact ⟨_, hqW, seamPoint_seamCoord hq (lt_trans (by linarith) hqW.1.1.1)⟩
  · obtain ⟨-, h2, h3⟩ := key a ha 0 ⟨by linarith, hη⟩
    refine ⟨h2, h3, hballH ?_, fun z hz => (key a ha z hz).1⟩
    obtain ⟨⟨s0, s1⟩, v0, v1⟩ := ha
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end Drawing

end SkeinStructure.StateSurface
