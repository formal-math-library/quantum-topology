/-
The sides of the disc of a seam seen in the lower regions.
-/
import Canon.Knot.StateSurface.Proofs.FibreSeamSides

/-!
# The disc at a seam

A side function of the disc of a seam has just below the plane one value inside the seam and the
other outside it.  In coordinates at the seam the disc has only points below both the plane and
the band, and there the side below the band is the one with the inner value.

## Main results

* `SkeinStructure.StateSurface.exists_planeValue`
* `SkeinStructure.StateSurface.Drawing.IsSeamWindow.eventually_match_of_low`
* `SkeinStructure.StateSurface.Drawing.IsSeamWindow.not_below_upper`
* `SkeinStructure.StateSurface.Drawing.IsSeamWindow.outer_value_ne`
* `SkeinStructure.StateSurface.Drawing.IsSeamWindow.exists_disc_low`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface

/-- Every point of the plane is a limit of points below it. -/
theorem neBot_nhdsWithin_neg {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) :
    (𝓝[{q | q 2 < 0}] p).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hp' : p = planeHeightHomeomorph (groundPoint p, 0) := by
    rw [← hp]
    exact (planeHeightHomeomorph.apply_symm_apply p).symm
  have hg : Tendsto (fun t : ℝ => planeHeightHomeomorph (groundPoint p, t)) (𝓝[<] 0) (𝓝 p) := by
    have h : Continuous fun t : ℝ => planeHeightHomeomorph (groundPoint p, t) := by fun_prop
    have h0 := h.tendsto 0
    rw [← hp'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hg (eventually_nhdsWithin_of_forall fun t ht => ?_)
  show planeHeightHomeomorph (groundPoint p, t) 2 < 0
  rw [(groundPoint_planeHeightHomeomorph _).2]
  exact ht

/-- A function locally constant below the plane off a closed set has one limit at a connected set
of points of the plane off it. -/
theorem exists_planeValue {G : Type*} [TopologicalSpace G] [DiscreteTopology G] [Nonempty G]
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsClosed K) {f : EuclideanSpace ℝ (Fin 3) → G}
    (hf : ∀ p ∈ {q | q 2 < 0} \ K, ∀ᶠ q in 𝓝 p, f q = f p)
    {R : Set (ℝ × ℝ)} (hR : IsPreconnected R)
    (hRK : ∀ w ∈ R, planeHeightHomeomorph (w, (0 : ℝ)) ∉ K) :
    ∃ g, ∀ w ∈ R, ∀ᶠ q in 𝓝[{q | q 2 < 0}] planeHeightHomeomorph (w, (0 : ℝ)), f q = g := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 < 0}
  have hHc : Convex ℝ H := convex_halfSpace_lt ((EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear) 0
  set P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w => planeHeightHomeomorph (w, (0 : ℝ))
  have hP : ∀ w, P w 2 = 0 := fun w => (groundPoint_planeHeightHomeomorph _).2
  have hex : ∀ w ∈ R, ∃ g, ∀ᶠ q in 𝓝[H] P w, f q = g := by
    intro w hw
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hK.isOpen_compl.mem_nhds (hRK w hw))
    have := neBot_nhdsWithin_neg (hP w)
    obtain ⟨q₀, hq₀⟩ :=
      ((eventually_mem_nhdsWithin (a := P w) (s := H)).and (mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (P w) hr))).exists
    refine ⟨f q₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (P w) hr)]
      with q hq hqb
    exact ((convex_ball _ _).inter hHc).isPreconnected.constant (fun x hx =>
      (continuousAt_const.congr (EventuallyEq.symm (hf x ⟨hx.2, hball hx.1⟩))).continuousWithinAt)
      ⟨hqb, hq⟩ ⟨hq₀.2, hq₀.1⟩
  rcases R.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨Classical.arbitrary G, fun w hw => hw.elim⟩
  choose! g hg using hex
  refine ⟨g w₀, fun w hw => ?_⟩
  suffices h : g w = g w₀ from h ▸ hg w hw
  refine hR.constant (f := g) (fun x hx => ?_) hw hw₀
  have hPc : Continuous P := by fun_prop
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hg x hx))
  refine (continuousWithinAt_const (b := g x)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hPc.continuousAt.preimage_mem_nhds (hUo.mem_nhds hxU))]
    with y hy hyU
  have := neBot_nhdsWithin_neg (hP y)
  obtain ⟨q, hq, hqH, hqU⟩ := ((hg y hy).and (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hyU)))).exists
  rw [← hq, hU q hqU hqH]

namespace Drawing.IsSeamWindow

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {c : Fin C.numCrossings} {σ : Bool} {j : Fin d.numDiscs}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)} {u δ η : ℝ}
  (hW : d.IsSeamWindow c σ j e u δ η) {f : EuclideanSpace ℝ (Fin 3) → ℤˣ}
  (hf : ∀ p ∈ {q | q 2 < 0} \ range (d.disc j), ∀ᶠ q in 𝓝 p, f q = f p)
  {gin : ℤˣ}
  (hgin : ∀ a : ℝ × ℝ, a.1 ∈ Ioo (0 : ℝ) 1 → a.2 ∈ Icc (0 : ℝ) 1 →
    ∀ᶠ q in 𝓝[{q | q 2 < 0}] d.seamPoint c σ (a, 0), f q = gin)

include hW hf hgin

/-- Below the plane a band point near the seam has next to it the inner value. -/
theorem value_band {a : ℝ × ℝ} (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ))
    (h1 : a.1 < 1) (hH : d.seamHeight c σ a < 0) :
    ∀ᶠ q in 𝓝 (d.seamPoint c σ (a, d.seamHeight c σ a)), f q = gin := by
  obtain ⟨s, v⟩ := a
  have hs : 0 < s := hW.fst_pos ha
  obtain ⟨hv0, hv1⟩ := hW.unit_mem _ ha
  obtain ⟨b1, b2⟩ := endCoord_mul_mem σ hs h1
  set hi := d.hi c (endCoord σ * s)
  set lo := d.lo c (-(endCoord σ * s))
  have hhi : 0 < hi := d.hi_pos c _ ⟨b1, b2⟩
  have hlo : lo < 0 := d.lo_neg c _ ⟨by linarith, by linarith⟩
  have hH' : (1 - v) * hi + v * lo < 0 := hH
  set v₀ := hi / (hi - lo)
  have hne : 0 < hi - lo := by linarith
  have hv₀0 : 0 < v₀ := div_pos hhi hne
  have hv₀v : v₀ < v := by
    rw [div_lt_iff₀ hne]
    linarith
  have hmul : v₀ * (hi - lo) = hi := div_mul_cancel₀ _ hne.ne'
  set p : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => d.bandPoint c (endCoord σ * s, t)
  have hpc : Continuous p := (d.continuous_bandPoint c).comp (by fun_prop)
  have hmem : ∀ t ∈ Ioc v₀ v,
      p t ∈ {q : EuclideanSpace ℝ (Fin 3) | q 2 < 0} \ range (d.disc j) := by
    intro t ht
    refine ⟨?_, d.bandPoint_notMem_disc c j ⟨b1, b2⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    show p t 2 < 0
    simp only [p, bandPoint_height]
    nlinarith [mul_pos (sub_pos.2 ht.1) hne]
  have hp₀ : p v₀ = d.seamPoint c σ ((s, v₀), 0) := by
    simp only [p, bandPoint, seamPoint]
    congr 2
    linarith
  have hlim : Tendsto p (𝓝[>] v₀) (𝓝[{q | q 2 < 0}] d.seamPoint c σ ((s, v₀), 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hp₀ ▸ (hpc.tendsto v₀).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hv₀v] with t ht using (hmem t ht).1
  obtain ⟨t, ht, htm⟩ := ((hlim.eventually (hgin (s, v₀) ⟨hs, h1⟩
    ⟨hv₀0.le, by linarith⟩)).and (Ioc_mem_nhdsGT hv₀v)).exists
  have hconst : f (p v) = f (p t) := isPreconnected_Ioc.constant (f := fun t => f (p t))
    (fun x hx => (continuousAt_const.congr (EventuallyEq.symm (hpc.continuousAt.eventually
      (hf _ (hmem x hx))))).continuousWithinAt) (right_mem_Ioc.2 hv₀v) htm
  rw [seamPoint_seamHeight]
  exact (hf _ (hmem v (right_mem_Ioc.2 hv₀v))).mono fun q hq => hq.trans (hconst.trans ht)

omit hgin in
/-- At a point below the plane off the band the sides of the surface are those of the disc, in
one of the two ways, and there are points near it off the surface. -/
theorem germ (hval : ∀ ε, ∃ p ∈ {q | q 2 < 0} \ range (d.disc j), f p = ε)
    {a : ℝ × ℝ} (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ))
    {z : ℝ} (hz : z ∈ Ioo (-η) η) (hz0 : z < 0) (hne : a.1 ≤ 1 → z ≠ d.seamHeight c σ a) :
    ((∀ᶠ q in 𝓝 (d.seamPoint c σ (a, z)), q ∉ F → (0 < endCoord σ * (e q).2 ↔ f q = gin)) ∨
      ∀ᶠ q in 𝓝 (d.seamPoint c σ (a, z)), q ∉ F → ¬(0 < endCoord σ * (e q).2 ↔ f q = gin)) ∧
      ∃ᶠ q in 𝓝 (d.seamPoint c σ (a, z)), q ∉ F := by
  set p := d.seamPoint c σ (a, z)
  have hp2 : p 2 < 0 := by rw [seamPoint_height]; exact hz0
  have hpe : p ∈ e.source := hW.mem_source a ha z hz
  by_cases hpF : p ∈ F
  swap
  · have hpd : p ∉ range (d.disc j) := fun h => hpF ((hW.mem_surface_iff ha hz).2 (Or.inr h))
    refine ⟨?_, (show p ∉ F from hpF) |> fun h => Frequently.mono
      ((show ∃ᶠ q in 𝓝 p, q = p from frequently_nhds_iff.2 fun U hU _ => ⟨p, hU, rfl⟩))
      fun q hq => hq ▸ h⟩
    have hev := (hW.eventually_below hpe hpF).and (hf p ⟨hp2, hpd⟩)
    by_cases hM : (0 < endCoord σ * (e p).2 ↔ f p = gin)
    · exact Or.inl (hev.mono fun q hq _ => by rw [hq.1, hq.2]; exact hM)
    · exact Or.inr (hev.mono fun q hq _ => by rw [hq.1, hq.2]; exact hM)
  have hpd : p ∈ range (d.disc j) :=
    ((hW.mem_surface_iff ha hz).1 hpF).resolve_left fun h => hne h.1 h.2
  -- near the point the surface is the disc
  set T : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ c', d.band c'
  have hTc : IsClosed T := isClosed_iUnion_of_finite fun c' => isClosed_band
  have hpT : p ∉ T := fun h => by
    obtain ⟨c', hc'⟩ := mem_iUnion.1 h
    by_cases hcc : c' = c
    · subst hcc
      obtain ⟨h1, h2⟩ := (seamPoint_mem_band_iff (hW.square_mem a ha) (hW.fst_pos ha)
        (Ioo_subset_Icc_self (hW.unit_mem a ha))).1 hc'
      exact hne h1 h2
    · exact seamPoint_notMem_band_of_ne (hW.square_mem a ha) hcc hc'
  obtain ⟨U, hUo, hpU, hUsub, hUp, hUn, hclp, hcln⟩ := exists_preconnected_halves e hpe
    ((hW.surface_iff p hpe).1 hpF) (O := {q | q 2 < 0} ∩ Tᶜ)
    (((isOpen_lt (by fun_prop) continuous_const).inter hTc.isOpen_compl).mem_nhds ⟨hp2, hpT⟩)
  have hdisc : ∀ q ∈ U, q ∈ range (d.disc j) ↔ (e q).2 = 0 := by
    intro q hq
    rw [← hW.surface_iff q (hUsub hq).2]
    refine ⟨fun h => d.surface_eq.superset (Or.inl (mem_iUnion.2 ⟨j, h⟩)), fun h => ?_⟩
    rcases d.surface_eq.subset h with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain rfl := hW.eq_disc q (hUsub hq).2 i hi
      exact hi
    · exact absurd h (hUsub hq).1.2
  have hconst : ∀ T ⊆ U, IsPreconnected T → (∀ q ∈ T, (e q).2 ≠ 0) →
      ∀ q ∈ T, ∀ q' ∈ T, f q = f q' := fun T hTU hT hT0 q hq q' hq' =>
    hT.constant (fun x hx => (continuousAt_const.congr (EventuallyEq.symm
      (hf x ⟨(hUsub (hTU hx)).1.1,
        fun h => hT0 x hx ((hdisc x (hTU hx)).1 h)⟩))).continuousWithinAt)
      hq hq'
  obtain ⟨qp, hqp⟩ : (U ∩ {q | 0 < (e q).2}).Nonempty := closure_nonempty_iff.1 ⟨p, hclp⟩
  obtain ⟨qn, hqn⟩ : (U ∩ {q | (e q).2 < 0}).Nonempty := closure_nonempty_iff.1 ⟨p, hcln⟩
  have hfp : ∀ q ∈ U ∩ {q | 0 < (e q).2}, f q = f qp := fun q hq =>
    hconst _ inter_subset_left hUp (fun x hx => ne_of_gt hx.2) q hq qp hqp
  have hfn : ∀ q ∈ U ∩ {q | (e q).2 < 0}, f q = f qn := fun q hq =>
    hconst _ inter_subset_left hUn (fun x hx => ne_of_lt hx.2) q hq qn hqn
  obtain ⟨ed, hed, hedΔ⟩ := d.flat_disc j
  have hab : f qp ≠ f qn := fun h =>
    not_eventually_const_sides hed hedΔ (d.disc_height j) hf hval hpd hp2 (f qp) (by
      filter_upwards [hUo.mem_nhds hpU] with q hq hqd
      rcases lt_trichotomy (e q).2 0 with h0 | h0 | h0
      · exact (hfn q ⟨hq, h0⟩).trans h.symm
      · exact absurd ((hdisc q hq).2 h0) hqd
      · exact hfp q ⟨hq, h0⟩)
  have hab' : ∀ x y z : ℤˣ, x ≠ y → (y = z ↔ ¬x = z) := by decide
  refine ⟨?_, ?_⟩
  · have key : ∀ q ∈ U, q ∉ F → ((0 < endCoord σ * (e q).2 ↔ f q = gin) ↔
        ((0 < endCoord σ) ↔ f qp = gin)) := by
      intro q hq hqF
      rcases lt_trichotomy (e q).2 0 with h0 | h0 | h0
      · rw [hfn q ⟨hq, h0⟩, hab' _ _ _ hab]
        rcases (endCoord_mem σ).2.lt_or_gt with hs | hs
        · simp only [mul_pos_of_neg_of_neg hs h0, lt_asymm hs, true_iff, false_iff]
        · simp only [lt_asymm (mul_neg_of_pos_of_neg hs h0), hs, true_iff, false_iff, not_not]
      · exact absurd ((hW.surface_iff q (hUsub hq).2).2 h0) hqF
      · rw [hfp q ⟨hq, h0⟩, mul_pos_iff_of_pos_right h0]
    by_cases hM : (0 < endCoord σ) ↔ f qp = gin
    · exact Or.inl (eventually_of_mem (hUo.mem_nhds hpU) fun q hq hqF => (key q hq hqF).2 hM)
    · exact Or.inr (eventually_of_mem (hUo.mem_nhds hpU) fun q hq hqF h =>
        hM ((key q hq hqF).1 h))
  · refine frequently_nhds_iff.2 fun N hpN hNo => ?_
    obtain ⟨q, hqN, hqU, hq0⟩ := mem_closure_iff.1 hclp N hNo hpN
    exact ⟨q, hqN, fun h => (ne_of_gt hq0) ((hW.surface_iff q (hUsub hqU).2).1 h)⟩

variable (hval : ∀ ε, ∃ p ∈ {q | q 2 < 0} \ range (d.disc j), f p = ε)

include hval

omit hgin in
/-- Along a connected piece below the plane off the band the sides match in one way. -/
theorem match_congr {T : Set ((ℝ × ℝ) × ℝ)} (hT : IsPreconnected T)
    (hTw : T ⊆ (Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) ×ˢ Ioo (-η) η)
    (hT0 : ∀ w ∈ T, w.2 < 0 ∧ (w.1.1 ≤ 1 → w.2 ≠ d.seamHeight c σ w.1))
    {w₀ : (ℝ × ℝ) × ℝ} (hw₀ : w₀ ∈ T)
    (h₀ : ∀ᶠ q in 𝓝 (d.seamPoint c σ w₀), q ∉ F → (0 < endCoord σ * (e q).2 ↔ f q = gin))
    {w : (ℝ × ℝ) × ℝ} (hw : w ∈ T) :
    ∀ᶠ q in 𝓝 (d.seamPoint c σ w), q ∉ F → (0 < endCoord σ * (e q).2 ↔ f q = gin) := by
  set A := {w | ∀ᶠ q in 𝓝 (d.seamPoint c σ w), q ∉ F → (0 < endCoord σ * (e q).2 ↔ f q = gin)}
  set B := {w | ∀ᶠ q in 𝓝 (d.seamPoint c σ w), q ∉ F → ¬(0 < endCoord σ * (e q).2 ↔ f q = gin)}
  have hgerm := fun x (hx : x ∈ T) => hW.germ hf (gin := gin) hval (hTw hx).1 (hTw hx).2
    (hT0 x hx).1 (hT0 x hx).2
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun x hx =>
    ((d.continuous_seamPoint c σ).tendsto x).eventually hx.eventually_nhds
  have hB : IsOpen B := isOpen_iff_mem_nhds.2 fun x hx =>
    ((d.continuous_seamPoint c σ).tendsto x).eventually hx.eventually_nhds
  by_contra hwA
  obtain ⟨x, hxT, hxA, hxB⟩ := hT A B hA hB (fun x hx => (hgerm x hx).1) ⟨w₀, hw₀, h₀⟩
    ⟨w, hw, (hgerm w hw).1.resolve_left hwA⟩
  obtain ⟨q, hq, hqA, hqB⟩ := ((hgerm x hxT).2.and_eventually (hxA.and hxB)).exists
  exact hqB hq (hqA hq)

omit hf hgin hval in
/-- The points below both the plane and the band make a connected piece. -/
theorem isPreconnected_low : IsPreconnected {w : (ℝ × ℝ) × ℝ |
    w ∈ (Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) ×ˢ Ioo (-η) η ∧
      w.2 < 0 ∧ (1 < w.1.1 ∨ w.2 < d.seamHeight c σ w.1)} := by
  have hδ := hW.δ_pos
  have hη := hW.η_pos
  set T : Set ((ℝ × ℝ) × ℝ) := {w | w ∈ (Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) ×ˢ Ioo (-η) η ∧
    w.2 < 0 ∧ (1 < w.1.1 ∨ w.2 < d.seamHeight c σ w.1)}
  have hbase : ((1, u), -(η / 2)) ∈ T := by
    refine ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩,
      by linarith, Or.inr ?_⟩
    linarith [seamHeight_end d c σ u]
  refine isPreconnected_of_forall ((1, u), -(η / 2)) fun w hw => ?_
  refine ⟨(Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) ×ˢ {-(η / 2)} ∪
    {w.1} ×ˢ uIcc w.2 (-(η / 2)), ?_, Or.inl ⟨hbase.1.1, rfl⟩, Or.inr ⟨rfl, left_mem_uIcc⟩, ?_⟩
  · rintro ⟨x, t⟩ (⟨hx, rfl⟩ | ⟨rfl, ht⟩)
    · exact ⟨⟨hx, by linarith, by linarith⟩, by linarith,
        Or.inr (by linarith [(abs_lt.1 (hW.height_lt x hx)).1])⟩
    · rcases le_total w.2 (-(η / 2)) with h' | h'
      · rw [uIcc_of_le h'] at ht
        exact ⟨⟨hw.1.1, by linarith [hw.1.2.1, ht.1], by linarith [ht.2]⟩, by linarith [ht.2],
          Or.inr (by linarith [(abs_lt.1 (hW.height_lt _ hw.1.1)).1, ht.2])⟩
      · rw [uIcc_of_ge h'] at ht
        exact ⟨⟨hw.1.1, by linarith [ht.1], by linarith [ht.2, hw.1.2.2]⟩,
          by linarith [ht.2, hw.2.1], hw.2.2.imp id fun h'' => by linarith [ht.2]⟩
  · exact IsPreconnected.union (w.1, -(η / 2)) ⟨hw.1.1, rfl⟩ ⟨rfl, right_mem_uIcc⟩
      (((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.prod isPreconnected_singleton)
      (isPreconnected_singleton.prod isPreconnected_uIcc)

omit hval in
/-- There is a point below both the plane and the band on the side below, with the inner value. -/
theorem exists_inner_low : ∃ a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ),
    ∃ t ∈ Ioo (-η) η, t < 0 ∧ t < d.seamHeight c σ a ∧ d.seamPoint c σ (a, t) ∉ F ∧
      0 < endCoord σ * (e (d.seamPoint c σ (a, t))).2 ∧ f (d.seamPoint c σ (a, t)) = gin := by
  have hδ := hW.δ_pos
  have hη := hW.η_pos
  -- an inner point just below the plane and the band
  set a₁ : ℝ × ℝ := (1 - δ / 2, u)
  have ha₁ : a₁ ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ) :=
    ⟨⟨by simp [a₁]; linarith, by simp [a₁]; linarith⟩, by simp [a₁]; linarith,
      by simp [a₁]; linarith⟩
  have h1 : a₁.1 < 1 := by simp [a₁]; linarith
  set H := d.seamHeight c σ a₁
  obtain ⟨hH1, hH2⟩ := hW.height_mem ha₁
  set m := min 0 H
  have hm0 : m ≤ 0 := min_le_left _ _
  have hmH : m ≤ H := min_le_right _ _
  have hmη : -η < m := lt_min (by linarith) hH1
  have hg : Continuous fun t : ℝ => d.seamPoint c σ (a₁, t) :=
    (d.continuous_seamPoint c σ).comp (by fun_prop)
  have hmd : d.seamPoint c σ (a₁, m) ∉ range (d.disc j) := by
    rcases le_total 0 H with hH | hH
    · rw [show m = 0 from min_eq_left hH]
      exact seamPoint_notMem_disc (hW.square_mem a₁ ha₁) (hW.fst_pos ha₁) (Or.inr ⟨rfl, h1.ne⟩) j
    · rw [show m = H from min_eq_right hH, seamPoint_seamHeight]
      exact d.bandPoint_notMem_disc c j (endCoord_mul_mem σ (hW.fst_pos ha₁) h1)
        (Ioo_subset_Icc_self (hW.unit_mem a₁ ha₁))
  have hev1 : ∀ᶠ t in 𝓝[<] m, d.seamPoint c σ (a₁, t) ∉ F := by
    filter_upwards [((hg.tendsto m).eventually ((isCompact_range
      (d.isEmbedding_disc j).continuous).isClosed.isOpen_compl.mem_nhds hmd)).filter_mono
        nhdsWithin_le_nhds, Ioo_mem_nhdsLT hmη] with t ht ht'
    exact fun hF => ((hW.mem_surface_iff ha₁ ⟨ht'.1, by linarith [ht'.2]⟩).1 hF).elim
      (fun h' => by linarith [h'.2, ht'.2]) ht
  have hev2 : ∀ᶠ t in 𝓝[<] m, 0 < endCoord σ * (e (d.seamPoint c σ (a₁, t))).2 := by
    rcases le_or_gt H 0 with hH | hH
    · have h2 := hW.eventually_below_iff_lt ha₁ h1
      rw [show d.seamHeight c σ a₁ = m from (min_eq_right hH).symm] at h2
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds, hev1, self_mem_nhdsWithin]
        with t ht ht1 (htm : t < m) using (ht ht1).2 htm
    · have h2 := hW.below_plane_of_pos ha₁ h1 hH
      have hz0' : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
      rw [show m = 0 from min_eq_left hH.le]
      exact (((hg.tendsto 0).eventually (hW.eventually_below (hW.mem_source a₁ ha₁ 0 hz0')
        (hW.notMem_surface ha₁ hz0' (Or.inr ⟨rfl, h1.ne⟩) fun _ => hH.ne))).mono
          fun t ht => ht.2 h2).filter_mono nhdsWithin_le_nhds
  have hev3 : ∀ᶠ t in 𝓝[<] m, f (d.seamPoint c σ (a₁, t)) = gin := by
    rcases lt_or_ge H 0 with hH | hH
    · rw [show m = H from min_eq_right hH.le]
      exact ((hg.tendsto H).eventually (hW.value_band hf hgin ha₁ h1 hH)).filter_mono
        nhdsWithin_le_nhds
    · rw [show m = 0 from min_eq_left hH]
      refine (tendsto_nhdsWithin_iff.2 ⟨(hg.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < 0) => ?_⟩).eventually
        (hgin a₁ ⟨hW.fst_pos ha₁, h1⟩ (Ioo_subset_Icc_self (hW.unit_mem a₁ ha₁)))
      show d.seamPoint c σ (a₁, t) 2 < 0
      rwa [seamPoint_height]
  obtain ⟨t, ht1, ht2, ht3, ht4, ht5⟩ :=
    (hev1.and (hev2.and (hev3.and (Ioo_mem_nhdsLT hmη)))).exists
  exact ⟨a₁, ha₁, t, ⟨ht4, by linarith⟩, by linarith, lt_of_lt_of_le ht5 hmH, ht1, ht2, ht3⟩

/-- Below both the plane and the band the side below is the one with the inner value. -/
theorem eventually_match_of_low
    {a : ℝ × ℝ} (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ))
    {z : ℝ} (hz : z ∈ Ioo (-η) η) (hz0 : z < 0) (h : 1 < a.1 ∨ z < d.seamHeight c σ a) :
    ∀ᶠ q in 𝓝 (d.seamPoint c σ (a, z)), q ∉ F → (0 < endCoord σ * (e q).2 ↔ f q = gin) := by
  obtain ⟨a₁, ha₁, t, ht, ht0, htH, ht1, ht2, ht3⟩ := hW.exists_inner_low hf hgin
  refine hW.match_congr hf hval hW.isPreconnected_low (fun w hw => hw.1) (fun w hw => ⟨hw.2.1,
    fun hle => hw.2.2.elim (fun h' => absurd h' hle.not_gt) ne_of_lt⟩)
    (w₀ := (a₁, t)) ⟨⟨ha₁, ht⟩, ht0, Or.inr htH⟩ ?_ (w := (a, z)) ⟨⟨ha, hz⟩, hz0, h⟩
  refine ((hW.germ hf hval ha₁ ht ht0 fun _ => htH.ne).1).resolve_right fun hn =>
    hn.self_of_nhds ht1 ?_
  exact iff_of_true ht2 ht3

/-- The points high in a window are not on the side below. -/
theorem not_below_upper {a₀ : ℝ × ℝ} (ha₀ : a₀ ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) :
    ¬ 0 < endCoord σ * (e (d.seamPoint c σ (a₀, η / 2))).2 := by
  have hδ := hW.δ_pos
  have hη := hW.η_pos
  set a₁ : ℝ × ℝ := (1 - δ / 2, u)
  have ha₁ : a₁ ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ) :=
    ⟨⟨by simp [a₁]; linarith, by simp [a₁]; linarith⟩, by simp [a₁]; linarith,
      by simp [a₁]; linarith⟩
  have h1 : a₁.1 < 1 := by simp [a₁]; linarith
  set H := d.seamHeight c σ a₁
  obtain ⟨hH1, hH2⟩ := hW.height_mem ha₁
  have hHη := (abs_lt.1 (hW.height_lt a₁ ha₁))
  rw [hW.below_upper_congr ha₀ ha₁]
  intro hU
  rcases le_or_gt 0 H with hH | hH
  · -- from the band straight up
    obtain ⟨t, ht, ht'⟩ := ((((hW.eventually_below_iff_lt ha₁ h1).filter_mono
      nhdsWithin_le_nhds : ∀ᶠ t in 𝓝[>] H, _)).and (Ioo_mem_nhdsGT hHη.2)).exists
    have hT : ∀ w ∈ ({a₁} ×ˢ Ioc H (η / 2) : Set ((ℝ × ℝ) × ℝ)), d.seamPoint c σ w ∉ F := by
      rintro ⟨x, s⟩ ⟨rfl, hs⟩
      exact hW.notMem_surface ha₁ ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (Or.inl (by linarith [hs.1])) fun _ => hs.1.ne'
    have hmem : (a₁, t) ∈ ({a₁} ×ˢ Ioc H (η / 2) : Set ((ℝ × ℝ) × ℝ)) :=
      ⟨rfl, ht'.1, ht'.2.le⟩
    have h2 := (hW.below_congr (isPreconnected_singleton.prod isPreconnected_Ioc)
      (fun w hw => ⟨hw.1 ▸ ha₁, by linarith [hw.2.1], by linarith [hw.2.2]⟩) hT
      (w := (a₁, η / 2)) ⟨rfl, hHη.2, le_rfl⟩ hmem).1 hU
    exact lt_asymm ht'.1 ((ht (hT _ hmem)).1 h2)
  · -- through the pocket above the band
    have hz0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
    have hP := hW.notMem_surface ha₁ hz0 (Or.inr ⟨rfl, h1.ne⟩) fun _ => hH.ne'
    have hU0 := (hW.below_plane_congr ha₁ (Or.inr ⟨h1, hH⟩)).2 hU
    have hg : Continuous fun t : ℝ => d.seamPoint c σ (a₁, t) :=
      (d.continuous_seamPoint c σ).comp (by fun_prop)
    have hTc : IsPreconnected ({a₁} ×ˢ Ioo H 0 : Set ((ℝ × ℝ) × ℝ)) :=
      isPreconnected_singleton.prod isPreconnected_Ioo
    have hTw : ∀ w ∈ ({a₁} ×ˢ Ioo H 0 : Set ((ℝ × ℝ) × ℝ)),
        w ∈ (Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) ×ˢ Ioo (-η) η := fun w hw =>
      ⟨hw.1 ▸ ha₁, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hT0 : ∀ w ∈ ({a₁} ×ˢ Ioo H 0 : Set ((ℝ × ℝ) × ℝ)),
        w.2 < 0 ∧ (w.1.1 ≤ 1 → w.2 ≠ d.seamHeight c σ w.1) := by
      rintro ⟨x, s⟩ ⟨rfl, hs⟩
      exact ⟨hs.2, fun _ => hs.1.ne'⟩
    -- near the plane the inner value is on the side of the points high in the window
    have hv : ∀ᶠ t in 𝓝[<] (0 : ℝ), f (d.seamPoint c σ (a₁, t)) = gin := by
      refine (tendsto_nhdsWithin_iff.2 ⟨(hg.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < 0) => ?_⟩).eventually
        (hgin a₁ ⟨hW.fst_pos ha₁, h1⟩ (Ioo_subset_Icc_self (hW.unit_mem a₁ ha₁)))
      show d.seamPoint c σ (a₁, t) 2 < 0
      rwa [seamPoint_height]
    obtain ⟨t₀, ht₀1, ⟨ht₀2, ht₀3⟩, ht₀4⟩ := (hv.and ((((hg.tendsto 0).eventually
      ((hW.eventually_below (hW.mem_source a₁ ha₁ 0 hz0) hP).and
        (hW.eventually_notMem (hW.mem_source a₁ ha₁ 0 hz0) hP))).filter_mono
          nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hH))).exists
    have hm₀ : (a₁, t₀) ∈ ({a₁} ×ˢ Ioo H 0 : Set ((ℝ × ℝ) × ℝ)) := ⟨rfl, ht₀4⟩
    have hpos : ∀ᶠ q in 𝓝 (d.seamPoint c σ (a₁, t₀)), q ∉ F →
        (0 < endCoord σ * (e q).2 ↔ f q = gin) :=
      ((hW.germ hf hval ha₁ (hTw _ hm₀).2 ht₀4.2 fun _ => ht₀4.1.ne').1).resolve_right fun hn =>
        hn.self_of_nhds ht₀3 (iff_of_true (ht₀2.2 hU0) ht₀1)
    -- near the band it is on the other side
    obtain ⟨t₁, ht₁1, ht₁2, ht₁3, ht₁4⟩ : ∃ t, d.seamPoint c σ (a₁, t) ∉ F ∧
        ¬ 0 < endCoord σ * (e (d.seamPoint c σ (a₁, t))).2 ∧
        f (d.seamPoint c σ (a₁, t)) = gin ∧ t ∈ Ioo H 0 := by
      have hd : d.seamPoint c σ (a₁, H) ∉ range (d.disc j) := by
        rw [seamPoint_seamHeight]
        exact d.bandPoint_notMem_disc c j (endCoord_mul_mem σ (hW.fst_pos ha₁) h1)
          (Ioo_subset_Icc_self (hW.unit_mem a₁ ha₁))
      obtain ⟨t, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := ((((hW.eventually_below_iff_lt ha₁ h1).and
        ((hg.tendsto H).eventually (hW.value_band hf hgin ha₁ h1 hH))).and
        ((hg.tendsto H).eventually ((isCompact_range
          (d.isEmbedding_disc j).continuous).isClosed.isOpen_compl.mem_nhds hd))).filter_mono
            (nhdsWithin_le_nhds (s := Ioi H)) |>.and (Ioo_mem_nhdsGT hH)).exists
      have htF : d.seamPoint c σ (a₁, t) ∉ F := fun hF =>
        ((hW.mem_surface_iff ha₁ ⟨by linarith [h5.1], by linarith [h5.2]⟩).1 hF).elim
          (fun h' => h5.1.ne' h'.2) h4
      exact ⟨t, htF, fun h => lt_asymm h5.1 ((h2 htF).1 h), h3, h5⟩
    have := (hW.match_congr hf hval hTc hTw hT0 hm₀ hpos (w := (a₁, t₁))
      ⟨rfl, ht₁4⟩).self_of_nhds ht₁1
    exact ht₁2 (this.2 ht₁3)

omit hf hgin hval in
/-- Just below the plane beyond the seam the points are off the surface and have the outer value. -/
theorem exists_outer_low {gout : ℤˣ} {a : ℝ × ℝ}
    (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) (h1 : 1 < a.1)
    (hgout : ∀ᶠ q in 𝓝[{q | q 2 < 0}] d.seamPoint c σ (a, 0), f q = gout) :
    ∃ t ∈ Ioo (-η) η, t < 0 ∧ d.seamPoint c σ (a, t) ∉ F ∧ f (d.seamPoint c σ (a, t)) = gout ∧
      ((0 < endCoord σ * (e (d.seamPoint c σ (a, t))).2) ↔
        0 < endCoord σ * (e (d.seamPoint c σ (a, 0))).2) := by
  have hη := hW.η_pos
  have hz0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  have hP := hW.notMem_surface ha hz0 (Or.inr ⟨rfl, h1.ne'⟩) fun h => absurd h h1.not_ge
  have hg : Continuous fun t : ℝ => d.seamPoint c σ (a, t) :=
    (d.continuous_seamPoint c σ).comp (by fun_prop)
  have hlim : Tendsto (fun t : ℝ => d.seamPoint c σ (a, t)) (𝓝[<] 0)
      (𝓝[{q | q 2 < 0}] d.seamPoint c σ (a, 0)) := tendsto_nhdsWithin_iff.2
    ⟨(hg.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : t < 0) => by
        show d.seamPoint c σ (a, t) 2 < 0
        rwa [seamPoint_height]⟩
  obtain ⟨t, ht1, ⟨ht2, ht3⟩, ht4⟩ := ((hlim.eventually hgout).and
    ((((hg.tendsto 0).eventually ((hW.eventually_below (hW.mem_source a ha 0 hz0) hP).and
      (hW.eventually_notMem (hW.mem_source a ha 0 hz0) hP))).filter_mono
        nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (neg_neg_iff_pos.2 hη)))).exists
  exact ⟨t, ⟨ht4.1, by linarith [ht4.2]⟩, ht4.2, ht3, ht1, ht2⟩

/-- The value beyond the seam is the other one. -/
theorem outer_value_ne {gout : ℤˣ} {a : ℝ × ℝ}
    (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) (h1 : 1 < a.1)
    (hgout : ∀ᶠ q in 𝓝[{q | q 2 < 0}] d.seamPoint c σ (a, 0), f q = gout) : gout ≠ gin := by
  obtain ⟨t, ht, ht0, htF, htf, htb⟩ := hW.exists_outer_low ha h1 hgout
  intro he
  refine hW.not_below_upper hf hgin hval ha ((hW.below_plane_congr ha (Or.inl h1)).1 (htb.1 ?_))
  exact ((hW.eventually_match_of_low hf hgin hval ha ht ht0 (Or.inl h1)).self_of_nhds htF).2
    (htf.trans he)

/-- In a window the disc has points below both the plane and the band. -/
theorem exists_disc_low {gout : ℤˣ} {a : ℝ × ℝ}
    (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) (h1 : 1 < a.1)
    (hgout : ∀ᶠ q in 𝓝[{q | q 2 < 0}] d.seamPoint c σ (a, 0), f q = gout) :
    ∃ w ∈ {w : (ℝ × ℝ) × ℝ | w ∈ (Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) ×ˢ Ioo (-η) η ∧
      w.2 < 0 ∧ (1 < w.1.1 ∨ w.2 < d.seamHeight c σ w.1)},
      d.seamPoint c σ w ∈ range (d.disc j) := by
  by_contra hn
  push Not at hn
  obtain ⟨a₁, ha₁, t₁, ht₁, ht₁0, ht₁H, -, -, ht₁f⟩ := hW.exists_inner_low hf hgin
  obtain ⟨t, ht, ht0, -, htf, -⟩ := hW.exists_outer_low ha h1 hgout
  refine hW.outer_value_ne hf hgin hval ha h1 hgout ?_
  rw [← htf, ← ht₁f]
  exact hW.isPreconnected_low.constant (f := fun w => f (d.seamPoint c σ w))
    (fun x hx => (continuousAt_const.congr (EventuallyEq.symm
      ((d.continuous_seamPoint c σ).continuousAt.eventually (hf _ ⟨by
        show d.seamPoint c σ x 2 < 0
        rw [seamPoint_height]
        exact hx.2.1, hn x hx⟩)))).continuousWithinAt)
    (x := (a, t)) ⟨⟨ha, ht⟩, ht0, Or.inl h1⟩ (y := (a₁, t₁)) ⟨⟨ha₁, ht₁⟩, ht₁0, Or.inr ht₁H⟩

end Drawing.IsSeamWindow

end SkeinStructure.StateSurface
