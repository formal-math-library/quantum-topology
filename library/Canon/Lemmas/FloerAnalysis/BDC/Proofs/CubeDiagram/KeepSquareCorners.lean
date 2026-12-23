import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareArc
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.QuadrantGerm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandCover

/-!
# The quadrants at the ends of an edge

In charts at a crossing in which the curves are the axes the quadrants correspond, and so do the
halves of the axes next to them. The half axis beside a dart lies in the edge at the dart. A strip
beside an edge, off the curves, from one quadrant to another identifies the darts at its ends.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.halfAxis`: the half of an axis beside a quadrant.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.exists_quadrantPerm`: the correspondence of quadrants;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.edgeStep_eq_of_strip`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem

open Nice
open Examples (E2)

/-- The half of the axis of the family `a` beside the quadrant `q`. -/
def halfAxis (a : Bool) (q : Fin 4) : Set E2 :=
  {v | axisMap a v 1 = 0 ∧ 0 < axisMap a v 0 * axisMap a (quadrant q) 0}

theorem convex_halfAxis (a : Bool) (q : Fin 4) : Convex ℝ (halfAxis a q) := by
  intro v ⟨hv₁, hv₀⟩ w ⟨hw₁, hw₀⟩ r s hr hs hrs
  refine ⟨by simp [hv₁, hw₁], ?_⟩
  rw [map_add, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul]
  rw [mul_assoc, mul_assoc]
  rcases hr.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h hv₀) (mul_nonneg hs hw₀.le)
  · subst h
    obtain rfl : s = 1 := by linarith
    simpa using hw₀

/-- The coordinates along and across an axis in a quadrant. -/
theorem pos_of_mem_openQuadrant (a : Bool) {q : Fin 4} {v : E2} (h : v ∈ openQuadrant q) :
    0 < axisMap a v 0 * axisMap a (quadrant q) 0 ∧
      0 < axisMap a v 1 * axisMap a (quadrant q) 1 := by
  obtain ⟨h₀, h₁⟩ := h
  cases a <;> simp only [axisMap_false_apply] <;> simp [axisMap] <;> constructor <;> linarith

theorem axisMap_quadrant_ne (a : Bool) (q : Fin 4) :
    axisMap a (quadrant q) 0 ≠ 0 ∧ axisMap a (quadrant q) 1 ≠ 0 := by
  cases a <;> fin_cases q <;> simp only [axisMap_false_apply] <;> simp [axisMap, quadrant]

/-- The quadrants on the two sides of a half axis. -/
theorem eq_or_eq_flipSide_of_halfAxis {a : Bool} {q q' : Fin 4} {v : E2} (h : v ∈ halfAxis a q)
    (h' : v ∈ halfAxis a q') : q' = q ∨ q' = flipSide a q := by
  obtain ⟨-, h₀⟩ := h
  obtain ⟨-, h₀'⟩ := h'
  cases a <;> fin_cases q <;> fin_cases q' <;> simp only [axisMap_false_apply] at h₀ h₀' <;>
    simp [axisMap, quadrant, flipSide] at h₀ h₀' ⊢ <;> linarith

theorem halfAxis_flipSide (a : Bool) (q : Fin 4) : halfAxis a (flipSide a q) = halfAxis a q := by
  have : axisMap a (quadrant (flipSide a q)) 0 = axisMap a (quadrant q) 0 := by
    cases a <;> fin_cases q <;> simp only [axisMap_false_apply] <;>
      simp [axisMap, quadrant, flipSide]
  simp only [halfAxis, this]

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} {H : CurveSystem S m k} {p : S}

/-- A chart in which the two families are the axes. -/
def IsAxesChart (H : CurveSystem S m k) (c : OpenPartialHomeomorph S E2) (p : S) : Prop :=
  p ∈ c.source ∧ c p = 0 ∧ ∀ z ∈ c.source, ∀ a, z ∈ H.circleUnion a ↔ axisMap a (c z) 1 = 0

/-- A point of the axis of a family with non-zero coordinate along it is off the other family. -/
theorem IsAxesChart.notMem_crossings {c : OpenPartialHomeomorph S E2} (hc : H.IsAxesChart c p)
    {a : Bool} {z : S} (hz : z ∈ c.source) (h : axisMap a (c z) 0 ≠ 0) : z ∉ H.crossings :=
  fun hx => h (by
    have := (hc.2.2 z hz (!a)).1 ((mem_crossings_iff a).1 hx).2
    cases a <;> simp only [Bool.not_false, Bool.not_true, axisMap_false_apply] at this ⊢
    · simpa [axisMap] using this
    · simpa [axisMap] using this)

/-- In two charts with the axes the quadrants and the half axes at the point correspond. -/
theorem exists_quadrantPerm {c c' : OpenPartialHomeomorph S E2} (hc : H.IsAxesChart c p)
    (hc' : H.IsAxesChart c' p) : ∃ π : Fin 4 ≃ Fin 4,
      (∀ q, ∀ᶠ z in 𝓝 p, c z ∈ openQuadrant q → c' z ∈ openQuadrant (π q)) ∧
      (∀ a q, π (flipSide a q) = flipSide a (π q)) ∧
      ∀ a q, ∀ᶠ z in 𝓝 p, c z ∈ halfAxis a q → c' z ∈ halfAxis a (π q) := by
  have hzero : ∀ {c c' : OpenPartialHomeomorph S E2}, H.IsAxesChart c p → H.IsAxesChart c' p →
      ∀ᶠ z in 𝓝 p, (c' z 0 = 0 → c z 0 = 0) ∧ (c' z 1 = 0 → c z 1 = 0) := by
    intro c c' hc hc'
    filter_upwards [c.open_source.mem_nhds hc.1, c'.open_source.mem_nhds hc'.1] with z hz hz'
    constructor
    · intro h
      have := (hc.2.2 z hz false).1 ((hc'.2.2 z hz' false).2 (by
        simp [axisMap_false_apply, h]))
      simpa [axisMap_false_apply] using this
    · intro h
      have := (hc.2.2 z hz true).1 ((hc'.2.2 z hz' true).2 (by simp [axisMap, h]))
      simpa [axisMap] using this
  choose π hπ using fun q => exists_openQuadrant_eventually hc.1 hc'.1 hc.2.1 (hzero hc hc') q
  choose π' hπ' using fun q => exists_openQuadrant_eventually hc'.1 hc.1 hc'.2.1 (hzero hc' hc) q
  have hlim : Tendsto c.symm (𝓝 0) (𝓝 p) := by
    have h := c.continuousAt_symm (c.map_source hc.1)
    rw [hc.2.1] at h
    simpa [ContinuousAt, ← hc.2.1, c.left_inv hc.1] using h
  have htgt : ∀ᶠ v in 𝓝 (0 : E2), v ∈ c.target :=
    c.open_target.mem_nhds (hc.2.1 ▸ c.map_source hc.1)
  have hne : ∀ q, ∃ᶠ v in 𝓝 (0 : E2), v ∈ openQuadrant q := fun q => by
    have ht : Tendsto (fun r : ℝ => r • quadrant q) (𝓝[>] 0) (𝓝 (0 : E2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ _))
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    fin_cases q <;> simp [openQuadrant, quadrant, hr]
  have hinv : ∀ q, π' (π q) = q := fun q => by
    obtain ⟨v, hvq, hv, h₁, h₂⟩ := ((hne q).and_eventually
      (htgt.and ((hlim.eventually (hπ q)).and (hlim.eventually (hπ' (π q)))))).exists
    rw [c.right_inv hv] at h₁ h₂
    exact eq_of_mem_openQuadrant (h₂ (h₁ hvq)) hvq
  have hinj : Injective π := fun q q' e => by rw [← hinv q, e, hinv q']
  have hhalf : ∀ a q, ∀ᶠ z in 𝓝 p, c z ∈ halfAxis a q → c' z ∈ halfAxis a (π q) := by
    intro a q
    obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1 ((hπ q).and
      ((c.open_source.eventually_mem hc.1).and (c'.open_source.eventually_mem hc'.1)))
    filter_upwards [hNo.mem_nhds hpN] with z hz hax
    obtain ⟨-, hzs, hzs'⟩ := hN z hz
    have h₁ : axisMap a (c' z) 1 = 0 := (hc'.2.2 z hzs' a).1 ((hc.2.2 z hzs a).2 hax.1)
    have h₀ : axisMap a (c' z) 0 ≠ 0 := fun h => by
      have hx : z ∈ H.circleUnion (!a) := (hc'.2.2 z hzs' (!a)).2 (by
        cases a <;> simp only [Bool.not_false, Bool.not_true, axisMap_false_apply] at h ⊢
        · simpa [axisMap] using h
        · simpa [axisMap] using h)
      exact hc.notMem_crossings (a := a) hzs (left_ne_zero_of_mul hax.2.ne')
        ((mem_crossings_iff a).2 ⟨(hc.2.2 z hzs a).2 hax.1, hx⟩)
    refine ⟨h₁, lt_of_le_of_ne ?_ (Ne.symm (mul_ne_zero h₀ (axisMap_quadrant_ne a _).1))⟩
    -- a limit of points of the quadrant
    have hv : ∀ᶠ r in 𝓝[>] (0 : ℝ), c z + r • quadrant q ∈ openQuadrant q := by
      obtain ⟨e₁, e₀⟩ := hax
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      cases a <;> fin_cases q <;> simp only [axisMap_false_apply] at e₀ e₁ <;>
        simp [axisMap, quadrant] at e₀ e₁ <;> constructor <;>
        simp [quadrant, e₁] <;> linarith
    have ht : Tendsto (fun r : ℝ => c.symm (c z + r • quadrant q)) (𝓝[>] 0) (𝓝 z) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h := (c.continuousAt_symm (c.map_source hzs)).tendsto.comp
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) (c z)
          (by simp) : Tendsto (fun r : ℝ => c z + r • quadrant q) (𝓝 0) (𝓝 (c z)))
      rwa [c.left_inv hzs] at h
    have htv : ∀ᶠ r in 𝓝[>] (0 : ℝ), c z + r • quadrant q ∈ c.target :=
      (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) (c z)
          (by simp) : Tendsto (fun r : ℝ => c z + r • quadrant q) (𝓝 0) (𝓝 (c z)))).eventually
        (c.open_target.mem_nhds (c.map_source hzs))
    refine ge_of_tendsto (((((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp
      (axisMap a).continuous).continuousAt.comp (c'.continuousAt hzs')).tendsto.comp ht).mul_const
        (axisMap a (quadrant (π q)) 0)) ?_
    filter_upwards [hv, htv, ht.eventually (hNo.mem_nhds hz)] with r hr hrt hrN
    obtain ⟨h, -, -⟩ := hN _ hrN
    rw [c.right_inv hrt] at h
    exact (pos_of_mem_openQuadrant a (h hr)).1.le
  refine ⟨Equiv.ofBijective π ⟨hinj, Finite.surjective_of_injective hinj⟩, hπ, fun a q => ?_,
    hhalf⟩
  have hfr : ∃ᶠ v in 𝓝 (0 : E2), v ∈ halfAxis a q := by
    obtain ⟨w, hw₁, hw₀⟩ : (halfAxis a q).Nonempty := by
      refine ⟨bif a then !₂[axisMap a (quadrant q) 0, 0] else !₂[0, axisMap a (quadrant q) 0], ?_⟩
      cases a <;> fin_cases q <;> simp only [halfAxis, mem_ofPred_eq, axisMap_false_apply] <;>
        simp [axisMap, quadrant]
    have ht : Tendsto (fun r : ℝ => r • w) (𝓝[>] 0) (𝓝 (0 : E2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ _))
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine ⟨by simp [hw₁], ?_⟩
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_pos hr hw₀
  obtain ⟨v, hvq, hv, h₁, h₂⟩ := (hfr.and_eventually
    (htgt.and ((hlim.eventually (hhalf a q)).and
      (hlim.eventually (hhalf a (flipSide a q)))))).exists
  rw [c.right_inv hv] at h₁ h₂
  rw [halfAxis_flipSide] at h₂
  exact (eq_or_eq_flipSide_of_halfAxis (h₁ hvq) (h₂ hvq)).resolve_left fun e =>
    flipSide_ne a q (hinj e)

namespace CurveFrame

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o}

variable (F) in
theorem isAxesChart_dartChart (q : H.crossings) :
    H.IsAxesChart (dartChart F.isTransverse q).chart q := by
  refine ⟨(dartChart F.isTransverse q).mem_source, (dartChart F.isTransverse q).apply_eq_zero,
    fun z hz a => ?_⟩
  cases a
  · rw [show (z ∈ H.circleUnion false ↔ _) ↔ (z ∈ H.betaUnion ↔ _) from Iff.rfl,
      (dartChart F.isTransverse q).beta_iff z hz]
    simp [axisMap_false_apply]
  · rw [show (z ∈ H.circleUnion true ↔ _) ↔ (z ∈ H.alphaUnion ↔ _) from Iff.rfl,
      (dartChart F.isTransverse q).alpha_iff z hz]
    simp [axisMap]

variable [T2Space S] {a : Bool} {i : Fin m}

/-- The half axis beside a dart lies in the edge at it. -/
theorem image_halfAxis_subset_edgeArc (d : H.Dart) :
    (dartChart F.isTransverse d.1).chart.symm '' halfAxis a d.2 ⊆ F.edgeArc a d := by
  set c := dartChart F.isTransverse d.1
  have hK := F.isAxesChart_dartChart d.1
  have htgt : ∀ v, v ∈ c.chart.target := fun v => c.target_eq ▸ mem_univ v
  refine subset_edgeArc_of_isPreconnected
    ((convex_halfAxis a d.2).isPreconnected.image _
      (c.chart.continuousOn_symm.mono fun v _ => htgt v)) ?_ ?_ ?_
  · rintro - ⟨v, hv, rfl⟩
    refine (hK.2.2 _ (c.chart.map_target (htgt v)) a).2 ?_
    rw [c.chart.right_inv (htgt v)]
    exact hv.1
  · rintro - ⟨v, hv, rfl⟩
    refine hK.notMem_crossings (a := a) (c.chart.map_target (htgt v)) ?_
    rw [c.chart.right_inv (htgt v)]
    exact left_ne_zero_of_mul hv.2.ne'
  obtain ⟨j, t, σ, v, hd⟩ := F.exists_dartAt a d
  have hlim : Tendsto (fun u => F.core a j (t + u)) (𝓝[≠] 0) (𝓝 (d.1 : S)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band a j).comp
      (Continuous.prodMk_left 0)).comp (continuous_const.add continuous_id) |>.tendsto' 0 _
        (by simpa using hd.1.symm))
  obtain ⟨u, ⟨⟨hu, hsrc⟩, hedge⟩, hpos⟩ :=
    (((tendsto_sgn_mul σ).eventually ((hd.2.and (hlim.eventually
      (c.chart.open_source.mem_nhds c.mem_source))).and hd.eventually_onEdge)).and
        (eventually_sgn_mul_pos σ)).exists
  set u' := sgn σ * u
  have hax : axisMap a (c.chart (F.core a j (t + u'))) 1 = 0 :=
    (hK.2.2 _ hsrc a).1 (F.core_mem_circleUnion a j _)
  have hne : axisMap a (c.chart (F.core a j (t + u'))) 0 ≠ 0 := fun h => by
    refine (hedge hpos).1 ((mem_crossings_iff a).2 ⟨F.core_mem_circleUnion a j _,
      (hK.2.2 _ hsrc (!a)).2 ?_⟩)
    cases a <;> simp only [Bool.not_false, Bool.not_true, axisMap_false_apply] at h ⊢
    · simpa [axisMap] using h
    · simpa [axisMap] using h
  refine ⟨F.core a j (t + u'), ⟨c.chart (F.core a j (t + u')), ⟨hax,
    lt_of_le_of_ne ?_ (Ne.symm (mul_ne_zero hne (axisMap_quadrant_ne a _).1))⟩,
    c.chart.left_inv hsrc⟩, (hedge hpos).core_mem_edgeArc⟩
  have ht : Tendsto (fun w => F.band a j (t + u', sgn v * w)) (𝓝[>] 0)
      (𝓝 (F.core a j (t + u'))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band a j).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
  refine ge_of_tendsto (((((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp
    (axisMap a).continuous).continuousAt.comp (c.chart.continuousAt hsrc)).tendsto.comp
      ht).mul_const (axisMap a (quadrant d.2) 0)) ?_
  filter_upwards [(tendsto_sgn_mul v).eventually hu, eventually_sgn_mul_pos v] with w hw hwv
  exact (pos_of_mem_openQuadrant a (hw hpos hwv).2).1.le

/-- An inner point of an edge tells the darts at its ends. -/
theorem eq_or_eq_of_mem_edgeArc_edgeArc {x z : H.Dart} {p : S} (hc : p ∉ H.crossings)
    (hx : p ∈ F.edgeArc a x) (hz : p ∈ F.edgeArc a z) :
    z = x ∨ z = H.flipDart a x ∨ z = F.edgeStep a x ∨ z = H.flipDart a (F.edgeStep a x) := by
  have key : ∀ d : H.Dart, p ∈ F.edgeArc a d →
      ∃ j s v, F.OnEdge a j s v d ∧ F.core a j s = p := by
    rintro d ⟨j, t, t', σ, v, hlt, hfree, hd, ht', s, hs, rfl⟩
    have hsI : s ∈ uIoo t t' := by
      rcases eq_or_mem_uIoo hs with rfl | rfl | hs
      exacts [absurd hd.mem_times hc, absurd ht' hc, hs]
    refine ⟨j, s, v, ⟨hc, t, σ, ?_, fun y h1 h2 => hfree y h1 ?_, hd⟩, rfl⟩ <;>
      rw [uIoo, mem_Ioo] at hsI <;> rcases le_total t t' with h | h <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h] at hsI <;>
      cases σ <;> simp at * <;> linarith [hsI.1, hsI.2]
  obtain ⟨j, s, v, hxs, rfl⟩ := key x hx
  obtain ⟨j', s', v', hzs, he⟩ := key z hz
  obtain ⟨rfl, n, rfl⟩ := F.eq_of_core_eq he
  have hzs' := hzs.add_int n
  by_cases hv : v' = v
  · subst hv
    rcases hxs.eq_or_eq_edgeStep hzs' with h | h
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]
  · obtain rfl : v' = !v := by cases v <;> cases v' <;> simp at hv ⊢
    rcases hxs.flip_side.eq_or_eq_edgeStep hzs' with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (h.trans (edgeStep_flipDart a x))))

variable (F) in
/-- The height of a point of a band over its core. -/
def bandHeight (a : Bool) (i : Fin m) (z : S) : ℝ :=
  (invFun (F.band a i) z).2

omit [T2Space S] in
theorem bandHeight_band (q : ℝ × ℝ) : F.bandHeight a i (F.band a i q) = q.2 :=
  ((F.isOrientedBand a i).1.injective_mod _ _ (invFun_eq ⟨q, rfl⟩)).1

omit [T2Space S] in
theorem isOpen_range_band : IsOpen (range (F.band a i)) :=
  (F.isOrientedBand a i).1.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range

omit [T2Space S] in
theorem continuousOn_bandHeight : ContinuousOn (F.bandHeight a i) (range (F.band a i)) := by
  refine continuousOn_open_iff isOpen_range_band |>.2 fun V hV => ?_
  have : range (F.band a i) ∩ F.bandHeight a i ⁻¹' V = F.band a i '' (univ ×ˢ V) := by
    ext z
    constructor
    · rintro ⟨⟨q, rfl⟩, hz⟩
      rw [mem_preimage, bandHeight_band] at hz
      exact ⟨q, ⟨mem_univ _, hz⟩, rfl⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨mem_range_self q, by rwa [mem_preimage, bandHeight_band]⟩
  rw [this]
  exact (F.isOrientedBand a i).1.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _
    (isOpen_univ.prod hV)

omit [T2Space S] in
theorem bandHeight_ne_zero {z : S} (hz : z ∈ range (F.band a i)) (hoff : z ∉ H.circleUnion a) :
    F.bandHeight a i z ≠ 0 := by
  obtain ⟨⟨u, w⟩, rfl⟩ := hz
  rw [bandHeight_band]
  rintro (rfl : w = 0)
  exact hoff (F.core_mem_circleUnion a i u)

omit [T2Space S] in
/-- Near a crossing the quadrant of a dart is on its side of the band. -/
theorem DartAt.eventually_bandHeight {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) : ∀ᶠ z in 𝓝 (d.1 : S),
      (dartChart F.isTransverse d.1).chart z ∈ openQuadrant d.2 →
        0 < sgn v * F.bandHeight a i z := by
  set c := dartChart F.isTransverse d.1
  have hK := F.isAxesChart_dartChart d.1
  have htgt : ∀ v, v ∈ c.chart.target := fun v => c.target_eq ▸ mem_univ v
  have hc0 : c.chart.symm 0 = (d.1 : S) := by
    rw [← c.apply_eq_zero, c.chart.left_inv c.mem_source]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((c.chart.continuousAt_symm (htgt 0)).preimage_mem_nhds
      (hc0.symm ▸ isOpen_range_band.mem_nhds
        (⟨(t, 0), h.1.symm⟩ : (d.1 : S) ∈ range (F.band a i))))
  set T := c.chart.symm '' (ball (0 : E2) r ∩ openQuadrant d.2)
  have hTr : T ⊆ range (F.band a i) := by
    rintro - ⟨v, hv, rfl⟩
    exact hball hv.1
  have hne : ∀ z ∈ T, sgn v * F.bandHeight a i z ≠ 0 := by
    intro z hz
    refine mul_ne_zero (by cases v <;> simp) (bandHeight_ne_zero (hTr hz) fun hcu => ?_)
    obtain ⟨w, hw, rfl⟩ := hz
    have := (hK.2.2 _ (c.chart.map_target (htgt w)) a).1 hcu
    rw [c.chart.right_inv (htgt w)] at this
    exact (pos_of_mem_openQuadrant a hw.2).2.ne' (by rw [this, zero_mul])
  have hTc : IsPreconnected T :=
    ((convex_ball _ _).inter (convex_openQuadrant d.2)).isPreconnected.image _
      (c.chart.continuousOn_symm.mono fun v _ => htgt v)
  have hfc : ContinuousOn (fun z => sgn v * F.bandHeight a i z) T :=
    continuousOn_const.mul (continuousOn_bandHeight.mono hTr)
  have hsrc : ∀ {z}, z ∈ c.chart.source → c.chart z ∈ ball (0 : E2) r →
      c.chart z ∈ openQuadrant d.2 → z ∈ T := fun hz hb hq =>
    ⟨_, ⟨hb, hq⟩, c.chart.left_inv hz⟩
  have hnhd : ∀ᶠ z in 𝓝 (d.1 : S), z ∈ c.chart.source ∧ c.chart z ∈ ball (0 : E2) r :=
    (c.chart.open_source.eventually_mem c.mem_source).and
      ((c.chart.continuousAt c.mem_source).preimage_mem_nhds
        (by rw [c.apply_eq_zero]; exact ball_mem_nhds _ hr))
  -- one point of the band
  obtain ⟨z₀, hz₀, hz₀'⟩ : ∃ z₀ ∈ T, 0 < sgn v * F.bandHeight a i z₀ := by
    obtain ⟨N, hN, hNo, hdN⟩ := _root_.eventually_nhds_iff.1 hnhd
    have ht : Tendsto (fun u => F.core a i (t + sgn σ * u)) (𝓝[>] 0) (𝓝 (d.1 : S)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band a i).comp
        (Continuous.prodMk_left 0)).comp (continuous_const.add (continuous_const.mul continuous_id))
          |>.tendsto' 0 _ (by simpa using h.1.symm))
    obtain ⟨u, ⟨hu, hpos⟩, huN⟩ := ((((tendsto_sgn_mul σ).eventually h.2).and
      (eventually_sgn_mul_pos σ)).and (ht.eventually (hNo.mem_nhds hdN))).exists
    have ht' : Tendsto (fun w => F.band a i (t + sgn σ * u, sgn v * w)) (𝓝[>] 0)
        (𝓝 (F.core a i (t + sgn σ * u))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band a i).comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
    obtain ⟨w, ⟨hw, hwpos⟩, hwN⟩ := ((((tendsto_sgn_mul v).eventually hu).and
      (eventually_sgn_mul_pos v)).and (ht'.eventually (hNo.mem_nhds huN))).exists
    refine ⟨_, hsrc (hN _ hwN).1 (hN _ hwN).2 (hw hpos hwpos).2, ?_⟩
    rwa [bandHeight_band]
  filter_upwards [hnhd] with z hz hq
  by_contra! hle
  obtain ⟨y, hy, hy0⟩ := hTc.intermediate_value (hsrc hz.1 hz.2 hq) hz₀ hfc ⟨hle, hz₀'.le⟩
  exact hne y hy hy0

/-- A connected set of curves off the crossings which meets a family lies on it. -/
theorem subset_circleUnion_of_isPreconnected (F : H.CurveFrame o) {L : Set S}
    (hL : IsPreconnected L) (hsub : L ⊆ H.alphaUnion ∪ H.betaUnion)
    (hc : ∀ z ∈ L, z ∉ H.crossings) (hmeet : (L ∩ H.circleUnion a).Nonempty) :
    L ⊆ H.circleUnion a := by
  have hcov : L ⊆ H.circleUnion a ∪ H.circleUnion (!a) := fun z hz => by
    rcases hsub hz with h | h <;> cases a
    exacts [Or.inr h, Or.inl h, Or.inl h, Or.inr h]
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hL _ _ (F.isClosed_circleUnion a)
    (F.isClosed_circleUnion !a) hcov (eq_empty_iff_forall_notMem.2 fun z hz =>
      hc z hz.1 ((mem_crossings_iff a).2 hz.2))).resolve_right fun h => ?_
  obtain ⟨z, hz, hza⟩ := hmeet
  exact hc z hz ((mem_crossings_iff a).2 ⟨hza, h hz⟩)

/-- A strip off the curves beside a path along the edge at a dart ends at the dart across. -/
theorem edgeStep_eq_of_strip {d d' : H.Dart} {γ : ℝ → ℝ → S}
    (hγ : ContinuousOn (uncurry γ) (Icc 0 1 ×ˢ Icc 0 1)) (h₀ : γ 0 0 = d.1) (h₁ : γ 1 0 = d'.1)
    (hpath : ∀ τ ∈ Ioo (0 : ℝ) 1,
      (γ τ 0 ∈ H.alphaUnion ∪ H.betaUnion) ∧ γ τ 0 ∉ H.crossings)
    (hray : ∀ᶠ τ in 𝓝[>] 0, γ τ 0 ∈ (dartChart F.isTransverse d.1).chart.symm '' halfAxis a d.2)
    (hray' : ∀ᶠ τ in 𝓝[<] 1,
      γ τ 0 ∈ (dartChart F.isTransverse d'.1).chart.symm '' halfAxis a d'.2)
    (hne : d' ≠ d) (hne' : d' ≠ H.flipDart a d)
    (hoff : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, γ τ s ∉ H.circleUnion a)
    (hend : ∀ᶠ s in 𝓝[>] 0, (dartChart F.isTransverse d.1).chart (γ 0 s) ∈ openQuadrant d.2)
    (hend' : ∀ᶠ s in 𝓝[>] 0,
      (dartChart F.isTransverse d'.1).chart (γ 1 s) ∈ openQuadrant d'.2) :
    F.edgeStep a d = d' := by
  set P := (fun τ => γ τ 0) '' Ioo (0 : ℝ) 1
  have hc0 : ∀ τ ∈ Icc (0 : ℝ) 1, (τ, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨hτ, left_mem_Icc.2 zero_le_one⟩
  have hcont : ContinuousOn (fun τ => γ τ 0) (Icc (0 : ℝ) 1) :=
    hγ.comp (f := fun τ => (τ, (0 : ℝ))) (by fun_prop) hc0
  have hPc : IsPreconnected P := isPreconnected_Ioo.image _ (hcont.mono Ioo_subset_Icc_self)
  obtain ⟨τ₀, hτ₀, hτ₀I⟩ := (hray.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨τ₁, hτ₁, hτ₁I⟩ := (hray'.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hτd := image_halfAxis_subset_edgeArc (F := F) d hτ₀
  have hcr : ∀ z ∈ P, z ∉ H.crossings := by
    rintro - ⟨τ, hτ, rfl⟩
    exact (hpath τ hτ).2
  have hsub : P ⊆ H.circleUnion a := F.subset_circleUnion_of_isPreconnected hPc
    (by rintro - ⟨τ, hτ, rfl⟩; exact (hpath τ hτ).1) hcr
    ⟨_, ⟨τ₀, hτ₀I, rfl⟩, edgeArc_subset_circleUnion hτd⟩
  have hPd : P ⊆ F.edgeArc a d :=
    subset_edgeArc_of_isPreconnected hPc hsub hcr ⟨_, ⟨τ₀, hτ₀I, rfl⟩, hτd⟩
  obtain ⟨i, t, t', σ, v, -, -, hd, hy, he⟩ := F.exists_edgeArc_eq a d
  rcases eq_or_eq_of_mem_edgeArc_edgeArc (hpath τ₁ hτ₁I).2 (hPd ⟨τ₁, hτ₁I, rfl⟩)
      (image_halfAxis_subset_edgeArc (F := F) d' hτ₁) with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact absurd rfl hne'
  · rfl
  exfalso
  -- the height keeps its sign along the strip
  have hband : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ 0 ∈ range (F.band a i) := by
    intro τ hτ
    rcases hτ.1.lt_or_eq with h0 | rfl
    · rcases hτ.2.lt_or_eq with h1 | rfl
      · obtain ⟨x, -, hx⟩ := he ▸ hPd ⟨τ, ⟨h0, h1⟩, rfl⟩
        exact ⟨(x, 0), hx⟩
      · exact ⟨(t', 0), hy.1.symm.trans h₁.symm⟩
    · exact ⟨(t, 0), hd.1.symm.trans h₀.symm⟩
  let G : ℝ × ℝ → S := fun q =>
    γ (projIcc 0 1 zero_le_one q.1) (projIcc 0 1 zero_le_one q.2)
  have hG : Continuous G := hγ.comp_continuous (f := fun q : ℝ × ℝ =>
    ((projIcc 0 1 zero_le_one q.1 : ℝ), (projIcc 0 1 zero_le_one q.2 : ℝ))) (by fun_prop)
      fun q => ⟨(projIcc 0 1 zero_le_one q.1).2, (projIcc 0 1 zero_le_one q.2).2⟩
  have hGI : ∀ {τ s}, τ ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → G (τ, s) = γ τ s := fun hτ hs => by
    simp [G, projIcc_of_mem zero_le_one hτ, projIcc_of_mem zero_le_one hs]
  have htube : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, G (τ, s) ∈ range (F.band a i) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
    exact (hG.comp continuous_swap).continuousAt.eventually_mem (isOpen_range_band.mem_nhds (by
      show G (τ, 0) ∈ _
      rw [hGI hτ (left_mem_Icc.2 zero_le_one)]
      exact hband τ hτ))
  have hlim : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 →
      Tendsto (fun s => γ τ s) (𝓝[>] 0) (𝓝 (γ τ 0)) := fun {τ} hτ => by
    refine Tendsto.congr' ?_ (tendsto_nhdsWithin_of_tendsto_nhds
      ((hG.comp (continuous_const.prodMk continuous_id)).tendsto' 0 _
        (hGI hτ (left_mem_Icc.2 zero_le_one))))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    exact hGI hτ ⟨hs.1.le, hs.2⟩
  have ht₀ := hlim (left_mem_Icc.2 zero_le_one)
  have ht₁ := hlim (right_mem_Icc.2 zero_le_one)
  rw [h₀] at ht₀
  rw [h₁] at ht₁
  have hl₀ := ht₀.eventually hd.eventually_bandHeight
  have hl₁ := ht₁.eventually hy.flip_side.eventually_bandHeight
  obtain ⟨s, ⟨⟨⟨htb, hq₀⟩, hq₁⟩, hs₀, hs₁⟩, hs⟩ := (((((htube.filter_mono nhdsWithin_le_nhds).and
    hend).and hend').and (hl₀.and hl₁)).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hpos₀ := hs₀ hq₀
  have hpos₁ := hs₁ hq₁
  have hC : IsPreconnected ((fun τ => γ τ s) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (hγ.comp (f := fun τ => (τ, s)) (by fun_prop)
      fun τ hτ => ⟨hτ, hsI⟩)
  have hCr : ((fun τ => γ τ s) '' Icc (0 : ℝ) 1) ⊆ range (F.band a i) := by
    rintro - ⟨τ, hτ, rfl⟩
    show γ τ s ∈ _
    exact hGI hτ hsI ▸ htb τ hτ
  have hle : sgn v * F.bandHeight a i (γ 1 s) ≤ 0 := by
    rw [sgn_not] at hpos₁
    linarith
  obtain ⟨-, ⟨τ, hτ, rfl⟩, hy0⟩ := hC.intermediate_value
    (f := fun z => sgn v * F.bandHeight a i z) ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
    ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ (continuousOn_const.mul (continuousOn_bandHeight.mono hCr))
    ⟨hle, hpos₀.le⟩
  exact mul_ne_zero (by cases v <;> simp)
    (bandHeight_ne_zero (hCr ⟨τ, hτ, rfl⟩) (hoff s hs τ hτ)) hy0

end CurveFrame

end Canon.Floer.Heegaard.CurveSystem

end
