/-
The coordinate of the point of a disc near a flat crossing.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.CrossingStrand

/-!
# The coordinate of the strand of a disc at a flat crossing

Over the part of the strip where a disc of a symmetric product has exactly one point near a flat
crossing, the coordinate of this point is a holomorphic function.  It is continuous up to the edges,
where it is in the diameters that are the circles.  Near an end at a tuple that contains the
crossing the strand is defined and its coordinate tends to zero; near the end at another tuple there
is no strand.

## Main definition and results

* `FloerAnalysis.GenericCurves.strandCoordinate`: the coordinate.
* `FloerAnalysis.GenericCurves.strandCoordinate_edge`: its values on the edges.
* `FloerAnalysis.GenericCurves.isClosed_setOf_norm_strandCoordinate_le`: along an edge the strand
  ends only where its coordinate is large.
* `FloerAnalysis.GenericCurves.exists_strandCoordinate_ne_zero`: it is not zero on an open set
  unless the crossing is in all tuples of the disc.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.TR Complex SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open FloerAnalysis.NICE (planePoint)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {q₀ : ℝ × ℝ}

/-- The coordinate of the strand of a disc near the centre `c` of a disc in the chart `φ`. -/
def strandCoordinate (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (ζ : ℂ) : ℂ :=
  coordinate φ c (7 / 8) (stripForm u (toStrip ζ))

/-- The coordinate of a tuple with one point in the disc. -/
theorem coordinate_eq_of_lonePoint {s : SymmetricProductSpace S d} {p : S} {t : Multiset S}
    (h : points s = p ::ₘ t) (hp : p ∈ φ.source) (hpc : ‖φ p - c‖ < 3 / 4)
    (ht : ∀ q ∈ t, q ∈ φ.source → 1 < ‖φ q - c‖) : coordinate φ c (7 / 8) s = φ p - c :=
  coordinate_eq h hp (by linarith) fun q hq hqs => by linarith [ht q hq hqs]

/-- The coordinate of the strand is small. -/
theorem norm_strandCoordinate_lt {ζ : ℂ} (hζ : ζ ∈ strandSet u φ c q₀) :
    ‖strandCoordinate u φ c ζ‖ < 3 / 4 := by
  obtain ⟨p, t, h, hp, hpc, ht⟩ := hζ.1
  rwa [strandCoordinate, coordinate_eq_of_lonePoint h hp hpc ht]

/-- Near an end at a tuple with one point in the disc the strand is defined. -/
theorem exists_subset_strandSet [T2Space S] (hc : closedBall c 1 ⊆ φ.target)
    {Tα Tβ : Set (SymmetricProductSpace S d)}
    {x y : SymmetricProductSpace S d} (hu : IsWhitneyDisk Tα Tβ x y u) :
    (x ∈ lonePoint φ c d → ∃ T : ℝ, {ζ : ℂ | ζ.im < T} ⊆ strandSet u φ c q₀) ∧
      (y ∈ lonePoint φ c d → ∃ T : ℝ, {ζ : ℂ | T < ζ.im} ⊆ strandSet u φ c q₀) := by
  have hq : (planePoint q₀).im = q₀.2 := by simp
  have ho := isOpen_lonePoint (d := d) hc
  constructor
  · intro hx
    obtain ⟨T, hT⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu (ho.mem_nhds hx)
    refine ⟨min (-T) q₀.2, fun ζ hζ => ?_⟩
    obtain ⟨h1, h2⟩ := lt_min_iff.1 (show ζ.im < min (-T) q₀.2 from hζ)
    have h3 := hT (x := ((toStrip ζ).1, -ζ.im))
      ⟨(toStrip_mem ζ).1, by simp only [mem_Ici]; linarith⟩
    simp only [neg_neg] at h3
    refine ⟨h3, fun h => ?_⟩
    rw [mem_singleton_iff.1 h, hq] at h2
    exact lt_irrefl _ h2
  · intro hy
    obtain ⟨T, hT⟩ := StripDisc.exists_mapsTo_halfStrip_top hu (ho.mem_nhds hy)
    refine ⟨max T q₀.2, fun ζ hζ => ?_⟩
    obtain ⟨h1, h2⟩ := max_lt_iff.1 (show max T q₀.2 < ζ.im from hζ)
    refine ⟨hT (x := toStrip ζ) ⟨(toStrip_mem ζ).1, mem_Ici.2 h1.le⟩, fun h => ?_⟩
    rw [mem_singleton_iff.1 h, hq] at h2
    exact lt_irrefl _ h2

variable [ChartedSpace ℂ S] [RiemannSurface S] {γ : Fin d → Circle → S} {w : ℂ}

/-- On an edge in the torus of a family that is a diameter of the disc the coordinate of the strand
is on this diameter. -/
theorem strandCoordinate_edge (hγ : CurveFamily.IsCurveFamily γ) (hc : closedBall c 1 ⊆ φ.target)
    (hw : ∀ z ∈ closedBall c 1, φ.symm z ∈ Manifold3.circleSet γ ↔ ((z - c) * w).im = 0)
    {ζ : ℂ} (hζ : ζ ∈ strandSet u φ c q₀) (hζγ : stripForm u (toStrip ζ) ∈ torus (range ∘ γ)) :
    (strandCoordinate u φ c ζ * w).im = 0 := by
  obtain ⟨p, t, h, hp, hpc, ht⟩ := hζ.1
  rw [strandCoordinate, coordinate_eq_of_lonePoint h hp hpc ht]
  exact (one_lt_of_mem_torus hc hw hγ hζγ h hp (by linarith)).1

/-- A tuple of the torus with a point in the smaller disc is a tuple with one point in the disc. -/
theorem mem_lonePoint_of_mem_torus (hγ : CurveFamily.IsCurveFamily γ)
    (hc : closedBall c 1 ⊆ φ.target)
    (hw : ∀ z ∈ closedBall c 1, φ.symm z ∈ Manifold3.circleSet γ ↔ ((z - c) * w).im = 0)
    {s : SymmetricProductSpace S d} (hs : s ∈ torus (range ∘ γ)) {p : S} (hps : p ∈ points s)
    (hp : p ∈ φ.source) (hpc : ‖φ p - c‖ < 3 / 4) :
    s ∈ lonePoint φ c d ∧ coordinate φ c (7 / 8) s = φ p - c := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hps
  have h1 := (one_lt_of_mem_torus hc hw hγ hs ht hp (by linarith)).2
  exact ⟨⟨p, t, ht, hp, hpc, h1⟩, coordinate_eq_of_lonePoint ht hp hpc h1⟩

/-- On an edge the strand leaves its set only where its coordinate is large. -/
theorem isClosed_setOf_norm_strandCoordinate_le (hγ : CurveFamily.IsCurveFamily γ)
    (hc : closedBall c 1 ⊆ φ.target)
    (hw : ∀ z ∈ closedBall c 1, φ.symm z ∈ Manifold3.circleSet γ ↔ ((z - c) * w).im = 0)
    {e : ℝ → ℂ} (he : Continuous e) (hq₀ : ∀ t, e t ≠ planePoint q₀)
    (heγ : ∀ t, stripForm u (toStrip (e t)) ∈ torus (range ∘ γ)) {r : ℝ} (hr : r < 3 / 4) :
    IsClosed {t : ℝ | e t ∈ strandSet u φ c q₀ ∧ ‖strandCoordinate u φ c (e t)‖ ≤ r} := by
  have hcr : closedBall c r ⊆ φ.target := (closedBall_subset_closedBall (by linarith)).trans hc
  have hK := isClosed_setOf_cons (d := d)
    ((isCompact_closedBall c r).image_of_continuousOn (φ.continuousOn_symm.mono hcr)).isClosed
    (isClosed_univ (X := S))
  have hcont : Continuous fun t => stripForm u (toStrip (e t)) :=
    (StripDisc.continuousOn_stripForm u).comp_continuous (continuous_toStrip.comp he)
      fun t => toStrip_mem _
  convert hK.preimage hcont using 1
  ext t
  constructor
  · rintro ⟨⟨⟨p, t, h, hp, hpc, ht⟩, -⟩, hle⟩
    rw [strandCoordinate, coordinate_eq_of_lonePoint h hp hpc ht] at hle
    exact ⟨p, t, h, ⟨φ p, mem_closedBall_iff_norm.2 hle, φ.left_inv hp⟩, fun _ _ => mem_univ _⟩
  · rintro ⟨_, t', h, ⟨z, hz, rfl⟩, -⟩
    have hzc := mem_closedBall_iff_norm.1 hz
    have h1 := mem_lonePoint_of_mem_torus hγ hc hw (heγ t)
      (h ▸ Multiset.mem_cons_self _ _) (φ.map_target (hcr hz)) (by
        rw [φ.right_inv (hcr hz)]
        linarith)
    refine ⟨⟨h1.1, hq₀ t⟩, ?_⟩
    rw [strandCoordinate, h1.2, φ.right_inv (hcr hz)]
    exact hzc

variable {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The points of a common point of the tori are crossings. -/
theorem mem_crossings_of_mem_points (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {c : S}
    (hc : c ∈ points x) : c ∈ crossings a b :=
  ⟨mem_circleSet_of_mem_torus hx.1 hc, mem_circleSet_of_mem_torus hx.2 hc⟩

/-- A common point of the tori has one point near a flat crossing that is one of its points, and
this has the coordinate zero. -/
theorem IsFlat.mem_lonePoint (ha : CurveFamily.IsCurveFamily a) (hφ : IsFlat a b φ)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {c : S} (hc : c ∈ points x) :
    x ∈ lonePoint φ (φ c) d ∧ coordinate φ (φ c) (7 / 8) x = 0 := by
  have hcr := mem_crossings_of_mem_points hx hc
  have h := mem_lonePoint_of_mem_torus (w := 1) ha (hφ.closedBall_subset c hcr)
    (by simpa only [mul_one] using hφ.fst c hcr) hx.1 hc (hφ.mem_source c hcr)
    (by rw [sub_self, norm_zero]; norm_num)
  rwa [sub_self] at h

/-- Near the end at `y` the disc has no point near a flat crossing that is not a point of `y`. -/
theorem IsFlat.eventually_notMem (hφ : IsFlat a b φ) {Tα Tβ : Set (SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk Tα Tβ x y u) (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {c : S}
    (hc : c ∈ crossings a b) (hcy : c ∉ points y) :
    ∃ T : ℝ, ∀ ζ ∈ strandSet u φ (φ c) q₀, ζ.im < T := by
  have hcb : closedBall (φ c) (3 / 4) ⊆ φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans (hφ.closedBall_subset c hc)
  have hK := isClosed_setOf_cons (d := d)
    ((isCompact_closedBall (φ c) (3 / 4)).image_of_continuousOn
      (φ.continuousOn_symm.mono hcb)).isClosed (isClosed_univ (X := S))
  obtain ⟨T, hT⟩ := StripDisc.exists_mapsTo_halfStrip_top hu (hK.isOpen_compl.mem_nhds (x := y) (by
    rintro ⟨_, t, h, ⟨z, hz, rfl⟩, -⟩
    have hmem : φ.symm z ∈ points y := h ▸ Multiset.mem_cons_self _ _
    have hcr := mem_crossings_of_mem_points hy hmem
    have hne : φ.symm z ≠ c := fun h => hcy (h ▸ hmem)
    have hd : Disjoint (closedBall (φ (φ.symm z)) 1) (closedBall (φ c) 1) :=
      hφ.disjoint hcr hc hne
    rw [φ.right_inv (hcb hz)] at hd
    exact disjoint_left.1 hd (mem_closedBall_self zero_le_one)
      (closedBall_subset_closedBall (by norm_num) hz)))
  refine ⟨T, fun ζ hζ => not_le.1 fun hle => ?_⟩
  obtain ⟨p, t, h, hp, hpc, ht⟩ := hζ.1
  exact hT (x := toStrip ζ) ⟨(toStrip_mem ζ).1, hle⟩
    ⟨p, t, h, ⟨φ p, mem_closedBall_iff_norm.2 hpc.le, φ.left_inv hp⟩, fun _ _ => mem_univ _⟩

variable [Nonempty S]

/-- The coordinate of the strand is continuous. -/
theorem continuousOn_strandCoordinate (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c 1 ⊆ φ.target) :
    ContinuousOn (strandCoordinate u φ c) (strandSet u φ c q₀) :=
  (onePoint_props (d := d) hφ (r := 7 / 8)
    ((closedBall_subset_closedBall (by norm_num)).trans hc)).2.1.continuousOn.comp
    ((StripDisc.continuousOn_stripForm u).comp continuous_toStrip.continuousOn fun ζ _ =>
      toStrip_mem ζ) fun _ hζ => lonePoint_subset_onePoint hζ.1

/-- The coordinate of the strand is holomorphic inside. -/
theorem differentiableOn_strandCoordinate (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c 1 ⊆ φ.target)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u) :
    DifferentiableOn ℂ (strandCoordinate u φ c) (strandSet u φ c q₀ ∩ verticalStrip 0 1) := by
  intro ζ hζ
  have h8 := onePoint_props (d := d) hφ (r := 7 / 8)
    ((closedBall_subset_closedBall (by norm_num)).trans hc)
  have hst : ∀ ζ ∈ verticalStrip 0 1, toStrip ζ = (ζ.re, ζ.im) := fun ζ hζ => by
    rw [toStrip, min_eq_right hζ.2.le, max_eq_right hζ.1.le]
  have h1 := lonePoint_subset_onePoint hζ.1.1
  rw [hst ζ hζ.2] at h1
  have h2 := ContMDiffAt.comp (g := coordinate φ c (7 / 8)) ζ
    (h8.2.1.contMDiffAt (h8.1.mem_nhds h1)) (contMDiffAt_stripForm hhol hζ.2)
  have h3 : DifferentiableAt ℂ
      (fun ζ : ℂ => coordinate φ c (7 / 8) (stripForm u (ζ.re, ζ.im))) ζ :=
    h2.contDiffAt.differentiableAt (by simp)
  refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
  have ho : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  filter_upwards [ho.mem_nhds hζ.2] with ζ' hζ'
  rw [strandCoordinate, hst ζ' hζ']

/-- The coordinate of a strand that is not constant is not zero on an open set. -/
theorem exists_strandCoordinate_ne_zero
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u) {c : S}
    (hc : c ∈ φ.source) (hmove : ∃ q ∈ strip, c ∉ points (stripForm u q)) {N : Set ℂ}
    (hN : IsOpen N) (hNO : N ⊆ strandSet u φ (φ c) q₀) (hne : (N ∩ verticalStrip 0 1).Nonempty) :
    ∃ ζ ∈ N ∩ verticalStrip 0 1, strandCoordinate u φ (φ c) ζ ≠ 0 := by
  by_contra! h
  have ho : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  have hst : ∀ ζ ∈ verticalStrip 0 1, toStrip ζ = (ζ.re, ζ.im) := fun ζ hζ => by
    rw [toStrip, min_eq_right hζ.2.le, max_eq_right hζ.1.le]
  obtain ⟨ζ₀, hζ₀⟩ := hne
  have hall := forall_mem_points (p := c) ho ((convex_Ioo (0 : ℝ) 1).is_linear_preimage
    reCLM.isLinear).isPreconnected
    (fun ζ hζ => (contMDiffAt_stripForm hhol hζ).mdifferentiableAt (by simp)) hζ₀.2
    (Eventually.frequently (Filter.Eventually.filter_mono nhdsWithin_le_nhds (by
      filter_upwards [(hN.inter ho).mem_nhds hζ₀] with ζ hζ
      obtain ⟨p, t, hpt, hp, hpc, ht⟩ := (hNO hζ.1).1
      have h1 := h ζ hζ
      rw [strandCoordinate, coordinate_eq_of_lonePoint hpt hp hpc ht, sub_eq_zero] at h1
      rw [← hst ζ hζ.2, hpt, ← φ.injOn hp hc h1]
      exact Multiset.mem_cons_self _ _)))
  obtain ⟨q, hq, hqc⟩ := hmove
  have hcl : q ∈ closure openStrip := by
    rw [openStrip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact hq
  have h1 := ((StripDisc.continuousOn_stripForm u q hq).mono (fun q hq =>
    ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩ : openStrip ⊆ strip)).mem_closure_image hcl
  refine hqc (closure_minimal (t := {s | c ∈ points s}) ?_ (isClosed_setOf_mem_points c) h1)
  rintro _ ⟨q', hq', rfl⟩
  have h2 := hall (planePoint q') (by simpa [verticalStrip] using hq'.1)
  simpa using h2

/-- Near an end at a tuple with the coordinate zero the coordinate of the strand is small. -/
theorem exists_norm_strandCoordinate_lt (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c 1 ⊆ φ.target) {Tα Tβ : Set (SymmetricProductSpace S d)}
    {x y : SymmetricProductSpace S d} (hu : IsWhitneyDisk Tα Tβ x y u) {δ : ℝ} (hδ : 0 < δ) :
    (x ∈ lonePoint φ c d ∧ coordinate φ c (7 / 8) x = 0 →
      ∃ T : ℝ, ∀ ζ : ℂ, ζ.im < T → ‖strandCoordinate u φ c ζ‖ < δ) ∧
      (y ∈ lonePoint φ c d ∧ coordinate φ c (7 / 8) y = 0 →
        ∃ T : ℝ, ∀ ζ : ℂ, T < ζ.im → ‖strandCoordinate u φ c ζ‖ < δ) := by
  have h8 := onePoint_props (d := d) hφ (r := 7 / 8)
    ((closedBall_subset_closedBall (by norm_num)).trans hc)
  have hmem : ∀ s : SymmetricProductSpace S d, s ∈ lonePoint φ c d ∧ coordinate φ c (7 / 8) s = 0 →
      {s | ‖coordinate φ c (7 / 8) s‖ < δ} ∈ 𝓝 s := fun s hs => by
    have h1 := (h8.2.1.continuousOn.continuousAt (h8.1.mem_nhds
      (lonePoint_subset_onePoint hs.1))).norm
    exact h1.eventually_lt_const (by simpa only [hs.2, norm_zero] using hδ)
  constructor
  · intro hx
    obtain ⟨T, hT⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu (hmem x hx)
    refine ⟨-T, fun ζ hζ => ?_⟩
    have h1 := hT (x := ((toStrip ζ).1, -ζ.im))
      ⟨(toStrip_mem ζ).1, by simp only [mem_Ici]; linarith⟩
    simp only [neg_neg] at h1
    exact h1
  · intro hy
    obtain ⟨T, hT⟩ := StripDisc.exists_mapsTo_halfStrip_top hu (hmem y hy)
    exact ⟨T, fun ζ hζ => hT (x := toStrip ζ) ⟨(toStrip_mem ζ).1, mem_Ici.2 hζ.le⟩⟩

end FloerAnalysis.GenericCurves
