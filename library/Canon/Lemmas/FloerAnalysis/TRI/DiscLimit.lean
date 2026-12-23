/-
Limits of maps of the closed disc off finitely many points, put together from parts of it.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.PartLimit
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Limits on parts of the closed disc

A limit off finitely many points of maps read in the chart of the strip is one on the part of the
closed disc under the chart.  Limits off finitely many points on open parts of the disc agree
where the parts meet and so give one limit on their union, which may be composed with converging
maps of the disc and extended to finitely many further points where it has limits.

## Main definitions

* `FloerAnalysis.chartRegion`: the part of the disc under a part of the strip.

## Main results

* `FloerAnalysis.tendstoLocallyUniformlyOn_chartRegion`: from the strip to the disc.
* `FloerAnalysis.tendstoLocallyUniformlyOn_comp_moving`: composing with converging maps.
* `FloerAnalysis.exists_glued_limit`: putting limits together.
-/

open Complex Set Filter Metric Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The points of the closed disc off `±i` whose coordinates in the strip lie in `D`. -/
def chartRegion (D : Set (ℝ × ℝ)) : Set (closedBall (0 : ℂ) 1) :=
  {z | (z : ℂ) ∉ ({-I, I} : Set ℂ) ∧ ((stripInv z).re, (stripInv z).im) ∈ D}

/-- The coordinates in the strip are continuous off `±i`. -/
theorem continuousOn_stripInv_coord :
    ContinuousOn (fun z : closedBall (0 : ℂ) 1 => ((stripInv z).re, (stripInv z).im))
      {z | (z : ℂ) ∉ ({-I, I} : Set ℂ)} :=
  (continuous_re.prodMk continuous_im).comp_continuousOn
    (continuousOn_stripInv.comp continuous_subtype_val.continuousOn fun z hz => ⟨z.2, hz⟩)

/-- The part under an open part of the strip is open. -/
theorem isOpen_chartRegion {D : Set (ℝ × ℝ)} (hD : IsOpen D) : IsOpen (chartRegion D) := by
  have ho : IsOpen {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∉ ({-I, I} : Set ℂ)} :=
    (finite_singleton I |>.insert (-I)).isClosed.isOpen_compl.preimage continuous_subtype_val
  exact continuousOn_stripInv_coord.isOpen_inter_preimage ho hD

/-- The point of the disc with given coordinates in the closed strip. -/
theorem exists_chartRegion_point {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) :
    ∃ z ∈ chartRegion D, (z : ℂ) = discChart 1 (p.1 + p.2 * I) ∧
      ((stripInv z).re, (stripInv z).im) = p := by
  have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hp.2.1
  have e : ((stripInv (stripMap (p.1 + p.2 * I))).re, (stripInv (stripMap (p.1 + p.2 * I))).im) =
      p := by simp [stripInv_stripMap hre]
  refine ⟨⟨stripMap (p.1 + p.2 * I), StripDisc.stripMap_mem_closedBall hre⟩,
    ⟨?_, by simpa only [e] using hp.1⟩, by simp [discChart], e⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2), stripMap_ne_I hre⟩

/-- Coordinates of a point of the part. -/
theorem mem_of_mem_chartRegion {D : Set (ℝ × ℝ)} {z : closedBall (0 : ℂ) 1}
    (hz : z ∈ chartRegion D) :
    ((stripInv z).re, (stripInv z).im) ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ ∧
      stripMap (((stripInv z).re : ℂ) + (stripInv z).im * I) = z := by
  obtain ⟨hne, hD⟩ := hz
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  have hn := mem_closedBall_zero_iff.1 z.2
  exact ⟨⟨hD, re_stripInv_mem hn hne.1 hne.2, mem_univ _⟩, by
    rw [re_add_im, stripMap_stripInv_of_ne hn hne.1 hne.2]⟩

variable {X W : Type*} [TopologicalSpace X] [UniformSpace W] {e : X → W}

/-- In the chart of the strip a map of the disc is itself. -/
theorem cornerForm_one_stripInv (u : C(closedBall (0 : ℂ) 1, X)) {D : Set (ℝ × ℝ)}
    {z : closedBall (0 : ℂ) 1} (hz : z ∈ chartRegion D) :
    cornerForm 1 (diskExtension u) ((stripInv z).re, (stripInv z).im) = u z := by
  simp only [cornerForm, discChart, one_mul, (mem_of_mem_chartRegion hz).2,
    StripDisc.diskExtension_apply z.2, Subtype.coe_eta]

/-- **From the strip to the disc.**  A limit on `D` off `B` in the chart of the strip is one on
the part of the disc under `D` off the points with coordinates in `B`. -/
theorem tendstoLocallyUniformlyOn_chartRegion {ι : Type*} {F : Filter ι}
    {u : ι → C(closedBall (0 : ℂ) 1, X)} {w : ℝ × ℝ → X} {D B : Set (ℝ × ℝ)}
    (hlim : TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm 1 (diskExtension (u n))) (e ∘ w) F
      ((D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B)) :
    TendstoLocallyUniformlyOn (fun n z => e (u n z))
      (fun z => e (w ((stripInv z).re, (stripInv z).im))) F
      (chartRegion D \ (fun z : closedBall (0 : ℂ) 1 =>
        ((stripInv z).re, (stripInv z).im)) ⁻¹' B) := by
  have h := hlim.comp (t := chartRegion D \ (fun z : closedBall (0 : ℂ) 1 =>
      ((stripInv z).re, (stripInv z).im)) ⁻¹' B)
    (fun z : closedBall (0 : ℂ) 1 => ((stripInv z).re, (stripInv z).im))
    (fun z hz => ⟨(mem_of_mem_chartRegion hz.1).1, hz.2⟩)
    (continuousOn_stripInv_coord.mono fun z hz => hz.1.1)
  exact h.congr fun n z hz => by simp only [Function.comp_apply, cornerForm_one_stripInv _ hz.1]

/-- The points of the part with coordinates in a finite set are finitely many. -/
theorem finite_chartRegion_inter {D B : Set (ℝ × ℝ)} (hB : B.Finite) :
    (chartRegion D ∩ (fun z : closedBall (0 : ℂ) 1 =>
      ((stripInv z).re, (stripInv z).im)) ⁻¹' B).Finite := by
  refine Finite.of_finite_image ((hB.image fun p : ℝ × ℝ => stripMap (p.1 + p.2 * I)).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨z, ⟨hz, hzB⟩, rfl⟩
  exact ⟨_, hzB, (mem_of_mem_chartRegion hz).2⟩

/-- A solution on `D` gives a continuous map of the part of the disc. -/
theorem continuousOn_chartRegion {w : ℝ × ℝ → X} {D : Set (ℝ × ℝ)}
    (hw : ContinuousOn w (D ∩ Icc (0 : ℝ) 1 ×ˢ univ)) :
    ContinuousOn (fun z : closedBall (0 : ℂ) 1 => w ((stripInv z).re, (stripInv z).im))
      (chartRegion D) :=
  hw.comp (continuousOn_stripInv_coord.mono fun _ hz => hz.1)
    fun _ hz => (mem_of_mem_chartRegion hz).1

/-- An open part of the closed disc lies in the closure of itself without finitely many points. -/
theorem subset_closure_sdiff_finite {O F : Set (closedBall (0 : ℂ) 1)} (hO : IsOpen O)
    (hF : F.Finite) : O ⊆ closure (O \ F) := by
  intro z hz
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨t, ht, htsub⟩ := mem_nhds_subtype _ _ _ |>.1 (inter_mem hN (hO.mem_nhds hz))
  obtain ⟨V, hVt, hVo, hzV⟩ := _root_.mem_nhds_iff.1 ht
  have hzcl : (z : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact z.2
  have hne : (V ∩ ball (0 : ℂ) 1).Nonempty := _root_.mem_closure_iff.1 hzcl V hVo hzV
  have hd : Dense (((Subtype.val '' F) : Set ℂ))ᶜ := by
    rw [compl_eq_univ_sdiff]
    exact dense_univ.sdiff_finite (hF.image _)
  obtain ⟨p, ⟨hpV, hpb⟩, hpF⟩ := hd.inter_open_nonempty _ (hVo.inter isOpen_ball) hne
  obtain ⟨hpN, hpO⟩ := htsub (a := ⟨p, ball_subset_closedBall hpb⟩) (hVt hpV)
  exact ⟨_, hpN, hpO, fun h => hpF ⟨_, h, rfl⟩⟩

/-- Two limits of one sequence, continuous on an open part of the disc, agree there. -/
theorem eqOn_of_tendsto_disc [T2Space X] (he : IsInducing e) {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → C(closedBall (0 : ℂ) 1, X)} {g g' : closedBall (0 : ℂ) 1 → X}
    {O F : Set (closedBall (0 : ℂ) 1)} (hO : IsOpen O) (hF : F.Finite) (hg : ContinuousOn g O)
    (hg' : ContinuousOn g' O)
    (h : ∀ z ∈ O \ F, Tendsto (fun n => e (u n z)) l (𝓝 (e (g z))))
    (h' : ∀ z ∈ O \ F, Tendsto (fun n => e (u n z)) l (𝓝 (e (g' z)))) :
    EqOn g g' O := by
  have hto : ∀ {f : closedBall (0 : ℂ) 1 → X} {z}, Tendsto (fun n => e (u n z)) l (𝓝 (e (f z))) →
      Tendsto (fun n => u n z) l (𝓝 (f z)) := fun hf => (he.tendsto_nhds_iff).2 hf
  exact EqOn.of_subset_closure (fun z hz => tendsto_nhds_unique (hto (h z hz)) (hto (h' z hz)))
    hg hg' sdiff_subset (subset_closure_sdiff_finite hO hF)

/-- **Composing with converging maps.**  A limit on an open part, composed with maps of the disc
that converge, is a limit on the preimage of the part. -/
theorem tendstoLocallyUniformlyOn_comp_moving {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    {l : Filter ι} {f : ι → Y → W} {g : Y → W} {ψ : ι → C(closedBall (0 : ℂ) 1, Y)}
    {ψ₀ : C(closedBall (0 : ℂ) 1, Y)} (hψ : Tendsto ψ l (𝓝 ψ₀)) {O : Set Y} (hO : IsOpen O)
    (hg : ContinuousOn g O) (h : TendstoLocallyUniformlyOn f g l O) :
    TendstoLocallyUniformlyOn (fun n z => f n (ψ n z)) (fun z => g (ψ₀ z)) l (ψ₀ ⁻¹' O) := by
  intro V hV z hz
  obtain ⟨V', hV', hsym, hVV⟩ := comp_symm_mem_uniformity_sets hV
  obtain ⟨V'', hV'', hsym', hVV'⟩ := comp_symm_mem_uniformity_sets hV'
  obtain ⟨t, ht, hev⟩ := h V' hV' (ψ₀ z) hz
  rw [hO.nhdsWithin_eq hz] at ht
  -- a neighbourhood of the value on which the limit varies little
  have hcont : ∀ᶠ y in 𝓝 (ψ₀ z), (g (ψ₀ z), g y) ∈ V'' :=
    (hg.continuousAt (hO.mem_nhds hz)).tendsto.eventually (UniformSpace.ball_mem_nhds _ hV'')
  obtain ⟨U, hUsub, hUo, hzU⟩ := _root_.mem_nhds_iff.1 (inter_mem ht hcont)
  obtain ⟨K, hKn, hKU, hK⟩ :=
    local_compact_nhds ((hUo.preimage ψ₀.continuous).mem_nhds (x := z) hzU)
  refine ⟨K, mem_nhdsWithin_of_mem_nhds hKn, ?_⟩
  filter_upwards [hev, hψ.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo hK hUo).mem_nhds
    (fun y hy => hKU hy : MapsTo ψ₀ K U))] with n hn hn' y hy
  obtain ⟨hy₁, hy₂⟩ := hUsub (hKU hy)
  obtain ⟨hy₁', hy₂'⟩ := hUsub (hn' hy)
  exact hVV ⟨g (ψ n y), hVV' ⟨g (ψ₀ z), hsym'.symm _ _ hy₂, hy₂'⟩, hn _ hy₁'⟩

/-- **Putting limits together.**  Limits on open parts of the disc, each off finitely many points,
give one on their union off those points. -/
theorem exists_glued_limit [T2Space X] [Nonempty X] (he : IsInducing e) {κ : Type*} {ι : Type*}
    {l : Filter ι} [l.NeBot] {u : ι → C(closedBall (0 : ℂ) 1, X)}
    {O F : κ → Set (closedBall (0 : ℂ) 1)} (hO : ∀ k, IsOpen (O k)) (hF : ∀ k, (F k).Finite)
    {g : κ → closedBall (0 : ℂ) 1 → X} (hg : ∀ k, ContinuousOn (g k) (O k))
    (hlim : ∀ k, TendstoLocallyUniformlyOn (fun n z => e (u n z)) (fun z => e (g k z)) l
      (O k \ F k)) :
    ∃ G : closedBall (0 : ℂ) 1 → X, ContinuousOn G (⋃ k, O k) ∧ (∀ k, EqOn G (g k) (O k)) ∧
      TendstoLocallyUniformlyOn (fun n z => e (u n z)) (fun z => e (G z)) l
        ((⋃ k, O k) \ ⋃ k, F k) := by
  classical
  have hag : ∀ k k', EqOn (g k) (g k') (O k ∩ O k') := fun k k' => by
    refine eqOn_of_tendsto_disc (l := l) (u := u) he ((hO k).inter (hO k')) ((hF k).union (hF k'))
      ((hg k).mono inter_subset_left) ((hg k').mono inter_subset_right) (fun z hz => ?_)
      fun z hz => ?_
    · exact (hlim k).tendsto_at ⟨hz.1.1, fun h => hz.2 (Or.inl h)⟩
    · exact (hlim k').tendsto_at ⟨hz.1.2, fun h => hz.2 (Or.inr h)⟩
  let G : closedBall (0 : ℂ) 1 → X := fun z =>
    if h : ∃ k, z ∈ O k then g h.choose z else Classical.arbitrary X
  have hG : ∀ k, EqOn G (g k) (O k) := fun k z hz => by
    have h : ∃ k, z ∈ O k := ⟨k, hz⟩
    simp only [G, dif_pos h]
    exact hag _ _ ⟨h.choose_spec, hz⟩
  refine ⟨G, fun z hz => ?_, hG, fun V hV z hz => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    exact (((hg k).congr (hG k)).continuousAt ((hO k).mem_nhds hk)).continuousWithinAt
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hz.1
    have hkF : z ∈ O k \ F k := ⟨hk, fun h => hz.2 (mem_iUnion.2 ⟨k, h⟩)⟩
    have ho := (hO k).sdiff (hF k).isClosed
    obtain ⟨t, ht, hev⟩ := hlim k V hV z hkF
    rw [ho.nhdsWithin_eq hkF] at ht
    refine ⟨t ∩ O k, mem_nhdsWithin_of_mem_nhds (inter_mem ht ((hO k).mem_nhds hk)),
      hev.mono fun n hn y hy => ?_⟩
    show (e (G y), e (u n y)) ∈ V
    rw [hG k hy.2]
    exact hn y hy.1

/-- A map continuous off finitely many points, with limits there, extends. -/
theorem exists_continuousMap_extend {V : Set (closedBall (0 : ℂ) 1)} (hV : V.Finite)
    {g : closedBall (0 : ℂ) 1 → X} (hg : ContinuousOn g Vᶜ) {val : closedBall (0 : ℂ) 1 → X}
    (hlim : ∀ v ∈ V, Tendsto g (𝓝[≠] v) (𝓝 (val v))) :
    ∃ U : C(closedBall (0 : ℂ) 1, X), EqOn U g Vᶜ ∧ EqOn U val V := by
  classical
  refine ⟨⟨V.piecewise val g, continuous_iff_continuousAt.2 fun z => ?_⟩,
    fun z hz => piecewise_eq_of_notMem _ _ _ hz, fun z hz => piecewise_eq_of_mem _ _ _ hz⟩
  by_cases hz : z ∈ V
  · rw [ContinuousAt, piecewise_eq_of_mem _ _ _ hz]
    rw [← nhdsNE_sup_pure, tendsto_sup]
    refine ⟨(hlim z hz).congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((hV.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          (show z ∉ V \ {z} from fun h => h.2 rfl))] with y hy hy'
      exact (piecewise_eq_of_notMem _ _ _ fun h => hy' ⟨h, hy⟩).symm
    · refine (tendsto_pure_nhds _ z).mono_right (le_of_eq ?_)
      rw [piecewise_eq_of_mem _ _ _ hz]
  · exact (hg.continuousAt (hV.isClosed.isOpen_compl.mem_nhds hz)).congr
      (eventually_of_mem (hV.isClosed.isOpen_compl.mem_nhds hz)
        fun y hy => (piecewise_eq_of_notMem _ _ _ hy).symm)

end FloerAnalysis
