/-
Fields patched from decaying families, cut off in a chart.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelFredholm

/-!
# Patched fields in a chart

At an end of the strip a chart of a cover either runs up to a puncture of the source, and there
its plateau is one and the others vanish, or it stays away.  So the field patched from a smooth
family that decays with its derivatives, cut off by a function that is one on the plateau, is
smooth on the strip and decays there with its derivative.

## Main definitions

* `BorderedFloer.Strips.IsSmoothDecaying`: smooth fields decaying at both ends.
* `BorderedFloer.Strips.SourceCover.cutPatch`: the patched field, cut off in a chart.

## Main results

* `BorderedFloer.Strips.SourceCover.exists_end`: a chart at an end of the strip.
* `BorderedFloer.Strips.SourceCover.isSmoothDecaying_cutPatch`: the cut-off patched field.
* `BorderedFloer.Strips.SourceCover.isSmoothDecaying_reading`: the readings of a family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- A smooth field on the strip that tends to zero with its derivative at both ends. -/
structure IsSmoothDecaying {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F) :
    Prop where
  /-- It is smooth up to the edges. -/
  smooth : ContDiffOn ℝ ∞ f strip
  /-- It decays with its derivative. -/
  decay : ∀ ε > (0 : ℝ), ∃ T, ∀ x ∈ strip, T ≤ |x.2| →
    ‖f x‖ ≤ ε ∧ ‖fderivWithin ℝ f strip x‖ ≤ ε

/-- Along a filter that leaves every bounded set of times it tends to zero with its derivative. -/
theorem IsSmoothDecaying.tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (h : IsSmoothDecaying f) {L : Filter ℝ}
    (hL : Tendsto (fun t : ℝ => |t|) L atTop) (s : ℝ) :
    Tendsto f (𝓝[Icc (0 : ℝ) 1] s ×ˢ L) (𝓝 0) ∧
      Tendsto (fderivWithin ℝ f strip) (𝓝[Icc (0 : ℝ) 1] s ×ˢ L) (𝓝 0) := by
  have key : ∀ ε > (0 : ℝ), ∀ᶠ x : ℝ × ℝ in 𝓝[Icc (0 : ℝ) 1] s ×ˢ L,
      ‖f x‖ < ε ∧ ‖fderivWithin ℝ f strip x‖ < ε := fun ε hε => by
    obtain ⟨T, hT⟩ := h.decay (ε / 2) (half_pos hε)
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1))
      (hL (Ici_mem_atTop T))] with x hx
    obtain ⟨h1, h2⟩ := hT x ⟨hx.1, trivial⟩ hx.2
    exact ⟨h1.trans_lt (half_lt_self hε), h2.trans_lt (half_lt_self hε)⟩
  constructor <;> refine Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun x hx => ?_
  · simpa [dist_zero_right] using hx.1
  · rw [dist_zero_right]; exact hx.2

/-- A field equal on the strip to a smooth decaying one is one. -/
theorem IsSmoothDecaying.congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × ℝ → F} (h : IsSmoothDecaying f) (he : EqOn g f strip) : IsSmoothDecaying g :=
  ⟨h.smooth.congr he, fun ε hε => (h.decay ε hε).imp fun _ hT x hx hxT => by
    rw [he hx, fderivWithin_congr he (he hx)]
    exact hT x hx hxT⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ}

namespace SourceCover

variable (C : SourceCover H u v Pm Pp E r)

/-- **A chart at an end**: far out on the side `ε` either its plateau is one at the points over the
strip and the other plateaus vanish, or the strip leaves its region. -/
theorem exists_end [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp) (i : Fin C.size) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ R : ℝ, (∀ x ∈ strip, R < ε * x.2 → toC x ∈ (C.chart i).target ∧
        C.plateau i ((C.chart i).invFun (toC x)) = 1 ∧
          ∀ j, j ≠ i → C.plateau j ((C.chart i).invFun (toC x)) = 0) ∨
      ∀ x ∈ strip, R < ε * x.2 → toC x ∉ (C.chart i).region := by
  have him : ∀ x : ℝ × ℝ, (toC x).im = x.2 := fun x => by
    simp [Complex.equivRealProdCLM_symm_apply]
  have hmem : ∀ x ∈ strip, toC x ∈ closedStrip := fun x hx => by
    simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1
  by_cases hd : Disjoint (C.nbhd i) (Pm ∪ Pp)
  · obtain ⟨R, hR⟩ := (C.region_bounded i hd).subset_closedBall 0
    refine ⟨|R|, .inr fun x _ h hr => ?_⟩
    have h' := (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 (hR hr))
    rw [him] at h'
    rcases hε with rfl | rfl <;> linarith [le_abs_self R, le_abs_self x.2, neg_abs_le x.2]
  obtain ⟨p, hpi, hp⟩ := not_disjoint_iff.1 hd
  have hN : {q | C.plateau i q = 1 ∧ ∀ j, j ≠ i → C.plateau j q = 0} ∈ 𝓝 p := by
    refine (C.isWeight_plateau.one p (.inl hp) i hpi).and (eventually_all.2 fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · exact Eventually.of_forall fun q h => absurd rfl h
    · filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds fun h =>
        hj (C.puncture_unique p (.inl hp) j i (C.plateau_subset j h) hpi)] with q hq _
      exact image_eq_zero_of_notMem_tsupport hq
  have hcv := C.coord_eq i ⟨p, hpi, hv.subset_boundary hp⟩
  have hnb := C.insert_source_mem_nhds hp hpi
  rcases hp with hm | hp
  · obtain ⟨R₀, hR₀⟩ := C.region_bot i ⟨p, hpi, hm⟩
    obtain ⟨R₁, hR₁⟩ := exists_high_bot hv hm (C.chart i) hnb hcv hN
    rcases hε with rfl | rfl
    · refine ⟨R₀, .inr fun x _ h hr => ?_⟩
      rw [hR₀] at hr
      rw [mem_ofPred_eq, him] at hr
      linarith
    · refine ⟨-R₁, .inl fun x hx h => ?_⟩
      obtain ⟨h1, h2⟩ := hR₁ (toC x) (hmem x hx) (by rw [him]; linarith)
      exact ⟨h1, h2⟩
  · obtain ⟨R₀, hR₀⟩ := C.region_top i ⟨p, hpi, hp⟩
    obtain ⟨R₁, hR₁⟩ := exists_high_top hv hp (C.chart i) hnb hcv hN
    rcases hε with rfl | rfl
    · refine ⟨R₁, .inl fun x hx h => ?_⟩
      obtain ⟨h1, h2⟩ := hR₁ (toC x) (hmem x hx) (by rw [him]; linarith)
      exact ⟨h1, h2⟩
    · refine ⟨-R₀, .inr fun x _ h hr => ?_⟩
      rw [hR₀] at hr
      rw [mem_ofPred_eq, him] at hr
      linarith

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {L : Fin C.size → Fin C.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}

/-- The patched field read in a chart and cut off by `χ`. -/
def cutPatch (L : Fin C.size → Fin C.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
    (η : Fin C.size → TR.StripSections 1 p) (i : Fin C.size) (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    Fin 1 → ℂ :=
  χ x • chartField (C.chart i) (C.patch L η i) x

/-- Patched from smooth values, the field is smooth in the source of a chart. -/
theorem contMDiffOn_patch [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp) (hL : C.IsFrame L)
    {η : Fin C.size → TR.StripSections 1 p} (hη : ∀ j, ContDiffOn ℝ ∞ (CR.rep (η j)) strip)
    (i : Fin C.size) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ (C.patch L η i) (C.chart i).source := by
  have hterm : ∀ j, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ (fun q => C.plateau j q •
      L i j q (CR.rep (η j) (Complex.equivRealProdCLM ((C.chart j).toFun q))))
      (C.chart i).source := fun j q hq => by
    by_cases hj : q ∈ tsupport (C.plateau j)
    · have hqj := C.mem_source hq (C.plateau_subset j hj)
      have hO : (C.chart i).source ∩ (C.chart j).source ∈ 𝓝 q :=
        ((C.chart i).open_source.inter (C.chart j).open_source).mem_nhds ⟨hq, hqj⟩
      have hval : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞
          (fun q => CR.rep (η j) (Complex.equivRealProdCLM ((C.chart j).toFun q)))
          (C.chart j).source :=
        (hη j).contMDiffOn.comp (Complex.equivRealProdCLM.contDiff.contMDiff.comp_contMDiffOn
          (contMDiffOn_stripChart hv (C.chart j) (C.disjoint_source j))) fun q hq => by
            simpa [strip, closedStrip] using ((C.chart j).mem_region hq).2
      have hLij : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) ∞ (L i j) q := by
        rcases eq_or_ne i j with rfl | hij
        · exact contMDiffAt_const.congr_of_eventuallyEq
            (eventually_of_mem ((C.chart i).open_source.mem_nhds hq) fun q hq => hL.self i q hq)
        · exact ((hL.smooth i j).mono fun q hq =>
            ⟨hq, C.notMem_east hij (C.mem_nbhd hq.1) (C.mem_nbhd hq.2)⟩).contMDiffAt hO
      exact (((C.plateau j).contMDiff q).smul (hLij.clm_apply
        ((hval.mono inter_subset_right).contMDiffAt hO))).contMDiffWithinAt
    · exact (contMDiffAt_const (c := (0 : Fin 1 → ℂ))).congr_of_eventuallyEq
        (eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hj) fun q hq => by
          simp [image_eq_zero_of_notMem_tsupport hq]) |>.contMDiffWithinAt
  exact (contMDiffOn_finsetSum fun j (_ : j ∈ Finset.univ) => hterm j).congr fun q _ => rfl

/-- **The cut-off patched field.**  For a cut-off that vanishes near the points of the strip out
of the region and is one where the plateau is, it is smooth on the strip and decays with its
derivative. -/
theorem isSmoothDecaying_cutPatch [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp)
    (hL : C.IsFrame L) {η : Fin C.size → TR.StripSections 1 p}
    (hη : ∀ j, IsSmoothDecaying (CR.rep (η j))) (i : Fin C.size) {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiffOn ℝ ∞ χ strip)
    (h0 : ∀ x ∈ strip, toC x ∉ (C.chart i).region → χ =ᶠ[𝓝[strip] x] 0)
    (h1 : ∀ x ∈ strip, toC x ∈ (C.chart i).target →
      C.plateau i ((C.chart i).invFun (toC x)) = 1 → χ x = 1) :
    IsSmoothDecaying (C.cutPatch L η i χ) := by
  set c := C.chart i
  have hval := C.contMDiffOn_patch hv hL (fun j => (hη j).smooth) i
  have hmem : ∀ y ∈ strip, toC y ∈ c.region → toC y ∈ c.target := fun y hy hr =>
    c.target_eq.symm.subset ⟨hr, by
      simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hy.1⟩
  have hsm : ContDiffOn ℝ ∞ (C.cutPatch L η i χ) strip := fun x hx => by
    by_cases hxr : toC x ∈ c.region
    · have hW : toC ⁻¹' c.region ∈ 𝓝 x :=
        (c.open_region.preimage Complex.equivRealProdCLM.symm.continuous).mem_nhds hxr
      have h2 := (hval.comp (contMDiffOn_stripChart_symm hv c (C.disjoint_source i))
        fun w hw => c.map_target' hw).comp
          Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn
          (s := strip ∩ toC ⁻¹' c.region) fun y hy => hmem y hy.1 hy.2
      refine ((((hχ x hx).mono inter_subset_left).smul
        (contMDiffWithinAt_iff_contDiffWithinAt.1 (h2 x ⟨hx, hxr⟩))).congr
          (f₁ := C.cutPatch L η i χ) (fun y hy => ?_)
          ?_).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin strip hW)
      · rw [cutPatch, chartField_of_mem _ _ (hmem y hy.1 hy.2)]
        rfl
      · rw [cutPatch, chartField_of_mem _ _ (hmem x hx hxr)]
        rfl
    · exact (contDiffWithinAt_const (c := (0 : Fin 1 → ℂ))).congr_of_eventuallyEq
        ((h0 x hx hxr).mono fun y hy => by simp [cutPatch, hy])
        (by simp [cutPatch, (h0 x hx hxr).self_of_nhdsWithin hx])
  refine ⟨hsm, fun δ hδ => ?_⟩
  obtain ⟨T, hT⟩ := (hη i).decay δ hδ
  have key : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ R : ℝ, ∀ x ∈ strip, R < ε * x.2 → T ≤ |x.2| →
      ‖C.cutPatch L η i χ x‖ ≤ δ ∧
        ‖fderivWithin ℝ (C.cutPatch L η i χ) strip x‖ ≤ δ := fun ε hε => by
    obtain ⟨R, hR⟩ := C.exists_end hv i hε
    refine ⟨R, fun x hx hxR hxT => ?_⟩
    have hS : {y : ℝ × ℝ | R < ε * y.2} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hxR
    rcases hR with hR | hR
    · have he : ∀ y ∈ strip, R < ε * y.2 → C.cutPatch L η i χ y = CR.rep (η i) y :=
        fun y hy hyR => by
        obtain ⟨ht, hi1, hj0⟩ := hR y hy hyR
        rw [cutPatch, h1 y hy ht hi1, one_smul, chartField_of_mem _ _ ht, patch,
          Finset.sum_eq_single i (fun j _ hj => by rw [hj0 j hj, zero_smul])
            fun h => absurd (Finset.mem_univ i) h, hi1, one_smul,
          hL.self i _ (c.map_target' ht)]
        simp only [ContinuousLinearMap.id_apply]
        rw [c.right_inv' ht]
        simp
      have hev : C.cutPatch L η i χ =ᶠ[𝓝[strip] x] CR.rep (η i) :=
        eventually_of_mem (inter_mem_nhdsWithin strip hS) fun y hy => he y hy.1 hy.2
      rw [he x hx hxR, hev.fderivWithin_eq (he x hx hxR)]
      exact hT x hx hxT
    · have he : ∀ y ∈ strip, R < ε * y.2 → C.cutPatch L η i χ y = 0 := fun y hy hyR => by
        rw [cutPatch, chartField_of_notMem _ _ fun h => hR y hy hyR (c.target_eq.subset h).1,
          smul_zero]
      have hev : C.cutPatch L η i χ =ᶠ[𝓝[strip] x] fun _ => 0 :=
        eventually_of_mem (inter_mem_nhdsWithin strip hS) fun y hy => he y hy.1 hy.2
      rw [he x hx hxR, hev.fderivWithin_eq (he x hx hxR), fderivWithin_const_apply]
      simp [hδ.le]
  obtain ⟨R₁, hR₁⟩ := key 1 (.inl rfl)
  obtain ⟨R₂, hR₂⟩ := key (-1) (.inr rfl)
  refine ⟨max T (max |R₁| |R₂| + 1), fun x hx hxT => ?_⟩
  have hT' : T ≤ |x.2| := (le_max_left _ _).trans hxT
  have hR' : max |R₁| |R₂| + 1 ≤ |x.2| := (le_max_right _ _).trans hxT
  rcases le_total 0 x.2 with h | h
  · refine hR₁ x hx ?_ hT'
    rw [abs_of_nonneg h] at hR'
    linarith [le_abs_self R₁, le_max_left |R₁| |R₂|]
  · refine hR₂ x hx ?_ hT'
    rw [abs_of_nonpos h] at hR'
    linarith [le_abs_self R₂, le_max_right |R₁| |R₂|]

/-- **The readings.**  The reading of a family of smooth decaying values in a chart is smooth and
decaying. -/
theorem isSmoothDecaying_reading [BorderedRiemannSurface X] [CompactSpace X]
    (hv : IsStripMap v Pm Pp) (hL : C.IsFrame L) (hp : p ≠ ⊤)
    {η : Fin C.size → TR.StripSections 1 p} (hη : ∀ j, IsSmoothDecaying (CR.rep (η j)))
    (i : Fin C.size) : IsSmoothDecaying (CR.rep (combine (C.reading hv hL) p η i)) := by
  set c := C.chart i
  have hK := C.isClosed_image hv i (isClosed_tsupport (C.plateau i)) (C.plateau_subset i)
  have hχ : ContDiffOn ℝ ∞ (chartField c (C.plateau i)) strip :=
    contDiffOn_chartField hv c (C.disjoint_source i) hK
      (fun q hq => image_eq_zero_of_notMem_tsupport hq) (C.plateau i).contMDiff.contMDiffOn
  refine (C.isSmoothDecaying_cutPatch hv hL hη i hχ (fun x hx hr => ?_)
    fun x _ ht h => (chartField_of_mem _ _ ht).trans h).congr fun x hx => ?_
  · have hx0 : toC x ∉ c.toFun '' (tsupport (C.plateau i) ∩ c.source) := by
      rintro ⟨q, hq, he⟩
      exact hr (he ▸ (c.mem_region hq.2).1)
    filter_upwards [nhdsWithin_le_nhds ((hK.isOpen_compl.preimage
      Complex.equivRealProdCLM.symm.continuous).mem_nhds hx0)] with y hy
    by_cases hyt : toC y ∈ c.target
    · rw [chartField_of_mem _ _ hyt]
      exact image_eq_zero_of_notMem_tsupport fun h =>
        hy ⟨_, ⟨h, c.map_target' hyt⟩, c.right_inv' hyt⟩
    · exact chartField_of_notMem _ _ hyt
  · by_cases hxt : toC x ∈ c.target
    · have hq := c.map_target' hxt
      have hqx : Complex.equivRealProdCLM (c.toFun (c.invFun (toC x))) = x := by
        rw [c.right_inv' hxt]
        simp
      rw [cutPatch, ← hqx, C.rep_reading hv hL hp η i hq, chartField_coord _ _ hq,
        chartField_coord _ _ hq]
    · rw [cutPatch, chartField_of_notMem _ _ hxt, chartField_of_notMem _ _ hxt, zero_smul,
        rep_combine hp _ _ _ hx]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [C.transfer_mult hv hL C.isWeight_plateau C.isWeight_plateau i j hx,
        chartField_of_notMem _ _ hxt]
      rfl

end SourceCover

end BorderedFloer.Strips
