/-
A topological simple closed curve of a closed surface is moved to a smooth one away from a closed
set.
-/
import Canon.Surface.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveStrip
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Skein.Curves

/-!
# Smoothing a simple closed curve relative to marked points

A simple closed curve of a closed smooth surface, given only by a topological embedding of the
circle, is the core of a strip. The branches of the strip are charts of a second smooth structure
near the curve, in which the curve is smooth. The identity from that structure to the given one is
made a local diffeomorphism along the curve by a motion supported in the strip, and the end of
the motion carries the curve to a smooth curve.

## Main results

* `Surface.exists_isotopy_image_eq_smooth`: on every closed smooth surface a curve that avoids a
  closed set is carried to a smooth curve by an isotopy that fixes the set.
* `Surface.exists_homotopicRel_image_eq_smooth`: the same with finitely many points and a
  homotopy relative to them.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface.CurveSmoothing

variable {M : Type*} [TopologicalSpace M]

/-- A space with chosen charts at its points, regarded as a charted space by them. -/
@[nolint unusedArguments]
def Recharted (c : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    (_hc : ∀ x, x ∈ (c x).source) : Type _ :=
  M

variable (c : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))) (hc : ∀ x, x ∈ (c x).source)

instance : TopologicalSpace (Recharted c hc) :=
  inferInstanceAs (TopologicalSpace M)

instance [T2Space M] : T2Space (Recharted c hc) :=
  inferInstanceAs (T2Space M)

instance [CompactSpace M] : CompactSpace (Recharted c hc) :=
  inferInstanceAs (CompactSpace M)

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Recharted c hc) where
  atlas := range c
  chartAt := c
  mem_chart_source := hc
  chart_mem_atlas x := mem_range_self x

/-- A point of the space as a point of the space with the chosen charts. -/
def Recharted.of (x : M) : Recharted c hc := x

/-- The identity from the space with the chosen charts to the space. -/
def Recharted.homeo : Recharted c hc ≃ₜ M :=
  Homeomorph.refl M

/-- The translation of the strip by `n` periods. -/
def shift (ε : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  ⟨z.re + n, ε ^ n * z.im⟩

/-- The translations of the strip are smooth. -/
theorem contDiff_shift (ε : ℝ) (n : ℤ) : ContDiff ℝ ∞ (shift ε n) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => z.re + n := Complex.reCLM.contDiff.add contDiff_const
  have h2 : ContDiff ℝ ∞ fun z : ℂ => ε ^ n * z.im := contDiff_const.mul Complex.imCLM.contDiff
  exact Complex.equivRealProdCLM.symm.contDiff.comp (h1.prodMk h2)

/-- The window of the strip about the parameter `q`. -/
def window (δ q : ℝ) : Set ℂ :=
  {z | |z.re - q| < 1 / 4 ∧ |z.im| < δ}

/-- The windows are open. -/
theorem isOpen_window (δ q : ℝ) : IsOpen (window δ q) :=
  (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

/-- The window about a parameter holds it. -/
theorem ofReal_mem_window {δ : ℝ} (hδ : 0 < δ) (q : ℝ) : (q : ℂ) ∈ window δ q := by
  simp [window, hδ]

section Strip

variable {θ : ℂ → M} {ε δ : ℝ}
  (hrel : ∀ z w : ℂ, |z.im| < δ → |w.im| < δ → θ z = θ w → ∃ n : ℤ, w = shift ε n z)

omit [TopologicalSpace M] in
include hrel in
/-- The strip is injective on each window. -/
theorem injOn_window (q : ℝ) : InjOn θ (window δ q) := by
  intro z hz w hw h
  obtain ⟨n, rfl⟩ := hrel z w hz.2 hw.2 h
  have hw1 : |z.re + n - q| < 1 / 4 := by simpa [window, shift] using hw.1
  have hn : n = 0 := by
    have h1 := abs_lt.1 hz.1
    have h2 := abs_lt.1 hw1
    have h3 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
    have h4 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 h3
    have := Int.cast_lt.1 h4
    omega
  subst hn
  apply Complex.ext <;> simp [shift]

include hrel in
/-- On the overlap of two windows the change of coordinates is one translation near each point. -/
theorem eventually_eq_shift {q' : ℝ} {e' : OpenPartialHomeomorph M ℂ} (hθ : Continuous θ)
    (htarget : e'.target = window δ q') (hinv : ∀ z, e'.symm z = θ z)
    {z : ℂ} (hz : |z.im| < δ) (hz' : θ z ∈ e'.source) :
    ∃ n : ℤ, ∀ᶠ w in 𝓝 z, e' (θ w) = shift ε n w := by
  have himg : ∀ w, θ w ∈ e'.source → |(e' (θ w)).im| < δ ∧ θ (e' (θ w)) = θ w := fun w hw =>
    ⟨(htarget ▸ e'.map_source hw).2, by rw [← hinv, e'.left_inv hw]⟩
  obtain ⟨n, hn⟩ := hrel z (e' (θ z)) hz (himg z hz').1 (himg z hz').2.symm
  refine ⟨n, ?_⟩
  have hc : ContinuousAt (fun w => (e' (θ w)).re - w.re) z :=
    (Complex.continuous_re.continuousAt.comp ((e'.continuousAt hz').comp hθ.continuousAt)).sub
      Complex.continuous_re.continuousAt
  have hval : (e' (θ z)).re - z.re = n := by rw [hn]; simp [shift]
  have hnear : ∀ᶠ w in 𝓝 z, |(e' (θ w)).re - w.re - n| < 1 := by
    have := hc.preimage_mem_nhds (ball_mem_nhds _ one_pos)
    filter_upwards [this] with w hw
    rw [mem_preimage, mem_ball, Real.dist_eq, hval] at hw
    exact hw
  filter_upwards [hnear, hθ.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hz'),
    (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds
      (show z ∈ {w : ℂ | |w.im| < δ} from hz)] with w hw hws hwδ
  obtain ⟨m, hm⟩ := hrel w (e' (θ w)) hwδ (himg w hws).1 (himg w hws).2.symm
  have h1 : (e' (θ w)).re - w.re - n = ((m - n : ℤ) : ℝ) := by
    rw [hm]; simp [shift]
  rw [h1, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, abs_lt] at hw
  rwa [show n = m by omega]

include hrel in
/-- An injective piece of the strip is an open partial homeomorphism into the surface. -/
theorem exists_window_chart [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] (hθ : Continuous θ)
    (q : ℝ) : ∃ e : OpenPartialHomeomorph M ℂ, e.target = window δ q ∧
      e.source = θ '' window δ q ∧ ∀ z, e.symm z = θ z := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toHomeomorph
  have hopen : ∀ U ⊆ window δ q, IsOpen U → IsOpen (θ '' U) := by
    intro U hU hUo
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    let φ := (chartAt (EuclideanSpace ℝ (Fin 2)) (θ z)).trans L.toOpenPartialHomeomorph
    have hφz : θ z ∈ φ.source := by simp [φ]
    have hUφ : IsOpen (U ∩ θ ⁻¹' φ.source) := hUo.inter (φ.open_source.preimage hθ)
    have h := Canon.isOpen_image_of_continuousOn_injOn hUφ (f := φ ∘ θ)
      (φ.continuousOn.comp hθ.continuousOn fun w hw => hw.2)
      fun a ha b hb h => injOn_window hrel q (hU ha.1) (hU hb.1) (φ.injOn ha.2 hb.2 h)
    refine mem_of_superset ((φ.symm.isOpen_image_of_subset_source h ?_).mem_nhds
      ⟨φ (θ z), ⟨z, ⟨hz, hφz⟩, rfl⟩, φ.left_inv hφz⟩) ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact φ.map_source hw.2
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw.1, (φ.left_inv hw.2).symm⟩
  let e : PartialEquiv ℂ M := (injOn_window hrel q).toPartialEquiv θ (window δ q)
  refine ⟨(OpenPartialHomeomorph.ofContinuousOpenRestrict e hθ.continuousOn ?_
    (isOpen_window δ q)).symm, rfl, rfl, fun z => rfl⟩
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  convert hopen (window δ q ∩ V) inter_subset_left ((isOpen_window δ q).inter hV) using 1
  ext x
  constructor
  · rintro ⟨⟨w, hw⟩, hwV, rfl⟩
    exact ⟨w, ⟨hw, hwV⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hwV⟩, rfl⟩
    exact ⟨⟨w, hw⟩, hwV, rfl⟩

end Strip

end Surface.CurveSmoothing

namespace Surface

open CurveSmoothing

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- A simple closed curve of a closed surface that avoids a closed set is carried onto a smooth
simple closed curve by an isotopy of the surface that fixes every point of the set. -/
theorem exists_isotopy_image_eq_smooth {P : Set M} (hP : IsClosed P) {C : Set M}
    (hC : IsSimpleClosedCurve C) (hCP : Disjoint C P) :
    ∃ (c : Canon.SimpleClosedCurve (𝓡 2) M) (F : I → M ≃ₜ M),
      Continuous (fun p : I × M => F p.1 p.2) ∧ F 0 = Homeomorph.refl M ∧
        (∀ t, ∀ x ∈ P, F t x = x) ∧ F 1 '' C = c.range := by
  classical
  obtain ⟨η, hη, rfl⟩ := hC
  set γ : ℝ → M := fun t => η (Circle.exp (2 * Real.pi * t))
  have hγ : Continuous γ := hη.continuous.comp (by fun_prop)
  have hγr : range γ = range η := by
    refine (range_comp_subset_range (fun t => Circle.exp (2 * Real.pi * t)) η).antisymm ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    exact ⟨a / (2 * Real.pi),
      congrArg (fun u => η (Circle.exp u)) (mul_div_cancel₀ a (by positivity))⟩
  have hγp : Function.Periodic γ 1 := fun t => congrArg η
    ((congrArg Circle.exp (mul_add (2 * Real.pi) t 1)).trans (by simp [Circle.exp_two_pi]))
  have hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n := fun s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hη.injective h)
    refine ⟨-m, mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_⟩
    push_cast
    linarith
  have hplane : Canon.HasPlaneCharts M := fun x => by
    obtain ⟨Φ, hΦ⟩ := Canon.exists_complexChart x
    exact ⟨Φ.toOpenPartialHomeomorph, hΦ⟩
  obtain ⟨ε, hε, Θ, hΘ, hΘ0, hΘp, hΘi⟩ := Canon.exists_curveStrip hplane hγ hγp hγi
  set θ : ℂ → M := fun z => Θ (z.re, z.im)
  have hθ : Continuous θ := hΘ.comp (by fun_prop)
  have hθ0 : ∀ t : ℝ, θ t = γ t := fun t => by simp [θ, hΘ0]
  -- a width at which the strip avoids the points
  obtain ⟨δ, hδ, hδ1, hδP⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z : ℂ, |z.im| < δ → θ z ∉ P := by
    have hev : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, Θ (x, y) ∉ P := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
      refine ((hP.isOpen_compl.preimage
        (hΘ.comp continuous_swap)).mem_nhds (x := ((0 : ℝ), x)) ?_)
      simpa [hΘ0] using disjoint_left.1 hCP (hγr.subset (mem_range_self x))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hev
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun z hz => ?_⟩
    have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    have hε0 : ε ≠ 0 := fun h => by simp [h] at hεa
    have hper : ∀ (n : ℤ) x y, Θ (x + n, y) = Θ (x, ε ^ n * y) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        intro x y
        rw [show x + ((n : ℤ) + 1 : ℤ) = x + (n : ℤ) + 1 by push_cast; ring, hΘp, ih,
          zpow_add_one₀ hε0, mul_assoc]
      | pred n ih =>
        intro x y
        have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
        have := hΘp (x + ((-(n : ℤ) - 1 : ℤ) : ℝ)) (ε * y)
        rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + (-(n : ℤ) : ℤ) by push_cast; ring, ih,
          ← mul_assoc ε, hεε, one_mul] at this
        rw [← this, ← mul_assoc, zpow_sub_one₀ hε0, ← eq_inv_of_mul_eq_one_left hεε]
    have hdec : θ z = Θ (Int.fract z.re, ε ^ ⌊z.re⌋ * z.im) := by
      rw [← hper, Int.fract_add_floor]
    rw [hdec]
    refine hsub ?_ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    simpa [abs_mul, abs_zpow, hεa] using hz.trans_le (min_le_left _ _)
  have hrel : ∀ z w : ℂ, |z.im| < δ → |w.im| < δ → θ z = θ w → ∃ n : ℤ, w = shift ε n z := by
    intro z w hz hw h
    obtain ⟨n, hn⟩ := hΘi (z.re, z.im) (w.re, w.im) (hz.le.trans hδ1) (hw.le.trans hδ1) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
    refine ⟨n, Complex.ext ?_ ?_⟩
    · simpa [shift] using h1
    · simpa [shift] using h2
  choose e het hes hei using exists_window_chart hrel hθ
  set V : Set M := ⋃ q, (e q).source
  have hV : IsOpen V := isOpen_iUnion fun q => (e q).open_source
  have hCV : range η ⊆ V := by
    rw [← hγr]
    rintro _ ⟨t, rfl⟩
    exact mem_iUnion.2 ⟨t, (hes t).symm.subset ⟨t, ofReal_mem_window hδ t, hθ0 t⟩⟩
  have hVP : Disjoint V P := by
    refine disjoint_left.2 fun x hx hxP => ?_
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    obtain ⟨z, hz, rfl⟩ := (hes q).subset hq
    exact hδP z hz.2 hxP
  -- the second smooth structure
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let ch : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)) := fun x =>
    if h : ∃ q, x ∈ (e q).source then
      (e h.choose).trans L.toHomeomorph.toOpenPartialHomeomorph
    else chartAt _ x
  have hch : ∀ x, x ∈ (ch x).source := fun x => by
    simp only [ch]
    split_ifs with h
    · simpa using h.choose_spec
    · exact mem_chart_source _ x
  have hchV : ∀ x ∈ V, ∃ q, x ∈ (e q).source ∧
      (∀ y, extChartAt (𝓡 2) (Recharted.of ch hch x) y = L (e q y)) ∧
      ∀ v, (extChartAt (𝓡 2) (Recharted.of ch hch x)).symm v = θ (L.symm v) := fun x hx => by
    have h : ∃ q, x ∈ (e q).source := mem_iUnion.1 hx
    have hchx : chartAt (EuclideanSpace ℝ (Fin 2)) (Recharted.of ch hch x) =
        (e h.choose).trans L.toHomeomorph.toOpenPartialHomeomorph := by
      show ch x = _
      exact dif_pos h
    refine ⟨h.choose, h.choose_spec, fun y => ?_, fun v => ?_⟩
    · show chartAt (EuclideanSpace ℝ (Fin 2)) (Recharted.of ch hch x) y = _
      rw [hchx]; rfl
    · show (chartAt (EuclideanSpace ℝ (Fin 2)) (Recharted.of ch hch x)).symm v = _
      rw [hchx]
      exact hei _ _
  have hbr : ∀ q, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞
      (fun z => (Recharted.of ch hch (θ z))) (window δ q) := by
    intro q z hz
    obtain ⟨q', hq', hfwd, -⟩ :=
      hchV (θ z) (mem_iUnion.2 ⟨q, (hes q).symm.subset ⟨z, hz, rfl⟩⟩)
    obtain ⟨n, hn⟩ := eventually_eq_shift hrel hθ (het q') (hei q') hz.2 hq'
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff]
    refine ⟨hθ.continuousAt, ?_⟩
    refine ((L.contDiff.comp (contDiff_shift ε n)).contDiffAt.congr_of_eventuallyEq
      ?_).contDiffWithinAt
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    filter_upwards [hn] with w hw
    exact (hfwd (θ w)).trans (congrArg L hw)
  have hfw : ∀ q, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun x : Recharted ch hch => e q x) (e q).source := by
    intro q x hx
    obtain ⟨q', hq', hfwd, hback⟩ := hchV x (mem_iUnion.2 ⟨q, hx⟩)
    have hz : |(e q' x).im| < δ := (het q' ▸ (e q').map_source hq').2
    have hxz : θ (e q' x) = x := by rw [← hei q', (e q').left_inv hq']
    obtain ⟨n, hn⟩ := eventually_eq_shift hrel hθ (het q) (hei q) hz
      (by rw [hxz]; exact hx)
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff]
    refine ⟨(e q).continuousAt hx, ?_⟩
    refine (((contDiff_shift ε n).comp L.symm.contDiff).contDiffAt.congr_of_eventuallyEq
      ?_).contDiffWithinAt
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe]
    rw [show extChartAt (𝓡 2) x x = L (e q' x) from hfwd x]
    have : Tendsto L.symm (𝓝 (L (e q' x))) (𝓝 (e q' x)) := by
      simpa using L.symm.continuous.tendsto (L (e q' x))
    filter_upwards [this.eventually hn] with v hv
    show e q ((extChartAt (𝓡 2) (Recharted.of ch hch x)).symm v) = shift ε n (L.symm v)
    exact (congrArg (e q) (hback v)).trans hv
  let pd : ℝ → PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) (Recharted ch hch) ℂ ∞ := fun q =>
    { toPartialEquiv := (e q).toPartialEquiv
      open_source := (e q).open_source
      open_target := (e q).open_target
      contMDiffOn_toFun := hfw q
      contMDiffOn_invFun := ((het q).symm ▸ hbr q).congr fun z _ => hei q z }
  -- the motion that makes the identity smooth along the curve
  obtain ⟨T, hT, hTb, hT0, hTV, hTd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡 2)
    (Recharted.homeo ch hch) (K := ∅) (C := range η) (U := V) isClosed_empty
    (fun x hx => (notMem_empty x hx).elim) (isCompact_range hη.continuous)
    (fun x hx => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 (hCV hx)
      exact ⟨pd q, hq, fun y hy => mem_iUnion.2 ⟨q, hy⟩⟩)
    fun x _ => Canon.exists_complexChart _
  have hT' : Continuous fun p : I × M =>
      Recharted.homeo ch hch (T p.1 (Recharted.of ch hch p.2)) := hT
  let F : I → M ≃ₜ M := fun u => (show Continuous (Equiv.ofBijective
      (fun x : M => Recharted.homeo ch hch (T u (Recharted.of ch hch x))) (hTb u)) from
    hT'.comp (Continuous.prodMk_right u)).homeoOfEquivCompactToT2
  let k : M ≃ₜ M := F 1
  have hkd : ∀ t, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
      (fun x : Recharted ch hch => Recharted.homeo ch hch (T 1 x)) (γ t) := fun t =>
    hTd (γ t) (.inr (hγr.subset (mem_range_self t)))
  have hsm : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun s => Recharted.of ch hch (γ s)) t := by
    intro t
    have h1 := (hbr t).contMDiffAt ((isOpen_window δ t).mem_nhds (ofReal_mem_window hδ t))
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun s : ℝ => (s : ℂ)) t :=
      Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt
    exact (h1.comp t h2).congr_of_eventuallyEq (Eventually.of_forall fun s => (hθ0 s).symm)
  have hcsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => k (γ t) := fun t =>
    (hkd t).contMDiffAt.comp t (hsm t)
  refine ⟨{
    toFun := fun t => k (γ t)
    contMDiff_toFun := hcsm
    periodic := fun t => congrArg k (hγp t)
    injective_mod := fun s t h => hγi s t (k.injective h)
    immersion := fun t ht => ?_ }, F, hT', Homeomorph.ext hT0, fun u x hx => hTV u x fun h =>
      disjoint_left.1 hVP h hx, ?_⟩
  · -- the velocity does not vanish
    obtain ⟨Φ, hΦt, hΦ⟩ := hkd t
    have hkt : k (γ t) ∈ Φ.target := by
      show (fun x : Recharted ch hch => Recharted.homeo ch hch (T 1 x)) (γ t) ∈ Φ.target
      rw [hΦ hΦt]
      exact Φ.map_source hΦt
    have hmem : Φ.symm (k (γ t)) = γ t := by
      show Φ.symm ((fun x : Recharted ch hch => Recharted.homeo ch hch (T 1 x)) (γ t)) = γ t
      rw [hΦ hΦt]
      exact Φ.left_inv hΦt
    have htsrc : γ t ∈ (pd t).source :=
      (hes t).symm.subset ⟨t, ofReal_mem_window hδ t, hθ0 t⟩
    have hG : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun y => pd t (Φ.symm y)) (k (γ t)) := by
      refine MDifferentiableAt.comp _ ?_ ((Φ.symm.contMDiffOn.contMDiffAt
        (Φ.open_target.mem_nhds hkt)).mdifferentiableAt (by simp))
      rw [hmem]
      exact ((pd t).contMDiffOn.contMDiffAt
        ((pd t).open_source.mem_nhds htsrc)).mdifferentiableAt (by simp)
    have heq : (fun y => pd t (Φ.symm y)) ∘ (fun s => k (γ s)) =ᶠ[𝓝 t] fun s : ℝ => (s : ℂ) := by
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦt),
        Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
          ((isOpen_window δ t).mem_nhds (ofReal_mem_window hδ t))] with s hs hsw
      show pd t (Φ.symm ((fun x : Recharted ch hch => Recharted.homeo ch hch (T 1 x)) (γ s))) = s
      rw [hΦ hs]
      refine (congrArg (pd t) (Φ.left_inv hs)).trans ?_
      show e t (γ s) = s
      rw [← hθ0, ← hei t]
      exact (e t).right_inv ((het t).symm ▸ hsw)
    have h := mfderiv_comp t hG ((hcsm t).mdifferentiableAt (by simp))
    rw [heq.mfderiv_eq] at h
    have h1 := DFunLike.congr_fun h (1 : ℝ)
    rw [mfderiv_eq_fderiv,
      show fderiv ℝ (fun s : ℝ => (s : ℂ)) t = Complex.ofRealCLM from Complex.ofRealCLM.fderiv]
      at h1
    change (Complex.ofRealCLM 1 : ℂ) =
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) _ _ (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => k (γ s)) t (1 : ℝ)) at h1
    rw [ht, map_zero] at h1
    exact one_ne_zero (Complex.ofReal_eq_zero.1 h1)
  · rw [← hγr, ← range_comp]
    rfl

/-- A simple closed curve of a closed surface that avoids finitely many points is carried onto a
smooth simple closed curve by a homeomorphism homotopic to the identity relative to the points. -/
theorem exists_homotopicRel_image_eq_smooth {P : Set M} (hP : P.Finite) {C : Set M}
    (hC : IsSimpleClosedCurve C) (hCP : Disjoint C P) :
    ∃ (c : Canon.SimpleClosedCurve (𝓡 2) M) (k : M ≃ₜ M),
      (k : C(M, M)).HomotopicRel (ContinuousMap.id _) P ∧ k '' C = c.range := by
  obtain ⟨c, F, hF, h0, hfix, h1⟩ := exists_isotopy_image_eq_smooth hP.isClosed hC hCP
  refine ⟨c, F 1, ⟨?_⟩, h1⟩
  let H : (ContinuousMap.id M).Homotopy (F 1 : C(M, M)) :=
    { toFun := fun p => F p.1 p.2
      continuous_toFun := hF
      map_zero_left := fun x => DFunLike.congr_fun h0 x
      map_one_left := fun x => rfl }
  exact { toHomotopy := H.symm, prop' := fun s x hx => (hfix _ x hx).trans (hfix 1 x hx).symm }

end Surface
