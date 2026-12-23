/-
From complex linear frames along the strip to given ones near its two edges.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ChangePaths
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.LimitPaths

/-!
# Frames of collars along a strip

Complex linear frames of open neighbourhoods of the two subsets are read in the frame of a
representative. Complex linear frames along the representative are joined to them near the edges, if
they are so on the edges by real maps: the path changes only a neighbourhood of the edges, and its
limits at the ends depend on the limits of the frames alone.

## Main definitions

* `FloerAnalysis.Orientation.frameAlong`: the frames along a representative.
* `FloerAnalysis.Orientation.collarEnd`: the limits of the path.

## Main results

* `FloerAnalysis.Orientation.exists_collarPath`: **the path to the frames of the collars**.
-/

open Set Filter HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-! ### Frames of open sets along a representative -/

section Rep

open scoped Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {r : StripRep d X}
  {φ : WhitneyClass Tα Tβ x y} {N : Set X} {K : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}

/-- Frames `K` of the points of the manifold, read in the frame of the representative. -/
def frameAlong (r : StripRep d X) (K : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (r.coframe p).comp ((K (r.map p)).restrictScalars ℝ)

/-- In a chart it is the given frame. -/
theorem frameInChart_mul_frameAlong (hr : r.IsOver φ) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip)
    (z : X) : r.frameInChart z p * frameAlong r K p =
      (chartDeriv z (r.map p)).comp ((K (r.map p)).restrictScalars ℝ) := by
  ext v : 1
  show chartDeriv z (r.map p) (r.frame p (r.coframe p (K (r.map p) v))) =
    chartDeriv z (r.map p) (K (r.map p) v)
  exact congrArg _ (DFunLike.congr_fun (hr.2.1 p hp).1 _)

/-- It is invertible and intertwines `i` with the structure in the frame. -/
theorem frameAlong_spec (hr : r.IsOver φ) (hb : ∀ q ∈ N, Function.Bijective (K q)) {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) (hN : r.map p ∈ N) :
    IsUnit (frameAlong r K p) ∧
      frameStructure r p * frameAlong r K p = frameAlong r K p * Gauge.mulI d := by
  obtain ⟨h1, h2⟩ := hr.2.1 _ hp
  refine ⟨?_, ?_⟩
  · have hu : IsUnit (r.coframe p) := ⟨⟨_, r.frame p, h2, h1⟩, rfl⟩
    exact hu.mul (ContinuousLinearMap.isUnit_iff_bijective.2 (hb _ hN))
  · ext v : 1
    show r.coframe p (Complex.I • r.frame p (r.coframe p (K (r.map p) v))) =
      r.coframe p (K (r.map p) (Complex.I • v))
    refine congrArg _ ?_
    rw [map_smul]
    exact congrArg _ (DFunLike.congr_fun h1 _)

/-- It is smooth where the representative is in the open set. -/
theorem contDiffWithinAt_frameAlong (hK : ExtendsLocallyAlong N K) (hN : IsOpen N) (hr : r.IsOver φ)
    {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) (hpN : r.map p ∈ N) :
    ContDiffWithinAt ℝ ∞ (frameAlong r K) HeegaardFloer.strip p := by
  set w := r.map p with hw
  obtain ⟨O, hO, hwO, hOs, f, hf, hfK⟩ := hK w hpN
  set ew := extChartAt 𝓘(ℝ, Fin d → ℂ) w with hew
  have hws : r.map p ∈ ew.source := mem_extChartAt_source _
  have himg : ew '' O ∈ 𝓝 (ew w) := by
    refine Filter.mem_of_superset (((chartAt (Fin d → ℂ) w).isOpen_image_of_subset_source hO
      (by rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]; exact hOs)).mem_nhds (mem_image_of_mem _ hwO))
      ?_
    simp [hew]
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 _ hp) hws
  have hi : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart w p) := hu ▸ contDiffAt_ringInverse ℝ u
  have hfd : ContDiffAt ℝ ∞ f (ew (r.map p)) := hf.contDiffAt himg
  have hmul := (hi.comp_contDiffWithinAt p (contDiffWithinAt_frameInChart hr hp hws).1).mul
    (hfd.comp_contDiffWithinAt p (contDiffWithinAt_chart_map hr hp hws))
  refine hmul.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [(continuousOn_map hr p hp).eventually_mem ((hO.inter hN).mem_nhds ⟨hwO, hpN⟩),
    self_mem_nhdsWithin] with q hq hqs
  have h := frameInChart_mul_frameAlong (K := K) hr hqs w
  rw [hfK _ ⟨hq.2, hq.1⟩] at h
  simp only [Function.comp_apply]
  rw [← h, ← mul_assoc, Ring.inverse_mul_cancel _ (frameInChart_inverse (hr.2.1 _ hqs) (hOs hq.1)),
    one_mul]

/-- At an end in the open set it tends to the frame of the point. -/
theorem endLimit_frameAlong (hK : ExtendsLocallyAlong N K) (hN : IsOpen N) (hr : r.IsOver φ)
    (hz : z ∈ N) {σ : ℤˣ} (he : r.HasEnd z σ) :
    EndLimit (fun p => r.frameInChart z p * frameAlong r K p)
      (fun _ => (K z).restrictScalars ℝ) σ := by
  obtain ⟨R, l, hR, -, hm, -, -⟩ := exists_rep_end hr he
  obtain ⟨O, hO, hzO, hOs, f, hf, hfK⟩ := hK z hz
  set ez := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  have himg : IsOpen (ez '' (O ∩ N)) := by
    have := (chartAt (Fin d → ℂ) z).isOpen_image_of_subset_source (hO.inter hN)
      (by rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]; exact inter_subset_left.trans hOs)
    simpa [ez] using this
  have hzm : ez z ∈ ez '' (O ∩ N) := mem_image_of_mem _ ⟨hzO, hz⟩
  have h1 : EndLimit (fun p : ℝ × ℝ => f (ez (r.map p))) (fun _ => f (ez z)) σ :=
    hm.comp (Φ := fun a : ℝ × (Fin d → ℂ) => f a.2) (V := univ ×ˢ (ez '' (O ∩ N)))
      (isOpen_univ.prod himg) (hf.comp contDiff_snd.contDiffOn fun a ha =>
        image_mono inter_subset_left ha.2.2) fun s _ => ⟨mem_univ _, hzm⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 himg (ez z) hzm
  obtain ⟨T, hT⟩ := hm.exists_norm_sub_le (half_pos hρ)
  have hKz : (K z).restrictScalars ℝ = f (ez z) := by
    rw [← hfK z ⟨hz, hzO⟩, chartDeriv_self]
    rfl
  rw [hKz]
  refine h1.congr (T₀ := max R T) fun p hp hpR => ?_
  rw [frameInChart_mul_frameAlong hr hp]
  have hsrc := hR p hp ((le_max_left _ _).trans hpR)
  obtain ⟨u, hu, hue⟩ := hball (mem_ball_iff_norm.2
    ((hT p hp ((le_max_right _ _).trans hpR)).trans_lt (half_lt_self hρ)))
  rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).injOn (hOs hu.1) hsrc hue] at hu
  exact hfK _ ⟨hu.2, hu.1⟩

/-- The identity on `[0, ℓ]`, continued to the constant `2 ℓ`. -/
def edgeStep (ℓ s : ℝ) : ℝ :=
  s + Real.smoothTransition (s / ℓ - 1) * (2 * ℓ - s)

theorem contDiff_edgeStep (ℓ : ℝ) : ContDiff ℝ ∞ (edgeStep ℓ) :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub
    contDiff_const)).mul (contDiff_const.sub contDiff_id))

theorem edgeStep_of_le {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : s ≤ ℓ) : edgeStep ℓ s = s := by
  rw [edgeStep, Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hℓ]; exact hs), zero_mul, add_zero]

theorem edgeStep_of_ge {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 2 * ℓ ≤ s) : edgeStep ℓ s = 2 * ℓ := by
  rw [edgeStep, Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hℓ]; linarith), one_mul, add_sub_cancel]

theorem edgeStep_le {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℝ) : edgeStep ℓ s ≤ 2 * ℓ := by
  rcases le_total (2 * ℓ) s with h | h
  · exact (edgeStep_of_ge hℓ h).le
  · have h1 := Real.smoothTransition.le_one (s / ℓ - 1)
    simp only [edgeStep]
    nlinarith

theorem edgeStep_mem {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 ≤ s) : edgeStep ℓ s ∈ Icc 0 (2 * ℓ) := by
  refine ⟨?_, edgeStep_le hℓ s⟩
  rcases le_total (2 * ℓ) s with h | h
  · rw [edgeStep_of_ge hℓ h]
    positivity
  · exact add_nonneg hs (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))

/-- A field in the frame of an open set, at places that are moved into it. -/
theorem movedFrame_spec (hr : r.IsOver φ) (hN : IsOpen N) (hK : ExtendsLocallyAlong N K)
    (hb : ∀ q ∈ N, Function.Bijective (K q)) {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiffOn ℝ ∞ G HeegaardFloer.strip)
    (hGu : ∀ p ∈ HeegaardFloer.strip, IsUnit (G p) ∧
      frameStructure r p * G p = G p * Gauge.mulI d) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hm : MapsTo χ (Icc 0 1) (Icc 0 1))
    (hχN : ∀ p ∈ HeegaardFloer.strip, r.map (χ p.1, p.2) ∈ N) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ring.inverse (frameAlong r K (χ p.1, p.2)) *
        G (χ p.1, p.2)) HeegaardFloer.strip ∧
      (∀ p ∈ HeegaardFloer.strip, IsUnit (Ring.inverse (frameAlong r K (χ p.1, p.2)) *
        G (χ p.1, p.2)) ∧ Commute (Ring.inverse (frameAlong r K (χ p.1, p.2)) *
        G (χ p.1, p.2)) (Gauge.mulI d)) ∧
      ∀ {z : X} {σ : ℤˣ} {g : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, z ∈ N → r.HasEnd z σ →
        EndLimit (fun p => r.frameInChart z p * G p) g σ →
        EndLimit (fun p : ℝ × ℝ => Ring.inverse (frameAlong r K (χ p.1, p.2)) * G (χ p.1, p.2))
          (fun s => Ring.inverse ((K z).restrictScalars ℝ) * g (χ s)) σ := by
  have hmaps : ∀ p ∈ HeegaardFloer.strip, (χ p.1, p.2) ∈ HeegaardFloer.strip := fun p hp =>
    ⟨hm hp.1, mem_univ _⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (χ p.1, p.2) :=
    (hχ.comp contDiff_fst).prodMk contDiff_snd
  have hu : ∀ p ∈ HeegaardFloer.strip, IsUnit (frameAlong r K (χ p.1, p.2)) := fun p hp =>
    (frameAlong_spec hr hb (hmaps p hp) (hχN p hp)).1
  refine ⟨(contDiffOn_inverse (fun p hp => ContDiffWithinAt.comp
      (f := fun p : ℝ × ℝ => (χ p.1, p.2)) p (contDiffWithinAt_frameAlong hK hN hr (hmaps p hp)
        (hχN p hp)) hs.contDiffWithinAt hmaps) hu).mul (hG.comp hs.contDiffOn hmaps),
    fun p hp => ⟨(hu p hp).ringInverse.mul (hGu _ (hmaps p hp)).1, ?_⟩, ?_⟩
  · obtain ⟨-, hI⟩ := hGu _ (hmaps p hp)
    obtain ⟨-, hI'⟩ := frameAlong_spec hr hb (hmaps p hp) (hχN p hp)
    refine ((hu p hp).mul_right_inj.1 ?_ : _ = _)
    rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ (hu p hp), one_mul, ← hI,
      ← mul_assoc, ← hI', mul_assoc, ← mul_assoc (frameAlong r K _),
      Ring.mul_inverse_cancel _ (hu p hp), one_mul]
  · intro z σ g hz he hg
    obtain ⟨R, -, hR, -⟩ := exists_rep_end hr he
    have hKu : IsUnit ((K z).restrictScalars ℝ) :=
      ContinuousLinearMap.isUnit_iff_bijective.2 (hb z hz)
    refine ((((endLimit_frameAlong hK hN hr hz he).comp_fst hχ.contDiffOn hm).inverse
      fun _ _ => hKu).mul (hg.comp_fst hχ.contDiffOn hm)).congr (T₀ := R) fun p hp hpR => ?_
    have hH := frameInChart_inverse (hr.2.1 _ (hmaps p hp)) (hR _ (hmaps p hp) hpR)
    have hHk := hH.mul (hu p hp)
    refine (hHk.mul_right_inj.1 ?_)
    rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hHk, one_mul,
      mul_assoc (r.frameInChart _ _), Ring.mul_inverse_cancel _ (hu p hp), mul_one]

variable {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The limit, at an end where complex linear frames have the limit `g`, of the path from them to
the frames `Kβ` and `Kα` of the collars. -/
def collarEnd (ℓ : ℝ) (g : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (Kβ Kα : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (vβ vα : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (σ s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  edgeEnd ℓ (fun s => Ring.inverse Kβ * g (edgeStep (2 * ℓ) s)) vβ σ s *
    edgeEnd ℓ (fun s => Ring.inverse Kα * g (1 - edgeStep (2 * ℓ) s)) vα σ (1 - s)

/-- Where no place is moved, no frame is changed. -/
theorem collarEnd_eq_one {ℓ σ s : ℝ} {g vβ vα : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Kβ Kα : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : edgeFactor ℓ (σ, s) = 1)
    (h' : edgeFactor ℓ (σ, 1 - s) = 1) (hK : IsUnit Kβ ∧ IsUnit Kα) (hg : ∀ s, IsUnit (g s))
    (hv : IsUnit (vβ 1) ∧ IsUnit (vα 1)) : collarEnd ℓ g Kβ Kα vβ vα σ s = 1 := by
  rw [collarEnd, edgeEnd, edgeEnd, h, h', one_mul, one_mul,
    Ring.inverse_mul_cancel _ (hK.1.ringInverse.mul (hg _)), Ring.inverse_mul_cancel _ hv.1,
    Ring.inverse_mul_cancel _ (hK.2.ringInverse.mul (hg _)), Ring.inverse_mul_cancel _ hv.2]
  simp

/-- **To the frames of the collars.** Let `Kβ` and `Kα` be complex linear frames near the two
subsets, and let the complex linear frames `G` along a representative be joined to them on the edges
by real maps. Then `G` is joined to complex linear frames that are `Kβ` and `Kα` near the edges. -/
theorem exists_collarPath (hr : r.IsOver φ) (hG : ContDiffOn ℝ ∞ G HeegaardFloer.strip)
    (hGu : ∀ p ∈ HeegaardFloer.strip, IsUnit (G p) ∧
      frameStructure r p * G p = G p * Gauge.mulI d)
    {gx gy : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hgx : EndLimit (fun p => r.frameInChart x p * G p) gx (-1))
    (hgy : EndLimit (fun p => r.frameInChart y p * G p) gy 1)
    (hgu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (gx s) ∧ IsUnit (gy s)) {Nα Nβ : Set X}
    (hNα : IsOpen Nα) (hNβ : IsOpen Nβ) {Kα Kβ : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hKα : ExtendsLocallyAlong Nα Kα) (hKβ : ExtendsLocallyAlong Nβ Kβ)
    (hbα : ∀ q ∈ Nα, Function.Bijective (Kα q)) (hbβ : ∀ q ∈ Nβ, Function.Bijective (Kβ q))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : 4 * ℓ ≤ 1)
    (h0 : ∀ p ∈ HeegaardFloer.strip, p.1 ≤ 4 * ℓ → r.map p ∈ Nβ)
    (h1 : ∀ p ∈ HeegaardFloer.strip, 1 - 4 * ℓ ≤ p.1 → r.map p ∈ Nα)
    (hx : x ∈ Nα ∩ Nβ) (hy : y ∈ Nα ∩ Nβ)
    {Vα Vβ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {αm αp βm βp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hVβ : IsRealHomotopy Vβ βm βp fun t => Ring.inverse (frameAlong r Kβ (0, t)) * G (0, t))
    (hVα : IsRealHomotopy Vα αm αp fun t => Ring.inverse (frameAlong r Kα (1, t)) * G (1, t)) :
    ∃ W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsFramePath W
        (collarEnd ℓ gx ((Kβ x).restrictScalars ℝ) ((Kα x).restrictScalars ℝ) βm αm)
        (collarEnd ℓ gy ((Kβ y).restrictScalars ℝ) ((Kα y).restrictScalars ℝ) βp αp) ∧
      (∀ p ∈ HeegaardFloer.strip, W 0 p = 1) ∧
      (∀ p ∈ HeegaardFloer.strip, p.1 ≤ ℓ → G p * W 1 p = frameAlong r Kβ p) ∧
      ∀ p ∈ HeegaardFloer.strip, 1 - ℓ ≤ p.1 → G p * W 1 p = frameAlong r Kα p := by
  have hK {N : Set X} {K : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
      (hb : ∀ q ∈ N, Function.Bijective (K q)) {z : X} (hz : z ∈ N) :
      IsUnit (Ring.inverse ((K z).restrictScalars ℝ)) :=
    (ContinuousLinearMap.isUnit_iff_bijective (f := (K z).restrictScalars ℝ)).2
      (hb z hz) |>.ringInverse
  have hχ0 : edgeStep (2 * ℓ) 0 = 0 := edgeStep_of_le (by positivity) (by positivity)
  have hχm : MapsTo (edgeStep (2 * ℓ)) (Icc 0 1) (Icc 0 1) := fun s hs => by
    have := edgeStep_mem (ℓ := 2 * ℓ) (by positivity) hs.1
    exact ⟨this.1, this.2.trans (by linarith)⟩
  have hχm' : MapsTo (fun s => 1 - edgeStep (2 * ℓ) s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [(hχm hs).2], by linarith [(hχm hs).1]⟩
  -- the two edges
  obtain ⟨hUs, hUu, hUl⟩ := movedFrame_spec hr hNβ hKβ hbβ hG hGu
    (contDiff_edgeStep (2 * ℓ)) hχm fun p hp => h0 _ ⟨hχm hp.1, mem_univ _⟩
      ((edgeStep_mem (by positivity) hp.1.1).2.trans_eq (by ring))
  obtain ⟨hUs', hUu', hUl'⟩ := movedFrame_spec (χ := fun s => 1 - edgeStep (2 * ℓ) s) hr hNα hKα hbα
    hG hGu (contDiff_const.sub (contDiff_edgeStep (2 * ℓ))) hχm' fun p hp =>
      h1 _ ⟨hχm' hp.1, mem_univ _⟩ (by
        have := (edgeStep_mem (ℓ := 2 * ℓ) (by positivity) hp.1.1).2
        show 1 - 4 * ℓ ≤ 1 - edgeStep (2 * ℓ) p.1
        linarith)
  obtain ⟨Wβ, hWβ, hWβ0, hWβ1, hWβ2⟩ := exists_edgePath hUs hUu
    (hUl hx.2 hr.2.2.2.2.2.1 hgx) (hUl hy.2 hr.2.2.2.2.2.2 hgy)
    (fun s hs => ⟨(hK hbβ hx.2).mul (hgu _ (hχm hs)).1, (hK hbβ hy.2).mul (hgu _ (hχm hs)).2⟩)
    (by simpa only [hχ0] using hVβ) hℓ (by linarith)
  obtain ⟨Wα, hWα, hWα0, hWα1, hWα2⟩ := exists_edgePath hUs' hUu'
    (hUl' hx.1 hr.2.2.2.2.2.1 hgx) (hUl' hy.1 hr.2.2.2.2.2.2 hgy)
    (fun s hs => ⟨(hK hbα hx.1).mul (hgu _ (hχm' hs)).1, (hK hbα hy.1).mul (hgu _ (hχm' hs)).2⟩)
    (by simpa only [hχ0, sub_zero] using hVα) hℓ (by linarith)
  have hρ : ∀ p ∈ HeegaardFloer.strip, (1 - p.1, p.2) ∈ HeegaardFloer.strip := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩
  have hcancel {N : Set X} {K : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
      (hb : ∀ q ∈ N, Function.Bijective (K q)) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip)
      (hpN : r.map p ∈ N) {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      (hA : Ring.inverse (frameAlong r K p) * G p * A = 1) : G p * A = frameAlong r K p := by
    have hu := (frameAlong_spec hr hb hp hpN).1
    refine hu.ringInverse.mul_right_inj.1 ?_
    rw [← mul_assoc, hA, Ring.inverse_mul_cancel _ hu]
  refine ⟨fun σ p => Wβ σ p * Wα σ (1 - p.1, p.2), hWβ.mul hWα.reflect, fun p hp => ?_,
    fun p hp h => ?_, fun p hp h => ?_⟩
  · beta_reduce
    rw [hWβ0 p hp, hWα0 _ (hρ p hp), one_mul]
  · beta_reduce
    rw [hWα1 1 _ (hρ p hp) (by show 2 * ℓ ≤ 1 - p.1; linarith), mul_one]
    have h2 := hWβ2 p hp h
    rw [edgeStep_of_le (by positivity) (by linarith : p.1 ≤ 2 * ℓ)] at h2
    exact hcancel hbβ hp (h0 p hp (by linarith)) h2
  · beta_reduce
    rw [hWβ1 1 p hp (by linarith), one_mul]
    have h2 := hWα2 _ (hρ p hp) (by show 1 - p.1 ≤ ℓ; linarith)
    rw [edgeStep_of_le (by positivity) (by show 1 - p.1 ≤ 2 * ℓ; linarith), sub_sub_cancel] at h2
    exact hcancel hbα hp (h1 p hp (by linarith)) h2

end Rep

end FloerAnalysis.Orientation
