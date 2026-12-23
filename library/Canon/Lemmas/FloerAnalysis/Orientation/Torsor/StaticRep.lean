/-
Representatives of every class that stand still at both ends, and their gluing.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Potentials
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticFrame
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticMap

/-!
# Static representatives

Over every class of Whitney discs between two tori with frames there is a representative that
stands still beyond some time, with the frames and potentials of the crossings there; the number
of turns at the left end may be prescribed.  Two representatives standing still that agree where
they meet are glued to one over the juxtaposition of their classes.

## Main results

* `FloerAnalysis.Orientation.exists_isOver_static`: static representatives.
* `FloerAnalysis.Orientation.isOver_glue_juxtapose`: their gluing.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The derivative of a rotated frame read in the frame is `i diag` of the speeds. -/
theorem inverse_mul_derivWithin_rotation {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hC : IsUnit C)
    (θ : Fin d → ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Ring.inverse (C * TR.endRotation θ s) *
      derivWithin (fun r => C * TR.endRotation θ r) (Icc 0 1) s = diagI θ := by
  have hd : DifferentiableWithinAt ℝ (TR.endRotation θ) (Icc 0 1) s :=
    ((TR.contDiff_endRotation θ (n := 1)).differentiable (by simp) s).differentiableWithinAt
  have hcomm : diagI θ * TR.endRotation θ s = TR.endRotation θ s * diagI θ := by
    ext u i
    simp [diagI]
    ring
  rw [(hd.hasDerivWithinAt.const_mul C).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs),
    derivWithin_endRotation θ hs, hcomm, ← mul_assoc C, ← mul_assoc,
    Ring.inverse_mul_cancel _ (hC.mul (isUnit_endRotation θ s)), one_mul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X}

/-- A smooth map and a field of linear maps that is smooth in the charts make a smooth map into
the tangent bundle. -/
theorem contMDiffOn_tangent_of_chart {v : ℝ × ℝ → X}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v HeegaardFloer.strip)
    (hG : ∀ p ∈ HeegaardFloer.strip, ∀ w, v p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
      ContDiffWithinAt ℝ ∞ (fun q => chartDeriv w (v q) * G q) HeegaardFloer.strip p) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨v a.1, G a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (HeegaardFloer.strip ×ˢ univ) := by
  intro a ha
  have hfst : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, ℝ × ℝ) ∞ Prod.fst
      (HeegaardFloer.strip ×ˢ univ) a :=
    contMDiffWithinAt_iff_contDiffWithinAt.2 contDiffWithinAt_fst
  have hmap : MapsTo Prod.fst (HeegaardFloer.strip ×ˢ (univ : Set (Fin d → ℂ)))
      HeegaardFloer.strip := fun b hb => hb.1
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨(hv a.1 ha.1).comp a hfst hmap, contMDiffWithinAt_iff_contDiffWithinAt.2 ?_⟩
  have hs : v a.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (v a.1)).source := mem_extChartAt_source _
  refine ((((hG a.1 ha.1 (v a.1) hs).comp a contDiffWithinAt_fst hmap).clm_apply
    contDiffWithinAt_snd)).congr_of_eventuallyEq_of_mem ?_ ha
  filter_upwards [((hv.continuousOn.comp continuous_fst.continuousOn hmap) a ha).eventually_mem
    ((isOpen_extChartAt_source (v a.1)).mem_nhds hs)] with b hb
  exact trivializationAt_snd_eq hb (G b.1 b.2)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Frames that extend locally are smooth along a smooth curve in the chart at each of its
points. -/
theorem contDiffAt_chartDeriv_frame {T : Set X} {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hF : ExtendsLocallyAlong T frame) {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ) (hT : ∀ t, γ t ∈ T) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun t' => chartDeriv (γ t) (γ t') * (frame (γ t')).restrictScalars ℝ) t := by
  obtain ⟨O, hO, htO, hOs, f, hf, hfF⟩ := hF (γ t) (hT t)
  have himg : IsOpen (extChartAt 𝓘(ℝ, Fin d → ℂ) (γ t) '' O) := by
    simpa using (chartAt (Fin d → ℂ) (γ t)).isOpen_image_of_subset_source hO
      (by rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]; exact hOs)
  refine ((hf.contDiffAt (himg.mem_nhds (mem_image_of_mem _ htO))).comp t
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (x := γ t)).comp t
      hγ.contMDiffAt))).congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds htO)] with t' ht'
  exact hfF _ ⟨hT t', ht'⟩

/-- **Edges in a complex frame.** A frame that extends locally, read in a complex linear frame
along an edge, is a smooth path of invertible complex linear maps. -/
theorem contDiff_edge {T : Set X} {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hF : ExtendsLocallyAlong T frame) (hb : ∀ q ∈ T, Function.Bijective (frame q))
    {v : ℝ × ℝ → X} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v HeegaardFloer.strip)
    {Θ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hΘ : ∀ p ∈ HeegaardFloer.strip, IsUnit (Θ p) ∧ Commute (Θ p) (Gauge.mulI d))
    (hΘs : ∀ p ∈ HeegaardFloer.strip, ∀ w, v p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
      ContDiffWithinAt ℝ ∞ (fun q => chartDeriv w (v q) * Θ q) HeegaardFloer.strip p)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hT : ∀ t, v (c, t) ∈ T) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        Ring.inverse (Θ (c, p.2)) * (frame (v (c, p.2))).restrictScalars ℝ) ∧
      ∀ p : ℝ × ℝ,
        IsUnit (Ring.inverse (Θ (c, p.2)) * (frame (v (c, p.2))).restrictScalars ℝ) ∧
        Commute (Ring.inverse (Θ (c, p.2)) * (frame (v (c, p.2))).restrictScalars ℝ)
          (Gauge.mulI d) := by
  have hmem : ∀ t : ℝ, ((c, t) : ℝ × ℝ) ∈ HeegaardFloer.strip := fun t => ⟨hc, mem_univ _⟩
  refine ⟨?_, fun p => ⟨(hΘ _ (hmem _)).1.ringInverse.mul
    (ContinuousLinearMap.isUnit_iff_bijective.2 (hb _ (hT _))),
    (commute_inverse (hΘ _ (hmem _)).2 (hΘ _ (hmem _)).1).mul_left
      (ContinuousLinearMap.ext fun u => map_smul (frame (v (c, p.2))) Complex.I u)⟩⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t => v (c, t) :=
    hv.comp_contMDiff (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)) hmem
  refine (contDiff_iff_contDiffAt.2 fun t => ?_ : ContDiff ℝ ∞ fun t =>
    Ring.inverse (Θ (c, t)) * (frame (v (c, t))).restrictScalars ℝ).comp contDiff_snd
  set w := v (c, t) with hw
  have hs : v (c, t) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source := mem_extChartAt_source _
  have hΘw : ContDiffAt ℝ ∞ (fun t' => chartDeriv w (v (c, t')) * Θ (c, t')) t :=
    contDiffWithinAt_univ.1 ((hΘs _ (hmem t) w hs).comp (f := fun t' : ℝ => ((c, t') : ℝ × ℝ)) t
      (contDiffWithinAt_const.prodMk contDiffWithinAt_id) fun t' _ => hmem t')
  obtain ⟨u, hu⟩ : IsUnit (chartDeriv w (v (c, t)) * Θ (c, t)) :=
    (isUnit_chartDeriv hs).mul (hΘ _ (hmem t)).1
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (chartDeriv w (v (c, t)) * Θ (c, t)) :=
    hu ▸ u.contDiffAt_ringInverse
  refine ((hinv.comp t hΘw).clm_comp
    (contDiffAt_chartDeriv_frame hF hγ hT t)).congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source w).mem_nhds hs)] with t' ht'
  obtain ⟨D, hD⟩ := isUnit_chartDeriv (d := d) ht'
  obtain ⟨m, hm⟩ := (hΘ _ (hmem t')).1
  show _ = Ring.inverse (chartDeriv w (v (c, t')) * Θ (c, t')) *
    (chartDeriv w (v (c, t')) * _)
  rw [← hD, ← hm, Ring.inverse_unit, ← Units.val_mul D m, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul, mul_assoc (↑m⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
    Units.inv_mul_cancel_left]

/-- A representative that stands still at an end, framed there by a rotated frame with the
potential of its speeds, has that end. -/
theorem hasEnd_of_still {r : StripRep d X} {σ : ℤˣ} {R : ℝ}
    {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hC : IsUnit C) (θ : Fin d → ℝ)
    (h : ∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.map p = z ∧ r.frame p = C * TR.endRotation θ p.1 ∧ r.potential p = diagI θ) :
    r.HasEnd z σ := by
  set D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := chartDeriv z z * C
  have hD : IsUnit D := (isUnit_chartDeriv (mem_extChartAt_source z)).mul hC
  refine hasEnd_of_endLimits (R := R) (l := fun s => D * TR.endRotation θ s)
    (fun p hp hpR => (h p hp hpR).1.symm ▸ mem_extChartAt_source z)
    (fun s _ => hD.mul (isUnit_endRotation θ s))
    ((EndLimit.const _ σ).congr (T₀ := R) fun p hp hpR => by rw [(h p hp hpR).1])
    ((EndLimit.of_fst (contDiffOn_const.clm_comp (contDiffOn_rotation θ)) σ).congr (T₀ := R)
      fun p hp hpR => ?_)
    (((EndLimit.const (diagI θ) σ).congr (T₀ := R) fun p hp hpR => (h p hp hpR).2.2).congr_limit
      fun s hs => inverse_mul_derivWithin_rotation hD θ hs)
  rw [frameInChart_eq, (h p hp hpR).1, (h p hp hpR).2.1]
  exact (mul_assoc _ _ _).symm

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]

/-- **Static representatives.** Over every class there is a representative with a complex linear
frame that stands still beyond some time at the frames of the crossings rotated with their speeds,
the first one turned `j` times at the left end, with a potential of these speeds. -/
theorem exists_isOver_static (hfl : HasFlatCharts (d := d) Tα Tβ)
    {F : FramedTori (d := d) Tα Tβ} (hF : F.ExtendsLocally) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) (φ : WhitneyClass Tα Tβ x y) (j : ℤ) :
    ∃ (k : ℤ) (R : ℝ) (r : StripRep d X), 0 ≤ R ∧ r.IsOver φ ∧ r.IsStaticBeyond R ∧
      (∀ p ∈ HeegaardFloer.strip, ∀ u, r.frame p (Complex.I • u) = Complex.I • r.frame p u) ∧
      IsPotential (shiftEnd j (F.angle x)) (shiftEnd k (F.angle y)) r.potential ∧
      IsStatic (shiftEnd j (F.angle x)) (shiftEnd k (F.angle y)) R r.potential ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
        (t ≤ -R → r.frame (s, t) = ((F.frameβ x).restrictScalars ℝ).comp
            (TR.endRotation (shiftEnd j (F.angle x)) s) ∧
          r.potential (s, t) = diagI (shiftEnd j (F.angle x))) ∧
        (R ≤ t → r.frame (s, t) = ((F.frameβ y).restrictScalars ℝ).comp
            (TR.endRotation (shiftEnd k (F.angle y)) s) ∧
          r.potential (s, t) = diagI (shiftEnd k (F.angle y))) := by
  classical
  obtain ⟨v, R₀, hR₀, hv, hedge, hvx, hvy, hdisc⟩ := exists_static_map hfl φ
  obtain ⟨Θ, R₁, cm, cp, hR₁, hR₀₁, hΘ, hΘs⟩ := exists_complexFrame hv hvx hvy
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΘ' : ∀ p ∈ HeegaardFloer.strip, IsUnit (Θ p) ∧ Commute (Θ p) (Gauge.mulI d) :=
    fun p hp => ⟨(hΘ p hp).1, (hΘ p hp).2.1⟩
  have hcm : IsUnit cm := (hΘ (0, -R₁) ⟨h0m, mem_univ _⟩).2.2.1 le_rfl ▸
    (hΘ (0, -R₁) ⟨h0m, mem_univ _⟩).1
  have hcp : IsUnit cp := (hΘ (0, R₁) ⟨h0m, mem_univ _⟩).2.2.2 le_rfl ▸
    (hΘ (0, R₁) ⟨h0m, mem_univ _⟩).1
  -- the edges in the frame
  obtain ⟨has, hau⟩ := contDiff_edge hF.2 F.bijective_β hv hΘ' hΘs h0m fun t => (hedge t).2
  obtain ⟨hbs, hbu⟩ := contDiff_edge hF.1 F.bijective_α hv hΘ' hΘs h1m fun t => (hedge t).1
  set a : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    Ring.inverse (Θ (0, p.2)) * (F.frameβ (v (0, p.2))).restrictScalars ℝ
  set b : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    Ring.inverse (Θ (1, p.2)) * (F.frameα (v (1, p.2))).restrictScalars ℝ
  have hlate : ∀ c ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      (t ≤ -R₁ → Θ (c, t) = cm ∧ v (c, t) = x) ∧ (R₁ ≤ t → Θ (c, t) = cp ∧ v (c, t) = y) :=
    fun c hc t =>
      ⟨fun ht => ⟨(hΘ (c, t) ⟨hc, mem_univ _⟩).2.2.1 ht,
        hvx (c, t) ⟨hc, mem_univ _⟩ (show t ≤ -R₀ by linarith)⟩,
      fun ht => ⟨(hΘ (c, t) ⟨hc, mem_univ _⟩).2.2.2 ht,
        hvy (c, t) ⟨hc, mem_univ _⟩ (show R₀ ≤ t by linarith)⟩⟩
  set am := Ring.inverse cm * (F.frameβ x).restrictScalars ℝ with ham
  set ap := Ring.inverse cp * (F.frameβ y).restrictScalars ℝ with hap
  set bm := Ring.inverse cm * (F.frameα x).restrictScalars ℝ with hbm
  set bp := Ring.inverse cp * (F.frameα y).restrictScalars ℝ with hbp
  have hab : ∀ t : ℝ, (t ≤ -R₁ → a (0, t) = am ∧ b (0, t) = bm) ∧
      (R₁ ≤ t → a (0, t) = ap ∧ b (0, t) = bp) := fun t => by
    refine ⟨fun ht => ⟨?_, ?_⟩, fun ht => ⟨?_, ?_⟩⟩
    · simp only [a, ((hlate 0 h0m t).1 ht).1, ((hlate 0 h0m t).1 ht).2, ham]
    · simp only [b, ((hlate 1 h1m t).1 ht).1, ((hlate 1 h1m t).1 ht).2, hbm]
    · simp only [a, ((hlate 0 h0m t).2 ht).1, ((hlate 0 h0m t).2 ht).2, hap]
    · simp only [b, ((hlate 1 h1m t).2 ht).1, ((hlate 1 h1m t).2 ht).2, hbp]
  have hfr : ∀ q ∈ Tα ∩ Tβ, ∀ c : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      c * (F.frameα q).restrictScalars ℝ =
        c * (F.frameβ q).restrictScalars ℝ * TR.endRotation (F.angle q) 1 := fun q hq c => by
    rw [mul_assoc]
    exact congrArg _ (ContinuousLinearMap.ext fun u => F.rotation q hq u)
  have hneg : ∀ {p : ℝ × ℝ}, R₁ ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * p.2 → p.2 ≤ -R₁ := fun {p} h => by
    simp at h; linarith
  have hpos : ∀ {p : ℝ × ℝ}, R₁ ≤ (((1 : ℤˣ) : ℤ) : ℝ) * p.2 → R₁ ≤ p.2 := fun {p} h => by
    simpa using h
  obtain ⟨k, W, hW, hWu, hWe, -, -, hWR⟩ := exists_fill (a := a) (b := b) (am := am) (bm := bm)
    (ap := ap) (bp := bp) (θm := shiftEnd j (F.angle x)) (θp := F.angle y) has hbs
    (fun p => rfl) (fun p => rfl) hau hbu
    ((EndLimit.const am _).congr (T₀ := R₁) fun p _ hp => ((hab p.2).1 (hneg hp)).1)
    ((EndLimit.const bm _).congr (T₀ := R₁) fun p _ hp => ((hab p.2).1 (hneg hp)).2)
    ((EndLimit.const ap _).congr (T₀ := R₁) fun p _ hp => ((hab p.2).2 (hpos hp)).1)
    ((EndLimit.const bp _).congr (T₀ := R₁) fun p _ hp => ((hab p.2).2 (hpos hp)).2)
    (hcm.ringInverse.mul (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x hx.2)))
    (hcp.ringInverse.mul (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β y hy.2)))
    (by rw [endRotation_shiftEnd_one, hbm, hfr x hx]) (by rw [hbp, hfr y hy])
  obtain ⟨R₂, hR₂⟩ := hWR R₁ hab
  obtain ⟨S, hS, hSs⟩ := exists_static_potential (shiftEnd j (F.angle x)) (shiftEnd k (F.angle y))
  set R := max (max R₁ R₂) 1 with hR
  have hRle : R₁ ≤ R ∧ R₂ ≤ R ∧ 1 ≤ R :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    if p ∈ HeegaardFloer.strip then Θ p * W p else 0 with hG
  set m : ℝ × ℝ → X := fun p =>
    if p ∈ HeegaardFloer.strip then v p else if p.2 ≤ 0 then x else y with hm
  set r : StripRep d X := (m, G, fun p => Ring.inverse (G p), S) with hr
  have hmap : ∀ p ∈ HeegaardFloer.strip, r.map p = v p := fun p hp => if_pos hp
  have hframe : ∀ p ∈ HeegaardFloer.strip, r.frame p = Θ p * W p := fun p hp => if_pos hp
  have hendm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≤ -R → r.map (s, t) = x ∧
      r.frame (s, t) = ((F.frameβ x).restrictScalars ℝ) *
        TR.endRotation (shiftEnd j (F.angle x)) s ∧
      r.potential (s, t) = diagI (shiftEnd j (F.angle x)) := fun s hs t ht => by
    refine ⟨(hmap _ ⟨hs, mem_univ _⟩).trans ((hlate s hs t).1 (by linarith)).2, ?_,
      (hSs s t).1 (by linarith)⟩
    rw [hframe _ ⟨hs, mem_univ _⟩, ((hlate s hs t).1 (by linarith)).1,
      (hR₂ s t).1 (by linarith), ← mul_assoc, ham, ← mul_assoc cm,
      Ring.mul_inverse_cancel _ hcm, one_mul]
  have hendp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, R ≤ t → r.map (s, t) = y ∧
      r.frame (s, t) = ((F.frameβ y).restrictScalars ℝ) *
        TR.endRotation (shiftEnd k (F.angle y)) s ∧
      r.potential (s, t) = diagI (shiftEnd k (F.angle y)) := fun s hs t ht => by
    refine ⟨(hmap _ ⟨hs, mem_univ _⟩).trans ((hlate s hs t).2 (by linarith)).2, ?_,
      (hSs s t).2 (by linarith)⟩
    rw [hframe _ ⟨hs, mem_univ _⟩, ((hlate s hs t).2 (by linarith)).1,
      (hR₂ s t).2 (by linarith), ← mul_assoc, hap, ← mul_assoc cp,
      Ring.mul_inverse_cancel _ hcp, one_mul]
  have hst : r.IsStaticBeyond R := by
    intro s t t' htt ht ht'
    rcases lt_trichotomy t 0 with h | h | h
    · have h' : t' ≤ 0 := by nlinarith
      rw [abs_of_neg h] at ht
      rw [abs_of_nonpos h'] at ht'
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · obtain ⟨e1, e2, e3⟩ := hendm s hs t (by linarith)
        obtain ⟨e1', e2', e3'⟩ := hendm s hs t' (by linarith)
        exact ⟨e1.trans e1'.symm, e2.trans e2'.symm, e3.trans e3'.symm⟩
      · have hns : ∀ u : ℝ, ((s, u) : ℝ × ℝ) ∉ HeegaardFloer.strip := fun u hu => hs hu.1
        exact ⟨by simp [hr, hm, StripRep.map, hns, h.le, h'],
          by simp [hr, hG, StripRep.frame, hns],
          ((hSs s t).1 (by linarith)).trans ((hSs s t').1 (by linarith)).symm⟩
    · exact absurd ht (by rw [h, abs_zero]; linarith)
    · have h' : 0 ≤ t' := by nlinarith
      rw [abs_of_pos h] at ht
      rw [abs_of_nonneg h'] at ht'
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · obtain ⟨e1, e2, e3⟩ := hendp s hs t ht
        obtain ⟨e1', e2', e3'⟩ := hendp s hs t' ht'
        exact ⟨e1.trans e1'.symm, e2.trans e2'.symm, e3.trans e3'.symm⟩
      · have hns : ∀ u : ℝ, ((s, u) : ℝ × ℝ) ∉ HeegaardFloer.strip := fun u hu => hs hu.1
        exact ⟨by simp [hr, hm, StripRep.map, hns, not_le.2 h,
            not_le.2 (show 0 < t' by linarith)],
          by simp [hr, hG, StripRep.frame, hns],
          ((hSs s t).2 (by linarith)).trans ((hSs s t').2 (by linarith)).symm⟩
  have hunit : ∀ p ∈ HeegaardFloer.strip, IsUnit (r.frame p) := fun p hp => by
    rw [hframe p hp]; exact (hΘ p hp).1.mul (hWu p hp).1
  have hbundle : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (HeegaardFloer.strip ×ˢ univ) :=
    contMDiffOn_tangent_of_chart (hv.congr hmap) fun p hp w hw => by
      refine ((hΘs p hp w (hmap p hp ▸ hw)).clm_comp (hW p hp)).congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [hmap q hq, hframe q hq]
      exact (mul_assoc _ _ _).symm
  have hfI : ∀ p ∈ HeegaardFloer.strip, ∀ u,
      r.frame p (Complex.I • u) = Complex.I • r.frame p u := fun p hp u => by
    rw [hframe p hp]
    exact DFunLike.congr_fun ((hΘ' p hp).2.mul_left (hWu p hp).2).eq u
  refine ⟨k, R, r, by linarith, ⟨?_, ?_, hbundle, hS.contDiffOn, fun t => ⟨?_, ?_⟩, ?_, ?_⟩, hst,
    hfI, hS, fun s t => ⟨fun ht => (hSs s t).1 (by linarith), fun ht => (hSs s t).2 (by linarith)⟩,
    fun s hs t => ⟨fun ht => (hendm s hs t ht).2, fun ht => (hendp s hs t ht).2⟩⟩
  · obtain ⟨u, hu, hq, hvu⟩ := hdisc
    exact ⟨u, hu, hq, fun p hp => (hmap p hp).trans (hvu p hp)⟩
  · exact fun p hp => ⟨Ring.mul_inverse_cancel _ (hunit p hp),
      Ring.inverse_mul_cancel _ (hunit p hp)⟩
  · rw [hframe _ ⟨h1m, mem_univ _⟩, (hWe t).2, hmap _ ⟨h1m, mem_univ _⟩,
      ← F.image_α _ (hedge t).1]
    simp only [b, ← mul_assoc, Ring.mul_inverse_cancel _ (hΘ (1, t) ⟨h1m, mem_univ _⟩).1, one_mul]
    rfl
  · rw [hframe _ ⟨h0m, mem_univ _⟩, (hWe t).1, hmap _ ⟨h0m, mem_univ _⟩,
      ← F.image_β _ (hedge t).2]
    simp only [a, ← mul_assoc, Ring.mul_inverse_cancel _ (hΘ (0, t) ⟨h0m, mem_univ _⟩).1, one_mul]
    rfl
  · exact hasEnd_of_still (R := R)
      (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x hx.2)) _
      fun p hp ht => hendm p.1 hp.1 p.2 (by simp at ht; linarith)
  · exact hasEnd_of_still (R := R)
      (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β y hy.2)) _
      fun p hp ht => hendp p.1 hp.1 p.2 (by simpa using ht)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **Gluing.** Two representatives that stand still beyond `R` and have the same frame and
potential where they meet glue, at a time longer than `|R|`, to one over the juxtaposition of
their classes. -/
theorem isOver_glue_juxtapose (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    {φ : WhitneyClass Tα Tβ x y} {φ' : WhitneyClass Tα Tβ y z} {r r' : StripRep d X} {R T : ℝ}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R)
    (hst' : r'.IsStaticBeyond R) (hT : |R| < T)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|) ∧
      r.potential (s, |R|) = r'.potential (s, -|R|)) :
    (r.glue r' T).IsOver (juxtapose φ φ') := by
  obtain ⟨⟨u, hu, rfl, hru⟩, hinv, hsm, hpot, himg, hendx, -⟩ := id hr
  obtain ⟨⟨v, hv, rfl, hrv⟩, hinv', hsm', hpot', himg', -, hendz⟩ := id hr'
  simp only [diskExtension_stripPoint_eq] at hru hrv
  have hR0 := abs_nonneg R
  have hu' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, T ≤ t → stripForm u (s, t) = y := fun s hs t ht =>
    stripForm_eq_of_le hu hru hst hs (by linarith)
  have hv' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t ≤ -T → stripForm v (s, t) = y := fun s hs t ht =>
    stripForm_eq_of_le_neg hv hrv hst' hs (by linarith)
  obtain ⟨w, hw, hwf⟩ := GLUB.exists_whitneyDisk_concat hu hv hx hz hu' hv'
  -- the static parts
  have habs : ∀ {a : ℝ}, |R| ≤ |a| → R ≤ |a| := fun h => (le_abs_self R).trans h
  have hlate : ∀ s t : ℝ, |R| ≤ t → r.map (s, t) = r.map (s, |R|) ∧
      r.frame (s, t) = r.frame (s, |R|) ∧ r.potential (s, t) = r.potential (s, |R|) := fun s t h =>
    hst s t |R| (mul_nonneg (hR0.trans h) hR0) (habs (h.trans (le_abs_self t)))
      (habs (le_abs_self _))
  have hearly : ∀ s t : ℝ, t ≤ -|R| → r'.map (s, t) = r'.map (s, -|R|) ∧
      r'.frame (s, t) = r'.frame (s, -|R|) ∧ r'.potential (s, t) = r'.potential (s, -|R|) :=
    fun s t h => hst' s t (-|R|) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      (habs (le_trans (by linarith) (neg_le_abs t))) (habs (by rw [abs_neg, abs_abs]))
  have hmid : ∀ p ∈ HeegaardFloer.strip, |p.2| ≤ T - |R| →
      (r.glue r' T).map p = r.map (p.1, |R|) ∧ (r.glue r' T).frame p = r.frame (p.1, |R|) ∧
        (r.glue r' T).potential p = r.potential (p.1, |R|) := by
    rintro ⟨s, t⟩ ⟨hs, -⟩ ht
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp only [StripRep.glue, StripRep.map, StripRep.frame, StripRep.potential]
    split_ifs with h
    · exact hlate s _ (by linarith)
    · obtain ⟨e1, e2, e3⟩ := hearly s (t - T) (by linarith)
      refine ⟨e1.trans ?_, e2.trans (hseam s hs).1.symm, e3.trans (hseam s hs).2.symm⟩
      show r'.map (s, -|R|) = r.map (s, |R|)
      rw [hrv (s, -|R|) ⟨hs, mem_univ _⟩, hru (s, |R|) ⟨hs, mem_univ _⟩,
        stripForm_eq_of_le_neg hv hrv hst' hs le_rfl, stripForm_eq_of_le hu hru hst hs le_rfl]
  have hshift : ∀ c : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2 + c) : ℝ × ℝ) := fun c =>
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  refine ⟨⟨w, hw, GLUB.mk_eq_juxtapose_of_concat (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (w := ⟨w, hw⟩)
      hx hy hz hu' hv' hwf, fun p hp => ?_⟩, fun p hp => ?_, fun a ha => ?_, fun p hp => ?_,
    fun t => ?_, ?_, ?_⟩
  · rw [diskExtension_stripPoint_eq, hwf p hp]
    simp only [StripRep.glue, StripRep.map, GLUB.stripConcat]
    split_ifs
    exacts [hru _ ⟨hp.1, mem_univ _⟩, hrv _ ⟨hp.1, mem_univ _⟩]
  · simp only [StripRep.glue, StripRep.frame, StripRep.coframe]
    split_ifs
    exacts [hinv _ ⟨hp.1, mem_univ _⟩, hinv' _ ⟨hp.1, mem_univ _⟩]
  · have key : ∀ (r₀ : StripRep d X) (ψ : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ ψ →
        ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
          (fun b => (⟨r₀.map b.1, r₀.frame b.1 b.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
          (HeegaardFloer.strip ×ˢ univ) →
        (∀ q ∈ HeegaardFloer.strip, ψ q ∈ HeegaardFloer.strip) →
        (∀ᶠ q in 𝓝[HeegaardFloer.strip] a.1, (r.glue r' T).map q = r₀.map (ψ q) ∧
          (r.glue r' T).frame q = r₀.frame (ψ q)) →
        ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
          (fun b => (⟨(r.glue r' T).map b.1, (r.glue r' T).frame b.1 b.2⟩ :
            TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (HeegaardFloer.strip ×ˢ univ) a := by
      intro r₀ ψ hψ h₀ hψs hev
      refine ((h₀.comp (contMDiff_iff_contDiff.2 ((hψ.comp contDiff_fst).prodMk
        contDiff_snd)).contMDiffOn fun b hb => ⟨hψs _ hb.1, mem_univ _⟩) a
          ha).congr_of_eventuallyEq_of_mem ?_ ha
      filter_upwards [(continuous_fst.continuousWithinAt.tendsto_nhdsWithin
        (fun b (hb : b ∈ HeegaardFloer.strip ×ˢ (univ : Set (Fin d → ℂ))) => hb.1)).eventually hev]
        with b hb
      show (⟨_, _⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X) = _
      rw [hb.1, hb.2]
      rfl
    rcases lt_trichotomy a.1.2 0 with h | h | h
    · refine key r _ (hshift T) hsm (fun q hq => ⟨hq.1, mem_univ _⟩) ?_
      filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds h))] with q hq
      simp [StripRep.glue, StripRep.map, StripRep.frame, le_of_lt (show q.2 < 0 from hq)]
    · refine key r (fun q => (q.1, |R|)) (contDiff_fst.prodMk contDiff_const) hsm
        (fun q hq => ⟨hq.1, mem_univ _⟩) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_snd.abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds
          (show |a.1.2| < T - |R| by rw [h, abs_zero]; linarith)))] with q hqs hq
      exact ⟨(hmid q hqs (le_of_lt hq)).1, (hmid q hqs (le_of_lt hq)).2.1⟩
    · refine key r' _ (hshift (-T)) hsm' (fun q hq => ⟨hq.1, mem_univ _⟩) ?_
      filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds h))] with q hq
      simp [StripRep.glue, StripRep.map, StripRep.frame, not_le.2 (show 0 < q.2 from hq),
        sub_eq_add_neg]
  · rcases lt_trichotomy p.2 0 with h | h | h
    · refine ((hpot.comp (hshift T).contDiffOn fun q hq => ⟨hq.1, mem_univ _⟩) p
        hp).congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds h))] with q hq
      simp [StripRep.glue, StripRep.potential, le_of_lt (show q.2 < 0 from hq)]
    · refine ((hpot.comp (contDiff_fst.prodMk (contDiff_const (c := |R|))).contDiffOn
        fun q hq => ⟨hq.1, mem_univ _⟩) p hp).congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_snd.abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds
          (show |p.2| < T - |R| by rw [h, abs_zero]; linarith)))] with q hqs hq
      exact (hmid q hqs (le_of_lt hq)).2.2
    · refine ((hpot'.comp (hshift (-T)).contDiffOn fun q hq => ⟨hq.1, mem_univ _⟩) p
        hp).congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds h))] with q hq
      simp [StripRep.glue, StripRep.potential, not_le.2 (show 0 < q.2 from hq), sub_eq_add_neg]
  · simp only [StripRep.glue, StripRep.frame, StripRep.map]
    split_ifs
    exacts [himg _, himg' _]
  · refine hasEnd_of_eq_late hr hendx (R := |R| + T) fun p hp ht => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ht
    simp only [StripRep.glue, StripRep.map, StripRep.frame, StripRep.potential,
      if_pos (show p.2 ≤ 0 by linarith)]
    exact hst p.1 (p.2 + T) p.2 (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      (habs (le_trans (by linarith) (neg_le_abs _)))
      (habs (le_trans (by linarith) (neg_le_abs _)))
  · refine hasEnd_of_eq_late hr' hendz (R := |R| + T) fun p hp ht => ?_
    simp only [Units.val_one, Int.cast_one, one_mul] at ht
    simp only [StripRep.glue, StripRep.map, StripRep.frame, StripRep.potential,
      if_neg (show ¬ p.2 ≤ 0 by linarith)]
    exact hst' p.1 (p.2 - T) p.2 (mul_nonneg (by linarith) (by linarith))
      (habs (le_trans (by linarith) (le_abs_self _)))
      (habs (le_trans (by linarith) (le_abs_self _)))

end FloerAnalysis.Orientation
