/-
The frame of a chart family along a disc and the Maslov index.
-/
import Canon.Lemmas.FloerAnalysis.CR.GaugeField
import Canon.Lemmas.FloerAnalysis.GLUB.GluedClass
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.RingInverse
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Maslov
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The index bridge

In a chart family along a disc between two generators the multiplication by `i` of the symmetric
product is a family of complex structures of `ℂ^d`.  There is a smooth frame `Q` for it that
keeps real vectors on the edges and near each end carries the linearised term of order zero to a
multiplication by `i φ`.  The numbers of multiples of `π` below the two sets of speeds differ by
the Maslov index of the class of the disc, whatever the path of almost complex structures is.

## Main results

* `FloerAnalysis.IndexBridge.exists_bridge_model`: the frame, for a model of the symmetric product.
* `FloerAnalysis.IndexBridge.exists_bridge`: the frame, for a pointed diagram.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
  HeegaardFloer.TrivializationFamily
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.IndexBridge

open Gauge GLUB

variable {d : ℕ}

section Derivative

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative of a chart of a complex manifold, as a real map, is the change of tangent
coordinates. -/
theorem mfderiv_extChartAt_eq_change [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {x₀ z : X} (hz : z ∈ dom d x₀) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) z :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = (change d z x₀ z).restrictScalars ℝ := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hC := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, Fin d → ℂ)) (x := z) (y := x₀)
    (z := z) ⟨mem_extChartAt_source z, by rwa [extChartAt_source]⟩
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at hC
  rw [show ⇑(extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) = ⇑(chartAt (Fin d → ℂ) x₀) by simp [extChartAt]]
  refine (mfderiv_chartAt_eq_tangentCoordChange hz).trans ?_
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact (hC.restrictScalars ℝ).fderiv

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- The derivative of a chart at its own point is the identity. -/
theorem mfderiv_extChartAt_apply [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {z w : X} (h : w = z)
    (v : Fin d → ℂ) :
    (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) w) v = v := by
  subst h
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have e := mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin d → ℂ)) (x := w)
  exact DFunLike.congr_fun e v

/-- The derivative of a slice of a chart family is the derivative along the fibre. -/
theorem flatDeriv_slice {p : ℝ × ℝ} {v : Fin d → ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (p, v)) :
    MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun u => Φ (p, u)) v ∧
      flatDeriv (E := Fin d → ℂ) (fun u => Φ (p, u)) v = fibreDeriv Φ (p, v) := by
  have hd : HasFDerivAt (fun u : Fin d → ℂ => (p, u))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) v := hasFDerivAt_prodMk_right p v
  refine ⟨hΦ.comp v hd.differentiableAt.mdifferentiableAt, ?_⟩
  have h := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I'' := 𝓘(ℝ, Fin d → ℂ)) v hΦ hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hd.fderiv] at h
  exact h

end Derivative

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {Tα Tβ : Set X} {x y : X} {ρ R : ℝ}

/-- The multiplication by `i` of the manifold read in a chart family. -/
def chartI (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  chartA Φ (fun _ _ => mulI d) q

/-- At an invertible fibre derivative `chartI` is the conjugate of multiplication by `i`. -/
theorem chartI_eq {q : (ℝ × ℝ) × (Fin d → ℂ)} :
    chartI Φ q = Ring.inverse (fibreDeriv Φ q) * (mulI d * fibreDeriv Φ q) := by
  rw [ContinuousLinearMap.ringInverse_eq_inverse]
  rfl

/-- An invertible linear map is a unit. -/
theorem isUnit_of_isInvertible {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : L.IsInvertible) :
    IsUnit L :=
  isUnit_of_injective fun _ hv => h.bijective.1 (hv.trans (map_zero L).symm)

/-- The fibre derivative intertwines `chartI` with multiplication by `i`. -/
theorem fibreDeriv_mul_chartI {q : (ℝ × ℝ) × (Fin d → ℂ)} (h : (fibreDeriv Φ q).IsInvertible) :
    fibreDeriv Φ q * chartI Φ q = mulI d * fibreDeriv Φ q ∧ chartI Φ q * chartI Φ q = -1 := by
  have hu := isUnit_of_isInvertible h
  have h1 : fibreDeriv Φ q * chartI Φ q = mulI d * fibreDeriv Φ q := by
    rw [chartI_eq, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  refine ⟨h1, hu.mul_left_cancel ?_⟩
  have hII : mulI d * mulI d = -1 := ContinuousLinearMap.ext fun v => by
    change Complex.I • Complex.I • v = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [← mul_assoc, h1, mul_assoc, h1, ← mul_assoc, hII]
  exact (Commute.neg_one_left (fibreDeriv Φ q)).eq

variable (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)

include h in
/-- The chart family is differentiable on its source. -/
theorem mdifferentiableAt_chart {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ V) :
    MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q :=
  (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).mdifferentiableAt (by simp)

include h in
/-- Beyond `R` the derivatives of a chart family along the fibre do not depend on `t`. -/
theorem static_fibreDeriv {s t t' : ℝ} {v : Fin d → ℂ} (hq : ((s, t), v) ∈ V)
    (ht : R < t ∧ R < t' ∨ t < -R ∧ t' < -R) :
    fibreDeriv Φ ((s, t'), v) = fibreDeriv Φ ((s, t), v) ∧
      ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
        chartA Φ J ((s, t'), v) = chartA Φ J ((s, t), v) := by
  have hq' : ((s, t'), v) ∈ V := by
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [(h.static_pos _ _ hq h1 h2).1, (h.static_neg _ _ hq h1 h2).1]
  set q' : (ℝ × ℝ) × (Fin d → ℂ) := ((s, t'), v) with hq'def
  have hτ : q'.1 + (0, t - t') = (s, t) := by simp [hq'def]
  have hmd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q'.1 + (0, t - t'), q'.2) := by
    rw [hτ]
    exact mdifferentiableAt_chart h hq
  have hev : Φ =ᶠ[𝓝 q'] fun q => Φ (q.1 + (0, t - t'), q.2) := by
    have hc : Continuous fun q : (ℝ × ℝ) × (Fin d → ℂ) => q.1.2 :=
      continuous_snd.comp continuous_fst
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · filter_upwards [h.isOpen_source.mem_nhds hq', hc.continuousAt.eventually (lt_mem_nhds h2),
        (hc.add continuous_const).continuousAt.eventually
          (lt_mem_nhds (show R < q'.1.2 + (t - t') by simpa [hq'def] using h1))] with q hqV hqR hqR'
      have e := (h.static_pos q _ hqV hqR hqR').2
      rw [e]
      exact congrArg Φ (by simp [Prod.ext_iff])
    · filter_upwards [h.isOpen_source.mem_nhds hq', hc.continuousAt.eventually (gt_mem_nhds h2),
        (hc.add continuous_const).continuousAt.eventually
          (gt_mem_nhds (show q'.1.2 + (t - t') < -R by simpa [hq'def] using h1))] with q hqV hqR
              hqR'
      have e := (h.static_neg q _ hqV hqR hqR').2
      rw [e]
      exact congrArg Φ (by simp [Prod.ext_iff])
  refine ⟨ContinuousLinearMap.ext fun w => ?_, fun J => ?_⟩
  · have := mfderiv_congr_translate hmd hev ((0, w) : (ℝ × ℝ) × (Fin d → ℂ))
    rw [hτ] at this
    exact this
  · have := chartA_congr_translate (J := J) hmd hev
    rwa [hτ] at this

include h in
/-- The points of the strip times a closed ball of radius less than `ρ` lie in the source. -/
theorem mem_source {r : ℝ} (hr : r < ρ) {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hq : q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r) : q ∈ V :=
  h.subset_source ⟨hq.1, closedBall_subset_ball hr hq.2⟩

include h in
/-- Near an end the zero section is constant, so the coefficient of order zero is made from the
derivative in `s` only, and its derivative in the fibre at zero is `D⁻¹ D'` for the fibre
derivative `D`. -/
theorem hasFDerivAt_chartB_end [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {s t : ℝ} {z : X}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : R < t ∧ z = y ∨ t < -R ∧ z = x) :
    ∃ D' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      HasDerivAt (fun a => fibreDeriv Φ ((a, t), 0)) D' s ∧
      ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
        HasFDerivAt (fun v => chartB Φ J ((s, t), v))
          (Ring.inverse (fibreDeriv Φ ((s, t), 0)) * D') 0 := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set q₀ : (ℝ × ℝ) × (Fin d → ℂ) := ((s, t), 0) with hq₀
  have hq₀V : q₀ ∈ V := h.subset_source ⟨⟨hs, trivial⟩, mem_ball_self h.radius_pos⟩
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ with hg
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source ∩
    {q | R < q.1.2 ∧ z = y ∨ q.1.2 < -R ∧ z = x} with hU
  have hUo : IsOpen U := by
    refine (h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source
      (chartAt (Fin d → ℂ) z).open_source).inter ?_
    have hc : Continuous fun q : (ℝ × ℝ) × (Fin d → ℂ) => q.1.2 :=
      continuous_snd.comp continuous_fst
    exact ((isOpen_lt continuous_const hc).inter isOpen_const).union
      ((isOpen_lt hc continuous_const).inter isOpen_const)
  have hzero : ∀ a t', ((a, t'), (0 : Fin d → ℂ)) ∈ V → (R < t' ∧ z = y ∨ t' < -R ∧ z = x) →
      Φ ((a, t'), 0) = z := fun a t' hV ht' => by
    rcases ht' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    exacts [h.zero_pos _ hV h1, h.zero_neg _ hV h1]
  have hq₀U : q₀ ∈ U := ⟨⟨hq₀V, by
    rw [mem_preimage, hzero s t hq₀V ht]; exact mem_chart_source _ _⟩, ht⟩
  have hgs : ContDiffOn ℝ ∞ g U :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (h.contMDiffOn.mono (inter_subset_left.trans inter_subset_left)) fun q hq => hq.1.2)
  set H := fderiv ℝ g with hH
  have hHs : ContDiffOn ℝ ∞ H U := hgs.fderiv_of_isOpen hUo le_rfl
  have hHd : HasFDerivAt H (fderiv ℝ H q₀) q₀ :=
    ((hHs.contDiffAt (hUo.mem_nhds hq₀U)).differentiableAt (by simp)).hasFDerivAt
  have hsymm : ∀ a b, fderiv ℝ H q₀ a b = fderiv ℝ H q₀ b a := fun a b =>
    ((hgs.contDiffAt (hUo.mem_nhds hq₀U)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) a b)
  set e : (ℝ × ℝ) × (Fin d → ℂ) := ((1, 0), 0) with he
  set inrE := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ) with hinr
  -- the fibre derivative and the derivative in `s`
  have hL : ∀ q ∈ U, ∀ w, H q w = (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (Φ q))
        (flatDeriv Φ q w) := fun q hq w =>
    fderiv_extChartAt_comp (mdifferentiableAt_chart h hq.1.1) hq.1.2 w
  have hfix : ∀ a, ((a, t), (0 : Fin d → ℂ)) ∈ U →
      (H ((a, t), 0)).comp inrE = fibreDeriv Φ ((a, t), 0) := fun a ha => by
    refine ContinuousLinearMap.ext fun w => (hL _ ha _).trans ?_
    exact mfderiv_extChartAt_apply (hzero a t ha.1.1 ht) _
  set D' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (fderiv ℝ H q₀ e).comp inrE with hD'
  have hline : HasDerivAt (fun a : ℝ => ((a, t), (0 : Fin d → ℂ))) e s :=
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).prodMk (hasDerivAt_const s _)
  have hDd : HasDerivAt (fun a => fibreDeriv Φ ((a, t), 0)) D' s := by
    have h1 := hHd.comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun a => (H ((a, t), 0)).comp inrE) D' s :=
      (((ContinuousLinearMap.compL ℝ (Fin d → ℂ) ((ℝ × ℝ) × (Fin d → ℂ)) (Fin d → ℂ)).flip
        inrE).hasFDerivAt.comp_hasDerivAt s h1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hline.continuousAt.preimage_mem_nhds (hUo.mem_nhds hq₀U)] with a ha
    exact (hfix a ha).symm
  refine ⟨D', hDd, fun J => ?_⟩
  have hvert : HasFDerivAt (fun v : Fin d → ℂ => ((s, t), v)) inrE 0 :=
    hasFDerivAt_prodMk_right (s, t) 0
  have hGe : HasFDerivAt (fun v : Fin d → ℂ => H ((s, t), v) e) D' 0 := by
    have h1 := (hHd.comp (0 : Fin d → ℂ) hvert).clm_apply
      (hasFDerivAt_const e (0 : Fin d → ℂ))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [hD', hsymm e]
  have hGe0 : H q₀ e = 0 := by
    have h1 := ((hgs.contDiffAt (hUo.mem_nhds hq₀U)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s hline
    refine h1.unique ((hasDerivAt_const s (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)).congr_of_eventuallyEq
        ?_)
    filter_upwards [hline.continuousAt.preimage_mem_nhds (hUo.mem_nhds hq₀U)] with a ha
    simp [hg, hzero a t ha.1.1 ht]
  set A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun v =>
    ((H ((s, t), v)).comp inrE).inverse with hA
  have hA0 : A 0 = Ring.inverse (fibreDeriv Φ q₀) := by
    simp only [hA]
    rw [hfix s hq₀U, ContinuousLinearMap.ringInverse_eq_inverse]
  have hinv₀ : ((H q₀).comp inrE).IsInvertible := by
    rw [hfix s hq₀U]
    exact h.isInvertible _ hq₀V
  have hAd : DifferentiableAt ℝ A 0 := by
    have h1 : DifferentiableAt ℝ (fun v : Fin d → ℂ => (H ((s, t), v)).comp inrE) 0 :=
      (hHd.comp (0 : Fin d → ℂ) hvert).differentiableAt.clm_comp (differentiableAt_const _)
    exact ((hinv₀.contDiffAt_map_inverse (n := ∞)).differentiableAt (by simp)).comp
      (0 : Fin d → ℂ) h1
  have hprod := hAd.hasFDerivAt.clm_apply hGe
  refine (hprod.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [hvert.continuousAt.preimage_mem_nhds (hUo.mem_nhds hq₀U)] with v hv
    have hv' : ((s, t), v) ∈ U := hv
    have hb : baseDeriv Φ ((s, t), v) (0, 1) = 0 := by
      have hcurve : HasFDerivAt (fun a : ℝ => (((s, a), v) : (ℝ × ℝ) × (Fin d → ℂ)))
          (ContinuousLinearMap.toSpanSingleton ℝ ((((0 : ℝ), (1 : ℝ)), (0 : Fin d → ℂ)))) t := by
        exact (((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).prodMk
          (hasDerivAt_const t v)).hasFDerivAt
      have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
        (I'' := 𝓘(ℝ, Fin d → ℂ)) t (mdifferentiableAt_chart h hv'.1.1)
        hcurve.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, hcurve.fderiv] at hc
      have hk : (fun a : ℝ => Φ ((s, a), v)) =ᶠ[𝓝 t] fun _ => Φ ((s, t), v) := by
        rcases ht with ⟨h1, -⟩ | ⟨h1, -⟩
        · filter_upwards [lt_mem_nhds h1] with a ha
          exact ((h.static_pos ((s, t), v) a hv'.1.1 h1 ha).2).symm
        · filter_upwards [gt_mem_nhds h1] with a ha
          exact ((h.static_neg ((s, t), v) a hv'.1.1 h1 ha).2).symm
      have hk' := hk.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin d → ℂ))
      rw [mfderiv_const] at hk'
      have h2 := DFunLike.congr_fun (hc.symm.trans hk') (1 : ℝ)
      refine Eq.trans ?_ h2
      exact congrArg (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ ((s, t), v))
        (one_smul ℝ ((((0 : ℝ), (1 : ℝ)), (0 : Fin d → ℂ)))).symm
    have hco := chart_coefficients_eq (J := J) (mdifferentiableAt_chart h hv'.1.1) hv'.1.2
      (h.isInvertible _ hv'.1.1)
    change chartB Φ J ((s, t), v) = A v (H ((s, t), v) e)
    have hlast : H ((s, t), v) ((0, 1), 0) = 0 := by
      rw [hL _ hv']
      exact (congrArg _ hb).trans (map_zero _)
    rw [hco.2.2]
    simp only [hA, hH, he] at hlast ⊢
    rw [hlast, map_zero, add_zero]
  · rw [show H ((s, t), (0 : Fin d → ℂ)) e = 0 from hGe0]
    ext w : 1
    simp [hA0, hq₀]

section Model

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {q : (Fin d → S) → X}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib hbij in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- On an edge the real vectors are totally real and their images span the tangent space of the
torus. -/
theorem edge_facts {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {p : ℝ × ℝ} {v : Fin d → ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (p, v))
    (hinv : (fibreDeriv Φ (p, v)).IsInvertible) (hρ : v ∈ ball (0 : Fin d → ℂ) ρ)
    (hvr : ∀ k, (v k).im = 0)
    (hT : ∀ u ∈ ball (0 : Fin d → ℂ) ρ, u ∈ realVectors d →
      Φ (p, u) ∈ torus.model q fun k => range (c k)) :
    IsUnit (edgeMap (chartI Φ (p, v))) ∧ ∃ σ : Fin d → Circle, q (fun i => c i (σ i)) = Φ (p, v) ∧
      ∀ w, (∃ u : Fin d → ℂ, (∀ k, (u k).im = 0) ∧ fibreDeriv Φ (p, v) u = w) ↔
        ∃ δ : Fin d → ℝ, torusVector q c σ (fun k => (δ k : ℂ)) = w := by
  obtain ⟨hg, hgd⟩ := flatDeriv_slice hΦ
  obtain ⟨P, hP, hPq⟩ := hT v hρ hvr
  choose σ hσ using hP
  have hσq : q (fun i => c i (σ i)) = Φ (p, v) := by rw [funext hσ]; exact hPq
  have hinj : Function.Injective (flatDeriv (E := Fin d → ℂ) (fun u => Φ (p, u)) v) := by
    rw [hgd]
    exact hinv.bijective.1
  have hmem : ∀ᶠ u in 𝓝 v, (∀ k, (u k).im = 0) →
      Φ (p, u) ∈ torus.model q fun k => range (c k) := by
    filter_upwards [isOpen_ball.mem_nhds hρ] with u hu hur
    exact hT u hu hur
  refine ⟨isUnit_of_injective fun w hw => ?_, σ, hσq, fun w => ?_⟩
  · have hre : ∀ k, (realPart d w k).im = 0 := fun k => by simp
    have him : ∀ k, (imagPart d w k).im = 0 := fun k => by simp
    have h0 : fibreDeriv Φ (p, v) (realPart d w) +
        Complex.I • fibreDeriv Φ (p, v) (imagPart d w) = 0 := by
      have h1 := congrArg (fibreDeriv Φ (p, v)) hw
      rw [map_zero, edgeMap, add_apply, map_add] at h1
      refine Eq.trans ?_ h1
      congr 1
      exact (DFunLike.congr_fun (fibreDeriv_mul_chartI hinv).1 (imagPart d w)).symm
    rw [← hgd] at h0
    obtain ⟨e1, e2⟩ := flatDeriv_totallyReal hq hfib hbij hc hg hinj hvr hmem hσq hre him h0
    funext k
    exact Complex.ext (by simpa using congrArg Complex.re (congrFun e1 k))
      (by simpa using congrArg Complex.re (congrFun e2 k))
  · have := flatDeriv_real_iff hq hfib hbij hc hg hinj hvr hmem hσq w
    rwa [hgd] at this

omit [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The preimages of the real vectors under a frame on an edge form a path of totally real
subspaces. -/
theorem isTotallyRealPath_edge {Θ I : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hΘs : ContDiff ℝ ∞ Θ) (hΘu : ∀ t, IsUnit (Θ t)) (hΘI : ∀ t, Θ t * mulI d = I t * Θ t)
    (hI : ∀ t, IsUnit (edgeMap (I t))) :
    IsTotallyRealPath fun t => (CR.realSubspace d).comap (Θ t).toLinearMap := by
  classical
  have hinv : ContDiff ℝ ∞ fun t => Ring.inverse (Θ t) :=
    contDiffOn_univ.1 (contDiffOn_ringInverse hΘs.contDiffOn fun t _ => hΘu t)
  have hΘi : ∀ t v, Θ t (Ring.inverse (Θ t) v) = v := fun t v =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hΘu t)) v
  have hiΘ : ∀ t v, Ring.inverse (Θ t) (Θ t v) = v := fun t v =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hΘu t)) v
  have hli : LinearIndependent ℝ fun k => (Pi.single k 1 : Fin d → ℂ) :=
    (Pi.linearIndependent_single_one (Fin d) ℂ).restrict_scalars' ℝ
  have hspan : ∀ t, Submodule.span ℝ
      (range fun k => Ring.inverse (Θ t) (Pi.single k (1 : ℂ))) =
      (CR.realSubspace d).comap (Θ t).toLinearMap := fun t => by
    refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨k, rfl⟩ j
      change (Θ t (Ring.inverse (Θ t) (Pi.single k (1 : ℂ))) j).im = 0
      rw [hΘi]
      by_cases hj : j = k
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    · rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun k => (Θ t v k).re, ?_⟩
      conv_rhs => rw [← hiΘ t v]
      simp only [← map_smul, ← map_sum]
      congr 1
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne' hk])
        (by simp)]
      refine Complex.ext (by simp) ?_
      simpa using (hv j).symm
  refine ⟨fun t => ⟨?_, fun v hv hIv => ?_⟩, _, contDiff_pi.2 fun k =>
    hinv.clm_apply contDiff_const, hspan⟩
  · change Module.finrank ℝ ((CR.realSubspace d).comap (Θ t).toLinearMap :
      Submodule ℝ (Fin d → ℂ)) = d
    rw [← hspan t, finrank_span_eq_card (b := fun k => Ring.inverse (Θ t) (Pi.single k (1 : ℂ)))
      (hli.map' (Ring.inverse (Θ t)).toLinearMap (LinearMap.ker_eq_bot.2
        (ContinuousLinearMap.isUnit_iff_bijective.1 (hΘu t).ringInverse).1)), Fintype.card_fin]
  · have hIw : ∀ k, (I t (Θ t v) k).im = 0 := by
      rw [show I t (Θ t v) = Θ t (Complex.I • v) from (DFunLike.congr_fun (hΘI t) v).symm]
      exact hIv
    set w := Θ t v with hw
    have hz : edgeMap (I t) (-(I t w) + Complex.I • w) = 0 := by
      have e1 : realPart d (-(I t w) + Complex.I • w) = -(I t w) := funext fun k =>
        Complex.ext (by simp [show (w k).im = 0 from hv k]) (by simp [hIw k])
      have e2 : imagPart d (-(I t w) + Complex.I • w) = w := funext fun k =>
        Complex.ext (by simp [hIw k]) (by simp [show (w k).im = 0 from hv k])
      rw [edgeMap, add_apply, ContinuousLinearMap.comp_apply, e1, e2,
        neg_add_cancel]
    have h0 := (ContinuousLinearMap.isUnit_iff_bijective.1 (hI t)).1 (hz.trans (map_zero _).symm)
    have hw0 : w = 0 := funext fun k => Complex.ext
      (by simpa [hIw k] using congrArg Complex.im (congrFun h0 k)) (hv k)
    rw [← hiΘ t v, ← hw, hw0, map_zero]

include hq hfib hbij in
/-- **The index bridge.** In a chart family along a disc between two generators there is a smooth
frame for the multiplication by `i` that keeps real vectors on the edges, does not depend on `t`
near the ends and carries there the derivative of the term of order zero at the zero section to
multiplication by `i φ`, for every path; the floors of `φ / π` differ by the Maslov index of the
class of every disc that is a section of the family. -/
theorem exists_bridge_model [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hd : 1 ≤ d) {a b : Fin d → Circle →
    S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (h : TR.IsDiscChart (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      x y Φ Ψ V W ρ R)
    (hx : x ∈ (torus.model q fun k => range (a k)) ∩ torus.model q fun k => range (b k))
    (hy : y ∈ (torus.model q fun k => range (a k)) ∩ torus.model q fun k => range (b k))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ρ) :
    ∃ (Q : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) (φp φm : Fin d → ℝ),
      R < T ∧ ContDiffOn ℝ ∞ Q ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r) ∧
      (∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin d → ℂ) r,
        IsUnit (Q z) ∧ Q z * mulI d = chartI Φ z * Q z) ∧
      (∀ s v t, T ≤ t → Q ((s, t), v) = Q ((s, T), v)) ∧
      (∀ s v t, t ≤ -T → Q ((s, t), v) = Q ((s, -T), v)) ∧
      (∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ k, (v k).im = 0) → ∀ u, (∀ k, (Q ((j, t), v) u k).im = 0) ↔ ∀ k, (u k).im = 0) ∧
      (∀ k, ∀ n : ℤ, φp k ≠ n * π ∧ φm k ≠ n * π) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (φ : Fin d → ℝ), T ≤ t ∧ φ = φp ∨ t ≤ -T ∧ φ = φm →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X, ∃ Q' B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
          HasDerivWithinAt (fun s' => Q ((s', t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun v => chartB Φ J ((s, t), v)) B 0 ∧
          ∀ v, Q' v + B (Q ((s, t), 0) v) = Q ((s, t), 0) fun k => (φ k * Complex.I) * v k) ∧
      ∀ (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk
          (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k)) x y u})
        (ξ : ℝ × ℝ → Fin d → ℂ), IsBallSection ρ ξ →
        (∀ p ∈ strip, stripForm u.1 p = Φ (p, ξ p)) → ∀ ν : ℤ,
          HasClassMaslovIndex q (fun k => range (a k)) (fun k => range (b k))
            (Quot.mk _ u : WhitneyClass (torus.model q fun k => range (a k))
              (torus.model q fun k => range (b k)) x y) ν ↔
            ν = ∑ k, ⌊φp k / π⌋ - ∑ k, ⌊φm k / π⌋ := by
  set B₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r with hB₀
  have hV : ∀ z ∈ B₀, z ∈ V := fun z hz => mem_source h hr hz
  have hmem : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → (p, (0 : Fin d → ℂ)) ∈ B₀ := fun p hp =>
    ⟨⟨hp, trivial⟩, mem_closedBall_self hr0⟩
  have hR := h.time_nonneg
  set D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => fibreDeriv Φ (p, 0) with hD
  have hDu : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → IsUnit (D p) := fun p hp =>
    isUnit_of_isInvertible (h.isInvertible _ (hV _ (hmem p hp)))
  -- the structures
  have hIs : ContDiffOn ℝ ∞ (chartI Φ) B₀ :=
    ((contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible
      (J := fun _ _ => mulI d) ComplexStructurePath.isAlmostComplexPath_smul_I).1).mono fun z hz =>
          ⟨hV z hz, hz.1.1⟩
  have hI2 : ∀ z ∈ B₀, chartI Φ z * chartI Φ z = -1 := fun z hz =>
    (fibreDeriv_mul_chartI (h.isInvertible _ (hV z hz))).2
  -- the ends
  have hend : ∀ {t₀ : ℝ} {z : X}, R < t₀ ∧ z = y ∨ t₀ < -R ∧ z = x →
      ContDiffOn ℝ ∞ (fun s => Ring.inverse (D (s, t₀))) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Ring.inverse (D (s, t₀))) ∧
        Ring.inverse (D (s, t₀)) * mulI d =
          chartI Φ ((s, t₀), 0) * Ring.inverse (D (s, t₀)) := by
    intro t₀ z ht₀
    refine ⟨contDiffOn_ringInverse ?_ fun s hs => hDu (s, t₀) hs, fun s hs => ?_⟩
    · have hz : ∀ s ∈ Icc (0 : ℝ) 1, Φ ((s, t₀), 0) = z := fun s hs => by
        rcases ht₀ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        exacts [h.zero_pos _ (hV _ (hmem _ hs)) h1, h.zero_neg _ (hV _ (hmem _ hs)) h1]
      set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source
      have hUo : IsOpen U := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source
        (chartAt (Fin d → ℂ) z).open_source
      have hgs : ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) U :=
        contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
          (h.contMDiffOn.mono inter_subset_left) fun w hw => hw.2)
      refine (((hgs.fderiv_of_isOpen hUo le_rfl).clm_comp (contDiffOn_const
        (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)))).comp
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
        fun s hs => ⟨hV _ (hmem (s, t₀) hs), by
          simp only [mem_preimage, id, hz s hs]; exact mem_chart_source _ _⟩).congr fun s hs => ?_
      refine ContinuousLinearMap.ext fun w => ?_
      symm
      refine (fderiv_extChartAt_comp (mdifferentiableAt_chart h (hV _ (hmem _ hs))) (by
        simp only [id, hz s hs]; exact mem_chart_source _ _) _).trans ?_
      exact mfderiv_extChartAt_apply (hz s hs) _
    · refine ⟨(hDu (s, t₀) hs).ringInverse, ?_⟩
      exact (mul_ringInverse_of_intertwines (hDu (s, t₀) hs)
        (fibreDeriv_mul_chartI (h.isInvertible _ (hV _ (hmem _ hs)))).1).symm
  obtain ⟨hDps, hDpI⟩ := hend (t₀ := R + 1) (z := y) (Or.inl ⟨by linarith, rfl⟩)
  obtain ⟨hDms, hDmI⟩ := hend (t₀ := -(R + 1)) (z := x) (Or.inr ⟨by linarith, rfl⟩)
  obtain ⟨Θ, Kp, Km, hΘs, hΘ, hΘp, hΘm, hKpu, hKmu, hKpI, hKmI, hΘend⟩ :=
    exists_normalised_frame hR hr0 hIs hI2
      (fun s hs v hv t t' ht ht' =>
        ((static_fibreDeriv h (hV _ ⟨⟨hs, trivial⟩, hv⟩) (Or.inl ⟨ht, ht'⟩)).2 _).symm)
      (fun s hs v hv t t' ht ht' =>
        ((static_fibreDeriv h (hV _ ⟨⟨hs, trivial⟩, hv⟩) (Or.inr ⟨ht, ht'⟩)).2 _).symm)
      hDps hDms hDpI hDmI
  -- the edges
  set c : ℝ → Fin d → Circle → S := fun j => if j = 1 then a else b with hc
  have hcj : ∀ j, IsCurveFamily (c j) := fun j => by simp only [hc]; split_ifs <;> assumption
  have hjm : ∀ j : ℝ, j = 0 ∨ j = 1 → j ∈ Icc (0 : ℝ) 1 := fun j hj => by
    rcases hj with rfl | rfl <;> simp
  have hfacts : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (v k).im = 0) → IsUnit (edgeMap (chartI Φ ((j, t), v))) ∧ ∃ σ : Fin d → Circle,
        q (fun i => c j i (σ i)) = Φ ((j, t), v) ∧
        ∀ w, (∃ u : Fin d → ℂ, (∀ k, (u k).im = 0) ∧ fibreDeriv Φ ((j, t), v) u = w) ↔
          ∃ δ : Fin d → ℝ, torusVector q (c j) σ (fun k => (δ k : ℂ)) = w := by
    intro j hj t v hv hvr
    have hzV := hV ((j, t), v) ⟨⟨hjm j hj, trivial⟩, hv⟩
    refine edge_facts hq hfib hbij (hcj j) (mdifferentiableAt_chart h hzV)
      (h.isInvertible _ hzV) (closedBall_subset_ball hr hv) hvr fun u hu hur => ?_
    rcases hj with rfl | rfl
    · simpa [hc] using (h.edge_zero t u hu).2 hur
    · simpa [hc] using (h.edge_one t u hu).2 hur
  obtain ⟨Θ', hΘ's, hΘ', hΘ'p, hΘ'm, hΘ'0, hΘ'e⟩ := exists_edge_frame hI2 hΘs hΘ hΘp hΘm
    fun j hj t v hv hvr => (hfacts j hj t v hv hvr).1
  set F : ℝ → ℝ → Submodule ℝ (Fin d → ℂ) := fun j t =>
    (CR.realSubspace d).comap (Θ' ((j, t), 0)).toLinearMap with hF
  set Fr : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => D p * Θ' (p, 0) with hFr
  have hFrI : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → IsUnit (Fr p) ∧ Commute (Fr p) (mulI d) :=
    fun p hp => by
      obtain ⟨hu, hi⟩ := hΘ' _ (hmem p hp)
      refine ⟨(hDu p hp).mul hu, ?_⟩
      simp only [hFr, hD, Commute, SemiconjBy, mul_assoc, hi]
      rw [← mul_assoc, (fibreDeriv_mul_chartI (h.isInvertible _ (hV _ (hmem p hp)))).1, mul_assoc]
  have hFrP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R + 2 ≤ t → Fr (s, t) = Kp := fun s hs t ht => by
    have e1 : D (s, t) = D (s, R + 1) :=
      (static_fibreDeriv h (hV _ (hmem (s, R + 1) hs))
        (Or.inl ⟨by linarith, by linarith⟩)).1
    simp only [hFr, hΘ'p s 0 t ht, hΘ'0 (s, R + 2) hs hr0, (hΘend s hs).1, e1]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hDu (s, R + 1) hs), one_mul]
  have hFrM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t ≤ -(R + 2) → Fr (s, t) = Km := fun s hs t ht => by
    have e1 : D (s, t) = D (s, -(R + 1)) :=
      (static_fibreDeriv h (hV _ (hmem (s, -(R + 1)) hs))
        (Or.inr ⟨by linarith, by linarith⟩)).1
    simp only [hFr, hΘ'm s 0 t ht, hΘ'0 (s, -(R + 2)) hs hr0, (hΘend s hs).2, e1]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hDu (s, -(R + 1)) hs), one_mul]
  have hFmem : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t, ∃ σ : Fin d → Circle,
      q (fun i => c j i (σ i)) = Φ ((j, t), 0) ∧ ∀ v, v ∈ F j t ↔
        ∃ δ : Fin d → ℝ, torusVector q (c j) σ (fun k => (δ k : ℂ)) = Fr (j, t) v := by
    intro j hj t
    obtain ⟨-, σ, hσ, hiff⟩ := hfacts j hj t 0 (mem_closedBall_self hr0) fun k => by simp
    refine ⟨σ, hσ, fun v => ?_⟩
    rw [← hiff]
    refine ⟨fun hv => ⟨_, hv, rfl⟩, fun ⟨u, hu, he⟩ => ?_⟩
    have := (h.isInvertible _ (hV _ (hmem (j, t) (hjm j hj)))).bijective.1
      (show fibreDeriv Φ ((j, t), 0) u = fibreDeriv Φ ((j, t), 0) (Θ' ((j, t), 0) v) from he)
    subst this
    exact hu
  have hpath : ∀ j : ℝ, j = 0 ∨ j = 1 → IsTotallyRealPath (F j) := fun j hj => by
    refine isTotallyRealPath_edge (I := fun t => chartI Φ ((j, t), 0)) ?_
      (fun t => (hΘ' _ (hmem (j, t) (hjm j hj))).1)
      (fun t => (hΘ' _ (hmem (j, t) (hjm j hj))).2)
      fun t => (hfacts j hj t 0 (mem_closedBall_self hr0) fun k => by simp).1
    exact contDiffOn_univ.1 (hΘ's.comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn
      fun t _ => hmem (j, t) (hjm j hj))
  -- the angles at the ends
  have hang : ∀ {z : X} {K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {l : Filter ℝ} [l.NeBot],
      IsUnit K → Commute K (mulI d) →
      (∀ j : ℝ, j = 0 ∨ j = 1 → ∀ᶠ t in l, Φ ((j, t), 0) = z ∧ Fr (j, t) = K) →
      ∃ (θ : Fin d → ℝ) (Θz : ℝ), HasEndAngles (F 0) (F 1) l θ ∧
        IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) z Θz ∧
        ∑ k, θ k = d * π - Θz := by
    intro z K l _ hK hKI hev
    have hσe : ∀ j : ℝ, j = 0 ∨ j = 1 → ∃ σ : Fin d → Circle,
        q (fun i => c j i (σ i)) = z ∧ ∀ᶠ t in l, ∀ v, v ∈ F j t ↔
          ∃ δ : Fin d → ℝ, torusVector q (c j) σ (fun k => (δ k : ℂ)) = K v := by
      intro j hj
      choose σ hσ hiff using hFmem j hj
      obtain ⟨t₀, ht₀⟩ := (hev j hj).exists
      refine ⟨σ t₀, (hσ t₀).trans ht₀.1, ?_⟩
      filter_upwards [hev j hj] with t ht
      have : σ t = σ t₀ := (isClosedEmbedding_torus hq hfib (hcj j)).injective
        ((hσ t).trans (ht.1.trans (((hσ t₀).trans ht₀.1).symm)))
      intro v
      rw [hiff t v, this, ht.2]
    obtain ⟨σb, hσb, hF0⟩ := hσe 0 (Or.inl rfl)
    obtain ⟨σa, hσa, hF1⟩ := hσe 1 (Or.inr rfl)
    simp only [hc, zero_ne_one, if_false, if_true] at hσa hσb hF0 hF1
    exact exists_endAngles hq hfib hbij ha hb hab hσa hσb
      (ContinuousLinearMap.isUnit_iff_bijective.1 hK).1
      (fun v => DFunLike.congr_fun hKI.eq v) hF0 hF1
  obtain ⟨θp, Θy, hθp, hcy, hsp⟩ := hang (z := y) (l := atTop) hKpu hKpI fun j hj => by
    filter_upwards [eventually_ge_atTop (R + 2)] with t ht
    exact ⟨h.zero_pos _ (hV _ (hmem _ (hjm j hj))) (by show R < t; linarith),
      hFrP j (hjm j hj) t ht⟩
  obtain ⟨θm, Θx, hθm, hcx, hsm⟩ := hang (z := x) (l := atBot) hKmu hKmI fun j hj => by
    filter_upwards [eventually_le_atBot (-(R + 2))] with t ht
    exact ⟨h.zero_neg _ (hV _ (hmem _ (hjm j hj))) (by show t < -R; linarith),
      hFrM j (hjm j hj) t ht⟩
  -- the gauge
  obtain ⟨a₀, a₁, M, Em, Ep, φm, φp, T₁, ha₀, ha₁, hT₁, hMs, hMd, hM0, hM1, hMm, hMp, hφm, hφp,
    hind⟩ := CR.exists_gauge hd (hpath 0 (Or.inl rfl)) (hpath 1 (Or.inr rfl)) hθp hθm
  obtain ⟨G, hG, hGM⟩ := CR.exists_field_of_matrix hMs
  have hGu : ∀ p, IsUnit (G p) := fun p => isUnit_of_injective fun v hv => by
    rw [hGM] at hv
    exact Matrix.eq_zero_of_mulVec_eq_zero (hMd p) hv
  have hGI : ∀ p, Commute (G p) (mulI d) := fun p => ContinuousLinearMap.ext fun v => by
    change G p (Complex.I • v) = Complex.I • G p v
    rw [hGM, hGM, Matrix.mulVec_smul]
  set T := max (T₁ + 1) (R + 2) with hT
  have hT1 : T₁ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hT2 : R + 2 ≤ T := le_max_right _ _
  have hGp : ∀ s t, T₁ ≤ t → G (s, t) = G (s, T) := fun s t ht =>
    ContinuousLinearMap.ext fun v => by rw [hGM, hGM, hMp s t ht, hMp s T hT1.le]
  have hGm : ∀ s t, t ≤ -T₁ → G (s, t) = G (s, -T) := fun s t ht =>
    ContinuousLinearMap.ext fun v => by rw [hGM, hGM, hMm s t ht, hMm s (-T) (by linarith)]
  refine ⟨fun z => Θ' z * G z.1, T, φp, φm, by linarith,
    hΘ's.clm_comp (hG.comp contDiff_fst).contDiffOn, fun z hz => ⟨(hΘ' z hz).1.mul (hGu _), ?_⟩,
    fun s v t ht => ?_, fun s v t ht => ?_, fun j hj t v hv hvr u => ?_,
    fun k n => ⟨hφp k n, hφm k n⟩, fun s hs t φ htφ J => ?_, fun u ξ hξ hu ν => ?_⟩
  · rw [mul_assoc, (hGI _).eq, ← mul_assoc, (hΘ' z hz).2, mul_assoc]
  · simp only [hΘ'p s v t (by linarith), hΘ'p s v T hT2, hGp s t (by linarith)]
  · simp only [hΘ'm s v t (by linarith), hΘ'm s v (-T) (by linarith), hGm s t (by linarith)]
  · refine (hΘ'e j hj t v hv hvr (G (j, t) u)).trans ?_
    change G (j, t) u ∈ F j t ↔ _
    rw [hGM]
    rcases hj with rfl | rfl
    exacts [hM0 t u, hM1 t u]
  · -- the ends
    obtain ⟨S', hS', ht', E', hE', z, hzR, Kz, hKz⟩ : ∃ S' : Set ℝ, IsOpen S' ∧ t ∈ S' ∧
        ∃ E' : Matrix (Fin d) (Fin d) ℂ, (∀ s, ∀ t ∈ S', M (s, t) =
          E' * Matrix.diagonal fun k => Complex.exp ((s * φ k : ℝ) * Complex.I)) ∧
        ∃ z, (R < t ∧ z = y ∨ t < -R ∧ z = x) ∧
        ∃ Kz, ∀ s ∈ Icc (0 : ℝ) 1, Fr (s, t) = Kz := by
      rcases htφ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact ⟨Ioi T₁, isOpen_Ioi, mem_Ioi.2 (by linarith), Ep, fun s t ht => hMp s t ht.le, y,
          Or.inl ⟨by linarith, rfl⟩, Kp, fun s hs => hFrP s hs t (by linarith)⟩
      · exact ⟨Iio (-T₁), isOpen_Iio, mem_Iio.2 (by linarith), Em, fun s t ht => hMm s t ht.le, x,
          Or.inr ⟨by linarith, rfl⟩, Km, fun s hs => hFrM s hs t (by linarith)⟩
    obtain ⟨D', hD'd, hB⟩ := hasFDerivAt_chartB_end h hs hzR
    have hGt : fderiv ℝ G (s, t) (0, 1) = 0 := by
      refine ((hG.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique
        ((hasDerivAt_const t (G (s, t))).congr_of_eventuallyEq ?_)
      filter_upwards [hS'.mem_nhds ht'] with t₁ ht₁
      exact ContinuousLinearMap.ext fun v => by
        simp only [Function.comp_apply, hGM, hE' s t₁ ht₁, hE' s t ht']
    have hGs : HasDerivAt (fun a => G (a, t)) (fderiv ℝ G (s, t) (1, 0)) s :=
      (hG.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    refine ⟨_, _, (hasDerivWithinAt_inverse_mul_mul (f := fun a => D (a, t))
        hD'd.hasDerivWithinAt (hDu (s, t) hs) Kz hGs.hasDerivWithinAt).congr_of_mem
      (fun s' hs' => ?_) hs, hB J, fun v => ?_⟩
    · simp only [← hKz s' hs', hFr, ← mul_assoc, Ring.inverse_mul_cancel _ (hDu (s', t) hs'),
        one_mul]
    · have hQ0 : Θ' ((s, t), 0) = Ring.inverse (D (s, t)) * Kz := by
        simp only [← hKz s hs, hFr, ← mul_assoc, Ring.inverse_mul_cancel _ (hDu (s, t) hs),
          one_mul]
      have hend' := CR.fderiv_field_end hG hGM hS' hE' s ht' v
      rw [hGt] at hend'
      simp only [zero_apply, smul_zero, add_zero] at hend'
      simp only [hQ0, hD, add_apply, neg_apply,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hend']
      abel
  · -- the index
    set ξ₀ : ℝ × ℝ → Fin d → ℂ := fun _ => 0 with hξ₀
    have hξ₀b : IsBallSection ρ ξ₀ :=
      ⟨continuousOn_const, fun p _ => mem_ball_self h.radius_pos, fun t k => by simp [hξ₀],
        fun t k => by simp [hξ₀], tendsto_const_nhds, tendsto_const_nhds⟩
    obtain ⟨u₀, hu₀, hu₀w⟩ := exists_whitneyDisk_of_isBallSection h hx hy hξ₀b
    rw [mk_eq_mk_of_isDiscChart (v := ⟨u₀, hu₀⟩) h hξ hξ₀b hu hu₀w]
    have hμ : HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y u₀
        (∑ k, ⌊φp k / π⌋ - ∑ k, ⌊φm k / π⌋) := by
      refine hasMaslovIndex_of_frame hq hfib hbij ha hb (w := fun p => Φ (p, 0)) (F := Fr)
        (T := R + 2) (fun s hs t ht => h.zero_pos _ (hV _ (hmem _ hs)) (by show R < t; linarith))
        (fun s hs t ht => h.zero_neg _ (hV _ (hmem _ hs)) (by show t < -R; linarith))
        (fun p hp => hFrI p hp.1) (fun x₀ p hp hp₀ => ?_) hFrP hFrM ?_ ?_ ha₀ ha₁ hu₀ hu₀w hcx hcy
        ?_
      · set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) x₀).source
        have hUo : IsOpen U := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source
          (chartAt (Fin d → ℂ) x₀).open_source
        have hgs : ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ ∘ Φ) U :=
          contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
            (h.contMDiffOn.mono inter_subset_left) fun w hw => hw.2)
        have hpU : ((p, 0) : (ℝ × ℝ) × (Fin d → ℂ)) ∈ U := ⟨hV _ (hmem p hp.1), hp₀⟩
        have hc0 : Continuous fun p' : ℝ × ℝ => ((p', 0) : (ℝ × ℝ) × (Fin d → ℂ)) := by fun_prop
        have h1 : ContinuousAt (fun p' : ℝ × ℝ => (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ ∘ Φ)
            (p', 0)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) p :=
          ContinuousAt.comp (f := fun p' : ℝ × ℝ => ((p', 0) : (ℝ × ℝ) × (Fin d → ℂ)))
            ((((hgs.fderiv_of_isOpen hUo (m := ∞) le_rfl).clm_comp
                contDiffOn_const).continuousOn).continuousAt
              (hUo.mem_nhds hpU)) hc0.continuousAt
        have h2 : ContinuousWithinAt (fun p' => Θ' (p', 0)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p :=
          ContinuousWithinAt.comp (f := fun p' : ℝ × ℝ => ((p', 0) : (ℝ × ℝ) × (Fin d → ℂ)))
            (hΘ's.continuousOn _ (hmem p hp.1)) hc0.continuousWithinAt fun p' hp' => hmem p' hp'.1
        refine ((h1.continuousWithinAt.mul h2)).congr_of_eventuallyEq_of_mem ?_ hp
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (hc0.continuousAt.preimage_mem_nhds (hUo.mem_nhds hpU))] with p' hp' hp'U
        simp only [hFr, ← mul_assoc]
        congr 1
        refine ContinuousLinearMap.ext fun w => ?_
        symm
        refine (fderiv_extChartAt_comp (mdifferentiableAt_chart h hp'U.1) hp'U.2 _).trans ?_
        rw [mfderiv_extChartAt_eq_change hp'U.2]
        rfl
      · simpa [hc] using hFmem 1 (Or.inr rfl)
      · simpa [hc] using hFmem 0 (Or.inl rfl)
      · rw [hind, mul_div_cancel₀ _ Real.pi_ne_zero, hsp, hsm]
        ring
    obtain ⟨μ, -, huniq⟩ := existsUnique_hasClassMaslovIndex hq hfib hbij ha hb hab
      (Quot.mk _ ⟨u₀, hu₀⟩ : WhitneyClass (torus.model q fun k => range (a k))
        (torus.model q fun k => range (b k)) x y)
    have hcl : HasClassMaslovIndex q (fun k => range (a k)) (fun k => range (b k))
        (Quot.mk _ ⟨u₀, hu₀⟩ : WhitneyClass (torus.model q fun k => range (a k))
          (torus.model q fun k => range (b k)) x y) (∑ k, ⌊φp k / π⌋ - ∑ k, ⌊φm k / π⌋) :=
      ⟨u₀, hu₀, rfl, hμ⟩
    exact ⟨fun hν => (huniq ν hν).trans (huniq _ hcl).symm, fun hν => hν ▸ hcl⟩

end Model

/-- **The index bridge of a pointed diagram.** In every chart family along a disc between two
generators there is a frame with the properties of `exists_bridge_model`. -/
theorem exists_bridge (D : PointedDiagram) {x y : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hy : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : TR.IsDiscChart (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y Φ Ψ V W ρ R)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ρ) :
    ∃ (Q : (ℝ × ℝ) × (Fin D.d → ℂ) → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) (T : ℝ)
      (φp φm : Fin D.d → ℝ),
      R < T ∧ ContDiffOn ℝ ∞ Q ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r) ∧
      (∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin D.d → ℂ) r,
        IsUnit (Q z) ∧ Q z * mulI D.d = chartI Φ z * Q z) ∧
      (∀ s v t, T ≤ t → Q ((s, t), v) = Q ((s, T), v)) ∧
      (∀ s v t, t ≤ -T → Q ((s, t), v) = Q ((s, -T), v)) ∧
      (∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin D.d → ℂ) r,
        (∀ k, (v k).im = 0) → ∀ u, (∀ k, (Q ((j, t), v) u k).im = 0) ↔ ∀ k, (u k).im = 0) ∧
      (∀ k, ∀ n : ℤ, φp k ≠ n * π ∧ φm k ≠ n * π) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (φ : Fin D.d → ℝ), T ≤ t ∧ φ = φp ∨ t ≤ -T ∧ φ = φm →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        ∃ Q' B : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ),
          HasDerivWithinAt (fun s' => Q ((s', t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun v => chartB Φ J ((s, t), v)) B 0 ∧
          ∀ v, Q' v + B (Q ((s, t), 0) v) = Q ((s, t), 0) fun k => (φ k * Complex.I) * v k) ∧
      ∀ (u : {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) //
          IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u})
        (ξ : ℝ × ℝ → Fin D.d → ℂ), IsBallSection ρ ξ →
        (∀ p ∈ strip, stripForm u.1 p = Φ (p, ξ p)) → ∀ ν : ℤ,
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper)
            (Quot.mk _ u : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y)
            ν ↔ ν = ∑ k, ⌊φp k / π⌋ - ∑ k, ⌊φm k / π⌋ := by
  have : IsManifold 𝓘(ℂ, Fin D.d → ℂ) 1 (SymmetricProductSpace D.Surface D.d) :=
    IsManifold.of_le (n := ω) le_top
  exact exists_bridge_model SymmetricProductSpace.contMDiff_mk SymmetricProductSpace.mk_eq_mk_iff
    (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) D.d_pos
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses h hx hy hr0 hr

end FloerAnalysis.IndexBridge
