/-
Frames along a triangle inside it, and sections with compact support there.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.FrameChange
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Two frames along one triangle

Inside the triangle a frame read in a chart is smooth, the operator is local and sections with
compact support are unknowns; deep points of the third end lie near the origin.

## Main results

* `FarFloer.ContactIndependence.exists_forall_norm_cornerPoint_lt`: deep points of the third end
  lie near the origin, uniformly.
* `FarFloer.ContactIndependence.mem_triangleSections_of_eq_zero`: sections with compact support
  inside are unknowns.
* `FarFloer.ContactIndependence.contDiffAt_frameInChart_triangle`: frames are smooth inside.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis Complex

noncomputable section

namespace FarFloer.ContactIndependence

variable {d : ℕ}

/-- Deep points of the third end lie near the origin, uniformly in the abscissa. -/
theorem exists_forall_norm_cornerPoint_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ q : ℝ × ℝ, q.2 ≤ -R → ‖cornerPoint q‖ < ε := by
  have hc : ContinuousAt (fun u : ℂ => equivRealProdCLM (Complex.log u / (I * Real.pi))) 1 :=
    (equivRealProdCLM.continuous.continuousAt).comp
      ((continuousAt_clog (by simp)).div_const _)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨2 / δ + 2, fun q hq => ?_⟩
  have hn : ‖halfPlanePoint q‖ = Real.exp (-(Real.pi * q.2)) := by
    rw [halfPlanePoint, Complex.norm_exp]
    congr 1
    simp
  have h2 : 0 < 2 / δ := div_pos two_pos hδ
  have he := Real.add_one_le_exp (-(Real.pi * q.2))
  have hw : 2 / δ < ‖halfPlanePoint q + 1‖ := by
    have := norm_sub_le (halfPlanePoint q + 1) 1
    rw [add_sub_cancel_right, norm_one] at this
    nlinarith [Real.pi_gt_three]
  have hne : halfPlanePoint q + 1 ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hw
    linarith
  have hd : dist ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)) 1 < δ := by
    rw [dist_eq_norm, div_sub_one hne,
      show halfPlanePoint q - 1 - (halfPlanePoint q + 1) = -2 by ring, norm_div, norm_neg,
      Complex.norm_two, div_lt_iff₀ (h2.trans hw)]
    exact (div_lt_iff₀' hδ).1 hw
  have := h hd
  simp only [Complex.log_one, zero_div, map_zero, dist_zero_right] at this
  exact this

/-- A function that vanishes eventually at an end tends to zero there. -/
theorem convergesAtEnd_zero_of_eventually {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {σ : ℤˣ} {R : ℝ}
    (h : ∀ p ∈ strip, R < ((σ : ℤ) : ℝ) * p.2 → f p = 0) :
    ConvergesAtEnd f (fun _ => 0) σ := fun n => by
  refine ⟨1, one_pos, 0, R + 1, fun p hp hR => ?_⟩
  have he : (fun q => f q - (0 : F)) =ᶠ[𝓝[strip] p] fun _ => (0 : F) := by
    have ho : {q : ℝ × ℝ | R < ((σ : ℤ) : ℝ) * q.2} ∈ 𝓝 p :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd)).mem_nhds
        (show R < ((σ : ℤ) : ℝ) * p.2 by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ho, self_mem_nhdsWithin] with q hq hqs
    rw [sub_zero, h q hqs hq]
  rw [he.iteratedFDerivWithin_eq (by rw [sub_zero]; exact h p hp (by linarith)) n,
    iteratedFDerivWithin_fun_zero]
  simp

/-- The interior of the triangle. -/
theorem mem_triangleStrip_of_mem_interior {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : p ∈ triangleStrip :=
  ⟨⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩, fun h => by
    rw [mem_singleton_iff] at h
    exact hp.1.1.ne' (congrArg Prod.fst h)⟩

/-- A smooth function that vanishes outside a compact rectangle inside the triangle is an
admitted unknown. -/
theorem mem_triangleSections_of_eq_zero {η : ℝ × ℝ → Fin d → ℂ} (hη : ContDiff ℝ ∞ η)
    {a b R : ℝ} (ha : 0 < a) (hb : b < 1)
    (h : ∀ p : ℝ × ℝ, p.1 < a ∨ b < p.1 ∨ R < |p.2| → η p = 0) : η ∈ triangleSections d := by
  refine ⟨⟨fun p hp => h p ?_, hη.contDiffOn,
    convergesAtEnd_zero_of_eventually (R := |R|) fun p _ hR => h p (Or.inr (Or.inr ?_)),
    convergesAtEnd_zero_of_eventually (R := |R|) fun p _ hR => h p (Or.inr (Or.inr ?_)),
    ?_⟩, fun t => ⟨fun k => by simp [h (0, t) (Or.inl ha)],
      fun k => by simp [h (1, t) (Or.inr (Or.inl hb))]⟩⟩
  · by_contra hc
    simp only [not_or, not_lt] at hc
    exact hp (mem_triangleStrip_of_mem_interior
      ⟨⟨ha.trans_le hc.1, hc.2.1.trans_lt hb⟩, mem_univ _⟩)
  · simp at hR
    exact (le_abs_self R).trans_lt (hR.trans_le (neg_le_abs p.2))
  · simp at hR
    exact (le_abs_self R).trans_lt (hR.trans_le (le_abs_self p.2))
  · obtain ⟨R', hR'⟩ := exists_forall_norm_cornerPoint_lt ha
    refine convergesAtEnd_zero_of_eventually (R := R') fun q _ hR => h _ (Or.inl ?_)
    simp at hR
    exact (le_abs_self _).trans_lt ((norm_fst_le _).trans_lt (hR' q (by linarith)))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The operator at a point depends only on the germ of the section there. -/
theorem triangleOperator_congr (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    {ξ η : ℝ × ℝ → Fin d → ℂ} {p : ℝ × ℝ} (h : ξ =ᶠ[𝓝 p] η) :
    triangleOperator r K ξ p = triangleOperator r K η p := by
  have h' := (h.filter_mono nhdsWithin_le_nhds).fderivWithin_eq (𝕜 := ℝ) (s := strip) h.self_of_nhds
  simp only [triangleOperator, h', h.self_of_nhds]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- Inside the triangle the frame, read in a chart, is smooth. -/
theorem contDiffAt_frameInChart_triangle (hr : IsOverTriangle r K ψ) {z : X} {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffAt ℝ ∞ (r.frameInChart z) p ∧
      ∀ᶠ q in 𝓝 p, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
  have hS : triangleStrip ∈ 𝓝 p := Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq => mem_triangleStrip_of_mem_interior hq
  have hsm : ∀ v : Fin d → ℂ, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))
      𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (p, v) :=
    fun v => hr.2.2.1.contMDiffAt (prod_mem_nhds hS univ_mem)
  have hcont : ContinuousAt (fun q => r.map q) p := by
    have h3 := (FiberBundle.continuous_proj (Fin d → ℂ)
      (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).continuousAt.comp (hsm 0).continuousAt
    exact h3.comp (f := fun q => (q, (0 : Fin d → ℂ)))
      (continuous_id.prodMk continuous_const).continuousAt
  have hev : ∀ᶠ q in 𝓝 p, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source :=
    hcont.eventually_mem ((isOpen_extChartAt_source z).mem_nhds hz)
  refine ⟨?_, hev⟩
  obtain ⟨u, hu, huo, hpu⟩ := mem_nhds_iff.1 (Filter.inter_mem hev hS)
  refine (contDiffOn_clm_apply.2 fun v q hq => ?_ : ContDiffOn ℝ ∞ (r.frameInChart z) u)
    |>.contDiffAt (huo.mem_nhds hpu)
  have hsrc : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := (hu hq).1
  have h1 := hr.2.2.1.mono (prod_mono (fun q hq => (hu hq).2) Subset.rfl) (q, v)
    (show (q, v) ∈ u ×ˢ univ from ⟨hq, mem_univ _⟩)
  have h2 := ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ))
      z).contMDiffWithinAt_iff (IM := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (IB := 𝓘(ℝ, Fin d → ℂ)) (by
        rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
        rwa [extChartAt_source] at hsrc)).1 h1
  refine ((contMDiffWithinAt_iff_contDiffWithinAt.1 h2.2).comp (f := fun q' => (q', v)) q
    (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
    fun q' hq' => ⟨hq', mem_univ _⟩).congr (fun q' hq' => ?_) ?_
  · exact (Orientation.trivializationAt_snd_eq (hu hq').1 _).symm
  · exact (Orientation.trivializationAt_snd_eq hsrc _).symm

end FarFloer.ContactIndependence
