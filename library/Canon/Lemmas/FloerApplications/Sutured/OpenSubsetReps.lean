/-
Representatives of operators on the strip over an open subset of the target.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.HeegaardFloer.CapCount

/-!
# Representatives over an open subset

The inclusion of an open subset has the identity as derivative in the preferred charts.  So a
representative over a class of discs of the subset is one over the class in the whole space, with
the same frames, the same operator for a restricted path and the same linearised equation.

## Main definitions and results

* `FarFloer.Sutured.inclRep`: the representative in the whole space.
* `FarFloer.Sutured.inclClass`, `FarFloer.Sutured.inclPoint`: classes and points.
* `FarFloer.Sutured.restrictPath`: the restricted path.
* `FarFloer.Sutured.isOver_inclRep`, `FarFloer.Sutured.isLinearization_inclRep`: what is kept.
* `FarFloer.Sutured.isSphereSum_inclRep`: sums with spheres are kept.
-/

open Set Metric Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open HeegaardFloer FloerAnalysis

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (W : Opens X)

/-- A chart of an open subset is the chart of the whole space. -/
theorem extChartAt_opens_apply (a b : W) :
    extChartAt 𝓘(ℝ, E) a b = extChartAt 𝓘(ℝ, E) (a : X) b := by
  simp [Opens.chartAt_eq]

/-- Its domain consists of the points of the subset in the domain. -/
theorem mem_extChartAt_opens_source (a b : W) :
    b ∈ (extChartAt 𝓘(ℝ, E) a).source ↔ (b : X) ∈ (extChartAt 𝓘(ℝ, E) (a : X)).source := by
  simp [Opens.chartAt_eq]

/-- Near the centre the inverse of a chart of an open subset is that of the whole space. -/
theorem eventually_extChartAt_opens_symm (a : W) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, E) a a),
      ((extChartAt 𝓘(ℝ, E) a).symm z : X) = (extChartAt 𝓘(ℝ, E) (a : X)).symm z := by
  filter_upwards [(show extChartAt 𝓘(ℝ, E) a a = chartAt E (a : X) a.1 by
    simp [Opens.chartAt_eq]) ▸ Opens.chartAt_subtype_val_symm_eventuallyEq (H := E) W (x := a)]
    with z hz
  simpa using hz.symm

/-- The derivative of the inclusion is the identity. -/
theorem mfderiv_opens_val (a : W) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : W → X) a = ContinuousLinearMap.id ℝ E := by
  have h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : W → X) a :=
    (contMDiff_subtype_val (n := ∞) a).mdifferentiableAt (by simp)
  rw [h.mfderiv]
  simp only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  refine (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_id (𝕜 := ℝ) _) ?_).fderiv
  filter_upwards [eventually_extChartAt_opens_symm W a,
    (isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a)] with z hz hzt
  show extChartAt 𝓘(ℝ, E) (a : X) ((extChartAt 𝓘(ℝ, E) a).symm z : X) = z
  rw [← extChartAt_opens_apply]
  exact (extChartAt 𝓘(ℝ, E) a).right_inv hzt

/-- A function of the whole space has the same derivative on an open subset. -/
theorem mfderiv_comp_opens_val (f : X → F) (a : W) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun b : W => f b) a = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f a := by
  by_cases hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f a
  · refine (mfderiv_comp a hf
      ((contMDiff_subtype_val (n := ∞) a).mdifferentiableAt (by simp))).trans ?_
    rw [mfderiv_opens_val]
    rfl
  · refine (mfderiv_zero_of_not_mdifferentiableAt fun h => hf ?_).trans
      (mfderiv_zero_of_not_mdifferentiableAt hf).symm
    exact (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val f a).2 h

end Chart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] (W : Opens X)
  {Tα Tβ : Set X}

/-- A point of intersection of the traces, in the whole space. -/
def inclPoint (x : ↥(((↑) : W → X) ⁻¹' Tα ∩ ((↑) : W → X) ⁻¹' Tβ)) : ↥(Tα ∩ Tβ) :=
  ⟨x.1.1, x.2⟩

/-- The inclusion as a continuous map. -/
abbrev inclMap : C(W, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The class in the whole space of a class of discs of the subset. -/
def inclClass {x y : W}
    (φ : WhitneyClass (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) x y) :
    WhitneyClass Tα Tβ (x : X) y :=
  Quot.map (fun u : {u : C(closedBall (0 : ℂ) 1, W) //
      IsWhitneyDisk (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) x y u} => ⟨(inclMap W).comp u.1,
      MaslovTransport.isWhitneyDisk_comp (inclMap W) (fun _ h => h) (fun _ h => h) rfl rfl u.2⟩)
    (fun _ _ h => MaslovTransport.homotopicWith_comp (inclMap W) (fun _ h => h) (fun _ h => h)
      rfl rfl h) φ

/-- A path of the whole space on the subset. -/
def restrictPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) W :=
  fun s w => J s (w : X)

variable {W}

/-- The representative in the whole space. -/
def inclRep (r : StripRep d W) : StripRep d X :=
  (fun p => (r.map p : X), r.2)

/-- The operators are equal. -/
theorem operator_inclRep (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d W) :
    (inclRep r).operator J = r.operator (restrictPath W J) :=
  rfl

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A static representative stays static. -/
theorem isStaticBeyond_inclRep {r : StripRep d W} {R : ℝ} (h : r.IsStaticBeyond R) :
    (inclRep r).IsStaticBeyond R := fun s t t' htt ht ht' =>
  ⟨congrArg Subtype.val (h s t t' htt ht ht').1, (h s t t' htt ht ht').2⟩

omit [ChartedSpace (Fin d → ℂ) X] in
/-- Inclusion commutes with gluing. -/
theorem inclRep_glue (r r' : StripRep d W) (T : ℝ) :
    inclRep (r.glue r' T) = (inclRep r).glue (inclRep r') T :=
  Prod.ext (funext fun _ => apply_ite Subtype.val _ _ _) rfl

/-- The frames read in charts are equal. -/
theorem frameInChart_inclRep (r : StripRep d W) (z : W) :
    (inclRep r).frameInChart (z : X) = r.frameInChart z := by
  funext p
  show ContinuousLinearMap.comp (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
    (extChartAt 𝓘(ℝ, Fin d → ℂ) (z : X)) (r.map p : X) :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r.frame p) = _
  rw [← mfderiv_comp_opens_val W _ (r.map p),
    show (fun b : W => extChartAt 𝓘(ℝ, Fin d → ℂ) (z : X) (b : X)) = extChartAt 𝓘(ℝ, Fin d → ℂ) z
      from funext fun b => (extChartAt_opens_apply W z b).symm]
  rfl

/-- The ends are the same. -/
theorem hasEnd_inclRep {r : StripRep d W} {z : W} {σ : ℤˣ} :
    (inclRep r).HasEnd (z : X) σ ↔ r.HasEnd z σ := by
  simp only [StripRep.HasEnd, frameInChart_inclRep]
  simp only [inclRep, StripRep.map, ← extChartAt_opens_apply, ← mem_extChartAt_opens_source]
  rfl

/-- The velocities at a point of the curves in the trace are those in the set. -/
theorem tangentVectors_preimage_val (T : Set X) (a : W) :
    tangentVectors (d := d) (((↑) : W → X) ⁻¹' T) a = tangentVectors (d := d) T (a : X) := by
  ext v
  constructor
  · rintro ⟨c, hc, hcT, hc0, rfl⟩
    refine ⟨fun t => (c t : X),
      (contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)).comp hc,
      range_subset_iff.2 fun t => hcT (mem_range_self t), congrArg Subtype.val hc0, ?_⟩
    refine (DFunLike.congr_fun (mfderiv_comp 0
      ((contMDiff_subtype_val (n := ∞) (c 0)).mdifferentiableAt (by simp))
      ((hc 0).mdifferentiableAt (by simp))) (1 : ℝ)).trans ?_
    show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Subtype.val (c 0) _ = _
    rw [mfderiv_opens_val]
    rfl
  · rintro ⟨c, hc, hcT, hc0, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((W.2.preimage hc.continuous).mem_nhds
      (show c 0 ∈ (W : Set X) from hc0.symm ▸ a.2))
    set h : ℝ → ℝ := fun t => δ * (t / δ) / Real.sqrt (1 + (t / δ) ^ 2) with hh
    have hpos : ∀ t, 0 < 1 + (t / δ) ^ 2 := fun t => by positivity
    have hlt : ∀ t, h t ∈ Metric.ball (0 : ℝ) δ := fun t => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hh]
      simp only
      rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (Real.sqrt_pos.2 (hpos t)),
        div_lt_iff₀ (Real.sqrt_pos.2 (hpos t)), mul_lt_mul_iff_right₀ hδ,
        ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_one_add _)
    have hs : ContDiff ℝ ∞ h :=
      (contDiff_const.mul (contDiff_id.div_const δ)).div
        ((contDiff_const.add ((contDiff_id.div_const δ).pow 2)).sqrt fun t => (hpos t).ne')
        fun t => (Real.sqrt_pos.2 (hpos t)).ne'
    have hd0 : HasDerivAt h 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ => δ * (t / δ)) 1 0 := by
        simpa [hδ.ne'] using ((hasDerivAt_id (0 : ℝ)).div_const δ).const_mul δ
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + (t / δ) ^ 2)) 0 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).div_const δ).pow 2).const_add 1).sqrt (hpos 0).ne'
      exact (h1.div h2 (by simp)).congr_deriv (by simp)
    set c' : ℝ → W := fun t => ⟨c (h t), hball (hlt t)⟩
    have hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ c' :=
      (ContMDiff.subtypeVal_comp_iff W c').1 (hc.comp hs.contMDiff)
    have h00 : h 0 = 0 := by simp [hh]
    refine ⟨c', hc', range_subset_iff.2 fun t => hcT (mem_range_self (h t)),
      Subtype.ext (by show c (h 0) = _; rw [h00, hc0]), ?_⟩
    have h3 := DFunLike.congr_fun (mfderiv_comp 0
      ((contMDiff_subtype_val (n := ∞) (c' 0)).mdifferentiableAt (by simp))
      ((hc' 0).mdifferentiableAt (by simp))) (1 : ℝ)
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (c ∘ h) 0
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c (h 0)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) :=
      ((hc (h 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
        (hasMFDerivAt_iff_hasFDerivAt.2 hd0.hasFDerivAt)
    refine Eq.trans ?_ ((DFunLike.congr_fun h4.mfderiv (1 : ℝ)).trans ?_)
    · refine (h3.trans ?_).symm
      show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Subtype.val (c' 0) _ = _
      rw [mfderiv_opens_val]
      rfl
    · show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c (h 0) ((1 : ℝ) • (1 : ℝ)) = _
      rw [one_smul, h00]

/-- A map into the tangent bundle of an open subset is smooth when it is in the whole space. -/
theorem contMDiffOn_of_tangentMap_val [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {g : A → W} {v : A → Fin d → ℂ} {S : Set A} (a₀ : W)
    (h : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨(g a : X), v a⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) S) :
    ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨g a, v a⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) W)) S := by
  classical
  set s : X → W := fun z => if hz : z ∈ W then ⟨z, hz⟩ else a₀ with hs_def
  have hsv : ∀ b : W, s b = b := fun b => dif_pos b.2
  have hs : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ s W := fun z hz => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff W s _ z).1
      ((contMDiffWithinAt_id (x := z)).congr (fun q hq => ?_) ?_) <;>
    simp only [Function.comp_apply, hs_def, id_eq]
    · rw [dif_pos (show q ∈ W from hq)]
    · rw [dif_pos (show z ∈ W from hz)]
  have hu : UniqueMDiffOn 𝓘(ℝ, Fin d → ℂ) (W : Set X) := W.2.uniqueMDiffOn
  refine ((hs.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hu).comp h
    (fun a _ => (g a).2)).congr fun a _ => ?_
  have hd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) s (g a : X) :=
    (hs.contMDiffAt (W.2.mem_nhds (g a).2)).mdifferentiableAt (by simp)
  have hid : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) s (g a : X) =
      ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
    have h1 := mfderiv_comp (g a) hd
      ((contMDiff_subtype_val (n := ∞) (g a)).mdifferentiableAt (by simp))
    rw [show s ∘ Subtype.val = id from funext hsv, mfderiv_id, mfderiv_opens_val] at h1
    exact h1.symm
  rw [Function.comp_apply, tangentMapWithin_eq_tangentMap (hu _ (g a).2) hd]
  refine (congrArg (fun b => (⟨b, v a⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) W))
    (hsv (g a))).symm.trans ?_
  refine (Bundle.TotalSpace.mk_inj (F := Fin d → ℂ)).2 ?_
  exact (DFunLike.congr_fun hid (v a)).symm

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {x y : W} {φ : WhitneyClass (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) x y}
  {r : StripRep d W}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The frame bundle map of the included representative. -/
theorem tangentMap_val_frame (r : StripRep d W) (a : (ℝ × ℝ) × (Fin d → ℂ)) :
    tangentMap 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Subtype.val : W → X)
        ⟨r.map a.1, r.frame a.1 a.2⟩ =
      (⟨(r.map a.1 : X), r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X) := by
  refine (Bundle.TotalSpace.mk_inj (F := Fin d → ℂ)).2 ?_
  rw [mfderiv_opens_val]
  rfl

/-- **The representative lies over the class in the whole space.** -/
theorem isOver_inclRep (hr : r.IsOver φ) : (inclRep r).IsOver (inclClass W φ) := by
  obtain ⟨⟨u, hu, hφ, hmap⟩, hinv, hsm, hpot, hedge, hx, hy⟩ := hr
  refine ⟨⟨(inclMap W).comp u,
      MaslovTransport.isWhitneyDisk_comp (inclMap W) (fun _ h => h) (fun _ h => h) rfl rfl hu,
      by rw [← hφ]; rfl, fun p hp => ?_⟩, hinv, ?_, hpot, fun t => ?_, hasEnd_inclRep.2 hx,
    hasEnd_inclRep.2 hy⟩
  · show (r.map p : X) = _
    rw [hmap p hp]
    exact (MaslovTransport.diskExtension_comp (inclMap W) u _).symm
  · exact ((contMDiff_subtype_val.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn hsm).congr
      fun a _ => (tangentMap_val_frame r a).symm
  · show _ = tangentVectors Tα (r.map (1, t) : X) ∧ _ = tangentVectors Tβ (r.map (0, t) : X)
    rw [← tangentVectors_preimage_val, ← tangentVectors_preimage_val]
    exact hedge t

/-- **A continuous family stays one.** -/
theorem isContinuousFamily_inclRep {r : ℝ → StripRep d W}
    (h : StripRep.IsContinuousFamily r x y) :
    StripRep.IsContinuousFamily (fun τ => inclRep (r τ)) (x : X) y := by
  refine ⟨((contMDiff_subtype_val.contMDiff_tangentMap (m := ∞)
    le_rfl).continuous.comp_continuousOn h.1).congr fun a _ =>
      (tangentMap_val_frame (r a.1) a.2).symm, h.2.1, ?_, ?_⟩ <;>
  · simp only [StripRep.HasUniformEnd, frameInChart_inclRep]
    simp only [inclRep, StripRep.map, ← extChartAt_opens_apply, ← mem_extChartAt_opens_source]
    first
      | exact h.2.2.1
      | exact h.2.2.2

/-- **The linearised equations are the same.** -/
theorem isLinearization_inclRep (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    (inclRep r).IsLinearization J ↔ r.IsLinearization (restrictPath W J) := by
  refine forall₄_congr fun ξ _ p _ => ?_
  have hpath : (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J (r.map p : X) (p.1, z)) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p))]
      fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) (restrictPath W J) (r.map p) (p.1, z) := by
    set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) with he
    filter_upwards [(eventually_extChartAt_opens_symm W (r.map p)).eventually_nhds,
      (isOpen_extChartAt_target (r.map p)).mem_nhds (mem_extChartAt_target (r.map p))]
      with z hz hzt
    have h0 : (e.symm z : X) = (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p : X)).symm z := hz.self_of_nhds
    have hd : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p : X)).symm z =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e.symm z := by
      refine (Filter.EventuallyEq.mfderiv_eq (hz.mono fun w hw => hw.symm)).trans ?_
      refine (mfderiv_comp z ((contMDiff_subtype_val (n := ∞) (e.symm z)).mdifferentiableAt
        (by simp)) (((contMDiffOn_extChartAt_symm (n := ∞) (r.map p)).contMDiffAt
          ((isOpen_extChartAt_target (r.map p)).mem_nhds hzt)).mdifferentiableAt
            (by simp))).trans ?_
      rw [mfderiv_opens_val]
      rfl
    simp only [pathInChart, modelWithCornersSelf_coe, range_id, mfderivWithin_univ, restrictPath]
    rw [hd, ← h0, ← mfderiv_comp_opens_val W _ (e.symm z),
      show (fun b : W => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p : X) (b : X)) = e
        from funext fun b => (extChartAt_opens_apply W (r.map p) b).symm]
    rfl
  show _ = _ + _ + fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J (r.map p : X) (p.1, z))
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p : X) (r.map p : X)) _ _ ↔ _
  rw [← extChartAt_opens_apply, hpath.fderiv_eq,
    show (inclRep r).map p = (r.map p : X) from rfl, frameInChart_inclRep,
    show (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p : X) ((inclRep r).map p')) =
      fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')
      from funext fun p' => (extChartAt_opens_apply W (r.map p) (r.map p')).symm]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The velocities of translation are the same. -/
theorem isTranslationVelocity_inclRep {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {v : ℝ × ℝ → Fin d → ℂ} :
    (inclRep r).IsTranslationVelocity J v ↔ r.IsTranslationVelocity (restrictPath W J) v := by
  simp only [StripRep.IsTranslationVelocity, operator_inclRep]
  simp only [inclRep, StripRep.map, ← extChartAt_opens_apply]
  rfl

/-- A representative over a class of the whole space whose map on the strip is that of a disc of
the subset gives one over the class of the disc. -/
theorem isOver_of_eqOn {r₁ : StripRep d X} {ψ : WhitneyClass Tα Tβ (x : X) y}
    (hr₁ : r₁.IsOver ψ) {u : C(closedBall (0 : ℂ) 1, W)}
    (hu : IsWhitneyDisk (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) x y u)
    (hφ : Quot.mk _ ⟨u, hu⟩ = φ) {r : StripRep d W} (hmap : ∀ p ∈ strip, (r.map p : X) = r₁.map p)
    (he : r.2 = r₁.2) (hru : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) :
    r.IsOver φ := by
  obtain ⟨-, hinv, hsm, hpot, hedge, hx, hy⟩ := hr₁
  have hfr : r.frame = r₁.frame := congrArg Prod.fst he
  have hpo : r.potential = r₁.potential := congrArg (Prod.snd ∘ Prod.snd) he
  have hco : r.coframe = r₁.coframe := congrArg (Prod.fst ∘ Prod.snd) he
  have hend : ∀ (z : W) (σ : ℤˣ), r₁.HasEnd (z : X) σ → r.HasEnd z σ := by
    intro z σ ⟨l, l', hl, hls, ⟨R, hR⟩, hm, hf, hp⟩
    refine hasEnd_inclRep.1 ⟨l, l', hl, hls, ⟨R, fun p hps hpR => ?_⟩, fun n => ?_, fun n => ?_,
      ?_⟩
    · rw [show (inclRep r).map p = r₁.map p from hmap p hps]
      exact hR p hps hpR
    · obtain ⟨δ, hδ, C, R', h⟩ := hm n
      refine ⟨δ, hδ, C, R', fun p hps hpR => ?_⟩
      rw [iteratedFDerivWithin_congr (fun q hq => ?_) hps n]
      · exact h p hps hpR
      · simp only [show (inclRep r).map q = r₁.map q from hmap q hq]
    · obtain ⟨δ, hδ, C, R', h⟩ := hf n
      refine ⟨δ, hδ, C, R', fun p hps hpR => ?_⟩
      rw [iteratedFDerivWithin_congr (fun q hq => ?_) hps n]
      · exact h p hps hpR
      · simp only [StripRep.frameInChart, show (inclRep r).frame = r₁.frame from hfr]
        exact congrArg (fun w : X => (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (z : X)) w).comp
            (r₁.frame q) - l q.1) (hmap q hq)
    · rw [show (inclRep r).potential = r₁.potential from hpo]
      exact hp
  refine ⟨⟨u, hu, hφ, hru⟩, fun p hp => by rw [hfr, hco]; exact hinv p hp, ?_,
    by rw [hpo]; exact hpot,
    fun t => ?_, hend x _ hx, hend y _ hy⟩
  · refine contMDiffOn_of_tangentMap_val (v := fun a => r.frame a.1 a.2) x
      (hsm.congr fun a ha => ?_)
    rw [hfr, hmap a.1 ha.1]
  · rw [hfr, tangentVectors_preimage_val, tangentVectors_preimage_val,
      hmap _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, hmap _ ⟨left_mem_Icc.2 zero_le_one,
        mem_univ _⟩]
    exact hedge t

/-- The frame stays smooth and invertible. -/
theorem isFramed_inclRep (h : r.IsFramed) : (inclRep r).IsFramed :=
  ⟨h.1, ((contMDiff_subtype_val.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn h.2).congr
    fun a _ => (tangentMap_val_frame r a).symm⟩

/-- **A sum with spheres stays one.** -/
theorem isSphereSum_inclRep {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {r' : StripRep d W} {n : ℕ}
    {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (hS : r.IsSphereSum (restrictPath W J) r' M p v) :
    (inclRep r).IsSphereSum J (inclRep r') M p v where
  almostComplex s hs m w := hac.1 s hs m w
  isFramed := ⟨isFramed_inclRep hS.isFramed.1, isFramed_inclRep hS.isFramed.2⟩
  exists_sphere := by
    obtain ⟨S, c, ρ, ⟨hρ, hin, hinf, H, hH, hH'⟩, hp, hout⟩ := hS.exists_sphere
    refine ⟨(inclMap W).comp S, c, ρ, ⟨hρ, hin, congrArg Subtype.val hinf,
      fun τ q => (H τ q : X), continuous_subtype_val.comp_continuousOn hH, fun q hq => ?_⟩, hp,
      fun q hq hd => ⟨congrArg Subtype.val (hout q hq hd).1, (hout q hq hd).2⟩⟩
    obtain ⟨h0, h1, h2⟩ := hH' q hq
    refine ⟨(congrArg Subtype.val h0).trans ?_, congrArg Subtype.val h1,
      fun hd τ hτ => congrArg Subtype.val (h2 hd τ hτ)⟩
    simp only [StripRep.attachSphere, apply_ite Subtype.val]
    rfl
  injective := hS.injective
  contDiffOn := hS.contDiffOn
  map_complexStructure := hS.map_complexStructure
  bijective := hS.bijective
  surjective := hS.surjective
  eq_zero_iff := hS.eq_zero_iff
  simpleZero := hS.simpleZero
  apply_complexStructure := hS.apply_complexStructure
  operator_comp := hS.operator_comp

end FarFloer.Sutured
