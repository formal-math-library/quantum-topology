/-
Limits of solutions of the Cauchy-Riemann equation on the strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.CPT.SmoothAscoli
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Limits of solutions on the strip

If solutions of `∂v/∂s + J_n ∂v/∂t = 0`, read in the normed space in which the target is embedded,
have locally bounded derivatives of all orders and the structures `J_n` converge, then a
subsequence converges with all derivatives, locally uniformly, to a solution of the limit
structure with the same boundary condition.

## Main results

* `FloerAnalysis.IsStripTarget.exists_leftInverse`: local smooth left inverses of the embedding.
* `FloerAnalysis.IsStripTarget.exists_isStripSolution_of_tendsto`: limits of solutions are
  solutions.
* `FloerAnalysis.IsStripTarget.exists_subseq_isStripSolution`: the subsequence.
-/

open Filter Set Metric
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W}

omit [FiniteDimensional ℝ E] in
/-- A solution on an open set is a solution on every smaller open set. -/
theorem IsStripSolution.mono
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D D' : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} (h : IsStripSolution T₀ T₁ J D v) (hD' : IsOpen D')
    (hsub : D' ⊆ D) : IsStripSolution T₀ T₁ J D' v where
  isOpen := hD'
  contMDiffOn := h.contMDiffOn.mono (inter_subset_inter_left _ hsub)
  equation z hz := h.equation z ⟨hsub hz.1, hz.2⟩
  edge_zero t ht := h.edge_zero t (hsub ht)
  edge_one t ht := h.edge_one t (hsub ht)

/-- Near every point the embedding of a strip target has a smooth left inverse, read in the chart
at the point. -/
theorem IsStripTarget.exists_leftInverse (T : IsStripTarget (E := E) T₀ T₁ e) (x : X) :
    ∃ (V : Set X) (U : Set W) (G : W → E), IsOpen V ∧ x ∈ V ∧ V ⊆ (chartAt E x).source ∧
      IsOpen U ∧ MapsTo e V U ∧ ContDiffOn ℝ ∞ G U ∧ ∀ y ∈ V, G (e y) = chartAt E x y := by
  set φ := chartAt E x with hφ
  have hx : x ∈ φ.source := mem_chart_source E x
  have hh : ContDiffOn ℝ ∞ (e ∘ φ.symm) φ.target :=
    (T.contMDiff.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, W) e x := T.contMDiff.mdifferentiableAt (by simp)
  have hA : Function.Injective (fderiv ℝ (e ∘ φ.symm) (φ x)) := by
    have h := T.injective_mfderiv x
    rw [hmd.mfderiv] at h
    simp [writtenInExtChartAt, ← hφ] at h
    exact h
  obtain ⟨L, hL⟩ : ∃ L : W →L[ℝ] E,
      L.comp (fderiv ℝ (e ∘ φ.symm) (φ x)) = ContinuousLinearMap.id ℝ E := by
    obtain ⟨g, hg⟩ := (fderiv ℝ (e ∘ φ.symm) (φ x) : E →ₗ[ℝ] W).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hA)
    exact ⟨LinearMap.toContinuousLinearMap g, ContinuousLinearMap.ext fun v =>
      LinearMap.congr_fun hg v⟩
  have hF : ContDiffOn ℝ ∞ (fun y => L (e (φ.symm y))) φ.target :=
    L.contDiff.comp_contDiffOn hh
  have hFa : ContDiffAt ℝ ∞ (fun y => L (e (φ.symm y))) (φ x) :=
    hF.contDiffAt (φ.open_target.mem_nhds (φ.map_source hx))
  have hFd : HasFDerivAt (fun y => L (e (φ.symm y)))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (φ x) := by
    have h := (L.hasFDerivAt (x := e (φ.symm (φ x)))).comp (φ x)
      ((hh.contDiffAt (φ.open_target.mem_nhds (φ.map_source hx))).differentiableAt
        (by simp)).hasFDerivAt
    rw [hL] at h
    exact h
  set P := hFa.toOpenPartialHomeomorph _ hFd (by simp) with hP
  have hPF : ∀ y, P y = L (e (φ.symm y)) := fun y => by
    rw [hP, ContDiffAt.toOpenPartialHomeomorph_coe]
  set Ω : Set E := φ.target ∩
    (fun y => fderiv ℝ (fun y => L (e (φ.symm y))) y) ⁻¹'
      range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) with hΩ
  have hΩo : IsOpen Ω :=
    (hF.continuousOn_fderiv_of_isOpen φ.open_target (by simp)).isOpen_inter_preimage
      φ.open_target ContinuousLinearEquiv.isOpen
  have hxΩ : φ x ∈ Ω := ⟨φ.map_source hx, ContinuousLinearEquiv.refl ℝ E, hFd.fderiv.symm⟩
  have hxP : φ x ∈ P.source := hFa.mem_toOpenPartialHomeomorph_source hFd (by simp)
  refine ⟨φ.source ∩ φ ⁻¹' (P.source ∩ Ω), L ⁻¹' (P.target ∩ P.symm ⁻¹' Ω),
    fun p => P.symm (L p), φ.isOpen_inter_preimage (P.open_source.inter hΩo),
    ⟨hx, hxP, hxΩ⟩, inter_subset_left,
    (P.isOpen_inter_preimage_symm hΩo).preimage L.continuous, ?_, ?_, ?_⟩
  · intro y hy
    have h1 : P (φ y) = L (e y) := by rw [hPF, φ.left_inv hy.1]
    refine ⟨h1 ▸ P.map_source hy.2.1, ?_⟩
    simp only [mem_preimage]
    rw [← h1, P.left_inv hy.2.1]
    exact hy.2.2
  · intro p hp
    obtain ⟨hp1, hp2, A, hA'⟩ := hp
    have h0 : ContDiffAt ℝ ∞ (fun y => L (e (φ.symm y))) (P.symm (L p)) :=
      hF.contDiffAt (φ.open_target.mem_nhds hp2)
    have h1 : ContDiffAt ℝ ∞ P.symm (L p) := by
      refine P.contDiffAt_symm hp1 (f₀' := A) ?_ (h0.congr_of_eventuallyEq
        (Eventually.of_forall hPF))
      rw [hA']
      exact ((h0.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall hPF))
    exact (h1.comp p L.contDiff.contDiffAt).contDiffWithinAt
  · intro y hy
    have h1 : P (φ y) = L (e y) := by rw [hPF, φ.left_inv hy.1]
    change P.symm (L (e y)) = _
    rw [← h1, P.left_inv hy.2.1]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A map that solves the equation in a chart at a point solves it on the manifold there. -/
theorem equation_of_fderiv_comp_equation {φ : OpenPartialHomeomorph X E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {v : ℝ × ℝ → X} {z : ℝ × ℝ} (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z)
    (hz : v z ∈ φ.source)
    (h : fderiv ℝ (φ ∘ v) z (1, 0) +
      chartCoeff φ J (z, φ (v z)) (fderiv ℝ (φ ∘ v) z (0, 1)) = 0) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (1, 0) +
      J z (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1)) = 0 := by
  have hc := mdifferentiable_of_mem_maximalAtlas hφ
  have hder : ∀ a : ℝ × ℝ, fderiv ℝ (φ ∘ v) z a =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z a) := fun a => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (hc.mdifferentiableAt hz) hv]
    rfl
  have key : ∀ (a : TangentSpace 𝓘(ℝ, E) (v z)) (p : X), p = v z →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p (J z p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ (v z))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (v z) a))) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (v z) (J z (v z) a) := by
    rintro a p rfl
    exact congrArg (fun b => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (v z) (J z (v z) b))
      (mfderiv_symm_apply_mfderiv hφ hz a)
  have hlin : ∀ (L : E →L[ℝ] E), Function.Injective L → ∀ p q c : E, c = L q →
      L p + c = 0 → p + q = 0 := by
    rintro L hL p q c rfl h0
    rw [← map_add] at h0
    exact (map_eq_zero_iff L hL).1 h0
  rw [hder, hder] at h
  exact hlin _ (hc.mfderiv_injective hz) _ _ _ (key _ _ (φ.left_inv hz)) h

/-- A continuous map into a strip target is smooth on a set where it is so read in the normed
space. -/
theorem IsStripTarget.contMDiffOn_of_comp (T : IsStripTarget (E := E) T₀ T₁ e)
    {w : ℝ × ℝ → X} {s : Set (ℝ × ℝ)} (hwc : ContinuousOn w s)
    (hg : ContDiffOn ℝ ∞ (fun p => e (w p)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w s := fun z hz => by
  obtain ⟨V, U, G, hV, hxV, hVs, hU, hVU, hG, hGe⟩ := T.exists_leftInverse (w z)
  have h1 : ContDiffWithinAt ℝ ∞ (G ∘ fun p => e (w p)) s z :=
    (hG.contDiffAt (hU.mem_nhds (hVU hxV))).comp_contDiffWithinAt z (hg z hz)
  have hev : ∀ᶠ p in 𝓝[s] z, w p ∈ V := (hwc z hz).eventually_mem (hV.mem_nhds hxV)
  refine (((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
      ((chartAt E (w z)).open_target.mem_nhds
        (show G (e (w z)) ∈ (chartAt E (w z)).target by
          rw [hGe _ hxV]; exact mem_chart_target E (w z)))).comp_contMDiffWithinAt z
    h1.contMDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with p hp
    simp only [Function.comp_apply]
    rw [hGe _ hp, (chartAt E (w z)).left_inv (hVs hp)]
  · simp only [Function.comp_apply]
    rw [hGe _ hxV, (chartAt E (w z)).left_inv (mem_chart_source E (w z))]

/-- Convergence of the derivatives read in the normed space gives convergence in the chart at the
limit point. -/
theorem IsStripTarget.tendsto_fderiv_chart (T : IsStripTarget (E := E) T₀ T₁ e) {α : Type*}
    {l : Filter α} {v : α → ℝ × ℝ → X} {w : ℝ × ℝ → X} {z : ℝ × ℝ}
    (hv : ∀ᶠ n in l, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (v n) z)
    (hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w z) (hlim : Tendsto (fun n => v n z) l (𝓝 (w z)))
    (hder : Tendsto (fun n => fderiv ℝ (fun p => e (v n p)) z) l
      (𝓝 (fderiv ℝ (fun p => e (w p)) z))) :
    Tendsto (fun n => fderiv ℝ (chartAt E (w z) ∘ v n) z) l
      (𝓝 (fderiv ℝ (chartAt E (w z) ∘ w) z)) := by
  obtain ⟨V, U, G, hV, hxV, hVs, hU, hVU, hG, hGe⟩ := T.exists_leftInverse (w z)
  have hread : ∀ f : ℝ × ℝ → X, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f z → f z ∈ V →
      fderiv ℝ (chartAt E (w z) ∘ f) z =
        (fderiv ℝ G (e (f z))).comp (fderiv ℝ (fun p => e (f p)) z) := by
    intro f hf hfV
    have heq : chartAt E (w z) ∘ f =ᶠ[𝓝 z] G ∘ fun p => e (f p) := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hV.mem_nhds hfV)] with p hp
      exact (hGe _ hp).symm
    rw [heq.fderiv_eq, fderiv_comp (g := G) (f := fun p => e (f p)) z
      ((hG.contDiffAt (hU.mem_nhds (hVU hfV))).differentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.1
        ((T.contMDiff.mdifferentiableAt (by simp)).comp z hf))]
  rw [hread w hw hxV]
  have h1 : Tendsto (fun n => fderiv ℝ G (e (v n z))) l (𝓝 (fderiv ℝ G (e (w z)))) :=
    ((hG.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds (hVU hxV))).tendsto.comp
      ((T.isClosedEmbedding.continuous.tendsto _).comp hlim)
  have hc : Continuous fun q : (W →L[ℝ] E) × ((ℝ × ℝ) →L[ℝ] W) => q.1.comp q.2 :=
    isBoundedBilinearMap_comp.continuous
  refine ((hc.tendsto (fderiv ℝ G (e (w z)), fderiv ℝ (fun p => e (w p)) z)).comp
    (h1.prodMk_nhds hder)).congr' ?_
  filter_upwards [hv, hlim.eventually_mem (hV.mem_nhds hxV)] with n hn hn'
  exact (hread _ hn hn').symm

/-- A limit of solutions is a solution.  The solutions `v n` of the structures `J n` on the open
sets `Dn n` converge, read in the normed space, pointwise to a smooth map, their derivatives
converge at the points of the open strip, and the structures converge at every point of the
strip, continuously in the point of the manifold. -/
theorem IsStripTarget.exists_isStripSolution_of_tendsto (T : IsStripTarget (E := E) T₀ T₁ e)
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (J p.1) (z, p.2)) (atTop ×ˢ 𝓝 y)
        (𝓝 (chartCoeff (chartAt E x) J' (z, y))))
    {v : ℕ → ℝ × ℝ → X} {Dn : ℕ → Set (ℝ × ℝ)}
    (hsol : ∀ n, IsStripSolution T₀ T₁ (J n) (Dn n) (v n)) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hexh : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ᶠ n in atTop, z ∈ Dn n)
    {g : ℝ × ℝ → W} (hg : ContDiffOn ℝ ∞ g (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hconv : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto (fun n => e (v n z)) atTop (𝓝 (g z)))
    (hder : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      Tendsto (fun n => fderiv ℝ (fun p => e (v n p)) z) atTop (𝓝 (fderiv ℝ g z))) :
    ∃ w : ℝ × ℝ → X, IsStripSolution T₀ T₁ J' D w ∧
      ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, e (w z) = g z ∧ Tendsto (fun n => v n z) atTop (𝓝 (w z)) :=
    by
  classical
  have : Nonempty X := ⟨v 0 0⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  refine ⟨fun z => Function.invFun e (g z), ?_, ?_⟩
  rotate_left
  all_goals
    have hrange : ∀ z ∈ D ∩ S, e (Function.invFun e (g z)) = g z := fun z hz =>
      Function.invFun_eq (T.isClosedEmbedding.isClosed_range.mem_of_tendsto (hconv z hz)
        (Eventually.of_forall fun n => mem_range_self _))
    have hlim : ∀ z ∈ D ∩ S,
        Tendsto (fun n => v n z) atTop (𝓝 (Function.invFun e (g z))) := fun z hz => by
      rw [T.isClosedEmbedding.isInducing.tendsto_nhds_iff, hrange z hz]
      exact hconv z hz
  · exact fun z hz => ⟨hrange z hz, hlim z hz⟩
  set w : ℝ × ℝ → X := fun z => Function.invFun e (g z) with hw
  have hwc : ContinuousOn w (D ∩ S) :=
    T.isClosedEmbedding.isInducing.continuousOn_iff.2 (hg.continuousOn.congr hrange)
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w (D ∩ S) :=
    T.contMDiffOn_of_comp hwc (hg.congr hrange)
  refine ⟨hD, hsmooth, fun z hz => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · -- the equation, read in the chart at the limit point
    have hzS : z ∈ D ∩ S := ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
    have hSn : S ∈ 𝓝 z := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz.2)
      (prod_mono Ioo_subset_Icc_self (subset_refl _))
    set φ := chartAt E (w z) with hφ
    have hwd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w z :=
      (hsmooth.contMDiffAt (inter_mem (hD.mem_nhds hz.1) hSn)).mdifferentiableAt (by simp)
    have hmd : ∀ n, z ∈ Dn n → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (v n) z := fun n hn =>
      ((hsol n).contMDiffOn.contMDiffAt
        (inter_mem ((hsol n).isOpen.mem_nhds hn) hSn)).mdifferentiableAt (by simp)
    have hev : ∀ᶠ n in atTop, v n z ∈ φ.source ∧ z ∈ Dn n :=
      ((hlim z hzS).eventually_mem (φ.open_source.mem_nhds (mem_chart_source E (w z)))).and
        (hexh z hzS)
    have hegw : fderiv ℝ (fun p => e (w p)) z = fderiv ℝ g z := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [inter_mem (hD.mem_nhds hz.1) hSn] with p hp using hrange p hp
    have hders : Tendsto (fun n => fderiv ℝ (φ ∘ v n) z) atTop (𝓝 (fderiv ℝ (φ ∘ w) z)) :=
      T.tendsto_fderiv_chart (hev.mono fun n hn => hmd n hn.2) hwd (hlim z hzS)
        (hegw.symm ▸ hder z hz)
    have hcoef : Tendsto (fun n => chartCoeff φ (J n) (z, φ (v n z))) atTop
        (𝓝 (chartCoeff φ J' (z, φ (w z)))) :=
      Tendsto.comp (g := fun p : ℕ × E => chartCoeff φ (J p.1) (z, p.2))
        (f := fun n => (n, φ (v n z))) (hJ (w z) z hzS.2 (φ (w z)) (mem_chart_target E (w z)))
        (tendsto_id.prodMk
          ((φ.continuousAt (mem_chart_source E (w z))).tendsto.comp (hlim z hzS)))
    have happ : ∀ a : ℝ × ℝ, Tendsto (fun n => fderiv ℝ (φ ∘ v n) z a) atTop
        (𝓝 (fderiv ℝ (φ ∘ w) z a)) := fun a =>
      ((ContinuousLinearMap.apply ℝ E a).continuous.tendsto _).comp hders
    refine equation_of_fderiv_comp_equation (IsManifold.chart_mem_maximalAtlas (w z)) hwd
      (mem_chart_source E (w z)) ?_
    refine tendsto_nhds_unique ((happ (1, 0)).add ((isBoundedBilinearMap_apply.continuous.tendsto
      (chartCoeff φ J' (z, φ (w z)), fderiv ℝ (φ ∘ w) z (0, 1))).comp
        (hcoef.prodMk_nhds (happ (0, 1))))) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    exact (fderiv_comp_equation (IsManifold.chart_mem_maximalAtlas (w z)) (hmd n hn.2) hn.1
      ((hsol n).equation z ⟨hn.2, hz.2⟩)).symm
  · exact T.isClosed_zero.mem_of_tendsto (hlim (0, t) ⟨ht, by simp, trivial⟩)
      ((hexh (0, t) ⟨ht, by simp, trivial⟩).mono fun n hn => (hsol n).edge_zero t hn)
  · exact T.isClosed_one.mem_of_tendsto (hlim (1, t) ⟨ht, by simp, trivial⟩)
      ((hexh (1, t) ⟨ht, by simp, trivial⟩).mono fun n hn => (hsol n).edge_one t hn)

/-- A sequence of solutions with locally bounded derivatives of all orders, for converging
structures, has a subsequence converging with all derivatives, locally uniformly, to a solution
of the limit structure. -/
theorem IsStripTarget.exists_subseq_isStripSolution (T : IsStripTarget (E := E) T₀ T₁ e)
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (J p.1) (z, p.2)) (atTop ×ˢ 𝓝 y)
        (𝓝 (chartCoeff (chartAt E x) J' (z, y))))
    {v : ℕ → ℝ × ℝ → X} {Dn : ℕ → Set (ℝ × ℝ)}
    (hsol : ∀ n, IsStripSolution T₀ T₁ (J n) (Dn n) (v n)) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hconvex : Convex ℝ D)
    (hbd : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ r > 0, (∀ᶠ n in atTop, ball z r ⊆ Dn n) ∧
      ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ ball z r,
        ‖iteratedFDerivWithin ℝ k (fun p => e (v n p)) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C) :
    ∃ (ψ : ℕ → ℕ) (w : ℝ × ℝ → X), StrictMono ψ ∧ IsStripSolution T₀ T₁ J' D w ∧
      TendstoLocallyUniformlyOn (fun n p => e (v (ψ n) p)) (fun p => e (w p)) atTop
        (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDerivWithin ℝ k (fun p => e (v (ψ n) p)) (Icc (0 : ℝ) 1 ×ˢ univ))
        (iteratedFDerivWithin ℝ k (fun p => e (w p)) (Icc (0 : ℝ) 1 ×ˢ univ)) atTop
        (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have huS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hu : UniqueDiffOn ℝ (D ∩ S) := inter_comm S D ▸ huS.inter hD
  have hiter : ∀ (k : ℕ) (f : ℝ × ℝ → W), EqOn (iteratedFDerivWithin ℝ k f (D ∩ S))
      (iteratedFDerivWithin ℝ k f S) (D ∩ S) := fun k f p hp => by
    rw [inter_comm D S, iteratedFDerivWithin_inter_open hD hp.1]
  obtain ⟨ψ, g, hψ, hg, hval, hders⟩ := exists_subseq_contDiffOn_tendsto
    (hconvex.inter ((convex_Icc _ _).prod convex_univ)) hu (f := fun n p => e (v n p))
    fun z hz => by
      obtain ⟨r, hr, hball, hC⟩ := hbd z hz
      obtain ⟨r', hr', hr'D⟩ := Metric.isOpen_iff.1 hD z hz.1
      refine ⟨min r r', lt_min hr hr', hball.mono fun n hn => ?_, fun k => ?_⟩
      · exact (T.contMDiff.comp_contMDiffOn (hsol n).contMDiffOn).contDiffOn.mono fun p hp =>
          ⟨hn (ball_subset_ball (min_le_left _ _) hp.2), hp.1.2⟩
      · obtain ⟨C, hC⟩ := hC k
        refine ⟨C, hC.mono fun n hn p hp => ?_⟩
        rw [hiter k _ hp.1]
        exact hn p ⟨hp.1.2, ball_subset_ball (min_le_left _ _) hp.2⟩
  have htop := hψ.tendsto_atTop
  have hexh : ∀ z ∈ D ∩ S, ∀ᶠ n in atTop, z ∈ Dn (ψ n) := fun z hz => by
    obtain ⟨r, hr, hball, -⟩ := hbd z hz
    exact (htop.eventually hball).mono fun n hn => hn (mem_ball_self hr)
  obtain ⟨w, hw, hweq⟩ := T.exists_isStripSolution_of_tendsto (J := fun n => J (ψ n))
    (fun x z hz y hy => (hJ x z hz y hy).comp ((htop.comp tendsto_fst).prodMk tendsto_snd))
    (fun n => hsol (ψ n)) hD hexh hg (fun z hz => hval.tendsto_at hz) fun z hz => by
      have hzS : z ∈ D ∩ S := ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
      have hnz : D ∩ S ∈ 𝓝 z := inter_mem (hD.mem_nhds hz.1)
        (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz.2)
          (prod_mono Ioo_subset_Icc_self (subset_refl _)))
      have hone : ∀ f : ℝ × ℝ → W, fderiv ℝ f z = continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W
          (iteratedFDerivWithin ℝ 1 f (D ∩ S) z) := fun f => by
        ext <;> simp [iteratedFDerivWithin_one_apply (hu z hzS),
          fderivWithin_of_mem_nhds hnz]
      simp only [hone]
      exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
        ((hders 1).tendsto_at hzS)
  have hEq : EqOn (fun p => e (w p)) g (D ∩ S) := fun p hp => (hweq p hp).1
  refine ⟨ψ, w, hψ, hw, hval.congr_right fun p hp => (hEq hp).symm, fun k => ?_⟩
  refine (((hders k).congr fun n p hp => hiter k _ hp).congr_right fun p hp => ?_)
  rw [← hiter k _ hp]
  exact (iteratedFDerivWithin_congr (fun q hq => hEq hq) hp k).symm

end FloerAnalysis
