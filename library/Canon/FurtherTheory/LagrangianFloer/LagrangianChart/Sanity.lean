/-
Tests for the charts of a symplectic manifold along a complex Lagrangian.
-/
import Canon.FurtherTheory.LagrangianFloer.LagrangianChart
import Canon.Lemmas.TopologicalTheories.SkeinFloer.MorseBottNormalForm
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CotangentLift
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ExistsChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ShearCover
import Canon.Models.FurtherTheory.LagrangianFloer.PuncturedPlane

/-!
# Tests for `L₀`-charts

Around every common point of two Lagrangians there is a chart.  It identifies their intersection
with the critical points of its function, whose Hessian is non-degenerate exactly where they are
transverse.  Where they meet cleanly, the function can be a sum of squares.  The projection to `U`
identifies the two Lagrangians and determines the chart near the intersection, and the chart
determines its function up to a locally constant one.  The coordinates on `U` are those of the
Lagrangian, and any other coordinates give a chart as well.  In the cotangent bundle of `ℂⁿ` there
are charts with every function, with any critical values, and with every linear polarisation that is
transverse to both Lagrangians; the double cover of the family of these polarisations is computed.
-/

noncomputable section

namespace FurtherTheory.LagrangianFloer.LagrangianChartTests

open Set Topology Filter Function TopologicalSpace
open scoped Manifold ContDiff

/-- The differential vanishes where the derivative does. -/
theorem differential_eq_zero_iff {n : ℕ} {f : Coord n → ℂ} {q : Coord n} :
    differential f q = 0 ↔ fderiv ℂ f q = 0 :=
  ⟨fun h => ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ (Fin n)).ext fun i => by
      rw [Pi.basisFun_apply]
      exact congrFun h i), fun h => funext fun i => by rw [differential, h]; rfl⟩

/-- **Charts exist** around every common point of the two Lagrangians. -/
theorem exists_chart {n : ℕ} (L : LagrangianPair n) {x : L.ambient} (h₀ : x ∈ L.fst.carrier)
    (h₁ : x ∈ L.snd.carrier) : ∃ c : LZeroChart L, x ∈ c.iso.source :=
  (exists_LZeroChart L h₀ h₁).imp fun c hc => (c.mem_source_iff.1 hc).1

section Chart

variable {n : ℕ} {L : LagrangianPair n} (c : LZeroChart L)

/-- The open set `U` of a chart, in coordinates. -/
def domain : Set (Coord n) :=
  {q | (q, 0) ∈ c.iso.target}

/-- **The isomorphism `i`**: a chart identifies its part of the intersection of the Lagrangians with
the critical points of its function. -/
theorem exists_homeomorph_critical :
    ∃ i : ↥(c.iso.source ∩ (L.fst.carrier ∩ L.snd.carrier)) ≃ₜ
        ↥(domain c ∩ {q | differential c.potential q = 0}),
      ∀ x : ↥(c.iso.source ∩ (L.fst.carrier ∩ L.snd.carrier)), c.iso x = ((i x).1, 0) := by
  have h0 : ∀ x ∈ c.iso.source ∩ (L.fst.carrier ∩ L.snd.carrier),
      c.iso x = ((c.iso x).1, 0) := fun x hx =>
    Prod.ext rfl ((c.iso_mem_fst_iff x hx.1).1 hx.2.1)
  refine ⟨{ toFun := fun x => ⟨(c.iso x).1, ?_, ?_⟩
            invFun := fun q => ⟨c.iso.symm (q.1, 0), c.iso.map_target q.2.1, ?_, ?_⟩
            left_inv := fun x => Subtype.ext ?_
            right_inv := fun q => Subtype.ext ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x => h0 x x.2⟩
  · exact c.iso_zero_mem _ (c.iso.map_source x.2.1)
  · exact ((c.iso_mem_snd_iff x x.2.1).1 x.2.2.2).symm.trans ((c.iso_mem_fst_iff x x.2.1).1 x.2.2.1)
  · exact (c.iso_mem_fst_iff _ (c.iso.map_target q.2.1)).2 (by rw [c.iso.right_inv q.2.1])
  · refine (c.iso_mem_snd_iff _ (c.iso.map_target q.2.1)).2 ?_
    rw [c.iso.right_inv q.2.1]
    exact (show differential c.potential q.1 = 0 from q.2.2).symm
  · exact (congrArg c.iso.symm (h0 x x.2)).symm.trans (c.iso.left_inv x.2.1)
  · exact congrArg Prod.fst (c.iso.right_inv q.2.1)
  · exact (continuous_fst.comp (c.iso.continuousOn.comp_continuous continuous_subtype_val
      fun x => x.2.1)).subtype_mk _
  · exact (c.iso.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun q => q.2.1).subtype_mk _

/-- The part of a subset of the manifold in a chart is identified with the open set `U` by the
polarisation, if it is the graph of a continuous map. -/
theorem exists_homeomorph_graph {S : Set L.ambient} {p : Coord n → Coord n}
    (hp : ContinuousOn p (domain c)) (h : ∀ q ∈ domain c, (q, p q) ∈ c.iso.target)
    (hS : ∀ x ∈ c.iso.source, x ∈ S ↔ (c.iso x).2 = p (c.iso x).1) :
    ∃ e : ↥(c.iso.source ∩ S) ≃ₜ domain c,
      ∀ x : ↥(c.iso.source ∩ S), (e x : Coord n) = (c.iso x).1 := by
  refine ⟨{ toFun := fun x => ⟨(c.iso x).1, c.iso_zero_mem _ (c.iso.map_source x.2.1)⟩
            invFun := fun q => ⟨c.iso.symm (q.1, p q), c.iso.map_target (h q q.2),
              (hS _ (c.iso.map_target (h q q.2))).2 (by rw [c.iso.right_inv (h q q.2)])⟩
            left_inv := fun x => Subtype.ext ?_
            right_inv := fun q => Subtype.ext ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x => rfl⟩
  · have h1 : ((c.iso x).1, p (c.iso x).1) = c.iso x :=
      Prod.ext rfl ((hS x x.2.1).1 x.2.2).symm
    exact (congrArg c.iso.symm h1).trans (c.iso.left_inv x.2.1)
  · exact congrArg Prod.fst (c.iso.right_inv (h q q.2))
  · exact (continuous_fst.comp (c.iso.continuousOn.comp_continuous continuous_subtype_val
      fun x => x.2.1)).subtype_mk _
  · exact (c.iso.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk hp.domRestrict) fun q => h q q.2).subtype_mk _

/-- The differential of the function is continuous. -/
theorem continuousOn_differential : ContinuousOn (differential c.potential) (domain c) :=
  continuousOn_pi.2 fun _ => c.iso_analyticOn.fderiv.continuousOn.clm_apply continuousOn_const

/-- **The polarisation** identifies the parts of both Lagrangians in a chart with the open set `U`,
and so with each other. -/
theorem exists_homeomorph_base :
    (∃ e : ↥(c.iso.source ∩ L.fst.carrier) ≃ₜ domain c,
      ∀ x : ↥(c.iso.source ∩ L.fst.carrier), (e x : Coord n) = (c.iso x).1) ∧
    ∃ e : ↥(c.iso.source ∩ L.snd.carrier) ≃ₜ domain c,
      ∀ x : ↥(c.iso.source ∩ L.snd.carrier), (e x : Coord n) = (c.iso x).1 :=
  ⟨exists_homeomorph_graph c continuousOn_const (fun _ hq => hq) c.iso_mem_fst_iff,
    exists_homeomorph_graph c (continuousOn_differential c) c.iso_graph_mem c.iso_mem_snd_iff⟩

/-- The set `U` is open. -/
theorem isOpen_domain : IsOpen (domain c) :=
  c.iso.open_target.preimage (by fun_prop)

/-- **The function** is determined by the isomorphism up to a locally constant function. -/
theorem potential_sub_eventuallyEq {c c' : LZeroChart L} (h : c.iso = c'.iso) {q : Coord n}
    (hq : q ∈ domain c) :
    ∀ᶠ r in 𝓝 q, c.potential r - c'.potential r = c.potential q - c'.potential q := by
  have hb : domain c = domain c' := by rw [domain, domain, h]
  have hd : ∀ r ∈ domain c, differential c.potential r = differential c'.potential r :=
    fun r hr => by
      have hm := c.iso_graph_mem r hr
      have h1 := c.iso.map_target hm
      have h2 := (c'.iso_mem_snd_iff _ (h ▸ h1)).1 ((c.iso_mem_snd_iff _ h1).2 (by
        rw [c.iso.right_inv hm]))
      rwa [← h, c.iso.right_inv hm] at h2
  have hf : ∀ r ∈ domain c, fderiv ℂ c.potential r = fderiv ℂ c'.potential r := fun r hr => by
    refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ (Fin n)).ext fun i => ?_)
    rw [Pi.basisFun_apply]
    exact congrFun (hd r hr) i
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 (isOpen_domain c) q hq
  filter_upwards [Metric.ball_mem_nhds q hε] with r hr
  refine (convex_ball q ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (f := fun r => c.potential r - c'.potential r) (fun r hr =>
      ((c.iso_analyticOn r (hB hr)).differentiableAt.sub
        (c'.iso_analyticOn r (hb.subset (hB hr))).differentiableAt).differentiableWithinAt)
    (fun r hr => ?_) hr (Metric.mem_ball_self hε)
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hr]
  exact (fderiv_fun_sub (c.iso_analyticOn r (hB hr)).differentiableAt
    (c'.iso_analyticOn r (hb.subset (hB hr))).differentiableAt).trans
      (sub_eq_zero.2 (hf r (hB hr)))

/-- A constant may be added to the function of a chart. -/
def addConst (v : ℂ) : LZeroChart L :=
  have h : differential (fun q => c.potential q + v) = differential c.potential := by
    unfold differential
    simp_rw [fderiv_add_const]
  { c with
    potential := fun q => c.potential q + v
    iso_analyticOn := c.iso_analyticOn.add analyticOnNhd_const
    iso_graph_mem := h ▸ c.iso_graph_mem
    iso_mem_snd_iff := h ▸ c.iso_mem_snd_iff }

/-- The part of a chart for vanishing cycles leaves out the fibres over the critical points at which
the function does not vanish. -/
theorem mem_toChart_source_iff {x : L.ambient} : x ∈ c.toChart.source ↔ x ∈ c.iso.source ∧
    (differential c.potential (c.iso x).1 = 0 → c.potential (c.iso x).1 = 0) := by
  refine c.mem_source_iff.trans (and_congr_right fun hx => ⟨fun h => h.self_of_nhds, fun h => ?_⟩)
  have hq : (c.iso x).1 ∈ domain c := c.iso_zero_mem _ (c.iso.map_source hx)
  by_cases hd : differential c.potential (c.iso x).1 = 0
  · filter_upwards [eventually_eq_of_fderiv_eq_zero (c.iso_analyticOn _ hq)] with r hr hr0
    exact (hr (differential_eq_zero_iff.1 hr0)).trans (h hd)
  · have hc := (continuousOn_differential c).continuousAt ((isOpen_domain c).mem_nhds hq)
    filter_upwards [hc.eventually_ne hd] with r hr hr0
    exact (hr hr0).elim

/-- **All critical values** are treated alike: each point of a chart lies in the part for vanishing
cycles of the same chart, for a function which differs by a constant. -/
theorem exists_mem_toChart_addConst {x : L.ambient} (hx : x ∈ c.iso.source) :
    ∃ v, x ∈ (addConst c v).toChart.source :=
  ⟨-c.potential (c.iso x).1, (mem_toChart_source_iff _).2 ⟨hx, fun _ => add_neg_cancel _⟩⟩

/-- The isomorphism of a chart is holomorphic. -/
theorem mdifferentiable_iso :
    c.iso.MDifferentiable 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas c.iso_mem_maximalAtlas).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas c.iso_mem_maximalAtlas).mdifferentiableOn (by simp)⟩

/-- A symplectic linear map which keeps the first component keeps differences in the second. -/
theorem eq_of_canonicalForm_eq {A : Coord n × Coord n →L[ℂ] Coord n × Coord n}
    (h1 : ∀ v, (A v).1 = v.1) (h2 : ∀ v w, canonicalForm (A v) (A w) = canonicalForm v w)
    (p : Coord n) : A (0, p) = (0, p) := by
  refine Prod.ext (h1 _) (funext fun i => ?_)
  have h := h2 (0, p) (Pi.single i 1, 0)
  simp only [canonicalForm, h1] at h
  simpa [Pi.single_apply] using h

/-- **The polarisation determines the isomorphism**: two charts with the same projection to `U` near
a point of the first Lagrangian agree near this point. -/
theorem iso_eventuallyEq {c c' : LZeroChart L} {x : L.ambient} (h₀ : x ∈ L.fst.carrier)
    (hx : x ∈ c.iso.source) (hx' : x ∈ c'.iso.source)
    (h : ∀ᶠ y in 𝓝 x, (c.iso y).1 = (c'.iso y).1) :
    c.iso =ᶠ[𝓝 x] c'.iso := by
  set φ : Coord n × Coord n → Coord n × Coord n := c'.iso ∘ c.iso.symm
  have hq : c.iso x = ((c.iso x).1, 0) := Prod.ext rfl ((c.iso_mem_fst_iff x hx).1 h₀)
  -- a ball in which the two charts are defined and have the same projection
  have hev : ∀ᶠ a in 𝓝 (c.iso x), a ∈ c.iso.target ∧ c.iso.symm a ∈ c'.iso.source ∧
      (φ a).1 = a.1 := by
    have hs := c.iso.continuousAt_symm (c.iso.map_source hx)
    rw [ContinuousAt, c.iso.left_inv hx] at hs
    filter_upwards [c.iso.open_target.mem_nhds (c.iso.map_source hx),
      hs.eventually (c'.iso.open_source.mem_nhds hx'), hs.eventually h] with a h1 h2 h3
    exact ⟨h1, h2, h3.symm.trans (congrArg Prod.fst (c.iso.right_inv h1))⟩
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hd : ∀ a ∈ Metric.ball (c.iso x) ε, DifferentiableAt ℂ φ a ∧
      ∀ p, fderiv ℂ φ a (0, p) = (0, p) := fun a ha => by
    obtain ⟨h1, h2, -⟩ := hB a ha
    have hs := (mdifferentiable_iso c).mdifferentiableAt_symm h1
    have hc' := (mdifferentiable_iso c').mdifferentiableAt h2
    have hφ : DifferentiableAt ℂ φ a := (hc'.comp a hs).differentiableAt
    have hm := mfderiv_comp a hc' hs
    rw [mfderiv_eq_fderiv] at hm
    refine ⟨hφ, eq_of_canonicalForm_eq (fun v => ?_) fun v w => ?_⟩
    · have h3 : (fun b => (φ b).1) =ᶠ[𝓝 a] fun b => b.1 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ha] with b hb
        exact (hB b hb).2.2
      exact congrArg (fun f : Coord n × Coord n →L[ℂ] Coord n => f v)
        ((hφ.hasFDerivAt.fst.congr_of_eventuallyEq h3.symm).unique hasFDerivAt_fst)
    · have h4 : ∀ v, mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.iso
          (c.iso.symm a) (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n)
            c.iso.symm a v) = v := fun v =>
        congrArg (fun f : Coord n × Coord n →L[ℂ] Coord n × Coord n => f v)
          ((mdifferentiable_iso c).comp_symm_deriv h1)
      have h5 : ∀ v, fderiv ℂ φ a v = mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n)
          c'.iso (c.iso.symm a) (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n)
            c.iso.symm a v) := fun v =>
        congrArg (fun f : Coord n × Coord n →L[ℂ] Coord n × Coord n => f v) hm
      exact (congrArg₂ canonicalForm (h5 v) (h5 w)).trans ((c'.iso_form_eq _ h2 _ _).symm.trans
        ((c.iso_form_eq _ (c.iso.map_target h1) _ _).trans (congrArg₂ canonicalForm (h4 v) (h4 w))))
  -- on the fibres of the projection the two charts differ by a constant
  have hc : ∀ a ∈ Metric.ball (c.iso x) ε, φ a = a := fun a ha => by
    rw [hq] at ha
    have ha1 : dist a.1 (c.iso x).1 < ε := (le_max_left _ _).trans_lt ha
    have hmem : ∀ p ∈ Metric.ball (0 : Coord n) ε, (a.1, p) ∈ Metric.ball (c.iso x) ε :=
      fun p hp => by
        rw [hq]
        exact max_lt ha1 hp
    have hD : ∀ p ∈ Metric.ball (0 : Coord n) ε,
        HasFDerivAt (fun p => φ (a.1, p) - (a.1, p)) (0 : Coord n →L[ℂ] Coord n × Coord n) p :=
      fun p hp => by
        have h1 := hasFDerivAt_prodMk_right (𝕜 := ℂ) a.1 p
        refine (((hd _ (hmem p hp)).1.hasFDerivAt.comp p h1).sub h1).congr_fderiv ?_
        exact ContinuousLinearMap.ext fun u => sub_eq_zero.2 ((hd _ (hmem p hp)).2 u)
    have h0 := (convex_ball (0 : Coord n) ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun p hp => (hD p hp).differentiableAt.differentiableWithinAt) (fun p hp =>
        (fderivWithin_of_isOpen Metric.isOpen_ball hp).trans (hD p hp).fderiv)
      ((le_max_right _ _).trans_lt ha : dist a.2 0 < ε) (Metric.mem_ball_self hε)
    have h1 := hB _ (hmem 0 (Metric.mem_ball_self hε))
    have h2 : φ (a.1, 0) = (a.1, 0) := Prod.ext h1.2.2 ((c'.iso_mem_fst_iff _ h1.2.1).1
      ((c.iso_mem_fst_iff _ (c.iso.map_target h1.1)).2 (by rw [c.iso.right_inv h1.1])))
    exact sub_eq_zero.1 (h0.trans (sub_eq_zero.2 h2))
  have hx'' := c.iso.continuousAt hx
  filter_upwards [c.iso.open_source.mem_nhds hx, hx'' (Metric.ball_mem_nhds _ hε)] with y hy hy'
  exact ((congrArg c'.iso (c.iso.left_inv hy)).symm.trans (hc _ hy')).symm

/-- The derivative of a chart on a tangent space of a Lagrangian. -/
def chartDeriv {Λ : SpinLagrangian L.isSymplectic} (x : Λ.carrier) :
    TangentSpace 𝓘(ℂ, Coord n) x →L[ℂ] Coord n × Coord n :=
  (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.iso x).comp
    (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val x)

variable {c} in
/-- The derivative of a chart on a tangent space of a Lagrangian is injective. -/
theorem injective_chartDeriv {Λ : SpinLagrangian L.isSymplectic} {x : Λ.carrier}
    (hx : x.1 ∈ c.iso.source) : Injective (chartDeriv c x) :=
  ((mdifferentiable_iso c).mfderiv_injective hx).comp
    (Λ.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) x)

/-- If a Lagrangian is a graph in a chart, its tangent spaces are the graphs of the derivatives. -/
theorem mem_range_chartDeriv {Λ : SpinLagrangian L.isSymplectic} {x : Λ.carrier}
    (hx : x.1 ∈ c.iso.source) {p : Coord n → Coord n}
    (hp : DifferentiableAt ℂ p (c.iso x).1)
    (hΛ : ∀ y ∈ c.iso.source, y ∈ Λ.carrier ↔ (c.iso y).2 = p (c.iso y).1)
    (a : Coord n × Coord n) :
    a ∈ range (chartDeriv c x) ↔ a.2 = fderiv ℂ p (c.iso x).1 a.1 := by
  have hg := ((mdifferentiable_iso c).mdifferentiableAt hx).hasMFDerivAt.comp x
    (Λ.isSmoothEmbedding.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h1 := ((ContinuousLinearMap.fst ℂ (Coord n) (Coord n)).hasFDerivAt
    (x := c.iso x)).hasMFDerivAt.comp x hg
  have h2 := ((ContinuousLinearMap.snd ℂ (Coord n) (Coord n)).hasFDerivAt
    (x := c.iso x)).hasMFDerivAt.comp x hg
  have he : (fun y : Λ.carrier => (c.iso y).2) =ᶠ[𝓝 x] fun y => p (c.iso y).1 := by
    filter_upwards [(c.iso.open_source.preimage continuous_subtype_val).mem_nhds hx] with y hy
    exact (hΛ y hy).1 y.2
  have h3 := hasMFDerivAt_unique h2
    ((hp.hasFDerivAt.hasMFDerivAt.comp x h1).congr_of_eventuallyEq he)
  have h4 : ∀ v, (chartDeriv c x v).2 = fderiv ℂ p (c.iso x).1 (chartDeriv c x v).1 := fun v =>
    congrArg (fun f : TangentSpace 𝓘(ℂ, Coord n) x →L[ℂ] Coord n => f v) h3
  refine ⟨?_, fun ha => ?_⟩
  · rintro ⟨v, rfl⟩
    exact h4 v
  · let P : Coord n →ₗ[ℂ] Coord n := LinearMap.fst ℂ _ _ ∘ₗ (chartDeriv c x).toLinearMap
    have hP : Injective P := (injective_iff_map_eq_zero P).2 fun v hv =>
      injective_chartDeriv hx ((Prod.ext hv ((h4 v).trans (by
        rw [show (chartDeriv c x v).1 = 0 from hv, map_zero]; rfl))).trans (map_zero _).symm)
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hP a.1
    have hv' : (chartDeriv c x v).1 = a.1 := hv
    exact ⟨v, Prod.ext hv' ((h4 v).trans (by rw [hv', ha]))⟩

open Classical in
/-- The coordinates of a chart on `U`, as coordinates of the first Lagrangian. -/
def coordinates [Nonempty L.fst.carrier] : OpenPartialHomeomorph L.fst.carrier (Coord n) where
  toFun x := (c.iso x).1
  invFun q := if h : q ∈ domain c then ⟨c.iso.symm (q, 0), (c.iso_mem_fst_iff _
    (c.iso.map_target h)).2 (by rw [c.iso.right_inv h])⟩ else Classical.arbitrary _
  source := {x | x.1 ∈ c.iso.source}
  target := domain c
  map_source' x hx := c.iso_zero_mem _ (c.iso.map_source hx)
  map_target' q hq := by
    rw [dif_pos hq]
    exact c.iso.map_target hq
  left_inv' x hx := by
    rw [dif_pos (show (c.iso x).1 ∈ domain c from c.iso_zero_mem _ (c.iso.map_source hx))]
    refine Subtype.ext (Eq.trans ?_ (c.iso.left_inv hx))
    exact congrArg c.iso.symm (Prod.ext rfl ((c.iso_mem_fst_iff x hx).1 x.2).symm)
  right_inv' q hq := by
    rw [dif_pos hq]
    exact congrArg Prod.fst (c.iso.right_inv hq)
  open_source := c.iso.open_source.preimage continuous_subtype_val
  open_target := isOpen_domain c
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (c.iso.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
  continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
    ((c.iso.continuousOn_symm.comp (f := fun q => (q, 0)) (by fun_prop) fun _ hq => hq).congr
      fun q hq => congrArg Subtype.val (dif_pos hq))

/-- **The open set `U`** of a chart is open in the first Lagrangian, and the chart has holomorphic
coordinates on it. -/
theorem coordinates_mem_maximalAtlas [Nonempty L.fst.carrier] :
    coordinates c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coord n) ω L.fst.carrier := by
  refine mem_maximalAtlas_of_injective_mfderiv fun x hx => (injective_iff_map_eq_zero _).2
    fun v hv => injective_chartDeriv hx (Eq.trans ?_ (map_zero _).symm)
  have h2 := (mem_range_chartDeriv c hx (p := fun _ => 0) (differentiableAt_const _)
    c.iso_mem_fst_iff (chartDeriv c x v)).1 ⟨v, rfl⟩
  have hg := ((mdifferentiable_iso c).mdifferentiableAt hx).hasMFDerivAt.comp x
    (L.fst.isSmoothEmbedding.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h1 := (((ContinuousLinearMap.fst ℂ (Coord n) (Coord n)).hasFDerivAt
    (x := c.iso x)).hasMFDerivAt.comp x hg).mfderiv
  refine Prod.ext ?_ (h2.trans (by simp))
  exact (congrArg (fun f : TangentSpace 𝓘(ℂ, Coord n) x →L[ℂ] Coord n => f v) h1).symm.trans hv

/-- Two charts on the same open set `S` whose polarisations have the same leaves. -/
def HaveSameLeaves (c c' : LZeroChart L) : Prop :=
  c'.iso.source = c.iso.source ∧ ∀ x ∈ c.iso.source, ∀ y ∈ c.iso.source,
    (c'.iso x).1 = (c'.iso y).1 ↔ (c.iso x).1 = (c.iso y).1

/-- **The choice of coordinates** on `U` does not matter: in every system of holomorphic coordinates
of the first Lagrangian there is a chart with the same open set `S`, the same polarisation and the
same function on `U`. -/
theorem exists_chart_coordinates {ψ : OpenPartialHomeomorph L.fst.carrier (Coord n)}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coord n) ω L.fst.carrier)
    (hU : ∀ x : L.fst.carrier, x.1 ∈ c.iso.source → x ∈ ψ.source) :
    ∃ c' : LZeroChart L, HaveSameLeaves c c' ∧
      ∀ x : L.fst.carrier, x.1 ∈ c.iso.source →
        c'.iso x = (ψ x, 0) ∧ c'.potential (ψ x) = c.potential (c.iso x).1 := by
  have : Nonempty L.fst.carrier := ⟨ψ.symm 0⟩
  set φ := (coordinates c).symm.trans ψ
  have hφ := (contDiffGroupoid ω 𝓘(ℂ, Coord n)).compatible_of_mem_maximalAtlas
    (coordinates_mem_maximalAtlas c) hψ
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hφ
  have hA : ∀ {f : Coord n → Coord n} {s : Set (Coord n)}, IsOpen s →
      (contDiffPregroupoid ω 𝓘(ℂ, Coord n)).property f s → AnalyticOnNhd ℂ f s := fun hs h =>
    hs.analyticOn_iff_analyticOnNhd.1 (ContDiffOn.analyticOn (by
      simpa [contDiffPregroupoid] using h))
  have hs : ∀ q ∈ domain c, q ∈ φ.source := fun q hq =>
    ⟨hq, hU _ ((coordinates c).map_target hq)⟩
  let c' := c.changeCoord (hA φ.open_source hφ.1) (hA φ.open_target hφ.2)
  have hq : ∀ x ∈ c.iso.source, (c.iso x).1 ∈ φ.source := fun x hx =>
    hs _ (c.iso_zero_mem _ (c.iso.map_source hx))
  refine ⟨c', ⟨ext fun x => and_iff_left_of_imp (hq x), fun x hx y hy => ?_⟩, fun x hx => ?_⟩
  · exact φ.injOn.eq_iff (hq x hx) (hq y hy)
  · have h0 : c.iso x = ((c.iso x).1, 0) := Prod.ext rfl ((c.iso_mem_fst_iff x hx).1 x.2)
    have h1 : φ (c.iso x).1 = ψ x := congrArg ψ ((coordinates c).left_inv hx)
    refine ⟨(congrArg (liftFun φ φ.symm) h0).trans ((liftFun_zero _ _ _).trans (by rw [h1])), ?_⟩
    rw [← h1]
    exact congrArg c.potential (φ.left_inv (hq x hx))

/-- **The Hessian**: the Lagrangians are transverse at a common point exactly when the function is
non-degenerate there. -/
theorem transverse_iff {x : L.ambient} (hx : x ∈ c.iso.source) (h₀ : x ∈ L.fst.carrier)
    (h₁ : x ∈ L.snd.carrier) :
    (∀ (v : TangentSpace 𝓘(ℂ, Coord n) (⟨x, h₀⟩ : L.fst.carrier))
      (w : TangentSpace 𝓘(ℂ, Coord n) (⟨x, h₁⟩ : L.snd.carrier)),
      (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val (⟨x, h₀⟩ : L.fst.carrier) v :
          TangentSpace 𝓘(ℂ, Coord n × Coord n) x) =
        mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val (⟨x, h₁⟩ : L.snd.carrier) w →
      v = 0) ↔
    Injective (fderiv ℂ (differential c.potential) (c.iso x).1) := by
  have hq : (c.iso x).1 ∈ domain c := c.iso_zero_mem _ (c.iso.map_source hx)
  have hd : DifferentiableAt ℂ (differential c.potential) (c.iso x).1 :=
    differentiableAt_pi.2 fun i => (c.iso_analyticOn.fderiv _ hq).differentiableAt.clm_apply
      (differentiableAt_const _)
  have t₀ := mem_range_chartDeriv c (Λ := L.fst) (x := ⟨x, h₀⟩) hx (p := fun _ => 0)
    (differentiableAt_const _) c.iso_mem_fst_iff
  have t₁ := mem_range_chartDeriv c (Λ := L.snd) (x := ⟨x, h₁⟩) hx hd c.iso_mem_snd_iff
  constructor
  · refine fun h => (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨v, hv⟩ := (t₀ (a, 0)).2 (by simp)
    obtain ⟨w, hw⟩ := (t₁ (a, 0)).2 ha.symm
    have h1 := h v w ((mdifferentiable_iso c).mfderiv_injective hx (hv.trans hw.symm))
    rw [h1, map_zero] at hv
    exact congrArg Prod.fst hv.symm
  · intro h v w hvw
    have h1 : chartDeriv c (⟨x, h₀⟩ : L.fst.carrier) v = chartDeriv c (⟨x, h₁⟩ : L.snd.carrier) w :=
      congrArg (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.iso x) hvw
    have h2 := (t₀ _).1 ⟨v, rfl⟩
    have h3 := (t₁ _).1 ⟨w, rfl⟩
    rw [← h1, h2] at h3
    have h4 := h (a₁ := (chartDeriv c (⟨x, h₀⟩ : L.fst.carrier) v).1) (a₂ := 0)
      (h3.symm.trans (by simp))
    exact injective_chartDeriv (Λ := L.fst) (x := ⟨x, h₀⟩) hx
      ((Prod.ext h4 (h2.trans (by simp))).trans (map_zero _).symm)

/-- **Clean intersections**: if the Lagrangians contain an immersed germ `γ` of dimension `k` and no
other tangent vectors are common to both at its point, then there is a chart around this point whose
function is the sum of the squares of the last `n - k` coordinates. -/
theorem exists_chart_clean {k : ℕ} {γ : (Fin k → ℂ) → L.ambient} {x : L.ambient} (hγ₀ : γ 0 = x)
    (h₀ : x ∈ L.fst.carrier) (h₁ : x ∈ L.snd.carrier)
    (hγ : ContMDiffAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Coord n × Coord n) ω γ 0)
    (hinj : Injective (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Coord n × Coord n) γ 0))
    (hmem : ∀ᶠ s in 𝓝 0, γ s ∈ L.fst.carrier ∩ L.snd.carrier)
    (hclean : ∀ (v : TangentSpace 𝓘(ℂ, Coord n) (⟨x, h₀⟩ : L.fst.carrier))
      (w : TangentSpace 𝓘(ℂ, Coord n) (⟨x, h₁⟩ : L.snd.carrier)),
      (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val (⟨x, h₀⟩ : L.fst.carrier) v :
          TangentSpace 𝓘(ℂ, Coord n × Coord n) x) =
        mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val (⟨x, h₁⟩ : L.snd.carrier) w →
      ∃ s, mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Coord n × Coord n) γ 0 s =
        mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val (⟨x, h₀⟩ : L.fst.carrier) v) :
    ∃ c : LZeroChart L, x ∈ c.iso.source ∧ c.iso x = 0 ∧
      ∀ q ∈ domain c, c.potential q = ∑ i with k ≤ i.1, q i ^ 2 := by
  subst hγ₀
  obtain ⟨c, hc⟩ := exists_LZeroChart L h₀ h₁
  have hx : γ 0 ∈ c.iso.source := hc.1
  set q₀ := (c.iso (γ 0)).1 with hq₀
  have hq : q₀ ∈ domain c := c.iso_zero_mem _ (c.iso.map_source hx)
  have hf := c.iso_analyticOn _ hq
  have hcrit : ∀ x ∈ c.iso.source, x ∈ L.fst.carrier ∩ L.snd.carrier →
      (c.iso x).2 = 0 ∧ fderiv ℂ c.potential (c.iso x).1 = 0 := fun x hx h =>
    have h1 := (c.iso_mem_fst_iff x hx).1 h.1
    ⟨h1, differential_eq_zero_iff.1 (((c.iso_mem_snd_iff x hx).1 h.2).symm.trans h1)⟩
  have hf0 : c.potential q₀ = 0 := ((mem_toChart_source_iff c).1 hc).2
    (differential_eq_zero_iff.2 (hcrit _ hx ⟨h₀, h₁⟩).2)
  -- the germ in the chart
  have hG : MDifferentiableAt 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.iso (γ 0) :=
    (mdifferentiable_iso c).mdifferentiableAt hx
  have hGγ : AnalyticAt ℂ (c.iso ∘ γ) 0 :=
    ((contMDiffAt_of_mem_maximalAtlas c.iso_mem_maximalAtlas hx).comp 0 hγ).contDiffAt.analyticAt
  have hd : ∀ s, fderiv ℂ (c.iso ∘ γ) 0 s =
      mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.iso (γ 0)
        (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Coord n × Coord n) γ 0 s) := fun s => by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply 0 hG (hγ.mdifferentiableAt (by simp)) s
  have hev : ∀ᶠ s in 𝓝 0, (c.iso (γ s)).2 = 0 ∧ fderiv ℂ c.potential (c.iso (γ s)).1 = 0 := by
    filter_upwards [hmem, hγ.continuousAt (c.iso.open_source.mem_nhds hx)] with s h1 h2
      using hcrit _ h2 h1
  have hg : AnalyticAt ℂ (fun s => (c.iso (γ s)).1) 0 := analyticAt_fst.comp hGγ
  have hg1 : ∀ s, fderiv ℂ (fun s => (c.iso (γ s)).1) 0 s = (fderiv ℂ (c.iso ∘ γ) 0 s).1 := fun s =>
    congrArg (fun f : (Fin k → ℂ) →L[ℂ] Coord n => f s) hGγ.differentiableAt.hasFDerivAt.fst.fderiv
  have hg2 : ∀ s, (fderiv ℂ (c.iso ∘ γ) 0 s).2 = 0 := fun s =>
    congrArg (fun f : (Fin k → ℂ) →L[ℂ] Coord n => f s)
      (hGγ.differentiableAt.hasFDerivAt.snd.unique
        ((hasFDerivAt_const (0 : Coord n) _).congr_of_eventuallyEq (hev.mono fun s hs => hs.1)))
  have hginj : Injective (fderiv ℂ (fun s => (c.iso (γ s)).1) 0) :=
    (injective_iff_map_eq_zero _).2 fun s hs => (injective_iff_map_eq_zero _).1 hinj s <|
      (injective_iff_map_eq_zero _).1 ((mdifferentiable_iso c).mfderiv_injective hx) _ <|
        (hd s).symm.trans (Prod.ext ((hg1 s).symm.trans hs) (hg2 s))
  have hker : ∀ v, fderiv ℂ (fderiv ℂ c.potential) q₀ v = 0 →
      v ∈ (fderiv ℂ (fun s => (c.iso (γ s)).1) 0 : (Fin k → ℂ) →ₗ[ℂ] Coord n).range := by
    intro v hv
    have hdd : DifferentiableAt ℂ (differential c.potential) q₀ := differentiableAt_pi.2 fun i =>
      hf.fderiv.differentiableAt.clm_apply (differentiableAt_const _)
    obtain ⟨u, hu⟩ := (mem_range_chartDeriv c (Λ := L.fst) (x := ⟨γ 0, h₀⟩) hx (p := fun _ => 0)
      (differentiableAt_const _) c.iso_mem_fst_iff (v, 0)).2 (by simp)
    obtain ⟨w, hw⟩ := (mem_range_chartDeriv c (Λ := L.snd) (x := ⟨γ 0, h₁⟩) hx hdd
      c.iso_mem_snd_iff (v, 0)).2 (funext fun i => by
        have h := hf.fderiv.differentiableAt.hasFDerivAt.clm_apply
          (hasFDerivAt_const (Pi.single i 1 : Coord n) q₀)
        have h' := congrArg (fun f : Coord n →L[ℂ] ℂ => f v)
          ((hasFDerivAt_pi'.1 hdd.hasFDerivAt i).unique h)
        simpa [hv] using h'.symm)
    obtain ⟨s, hs⟩ := hclean u w ((mdifferentiable_iso c).mfderiv_injective hx (hu.trans hw.symm))
    exact ⟨s, (hg1 s).trans (congrArg Prod.fst ((hd s).trans ((congrArg _ hs).trans hu)))⟩
  obtain ⟨m, e, hkm, h0, he0, he, he', hef⟩ := FarTopology.SkeinFloer.MorseBott.exists_normalForm hf
    hg rfl hginj (hev.mono fun s hs => hs.2) hker
  rw [Module.finrank_fin_fun] at hkm
  subst hkm
  let l : ((Fin k → ℂ) × (Fin m → ℂ)) ≃L[ℂ] Coord (k + m) :=
    ((LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin m) ℂ ℂ).symm.trans
      (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv.symm)).toContinuousLinearEquiv
  let φ := e.symm.trans l.toHomeomorph.toOpenPartialHomeomorph
  have hφ : AnalyticOnNhd ℂ φ φ.source := fun q hq =>
    (l.toContinuousLinearMap.analyticAt _).comp (he' q hq.1)
  have hφ' : AnalyticOnNhd ℂ φ.symm φ.target := fun q hq =>
    (he _ hq.2).comp (l.symm.toContinuousLinearMap.analyticAt _)
  have hφq : φ q₀ = 0 := by
    show l (e.symm q₀) = 0
    rw [← he0, e.left_inv h0, map_zero]
  have hq₁ : q₀ ∈ e.target := he0 ▸ e.map_source h0
  refine ⟨c.changeCoord hφ hφ', ⟨hx, hq₁, trivial⟩, ?_, fun q hq => ?_⟩
  · show liftFun φ φ.symm (c.iso (γ 0)) = 0
    rw [show c.iso (γ 0) = (q₀, 0) from Prod.ext rfl (hcrit _ hx ⟨h₀, h₁⟩).1, liftFun_zero, hφq]
    rfl
  · refine (hef _ ((c.mem_target_trans_iff hφ hφ').1 hq).1.2).1.trans ?_
    rw [hf0, zero_add, Finset.sum_filter, Fin.sum_univ_add, Finset.sum_eq_zero fun i _ =>
      if_neg i.2.not_ge, zero_add]
    simp [l]

/-- **The double cover `Q`**: over a family of charts, the isomorphisms of the spin structures which
square to the isomorphism of the canonical bundles form a double cover. -/
theorem isDoubleCovering_rootCover {d : ℕ} (F : LZeroChartFamily L d) :
    IsDoubleCovering fun p : F.rootCover => p.1.1 :=
  F.isDoubleCovering

end Chart

section Examples

variable {n : ℕ}

attribute [local instance] Cotangent.graphChartedSpace Cotangent.graph_isManifold

/-- **The standard chart**: over an open set `U` the cotangent bundle is a chart for the zero
section and the graph of the differential of a function `f`, and the function of this chart is
`f`. -/
theorem exists_chart_id {U : Opens (Coord n)} [Nonempty U] (f : Cotangent.HolomorphicOn U)
    (S₀ : CanonicalRoot n (Cotangent.graph (Cotangent.zeroOn U)))
    (S₁ : CanonicalRoot n (Cotangent.graph f)) :
    ∃ c : LZeroChart (Cotangent.pair f S₀ S₁), c.iso.source = {x | x.1 ∈ U} ∧
      (∀ x, c.iso x = x) ∧ c.potential = f.1 :=
  ⟨Cotangent.chart f S₀ S₁, rfl, fun _ => rfl, rfl⟩

attribute [local instance] Cotangent.nonempty_top

/-- The function `q³ - 3 q` on `ℂ`. -/
def cubic : Cotangent.HolomorphicOn (⊤ : Opens (Coord 1)) :=
  ⟨fun q => q 0 ^ 3 - 3 * q 0, fun q _ =>
    contDiff_omega_iff_analyticOnNhd.1 (by fun_prop) q trivial⟩

/-- The critical points of `q³ - 3 q` are `1` and `-1`. -/
theorem differential_cubic_eq_zero {q : Coord 1} :
    differential cubic.1 q = 0 ↔ q 0 = 1 ∨ q 0 = -1 := by
  have h0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt (x := q)
  have h : differential cubic.1 q 0 = 3 * q 0 ^ 2 - 3 := by
    refine (congrArg (fun f : Coord 1 →L[ℂ] ℂ => f (Pi.single 0 1))
      ((h0.pow 3).sub (h0.const_mul 3)).fderiv).trans ?_
    simp
  rw [funext_iff, Fin.forall_fin_one, h, Pi.zero_apply, ← sq_eq_one_iff, sub_eq_zero]
  exact ⟨fun h => mul_left_cancel₀ three_ne_zero (h.trans (mul_one 3).symm), fun h => by simp [h]⟩

/-- **Several critical values**: for the function `q³ - 3 q` all of `T*ℂ` is a chart.  Its function
takes the values `-2` and `2` on the intersection of the two Lagrangians. -/
theorem exists_chart_two_values
    (S₀ : CanonicalRoot 1 (Cotangent.graph (Cotangent.zeroOn (⊤ : Opens (Coord 1)))))
    (S₁ : CanonicalRoot 1 (Cotangent.graph cubic)) :
    ∃ c : LZeroChart (Cotangent.pair cubic S₀ S₁), c.iso.source = univ ∧
      (fun x => c.potential (c.iso x).1) '' (Cotangent.graph (Cotangent.zeroOn ⊤) ∩
        Cotangent.graph cubic) = {-2, 2} := by
  obtain ⟨c, hs, hc, hf⟩ := exists_chart_id cubic S₀ S₁
  refine ⟨c, hs.trans (eq_univ_of_forall fun x => trivial), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨h0, h1⟩, rfl⟩
    have h : differential cubic.1 x.1 = 0 := h1.2.symm.trans (Cotangent.mem_graph_zeroOn.1 h0).2
    show c.potential (c.iso x).1 ∈ _
    rw [hc, hf]
    rcases differential_cubic_eq_zero.1 h with h | h
    · exact Or.inl (by norm_num [cubic, h])
    · exact Or.inr (by norm_num [cubic, h])
  · have h : ∀ a : ℂ, a = 1 ∨ a = -1 → ((fun _ => a, 0) : Coord 1 × Coord 1) ∈
        Cotangent.graph (Cotangent.zeroOn ⊤) ∩ Cotangent.graph cubic := fun a ha =>
      ⟨Cotangent.mem_graph_zeroOn.2 ⟨trivial, rfl⟩, trivial,
        ((differential_cubic_eq_zero (q := fun _ => a)).2 ha).symm⟩
    rintro _ (rfl | rfl)
    · refine ⟨_, h 1 (Or.inl rfl), ?_⟩
      show c.potential (c.iso _).1 = _
      rw [hc, hf]
      norm_num [cubic]
    · refine ⟨_, h (-1) (Or.inr rfl), ?_⟩
      show c.potential (c.iso _).1 = _
      rw [hc, hf]
      norm_num [cubic]

variable (S₀ : CanonicalRoot n (Cotangent.graph (Cotangent.zeroOn (⊤ : Opens (Coord n)))))
  (S₁ : CanonicalRoot n (Cotangent.graph (Cotangent.diagonal n)))

/-- The diagonal `p = q` of `T*ℂⁿ` has a chart with the projection `q + t p` exactly when this
polarisation is transverse to the diagonal. -/
theorem exists_chart_shear_iff [NeZero n] (t : ℂ) :
    (∃ c : LZeroChart (Cotangent.pair (Cotangent.diagonal n) S₀ S₁), 0 ∈ c.iso.source ∧
      ∀ x ∈ c.iso.source, (c.iso x).1 = x.1 + t • x.2) ↔ t ≠ -1 := by
  refine ⟨?_, fun ht => ⟨Cotangent.shearChart S₀ S₁ t,
    fun h => ht (eq_neg_of_add_eq_zero_right h), fun _ _ => rfl⟩⟩
  rintro ⟨c, h0, hc⟩ rfl
  have h1 : domain c ⊆ {0} := fun q hq => by
    have hm := c.iso.map_target (c.iso_graph_mem q hq)
    have h2 := Cotangent.mem_graph_diagonal.1 ((c.iso_mem_snd_iff _ hm).2 (by
      rw [c.iso.right_inv (c.iso_graph_mem q hq)]))
    have h3 := hc _ hm
    rw [c.iso.right_inv (c.iso_graph_mem q hq), h2] at h3
    exact h3.trans (by simp)
  have h2 : (0 : Coord n) ∈ domain c := by
    have h3 := c.iso_zero_mem _ (c.iso.map_source h0)
    rwa [hc 0 h0, show (0 : Coord n × Coord n).1 + (-1 : ℂ) • (0 : Coord n × Coord n).2 = 0 by simp]
      at h3
  have := Module.punctured_nhds_neBot ℂ (Coord n) 0
  exact not_isOpen_singleton (0 : Coord n)
    (h1.antisymm (singleton_subset_iff.2 h2) ▸ isOpen_domain c)

/-- For the polarisations `q + t p`, which multiply the coordinates of the diagonal by `1 + t`, the
double cover consists of the square roots of `(1 + t)ⁿ`. -/
theorem exists_homeomorph_rootCover : ∃ e : (Cotangent.flatFamily n).rootCover ≃ₜ
    {q : (Cotangent.flatFamily n).base × ℂ // q.2 ^ 2 = (1 + q.1.1.1 0) ^ n},
      ∀ p, (e p).1.1 = p.1.1 :=
  ⟨Cotangent.flatCover n, Cotangent.flatCover_fst⟩

/-- A loop of polarisations around `t = -1` exchanges the sheets of the double cover exactly if `n`
is odd. -/
theorem exists_section_iff : (∃ s : C((Cotangent.flatFamily n).base,
    (Cotangent.flatFamily n).rootCover), ∀ z, (s z).1.1 = z) ↔ Even n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    refine Nat.not_odd_iff_even.1 fun hn => ?_
    let b : C({u : ℂ // u ≠ 0}, (Cotangent.flatFamily n).base) :=
      ⟨fun u => ⟨(fun _ => u.1 - 1, 0), by
        show (0, 0) ∈ (Cotangent.shearChart _ _ (u.1 - 1)).toChart.target
        rw [Cotangent.shearChart_toChart]
        show 1 + (u.1 - 1) ≠ 0
        rw [add_sub_cancel]
        exact u.2⟩, by fun_prop⟩
    refine not_sq_eq_zpow (g := fun u => (Cotangent.flatCover n (s (b u))).1.2)
      (continuous_snd.comp (continuous_subtype_val.comp
        ((Cotangent.flatCover n).continuous.comp (s.comp b).continuous)))
      (m := n) (by exact_mod_cast hn) one_ne_zero fun u => ?_
    rw [(Cotangent.flatCover n (s (b u))).2, Cotangent.flatCover_fst, hs]
    simp [b]
  · rintro ⟨m, hm⟩
    let r : C((Cotangent.flatFamily n).base, {q : (Cotangent.flatFamily n).base × ℂ //
        q.2 ^ 2 = (1 + q.1.1.1 0) ^ n}) :=
      ⟨fun z => ⟨(z, (1 + z.1.1 0) ^ m), (pow_mul _ _ _).symm.trans
        (congrArg ((1 + z.1.1 0) ^ ·) (by omega))⟩, by fun_prop⟩
    exact ⟨((Cotangent.flatCover n).symm : C(_, _)).comp r, fun z => congrArg (fun q => q.1.1)
      ((Cotangent.flatCover n).apply_symm_apply (r z))⟩

end Examples

end FurtherTheory.LagrangianFloer.LagrangianChartTests

end
