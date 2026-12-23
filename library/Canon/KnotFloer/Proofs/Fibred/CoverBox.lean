/-
Boxes in the cyclic cover of the open side given by a circle valued map.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.PathPotential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas

/-!
# The cover of the open side

For a map `ψ` of norm one on the open side `0 < h` the points `(x, t)` with `ψ x = exp (2 π t i)`
form its cyclic cover, a subset of `N × ℝ`.  Maps of simply connected spaces into the open side
lift to it, uniquely given one value, and the inverse of a chart on a convex open set lifts to a
box in it.

## Main results

* `FarFloer.FibredDetection.exists_sideCover_lift`, `eq_of_sideCover_lift`
* `FarFloer.FibredDetection.exists_coverBox`
* `FarFloer.FibredDetection.isLocallyPathConnectedOn_sideCover`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] {h : N → ℝ} {ψ : N → ℂ}

/-- The cyclic cover of the open side given by a map of norm one. -/
def sideCover (h : N → ℝ) (ψ : N → ℂ) : Set (N × ℝ) :=
  {q | 0 < h q.1 ∧ ψ q.1 = Complex.exp (((2 * π * q.2 : ℝ) : ℂ) * Complex.I)}

omit [TopologicalSpace N] in
/-- Two points of the cover over one point differ by an integer. -/
theorem exists_int_of_sideCover {x : N} {t t' : ℝ} (h₁ : (x, t) ∈ sideCover h ψ)
    (h₂ : (x, t') ∈ sideCover h ψ) : ∃ k : ℤ, t' = t + k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h₂.2.symm.trans h₁.2)
  refine ⟨k, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
  have := congrArg Complex.im hk
  simp at this
  linarith

omit [TopologicalSpace N] in
/-- The cover is invariant under integral shifts. -/
theorem add_int_mem_sideCover {x : N} {t : ℝ} (hx : (x, t) ∈ sideCover h ψ) (k : ℤ) :
    (x, t + k) ∈ sideCover h ψ := by
  refine ⟨hx.1, hx.2.trans ?_⟩
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
  push_cast
  ring

omit [TopologicalSpace N] in
/-- A point of the open side lies under a point of the cover. -/
theorem exists_mem_sideCover (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1) {x : N} (hx : 0 < h x) :
    ∃ t, (x, t) ∈ sideCover h ψ := by
  refine ⟨(ψ x).arg / (2 * π), hx, ?_⟩
  rw [show 2 * π * ((ψ x).arg / (2 * π)) = (ψ x).arg by field_simp]
  simpa [hn x hx] using (Complex.norm_mul_exp_arg_mul_I (ψ x)).symm

/-- Lifts of one map on a connected space that agree at a point are equal. -/
theorem eq_of_sideCover_lift {Z : Type*} [TopologicalSpace Z] {S : Set Z} (hS : IsPreconnected S)
    {f g : Z → N × ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfm : MapsTo f S (sideCover h ψ)) (hgm : MapsTo g S (sideCover h ψ))
    (hfst : ∀ z ∈ S, (f z).1 = (g z).1) {z₀ : Z} (hz₀ : z₀ ∈ S) (h0 : f z₀ = g z₀) :
    EqOn f g S := by
  intro z hz
  have hint : ∀ w ∈ S, ∃ k : ℤ, (g w).2 = (f w).2 + k := fun w hw =>
    exists_int_of_sideCover (hfm hw) (by rw [hfst w hw]; exact hgm hw)
  have hd : IsPreconnected ((fun w => (g w).2 - (f w).2) '' S) :=
    hS.image _ ((continuous_snd.comp_continuousOn hg).sub (continuous_snd.comp_continuousOn hf))
  have hsub : (fun w => (g w).2 - (f w).2) '' S ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨k, hk⟩ := hint w hw
    exact ⟨k, by simp only; linarith⟩
  have hone := ((countable_range ((↑) : ℤ → ℝ)).isTotallyDisconnected _ hsub hd)
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hz₀)
  simp only [h0, sub_self] at hone
  exact Prod.ext (hfst z hz) (by linarith)

/-- **Lifting.** A map of a simply connected, locally path connected space into the open side
lifts to the cover through any point over one of its values. -/
theorem exists_sideCover_lift (hψ : ContinuousOn ψ {x | 0 < h x})
    (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1) {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] (f : C(Z, N)) (hf : ∀ z, 0 < h (f z)) (z₀ : Z) {t₀ : ℝ}
    (ht₀ : (f z₀, t₀) ∈ sideCover h ψ) :
    ∃ g : C(Z, N × ℝ), g z₀ = (f z₀, t₀) ∧ ∀ z, g z ∈ sideCover h ψ ∧ (g z).1 = f z := by
  let c : C(Z, Circle) := ⟨fun z => ⟨ψ (f z), mem_sphere_zero_iff_norm.2 (hn _ (hf z))⟩,
    (hψ.comp_continuous f.continuous hf).subtype_mk _⟩
  have h0 : Circle.exp (2 * π * t₀) = c z₀ := Subtype.ext <| by
    show (Circle.exp (2 * π * t₀) : ℂ) = ψ (f z₀)
    simpa [Circle.coe_exp] using ht₀.2.symm
  obtain ⟨θ, ⟨hθ0, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c z₀ _ h0
  refine ⟨⟨fun z => (f z, θ z / (2 * π)), f.continuous.prodMk (θ.continuous.div_const _)⟩,
    ?_, fun z => ⟨⟨hf z, ?_⟩, rfl⟩⟩
  · simp [hθ0]
  · have := congrArg Subtype.val (congrFun hθ z)
    simp only [Function.comp_apply, Circle.coe_exp] at this
    change ψ (f z) = Complex.exp (((2 * π * (θ z / (2 * π)) : ℝ) : ℂ) * Complex.I)
    rw [show 2 * π * (θ z / (2 * π)) = θ z by field_simp, this]
    rfl

/-- **Boxes of the cover.** The inverse of a chart on a convex open set in the open side lifts to
the cover, openly. -/
theorem exists_coverBox (hψ : ContinuousOn ψ {x | 0 < h x}) (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : Convex ℝ C) (hCo : IsOpen C) (hCt : C ⊆ e.target)
    (hpos : ∀ z ∈ C, 0 < h (e.symm z)) {z₀ : EuclideanSpace ℝ (Fin 3)} (hz₀ : z₀ ∈ C) {t₀ : ℝ}
    (ht₀ : (e.symm z₀, t₀) ∈ sideCover h ψ) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → N × ℝ, ContinuousOn f C ∧ f z₀ = (e.symm z₀, t₀) ∧
      (∀ z ∈ C, f z ∈ sideCover h ψ ∧ (f z).1 = e.symm z) ∧ SimplyConnectedSpace (f '' C) ∧
      ∀ O ⊆ C, IsOpen O → ∀ z ∈ O, f '' O ∈ 𝓝[sideCover h ψ] (f z) := by
  classical
  have : ContractibleSpace C := hC.contractibleSpace ⟨z₀, hz₀⟩
  have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
  let b : C(C, N) := ⟨fun z => e.symm z,
    e.continuousOn_symm.comp_continuous continuous_subtype_val fun z => hCt z.2⟩
  obtain ⟨g, hg0, hg⟩ := exists_sideCover_lift hψ hn b (fun z => hpos _ z.2) ⟨z₀, hz₀⟩ ht₀
  let f : EuclideanSpace ℝ (Fin 3) → N × ℝ := fun z =>
    if hz : z ∈ C then g ⟨z, hz⟩ else (e.symm z₀, t₀)
  have hfg : ∀ z (hz : z ∈ C), f z = g ⟨z, hz⟩ := fun z hz => dif_pos hz
  have hf : ∀ z ∈ C, f z ∈ sideCover h ψ ∧ (f z).1 = e.symm z := fun z hz => by
    rw [hfg z hz]; exact hg ⟨z, hz⟩
  have hfc : ContinuousOn f C := continuousOn_iff_continuous_domRestrict.2
    (g.continuous.congr fun z => (hfg z z.2).symm)
  have hinv : ∀ z ∈ C, e (f z).1 = z := fun z hz => by rw [(hf z hz).2, e.right_inv (hCt hz)]
  refine ⟨f, hfc, (hfg z₀ hz₀).trans hg0, hf, ?_, fun O hOC hO z hz => ?_⟩
  · let H : C ≃ₜ f '' C :=
      { toFun := fun z => ⟨f z, mem_image_of_mem _ z.2⟩
        invFun := fun q => ⟨e (q : N × ℝ).1, by
          obtain ⟨z, hz, hzq⟩ := q.2
          rw [← hzq, hinv z hz]; exact hz⟩
        left_inv := fun z => Subtype.ext (hinv z z.2)
        right_inv := fun q => by
          obtain ⟨z, hz, hzq⟩ := q.2
          refine Subtype.ext ?_
          simp only [← hzq, hinv z hz]
        continuous_toFun := hfc.domRestrict.subtype_mk _
        continuous_invFun := Continuous.subtype_mk (e.continuousOn.comp_continuous
          (continuous_fst.comp continuous_subtype_val) fun q => by
            obtain ⟨z, hz, hzq⟩ := q.2
            show (q : N × ℝ).1 ∈ e.source
            rw [← hzq, (hf z hz).2]; exact e.map_target (hCt hz)) fun q => by
          obtain ⟨z, hz, hzq⟩ := q.2
          show e (q : N × ℝ).1 ∈ C
          rw [← hzq, hinv z hz]; exact hz }
    exact H.symm.toHomotopyEquiv.simplyConnectedSpace
  · have hfz : f z ∈ sideCover h ψ := (hf z (hOC hz)).1
    have hfst : (f z).1 = e.symm z := (hf z (hOC hz)).2
    have hzs : (f z).1 ∈ e.source := hfst ▸ e.map_target (hCt (hOC hz))
    have hce : ContinuousAt (fun q : N × ℝ => e q.1) (f z) :=
      ContinuousAt.comp (g := e) (e.continuousAt hzs) continuous_fst.continuousAt
    have h1 : ∀ᶠ q in 𝓝 (f z), q.1 ∈ e.source ∧ e q.1 ∈ O :=
      (continuous_fst.continuousAt.eventually (e.open_source.mem_nhds hzs)).and
        (hce.eventually (hO.mem_nhds (by simpa only [hinv z (hOC hz)] using hz)))
    have hcz : ContinuousAt f z := (hfc z (hOC hz)).continuousAt (hCo.mem_nhds (hOC hz))
    have h2 : ∀ᶠ q in 𝓝 (f z), |(f (e q.1)).2 - q.2| < 1 := by
      have hce0 : e (f z).1 = z := hinv z (hOC hz)
      have hc : ContinuousAt (fun q : N × ℝ => |(f (e q.1)).2 - q.2|) (f z) :=
        ((continuous_snd.continuousAt.comp (ContinuousAt.comp (g := f) (by rwa [hce0]) hce)).sub
          continuous_snd.continuousAt).abs
      exact hc.eventually (eventually_lt_nhds (by simp [hce0]))
    filter_upwards [nhdsWithin_le_nhds (h1.and h2),
      self_mem_nhdsWithin] with q ⟨⟨hqs, hqO⟩, hq2⟩ hq
    refine ⟨e q.1, hqO, ?_⟩
    obtain ⟨hm, hm1⟩ := hf _ (hOC hqO)
    rw [e.left_inv hqs] at hm1
    obtain ⟨k, hk⟩ := exists_int_of_sideCover (x := q.1) (t := (f (e q.1)).2)
      (by rw [show (q.1, (f (e q.1)).2) = f (e q.1) from Prod.ext hm1.symm rfl]; exact hm) hq
    have hk0 : |(k : ℝ)| < 1 := by rw [hk, sub_add_cancel_left, abs_neg] at hq2; exact hq2
    have : k = 0 := by rw [← Int.abs_lt_one_iff]; exact_mod_cast hk0
    exact Prod.ext hm1 (by rw [hk, this]; simp)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The cover is locally path connected. -/
theorem isLocallyPathConnectedOn_sideCover (hh : Continuous h)
    (hψ : ContinuousOn ψ {x | 0 < h x}) (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1) :
    IsLocallyPathConnectedOn (sideCover h ψ) := by
  intro q hq D hD
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) q.1
  have hqs : q.1 ∈ e.source := mem_chart_source _ q.1
  have hU : e.target ∩ e.symm ⁻¹' {x | 0 < h x} ∈ 𝓝 (e q.1) :=
    (e.isOpen_inter_preimage_symm (isOpen_lt continuous_const hh)).mem_nhds
      ⟨e.map_source hqs, by simpa [e.left_inv hqs] using hq.1⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨f, hfc, hf0, hf, -, hnb⟩ := exists_coverBox hψ hn (e := e)
    (convex_ball (e q.1) ε) Metric.isOpen_ball (fun z hz => (hsub hz).1) (fun z hz => (hsub hz).2)
    (Metric.mem_ball_self hε) (t₀ := q.2) (by rw [e.left_inv hqs]; exact hq)
  rw [e.left_inv hqs] at hf0
  have hct : Tendsto f (𝓝 (e q.1)) (𝓝[sideCover h ψ] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hfc _ (Metric.mem_ball_self hε)).continuousAt (Metric.ball_mem_nhds _ hε)
      rwa [ContinuousAt, hf0] at this
    · filter_upwards [Metric.ball_mem_nhds (e q.1) hε] with z hz using (hf z hz).1
  obtain ⟨δ, hδ, hδD⟩ := Metric.mem_nhds_iff.1 (inter_mem (hct hD) (Metric.ball_mem_nhds _ hε))
  refine ⟨f '' Metric.ball (e q.1) δ, image_subset_iff.2 fun z hz => (hδD hz).1, ?_,
    ((convex_ball _ _).isPathConnected ⟨_, Metric.mem_ball_self hδ⟩).image'
      (hfc.mono fun z hz => (hδD hz).2)⟩
  have := hnb _ (fun z hz => (hδD hz).2) Metric.isOpen_ball _ (Metric.mem_ball_self hδ)
  rwa [hf0] at this

end FarFloer.FibredDetection
