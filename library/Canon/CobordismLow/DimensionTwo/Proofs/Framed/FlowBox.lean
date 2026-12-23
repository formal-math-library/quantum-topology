import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FlowFamily
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Normal
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Chart
import Canon.CobordismLow.Structured.Proofs.Generic.ChartExtension

/-!
# Flow boxes of the second vector of an extended frame

Around a continuous point of the members over a closed set of parameters at which the frame
extends smoothly along the fibres, there is a chart of the members whose second coordinate lines
are the orbits of the second vector of the frame, and whose derivative at the centre is the frame.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_pointFamily`: continuous points over neighbourhoods.
* `CobordismLow.DimensionTwo.Framed.exists_secondVectorField`: the second vector as a family of
  fields of the plane, `CobordismLow.DimensionTwo.Framed.exists_orbit_coordinates`: its orbits as
  coordinates.
* `CobordismLow.DimensionTwo.Framed.exists_flowBox`: the chart.
-/

open Set Filter Metric Canon.Bordism
open CobordismLow.Opens (value)
open scoped Topology ContDiff NNReal

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- Through each point of a fibrewise submanifold there is a continuous point over a closed
neighbourhood of its parameter, inside any given neighbourhood of the point. -/
theorem exists_pointFamily {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace P] [RegularSpace P] {d : ℕ} {S U : Set (E × P)}
    (hS : IsFibrewiseSubmanifold d S) {q : E × P} (hqS : q ∈ S) (hU : IsOpen U) (hqU : q ∈ U) :
    ∃ (P₀ : Set P) (c : C(P₀, E)), IsClosed P₀ ∧ P₀ ∈ 𝓝 q.2 ∧
      (∀ h : q.2 ∈ P₀, c ⟨q.2, h⟩ = q.1) ∧ ∀ p : P₀, (c p, (p : P)) ∈ S ∩ U := by
  obtain ⟨Φ, L, hΦ, -, hsnd, -, -, hmem⟩ := hS q hqS
  have hev : ∀ᶠ p in 𝓝 q.2, ((Φ q).1, p) ∈ Φ.target ∧ Φ.symm ((Φ q).1, p) ∈ U := by
    have hc : Continuous fun p : P ↦ ((Φ q).1, p) := continuous_const.prodMk continuous_id
    have he : ((Φ q).1, q.2) = Φ q := Prod.ext rfl (hsnd q hΦ).symm
    refine (hc.continuousAt.eventually (Φ.open_target.mem_nhds (he ▸ Φ.map_source hΦ))).and ?_
    have hs : ContinuousAt (fun p : P ↦ Φ.symm ((Φ q).1, p)) q.2 :=
      ContinuousAt.comp (g := Φ.symm) (he.symm ▸ Φ.continuousAt_symm (Φ.map_source hΦ))
        hc.continuousAt
    refine hs.eventually (hU.mem_nhds ?_)
    show Φ.symm ((Φ q).1, q.2) ∈ U
    rw [he, Φ.left_inv hΦ]
    exact hqU
  obtain ⟨P₀, hnhds, hP₀, hsub⟩ := exists_mem_nhds_isClosed_subset hev
  let c : C(P₀, E) := ⟨fun p ↦ (Φ.symm ((Φ q).1, (p : P))).1,
    continuous_fst.comp (Φ.continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun p ↦ (hsub p.2).1)⟩
  refine ⟨P₀, c, hP₀, hnhds, fun h ↦ ?_, fun p ↦ ?_⟩
  · show (Φ.symm ((Φ q).1, q.2)).1 = q.1
    rw [show ((Φ q).1, q.2) = Φ q from Prod.ext rfl (hsnd q hΦ).symm, Φ.left_inv hΦ]
  · have ht := (hsub p.2).1
    have hp : (Φ.symm ((Φ q).1, (p : P))).2 = p := by
      rw [← hsnd _ (Φ.map_target ht), Φ.right_inv ht]
    have e : (c p, (p : P)) = Φ.symm ((Φ q).1, (p : P)) := Prod.ext rfl hp.symm
    rw [e]
    refine ⟨(hmem _ (Φ.map_target ht)).2 ?_, (hsub p.2).2⟩
    rw [Φ.right_inv ht]
    exact (hmem q hΦ).1 hqS

/-- An immersion into a fibrewise submanifold of the dimension of its source is onto the tangent
spaces of the fibres. -/
theorem range_fibreDeriv_eq_span_tangentConeAt {E P : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}
    (hS : IsFibrewiseSubmanifold d S) {U : Set ((Fin d → ℝ) × P)} (hU : IsOpen U)
    {φ : (Fin d → ℝ) × P → E} (hφ : IsSmoothAlongFibres φ U) (hφS : ∀ q ∈ U, (φ q, q.2) ∈ S)
    {q : (Fin d → ℝ) × P} (hq : q ∈ U) (hinj : Function.Injective (fibreDeriv φ q)) :
    LinearMap.range (fibreDeriv φ q).toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} (φ q)) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨u, rfl⟩
    refine Submodule.subset_span (tangentConeAt_mono ?_
      ((hφ.hasFDerivAt hq).hasFDerivWithinAt.mapsTo_tangent_cone (s := {y | (y, q.2) ∈ U}) ?_))
    · rintro _ ⟨y, hy, rfl⟩
      exact hφS (y, q.2) hy
    · have h : {y | (y, q.2) ∈ U} ∈ 𝓝 q.1 :=
        (hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq
      rw [tangentConeAt_of_mem_nhds h]
      trivial
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    exact (hS.finrank_span_tangentConeAt (p := (φ q, q.2)) (hφS q hq)).symm

/-- Near a point at which a family of maps is a left inverse, its derivative is a left inverse of
the derivative. -/
theorem fibreDeriv_fibreDeriv_of_leftInverse {E F P : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
    {g : F × P → E} {φ : E × P → F} {s : Set (E × P)} (hg : IsSmoothAlongFibres g univ)
    (hφ : IsSmoothAlongFibres φ s) {q : E × P} (hq : q ∈ s)
    (h : ∀ᶠ y in 𝓝 q.1, g (φ (y, q.2), q.2) = y) (u : E) :
    fibreDeriv g (φ q, q.2) (fibreDeriv φ q u) = u :=
  DFunLike.congr_fun ((HasFDerivAt.comp (g := fun e ↦ g (e, q.2)) q.1
    (hg.hasFDerivAt (q := (φ q, q.2)) trivial) (hφ.hasFDerivAt hq)).unique
      ((hasFDerivAt_id q.1).congr_of_eventuallyEq h)) u

/-- A family of fields zero outside a ball and smooth near it is tame. -/
theorem isTameFieldFamily_of_eq_zero_of_lt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Type*} [TopologicalSpace P] {V : E × P → E} {r : ℝ}
    {Ω : Set (E × P)} (hΩ : IsOpen Ω) (hrΩ : ∀ q, ‖q.1‖ ≤ r → q ∈ Ω)
    (hV : IsSmoothAlongFibres V Ω) (hV0 : ∀ q, r < ‖q.1‖ → V q = 0) : IsTameFieldFamily V 0 := by
  refine ⟨IsSmoothAlongFibres.of_local fun q _ ↦ ?_,
    closedBall 0 r, isCompact_closedBall _ _, fun z hz p ↦ hV0 (z, p)
      (not_le.1 fun h ↦ hz (mem_closedBall_zero_iff.2 h))⟩
  by_cases hq : ‖q.1‖ ≤ r
  · exact ⟨Ω, hΩ, hrΩ q hq, hV⟩
  · exact ⟨{q | r < ‖q.1‖}, isOpen_lt continuous_const (by fun_prop), not_le.1 hq,
      (HigherBord.isSmoothAlongFibres_const (0 : E)).congr
        (isOpen_lt continuous_const (by fun_prop)) fun y hy ↦ hV0 y hy⟩

/-- In a chart of the members over a compact set of parameters, with centres in the domain of the
extension, there is a tame family of fields of the plane which the chart pushes, near the centres,
to the second vector of the extension. -/
theorem exists_secondVectorField (hN : Generic.IsChartBound x.family N)
    (hf : IsFrameExtension x W f) {P₀ : Set (Canon.TopologicalSimplex b.len)} [CompactSpace P₀]
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) {φ : (Fin 2 → ℝ) × P₀ → Coords N}
    (hφ : IsSmoothAlongFibres φ (ball 0 ρ₁ ×ˢ univ))
    (hφW : ∀ p : P₀, (φ (0, p), (p : Canon.TopologicalSimplex b.len)) ∈ W)
    (hφS : ∀ q ∈ ball 0 ρ₁ ×ˢ univ,
      inclPoint N (φ q, (q.2 : Canon.TopologicalSimplex b.len)) ∈ x.family.total)
    (hφinj : InjOn (fun q ↦ (φ q, q.2)) (ball 0 ρ₁ ×ˢ univ))
    (hφimm : ∀ q ∈ ball 0 ρ₁ ×ˢ univ, Function.Injective (fibreDeriv φ q))
    (hφcov : ∀ ε > 0, ∃ V : Set (Coords N × P₀), IsOpen V ∧ (∀ p, (φ (0, p), p) ∈ V) ∧
      ∀ y ∈ V, inclPoint N (y.1, (y.2 : Canon.TopologicalSimplex b.len)) ∈ x.family.total →
        ∃ z ∈ ball (0 : Fin 2 → ℝ) ε, φ (z, y.2) = y.1) :
    ∃ (r : ℝ) (V : (Fin 2 → ℝ) × P₀ → Fin 2 → ℝ), 0 < r ∧ IsTameFieldFamily V 0 ∧
      (∀ q : (Fin 2 → ℝ) × P₀, ‖q.1‖ ≤ r → q ∈ ball 0 ρ₁ ×ˢ univ ∧
        (φ q, (q.2 : Canon.TopologicalSimplex b.len)) ∈ W) ∧
      ∀ q : (Fin 2 → ℝ) × P₀, ‖q.1‖ < r / 2 →
        fibreDeriv φ q (V q) = f (φ q, (q.2 : Canon.TopologicalSimplex b.len)) 1 := by
  set S : Set (Coords N × P₀) :=
    {q | inclPoint N (q.1, (q.2 : Canon.TopologicalSimplex b.len)) ∈ x.family.total}
  have hS : IsFibrewiseSubmanifold 2 S := hN.total.preimage continuous_subtype_val
  let f₀ : Coords N × P₀ → Fin 2 → Coords N := fun q ↦ f (q.1, q.2)
  have hW₀ : IsOpen {q : Coords N × P₀ | (q.1, (q.2 : Canon.TopologicalSimplex b.len)) ∈ W} :=
    hf.1.preimage (by fun_prop)
  have hf₀ : IsSmoothAlongFibres f₀ {q | (q.1, (q.2 : Canon.TopologicalSimplex b.len)) ∈ W} :=
    hf.2.1.pullback continuous_subtype_val
  -- a radius inside the domain of the extension, and coordinates on the ambient space
  obtain ⟨R, hR, hRρ, hext⟩ := Generic.exists_chartExtension (S := S) hρ₁ hφ hφS hφinj
    (fun p ↦ hφimm (0, p) ⟨mem_ball_self hρ₁, trivial⟩) hφcov
  have hevW : ∀ᶠ z : Fin 2 → ℝ in 𝓝 0, ∀ p ∈ (univ : Set P₀),
      (φ (z, p), (p : Canon.TopologicalSimplex b.len)) ∈ W := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ ↦ ?_
    have h : ContinuousAt (fun q : (Fin 2 → ℝ) × P₀ ↦
        (φ q, (q.2 : Canon.TopologicalSimplex b.len))) (0, p) :=
      (hφ.continuousOn.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨mem_ball_self hρ₁, trivial⟩)).prodMk
          (continuous_subtype_val.comp continuous_snd).continuousAt
    exact h.eventually (hf.1.mem_nhds (hφW p))
  obtain ⟨r₀, hr₀, hr₀W⟩ := Metric.eventually_nhds_iff.1 hevW
  set r := min r₀ R / 2 with hrdef
  have hr : 0 < r := by positivity
  have hrR : r < R := lt_of_lt_of_le (half_lt_self (lt_min hr₀ hR)) (min_le_right _ _)
  have hrW : ∀ z : Fin 2 → ℝ, ‖z‖ ≤ r → ∀ p,
      (φ (z, p), ((p : P₀) : Canon.TopologicalSimplex b.len)) ∈ W := fun z hz p ↦
    hr₀W (y := z) (by
      rw [dist_zero_right]
      exact hz.trans_lt (lt_of_lt_of_le (half_lt_self (lt_min hr₀ hR)) (min_le_left _ _))) p trivial
  let bump : ContDiffBump (0 : Fin 2 → ℝ) := ⟨(r + R) / 2, R, by linarith, by linarith⟩
  obtain ⟨g, hg, -, hgφ, -⟩ := hext (fun q : (Fin 2 → ℝ) × P₀ ↦ bump q.1 • q.1)
    (IsSmoothAlongFibres.of_contDiff (bump.contDiff.smul contDiff_id)) fun q hq ↦ by
      show bump q.1 • q.1 = 0
      rw [bump.zero_of_le_dist (by rw [dist_zero_right]; exact hq.le), zero_smul]
  -- the second vector in the chart
  let cut : ContDiffBump (0 : Fin 2 → ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let Ω : Set ((Fin 2 → ℝ) × P₀) := {q | q ∈ ball 0 ρ₁ ×ˢ univ ∧
    (φ q, (q.2 : Canon.TopologicalSimplex b.len)) ∈ W}
  have hΩ : IsOpen Ω := (hφ.continuousOn.prodMk
    (continuous_subtype_val.comp continuous_snd).continuousOn).isOpen_inter_preimage
      (isOpen_ball.prod isOpen_univ) hf.1
  have hrΩ : ∀ q : (Fin 2 → ℝ) × P₀, ‖q.1‖ ≤ r → q ∈ Ω := fun q hq ↦
    ⟨⟨by rw [mem_ball_zero_iff]; linarith, trivial⟩, hrW q.1 hq q.2⟩
  let V : (Fin 2 → ℝ) × P₀ → Fin 2 → ℝ := fun q ↦
    cut q.1 • fibreDeriv g (φ q, q.2) (f₀ (φ q, q.2) 1)
  have hV0 : ∀ q : (Fin 2 → ℝ) × P₀, r < ‖q.1‖ → V q = 0 := fun q hq ↦ by
    show cut q.1 • _ = 0
    rw [cut.zero_of_le_dist (by rw [dist_zero_right]; exact hq.le), zero_smul]
  have hVΩ : IsSmoothAlongFibres V Ω := by
    have h₁ : IsSmoothAlongFibres (fun q ↦ fibreDeriv g (φ q, q.2)) Ω :=
      (hg.fibreDeriv isOpen_univ).comp (hφ.mono fun q hq ↦ hq.1) hΩ isOpen_univ fun _ _ ↦ trivial
    have h₂ : IsSmoothAlongFibres (fun q ↦ f₀ (φ q, q.2) 1) Ω :=
      (hf₀.comp (hφ.mono fun q hq ↦ hq.1) hΩ hW₀ fun q hq ↦ hq.2).comp_left
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) 1)
    have h₃ : IsSmoothAlongFibres
        (fun q ↦ (fibreDeriv g (φ q, q.2), f₀ (φ q, q.2) 1)) Ω :=
      isSmoothAlongFibres_iff_forall.2 fun k ↦
        (h₁.contDiffAlongFibres k).prodMk (h₂.contDiffAlongFibres k)
    exact HigherBord.isSmoothAlongFibres_smul hΩ
      (IsSmoothAlongFibres.of_contDiff (g := cut) cut.contDiff)
      (IsSmoothAlongFibres.comp_contDiff
        (g := fun a : (Coords N →L[ℝ] Fin 2 → ℝ) × Coords N ↦ a.1 a.2)
        (contDiff_fst.clm_apply contDiff_snd) h₃ hΩ)
  have hVs : IsTameFieldFamily V 0 := isTameFieldFamily_of_eq_zero_of_lt hΩ hrΩ hVΩ hV0
  -- the field pushes to the second vector
  have hVf : ∀ q : (Fin 2 → ℝ) × P₀, ‖q.1‖ < r / 2 → fibreDeriv φ q (V q) = f₀ (φ q, q.2) 1 := by
    intro q hq
    have hqρ : q ∈ ball 0 ρ₁ ×ˢ (univ : Set P₀) := (hrΩ q (by linarith)).1
    have hqW := (hrΩ q (by linarith)).2
    obtain ⟨u, hu⟩ : f₀ (φ q, q.2) 1 ∈ LinearMap.range (fibreDeriv φ q).toLinearMap := by
      rw [range_fibreDeriv_eq_span_tangentConeAt hS (isOpen_ball.prod isOpen_univ) hφ hφS hqρ
        (hφimm q hqρ)]
      exact extension_mem_tangent hN hf (q := (φ q, (q.2 : Canon.TopologicalSimplex b.len))) hqW
        (hφS q hqρ) 1
    have hgd : fibreDeriv g (φ q, q.2) (fibreDeriv φ q u) = u := by
      refine fibreDeriv_fibreDeriv_of_leftInverse hg hφ hqρ ?_ u
      filter_upwards [isOpen_ball.mem_nhds (show q.1 ∈ ball (0 : Fin 2 → ℝ) ((r + R) / 2) by
        rw [mem_ball_zero_iff]; linarith)] with y hy
      rw [mem_ball_zero_iff] at hy
      rw [hgφ (y, q.2) ⟨by rw [mem_ball_zero_iff]; linarith, trivial⟩]
      show bump y • y = y
      rw [bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy.le), one_smul]
    have hu' : fibreDeriv φ q u = f₀ (φ q, q.2) 1 := hu
    show fibreDeriv φ q (cut q.1 • fibreDeriv g (φ q, q.2) (f₀ (φ q, q.2) 1)) = _
    rw [cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hq.le), one_smul, ← hu', hgd]
  exact ⟨r, V, hr, hVs, hrΩ, hVf⟩

/-- A family of maps with the derivative the identity at the origin gives coordinates on a small
ball: small, with injective derivatives, injective, and covering smaller balls. -/
theorem exists_radius_of_fibreDeriv_eq_id {P : Type} [TopologicalSpace P] [CompactSpace P]
    {D : (Fin 2 → ℝ) × P → Fin 2 → ℝ} (hD : IsSmoothAlongFibres D univ)
    (hD0 : ∀ p, D (0, p) = 0)
    (hDid : ∀ p, fibreDeriv D (0, p) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) {s : ℝ} (hs : 0 < s) :
    ∃ ρ > 0, (∀ q ∈ ball 0 ρ ×ˢ univ, ‖D q‖ < s ∧ Function.Injective (fibreDeriv D q)) ∧
      (∀ p, InjOn (fun z ↦ D (z, p)) (ball 0 ρ)) ∧
      ∀ δ, 0 < δ → δ < ρ → ∀ p, ∀ u ∈ ball (0 : Fin 2 → ℝ) (δ / 2),
        ∃ z ∈ closedBall (0 : Fin 2 → ℝ) δ, D (z, p) = u := by
  have hev : ∀ᶠ z : Fin 2 → ℝ in 𝓝 0, ∀ p ∈ (univ : Set P),
      ‖D (z, p)‖ < s ∧ ‖fibreDeriv D (z, p) - fibreDeriv D (0, p)‖ < 1 / 4 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ ↦ ?_
    have hcD : Continuous D := continuousOn_univ.1 hD.continuousOn
    have hcd : Continuous (fibreDeriv D) :=
      continuousOn_univ.1 (hD.fibreDeriv isOpen_univ).continuousOn
    have h₁ : Continuous fun w : (Fin 2 → ℝ) × P ↦
        ‖fibreDeriv D w - fibreDeriv D ((0 : Fin 2 → ℝ), w.2)‖ :=
      (hcd.sub (hcd.comp (by fun_prop))).norm
    exact (hcD.norm.continuousAt.eventually_lt continuousAt_const
      (by rw [hD0, norm_zero]; exact hs)).and
        (h₁.continuousAt.eventually_lt continuousAt_const (by simp))
  obtain ⟨ρ, hρ, hρD⟩ := Metric.eventually_nhds_iff.1 hev
  have happ : ∀ p : P, ApproximatesLinearOn (fun z ↦ D (z, p))
      ((ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)) : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ)
      (ball 0 ρ) (1 / 4 : ℝ≥0) := fun p z hz z' hz' ↦ by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := fun z ↦ D (z, p))
      (fun w _ ↦ (hD.hasFDerivAt (q := (w, p)) trivial).differentiableAt) (fun w hw ↦ ?_)
      (convex_ball _ _) hz' hz
    have h := (hρD (y := w) (mem_ball.1 hw) p trivial).2
    rw [hDid] at h
    norm_num
    exact h.le
  refine ⟨ρ, hρ,
    fun q hq ↦ ⟨(hρD (mem_ball.1 hq.1) q.2 trivial).1, fun u w huw ↦ ?_⟩,
    fun p ↦ (happ p).injOn (Or.inr (by simp; norm_num)), fun δ hδ hδρ p u hu ↦ ?_⟩
  · have h := (hρD (mem_ball.1 hq.1) q.2 trivial).2
    rw [hDid] at h
    have hle := (fibreDeriv D q - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).le_of_opNorm_le h.le
      (u - w)
    rw [sub_apply, ContinuousLinearMap.id_apply, map_sub,
      show fibreDeriv D q u = fibreDeriv D q w from huw, sub_self, zero_sub, norm_neg] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (u - w)]))
  · obtain ⟨z, hz, hzu⟩ := (happ p).surjOn_closedBall_of_nonlinearRightInverse
      (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)).toNonlinearRightInverse hδ.le
      (closedBall_subset_ball hδρ) (a := u) (by
        rw [hD0, mem_closedBall, dist_zero_right]
        rw [mem_ball_zero_iff] at hu
        have hN1 : (((ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)).toNonlinearRightInverse.nnnorm :
            ℝ≥0) : ℝ) ≤ 1 := ContinuousLinearMap.norm_id_le
        have hN0 : 0 < (((ContinuousLinearEquiv.refl ℝ
            (Fin 2 → ℝ)).toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ) :=
          (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)).norm_symm_pos
        have h1 := (one_le_inv₀ hN0).2 hN1
        push_cast
        nlinarith)
    exact ⟨z, hz, hzu⟩

/-- The orbits of a tame family of fields through the first axis are coordinates near the origin
when the fields are the second unit vector there, with identity derivative at the origin. -/
theorem exists_orbit_coordinates {P : Type} [TopologicalSpace P] [CompactSpace P]
    {V : (Fin 2 → ℝ) × P → Fin 2 → ℝ} (hVs : IsTameFieldFamily V 0)
    (hV1 : ∀ p, V (0, p) = Pi.single 1 1) {s : ℝ} (hs : 0 < s) :
    ∃ (ρ : ℝ) (D : (Fin 2 → ℝ) × P → Fin 2 → ℝ), 0 < ρ ∧ IsSmoothAlongFibres D univ ∧
      (∀ p, D (0, p) = 0) ∧ (∀ q, fibreDeriv D q (Pi.single 1 1) = V (D q, q.2)) ∧
      (∀ p, fibreDeriv D (0, p) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) ∧
      (∀ q ∈ ball 0 ρ ×ˢ univ, ‖D q‖ < s ∧ Function.Injective (fibreDeriv D q)) ∧
      (∀ p, InjOn (fun z ↦ D (z, p)) (ball 0 ρ)) ∧
      ∀ δ, 0 < δ → δ < ρ → ∀ p, ∀ u ∈ ball (0 : Fin 2 → ℝ) (δ / 2),
        ∃ z ∈ closedBall (0 : Fin 2 → ℝ) δ, D (z, p) = u := by
  let e₀ : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) := (ContinuousLinearMap.proj (R := ℝ) 1).prod
    ((ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
        (ContinuousLinearMap.proj (R := ℝ) 0))
  let D : (Fin 2 → ℝ) × P → Fin 2 → ℝ := fun q ↦ hVs.flow (e₀ q.1, q.2)
  have hD : IsSmoothAlongFibres D univ :=
    (hVs.isSmoothAlongFibres_flow.comp_right isOpen_univ e₀).mono (subset_univ _)
  have hD0 : ∀ p, D (0, p) = 0 := fun p ↦ by
    show hVs.flow (e₀ 0, p) = 0
    rw [map_zero]
    exact hVs.flow_zero 0 p
  have hline : ∀ q : (Fin 2 → ℝ) × P,
      fibreDeriv D q (Pi.single 1 1) = V (D q, q.2) := fun q ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ q.1 + t • (Pi.single 1 1 : Fin 2 → ℝ)) (Pi.single 1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 1 1 : Fin 2 → ℝ)).const_add q.1
    have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
      (hD.hasFDerivAt (q := q) trivial) hl (by simp)
    have h₂ : HasDerivAt (fun t ↦ D (q.1 + t • Pi.single 1 1, q.2)) (V (D q, q.2)) (0 : ℝ) := by
      have h := (hVs.hasDerivAt_flow (Pi.single 0 (q.1 0)) q.2 (q.1 1 + (0 : ℝ))).comp_const_add
        (q.1 1) (0 : ℝ)
      have e₁ : (fun t ↦ D (q.1 + t • Pi.single 1 1, q.2)) =
          fun t ↦ hVs.flow ((q.1 1 + t, Pi.single 0 (q.1 0)), q.2) := funext fun t ↦ by
        show hVs.flow (e₀ (q.1 + t • Pi.single 1 1), q.2) = _
        simp [e₀]
      have e₂ : D q = hVs.flow ((q.1 1 + 0, Pi.single 0 (q.1 0)), q.2) := by
        show hVs.flow (e₀ q.1, q.2) = _
        simp [e₀]
      rw [e₁, e₂]
      exact h
    simpa [Function.comp_def] using h₁.unique h₂
  have hDd : ∀ p, fibreDeriv D (0, p) (Pi.single 0 1) = Pi.single 0 1 := fun p ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ t • (Pi.single 0 1 : Fin 2 → ℝ)) (Pi.single 0 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 2 → ℝ)
    have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
      (hD.hasFDerivAt (q := ((0 : Fin 2 → ℝ), p)) trivial) hl (by simp)
    have h₂ : HasDerivAt (fun t : ℝ ↦ D (t • Pi.single 0 1, p)) (Pi.single 0 1) 0 := by
      have heq : (fun t : ℝ ↦ D (t • Pi.single 0 1, p)) =
          fun t ↦ t • (Pi.single 0 1 : Fin 2 → ℝ) := funext fun t ↦ by
        show hVs.flow (e₀ (t • Pi.single 0 1), p) = _
        simp [e₀, ← Pi.single_smul]
      rw [heq]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 2 → ℝ)
    simpa [Function.comp_def] using h₁.unique h₂
  have hDid : ∀ p, fibreDeriv D (0, p) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := fun p ↦ by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    rw [show y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp,
      map_add, map_smul, map_smul, hDd, hline, hD0, hV1]
    rfl
  obtain ⟨ρ, hρ, hsmall, hinj, hcov⟩ := exists_radius_of_fibreDeriv_eq_id hD hD0 hDid hs
  exact ⟨ρ, D, hρ, hD, hD0, hline, hDid, hsmall, hinj, hcov⟩

/-- **Flow boxes.** Around a continuous point over a closed set of parameters at which the frame
extends there is a chart of the members on one ball, inside the domain of the extension, whose
derivative at the centre is the frame and whose derivative along the second coordinate is the
second vector everywhere; the chart covers a neighbourhood of its centres. -/
theorem exists_flowBox (hN : Generic.IsChartBound x.family N) (hf : IsFrameExtension x W f)
    {P₀ : Set (Canon.TopologicalSimplex b.len)} (hP₀ : IsClosed P₀) (c : C(P₀, Coords N))
    (hcW : ∀ p : P₀, (c p, (p : Canon.TopologicalSimplex b.len)) ∈ W)
    (hcS : ∀ p : P₀, inclPoint N (c p, (p : Canon.TopologicalSimplex b.len)) ∈ x.family.total) :
    ∃ (ρ : ℝ) (ψ : (Fin 2 → ℝ) × P₀ → Coords N), 0 < ρ ∧
      IsSmoothAlongFibres ψ (ball 0 ρ ×ˢ univ) ∧ (∀ p, ψ (0, p) = c p) ∧
      (∀ q ∈ ball 0 ρ ×ˢ univ, (ψ q, (q.2 : Canon.TopologicalSimplex b.len)) ∈ W) ∧
      (∀ q ∈ ball 0 ρ ×ˢ univ,
        inclPoint N (ψ q, (q.2 : Canon.TopologicalSimplex b.len)) ∈ x.family.total) ∧
      InjOn (fun q ↦ (ψ q, q.2)) (ball 0 ρ ×ˢ univ) ∧
      (∀ q ∈ ball 0 ρ ×ˢ univ, Function.Injective (fibreDeriv ψ q)) ∧
      (∀ q ∈ ball 0 ρ ×ˢ univ, fibreDeriv ψ q (Pi.single 1 1) =
        f (ψ q, (q.2 : Canon.TopologicalSimplex b.len)) 1) ∧
      (∀ p, fibreDeriv ψ (0, p) (Pi.single 0 1) = f (c p, (p : Canon.TopologicalSimplex b.len)) 0) ∧
      ∀ ε > 0, ∃ V : Set (Coords N × P₀), IsOpen V ∧ (∀ p, (ψ (0, p), p) ∈ V) ∧
        ∀ y ∈ V, inclPoint N (y.1, (y.2 : Canon.TopologicalSimplex b.len)) ∈ x.family.total →
          ∃ z ∈ ball (0 : Fin 2 → ℝ) ε, ψ (z, y.2) = y.1 := by
  have : CompactSpace P₀ := isCompact_iff_compactSpace.1 hP₀.isCompact
  set S : Set (Coords N × P₀) :=
    {q | inclPoint N (q.1, (q.2 : Canon.TopologicalSimplex b.len)) ∈ x.family.total}
  have hS : IsFibrewiseSubmanifold 2 S := hN.total.preimage continuous_subtype_val
  let f₀ : Coords N × P₀ → Fin 2 → Coords N := fun q ↦ f (q.1, q.2)
  have hW₀ : IsOpen {q : Coords N × P₀ | (q.1, (q.2 : Canon.TopologicalSimplex b.len)) ∈ W} :=
    hf.1.preimage (by fun_prop)
  have hf₀ : IsSmoothAlongFibres f₀ {q | (q.1, (q.2 : Canon.TopologicalSimplex b.len)) ∈ W} :=
    hf.2.1.pullback continuous_subtype_val
  -- the chart with the frame at the centre
  have hfc : Continuous fun p : P₀ ↦ f₀ (c p, p) :=
    hf₀.continuousOn.comp_continuous (c.continuous.prodMk continuous_id) hcW
  let v : C(P₀, (Fin 2 → ℝ) →L[ℝ] Coords N) :=
    ⟨fun p ↦ (ContinuousLinearMap.proj (R := ℝ) 0).smulRight (f₀ (c p, p) 0) +
        (ContinuousLinearMap.proj (R := ℝ) 1).smulRight (f₀ (c p, p) 1),
      (((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) (Coords N) _).continuous.comp
        ((continuous_apply 0).comp hfc))).add
          ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) (Coords N) _).continuous.comp
            ((continuous_apply 1).comp hfc))⟩
  have hv : ∀ p y, v p y = ∑ i, y i • f₀ (c p, p) i := fun p y ↦ by
    simp only [v, Fin.sum_univ_two]
    rfl
  obtain ⟨ρ₁, φ, hρ₁, hφ, hφ0, hφd, hφS, hφinj, hφimm, hφcov⟩ :=
    Sites.exists_centred_chart hS c hcS v
      (fun p ↦ (injective_iff_map_eq_zero (v p : (Fin 2 → ℝ) →ₗ[ℝ] Coords N)).2 fun y hy ↦
        funext (Fintype.linearIndependent_iff.1
          (linearIndependent_extension hf (hcW p) (hcS p)) y ((hv p y).symm.trans hy)))
      fun p y ↦ by
        rw [hv]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (extension_mem_tangent hN hf (hcW p) (hcS p) i)
  have hv0 : ∀ p, v p (Pi.single 0 1) = f₀ (c p, p) 0 ∧ v p (Pi.single 1 1) = f₀ (c p, p) 1 :=
    fun p ↦ by constructor <;> rw [hv] <;> simp
  obtain ⟨r, V, hr, hVs, hrΩ, hVf⟩ := exists_secondVectorField hN hf hρ₁ hφ
    (fun p ↦ (hφ0 p).symm ▸ hcW p) hφS hφinj hφimm fun ε hε ↦ by
      obtain ⟨V, hV, hVc, hVS⟩ := hφcov ε hε
      exact ⟨V, hV, fun p ↦ (hφ0 p).symm ▸ hVc p, hVS⟩
  have hV1 : ∀ p, V (0, p) = Pi.single 1 1 := fun p ↦ by
    refine hφimm (0, p) ⟨mem_ball_self hρ₁, trivial⟩ ?_
    rw [hVf (0, p) (by simpa using half_pos hr), hφd, (hv0 p).2, hφ0]
  -- the orbits through the first axis
  obtain ⟨ρ, D, hρ, hD, hD0, hline, hDid, hDρ, hDinj, hDcov⟩ :=
    exists_orbit_coordinates hVs hV1 (half_pos hr)
  have hDr : ∀ q ∈ ball (0 : Fin 2 → ℝ) ρ ×ˢ (univ : Set P₀), ‖D q‖ ≤ r :=
    fun q hq ↦ by linarith [(hDρ q hq).1]
  have hψd : ∀ q ∈ ball (0 : Fin 2 → ℝ) ρ ×ˢ (univ : Set P₀),
      fibreDeriv (fun q ↦ φ (D q, q.2)) q = (fibreDeriv φ (D q, q.2)).comp (fibreDeriv D q) :=
    fun q hq ↦ (HasFDerivAt.comp (g := fun e ↦ φ (e, q.2)) q.1
      (hφ.hasFDerivAt (q := (D q, q.2)) (hrΩ (D q, q.2) (hDr q hq)).1)
      (hD.hasFDerivAt (q := q) trivial)).fderiv
  refine ⟨ρ, fun q ↦ φ (D q, q.2), hρ, ?_, fun p ↦ show φ (D (0, p), p) = c p by rw [hD0, hφ0],
    fun q hq ↦ (hrΩ (D q, q.2) (hDr q hq)).2,
    fun q hq ↦ hφS (D q, q.2) (hrΩ (D q, q.2) (hDr q hq)).1, fun a ha d hd had ↦ ?_,
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun p ↦ ?_, fun ε hε ↦ ?_⟩
  · exact hφ.comp (hD.mono (subset_univ _)) (isOpen_ball.prod isOpen_univ)
      (isOpen_ball.prod isOpen_univ) fun q hq ↦ (hrΩ (D q, q.2) (hDr q hq)).1
  · have h := hφinj (x₁ := (D a, a.2)) (hrΩ (D a, a.2) (hDr a ha)).1
      (x₂ := (D d, d.2)) (hrΩ (D d, d.2) (hDr d hd)).1 had
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    refine Prod.ext (hDinj d.2 ha.1 hd.1 ?_) h₂
    show D (a.1, d.2) = D (d.1, d.2)
    rw [← h₂]
    exact h₁.trans (by rw [h₂])
  · rw [hψd q hq]
    exact (hφimm _ (hrΩ (D q, q.2) (hDr q hq)).1).comp (hDρ q hq).2
  · rw [hψd q hq]
    show fibreDeriv φ (D q, q.2) (fibreDeriv D q (Pi.single 1 1)) = _
    rw [hline]
    exact hVf (D q, q.2) (hDρ q hq).1
  · rw [hψd _ ⟨mem_ball_self hρ, trivial⟩, hDid, hD0, hφd]
    exact (hv0 p).1
  · -- the orbits cover a neighbourhood of the centre
    set δ := min ε ρ / 2 with hδdef
    have hδ : 0 < δ := by positivity
    obtain ⟨V', hV', hcV', hV'S⟩ := hφcov (δ / 2) (half_pos hδ)
    refine ⟨V', hV', fun p ↦ show (φ (D (0, p), p), p) ∈ V' by rw [hD0, hφ0]; exact hcV' p,
        fun y hy hyS ↦ ?_⟩
    obtain ⟨u, hu, huy⟩ := hV'S y hy hyS
    obtain ⟨z, hz, hzu⟩ := hDcov δ hδ (by linarith [min_le_right ε ρ]) y.2 u hu
    refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt
      (by linarith [min_le_left ε ρ])), ?_⟩
    show φ (D (z, y.2), y.2) = y.1
    rw [show D (z, y.2) = u from hzu, huy]

end CobordismLow.DimensionTwo.Framed
