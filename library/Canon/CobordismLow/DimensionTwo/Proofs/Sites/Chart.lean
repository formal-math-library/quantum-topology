import Canon.CobordismLow.Structured.Proofs.Continuous.Retraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse

/-!
# Charts of the members around a continuous point

A continuous point of the members of a fibrewise submanifold over a compact space of parameters,
with injective linear maps onto the tangent spaces there, is the centre of a chart of all the
members at once: smooth along fibres on one ball, with those derivatives at the centre, injective,
and onto a neighbourhood of the point in the family.

## Main results

* `CobordismLow.Sites.fibreDeriv_retraction_eq_self`: a retraction fixes tangent vectors.
* `CobordismLow.Sites.exists_chart_nhds`: charts near one parameter.
* `CobordismLow.Sites.exists_centred_chart`: the chart.
-/

open Set Filter Metric Canon.Bordism
open scoped ContDiff Topology

namespace CobordismLow.Sites

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type} [MetricSpace P] {d : ℕ} {S : Set (E × P)}

omit [FiniteDimensional ℝ E] in
/-- The derivative of a retraction onto a fibrewise submanifold fixes its tangent vectors. -/
theorem fibreDeriv_retraction_eq_self {τ : E →L[ℝ] ℝ} {U : Set (E × P)} {r : E × P → E}
    (hr : IsRetractionPreserving S τ U r) {q : E × P} (hqU : q ∈ U) (hqS : q ∈ S) {v : E}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) :
    fibreDeriv r q v = v := by
  have hnhds : {e | (e, q.2) ∈ U} ∈ 𝓝 q.1 :=
    (hr.1.preimage (Continuous.prodMk_left q.2)).mem_nhds hqU
  have hev : (fun e ↦ r (e, q.2)) =ᶠ[𝓝[{e | (e, q.2) ∈ S}] q.1] id := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with e he he'
    exact hr.2.2.2 (e, q.2) he he'
  have hid : HasFDerivWithinAt (fun e ↦ r (e, q.2)) (ContinuousLinearMap.id ℝ E)
      {e | (e, q.2) ∈ S} q.1 :=
    (hasFDerivWithinAt_id q.1 _).congr_of_eventuallyEq hev (hr.2.2.2 q hqU hqS)
  have hd := (hr.2.1.hasFDerivAt hqU).hasFDerivWithinAt (s := {e | (e, q.2) ∈ S})
  induction hv using Submodule.span_induction with
  | mem w hw => exact hd.unique_on hid hw
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul a w _ hw => rw [map_smul, hw]

/-- Near a parameter, an immersion into the members onto their tangent spaces there is a chart:
injective, immersive, and onto a neighbourhood of its point in the family. -/
theorem exists_chart_nhds (hS : IsFibrewiseSubmanifold d S) {U₀ : Set ((Fin d → ℝ) × P)}
    (hU₀ : IsOpen U₀) {φ : (Fin d → ℝ) × P → E} (hφ : IsSmoothAlongFibres φ U₀)
    (hφS : ∀ q ∈ U₀, (φ q, q.2) ∈ S) {p₀ : P} (h0 : ((0 : Fin d → ℝ), p₀) ∈ U₀)
    {v : (Fin d → ℝ) →L[ℝ] E} (hv : Function.Injective v) (hd : fibreDeriv φ (0, p₀) = v)
    (hvT : ∀ y, v y ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p₀) ∈ S} (φ (0, p₀)))) :
    ∃ O : Set ((Fin d → ℝ) × P), IsOpen O ∧ (0, p₀) ∈ O ∧ O ⊆ U₀ ∧
      InjOn (fun q ↦ (φ q, q.2)) O ∧ (∀ q ∈ O, Function.Injective (fibreDeriv φ q)) ∧
      ∀ ε > 0, ∃ W : Set (E × P), IsOpen W ∧ (φ (0, p₀), p₀) ∈ W ∧
        ∀ x ∈ W, x ∈ S → ∃ y ∈ ball (0 : Fin d → ℝ) ε, φ (y, x.2) = x.1 := by
  have hpS : (φ (0, p₀), p₀) ∈ S := hφS _ h0
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective
    (v : (Fin d → ℝ) →ₗ[ℝ] E) (LinearMap.ker_eq_bot.2 hv)
  let π : E →L[ℝ] (Fin d → ℝ) := π₀.toContinuousLinearMap
  have hπ : ∀ y, π (v y) = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  have hsl : ∀ q ∈ U₀, fibreDeriv (fun q ↦ π (φ q)) q = π.comp (fibreDeriv φ q) :=
    fun q hq ↦ (π.hasFDerivAt.comp q.1 (hφ.hasFDerivAt hq)).fderiv
  obtain ⟨G, hG0, hGU, hGapp, -⟩ := (hφ.comp_left π).exists_openPartialHomeomorph hU₀
    h0 (ContinuousLinearEquiv.refl ℝ _) (by
      rw [hsl _ h0, hd]
      exact ContinuousLinearMap.ext fun y ↦ (hπ y).symm)
  set T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p₀) ∈ S} (φ (0, p₀)))
  have hT : LinearMap.range (v : (Fin d → ℝ) →ₗ[ℝ] E) = T :=
    Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_iff_comap.2 <| eq_top_iff.2
      fun y _ ↦ hvT y) <| by
    rw [LinearMap.finrank_range_of_inj hv, Module.finrank_fin_fun]
    exact (hS.finrank_span_tangentConeAt (p := (φ (0, p₀), p₀)) hpS).symm
  let πT : E →L[ℝ] T := (v.comp π).codRestrict T fun e ↦ hvT _
  have hπT : ∀ x : T, πT x = x := fun x ↦ by
    obtain ⟨y, hy⟩ := (SetLike.ext_iff.1 hT _).2 x.2
    exact Subtype.ext (show v (π (x : E)) = (x : E) by
      rw [← hy]; exact congrArg v (hπ y))
  obtain ⟨O', W₁, σ, hO', hW₁, hpW₁, hσ, hval, huniq⟩ :=
    hS.exists_graph (p := (φ (0, p₀), p₀)) hpS rfl πT hπT
  let I : Set ((Fin d → ℝ) →L[ℝ] Fin d → ℝ) :=
    range ((↑) : ((Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) → (Fin d → ℝ) →L[ℝ] Fin d → ℝ)
  have hinjπ : IsOpen I := ContinuousLinearEquiv.isOpen
  let O₁ := {q ∈ U₀ | π.comp (fibreDeriv φ q) ∈ I}
  have hO₁ : IsOpen O₁ :=
    (continuousOn_const.clm_comp (hφ.fibreDeriv hU₀).continuousOn).isOpen_inter_preimage hU₀
      hinjπ
  refine ⟨G.source ∩ O₁, G.open_source.inter hO₁, ⟨hG0, h0, ?_⟩,
    inter_subset_left.trans hGU, ?_, ?_, fun ε hε ↦ ?_⟩
  · exact ⟨.refl ℝ _, ContinuousLinearMap.ext fun y ↦ by
      rw [hd]; exact (hπ y).symm⟩
  · intro a ha b hb hab
    refine G.injOn ha.1 hb.1 ?_
    rw [hGapp a ha.1, hGapp b hb.1]
    exact Prod.ext (congrArg π (Prod.ext_iff.1 hab).1) (Prod.ext_iff.1 hab).2
  · rintro q ⟨-, -, A, hA⟩ a b hab
    exact A.injective ((DFunLike.congr_fun hA a).trans
      ((congrArg π hab).trans (DFunLike.congr_fun hA b).symm))
  -- the inverse of the chart at the point, read by the projection
  have hGz : G (0, p₀) = (π (φ (0, p₀)), p₀) := hGapp _ hG0
  let k : E × P → (Fin d → ℝ) × P := fun x ↦ G.symm (π x.1, x.2)
  have hk : ContinuousAt k (φ (0, p₀), p₀) :=
    ContinuousAt.comp (g := G.symm) (hGz ▸ G.continuousAt_symm (G.map_source hG0))
      (by fun_prop)
  have hk0 : k (φ (0, p₀), p₀) = (0, p₀) := by
    show G.symm (π (φ (0, p₀)), p₀) = _
    rw [← hGz, G.left_inv hG0]
  have hφk : ContinuousAt (fun x ↦ (φ (k x), (k x).2)) (φ (0, p₀), p₀) :=
    ((hk0 ▸ (hφ.continuousOn.continuousAt (hU₀.mem_nhds h0))).comp hk).prodMk
      (continuous_snd.continuousAt.comp hk)
  have hev : ∀ᶠ x in 𝓝 (φ (0, p₀), p₀), (π x.1, x.2) ∈ G.target ∧
      k x ∈ ball (0 : Fin d → ℝ) ε ×ˢ (univ : Set P) ∧ (φ (k x), (k x).2) ∈ W₁ ∧ x ∈ W₁ := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ (hW₁.eventually_mem hpW₁)))
    · exact (show Continuous fun x : E × P ↦ (π x.1, x.2) by fun_prop).continuousAt.eventually
        (G.open_target.mem_nhds (show (π (φ (0, p₀)), p₀) ∈ G.target from
          hGz ▸ G.map_source hG0))
    · exact hk.eventually ((isOpen_ball.prod isOpen_univ).mem_nhds
        (by rw [hk0]; exact ⟨mem_ball_self hε, trivial⟩))
    · exact hφk.eventually (hW₁.mem_nhds (by
        show (φ (k (φ (0, p₀), p₀)), (k (φ (0, p₀), p₀)).2) ∈ W₁
        rw [hk0]; exact hpW₁))
  obtain ⟨W, hWP, hW, hpW⟩ := _root_.eventually_nhds_iff.1 hev
  refine ⟨W, hW, hpW, fun x hx hxS ↦ ?_⟩
  obtain ⟨htgt, hball, hφW, hxW⟩ := hWP x hx
  have hksrc : k x ∈ G.source := G.map_target htgt
  have heq : (π (φ (k x)), (k x).2) = (π x.1, x.2) := by
    rw [← hGapp _ hksrc]; exact G.right_inv htgt
  obtain ⟨hπeq, hsnd⟩ := Prod.ext_iff.1 heq
  refine ⟨(k x).1, hball.1, ?_⟩
  rw [show ((k x).1, x.2) = k x from Prod.ext rfl hsnd.symm]
  have hφS : (φ (k x), (k x).2) ∈ S := hφS _ (hGU hksrc)
  have h₁ := (huniq _ hφW hφS).2
  rw [show πT (φ (k x)) = πT x.1 from Subtype.ext (congrArg v hπeq), hsnd,
    (huniq _ hxW hxS).2] at h₁
  exact h₁.symm

/-- Around a continuous point of the members, with injective linear maps onto the tangent spaces
there, there is a chart of all members on one ball with those derivatives at the centre: it is
smooth along fibres, injective and immersive, and covers a neighbourhood of the point. -/
theorem exists_centred_chart [CompactSpace P] (hS : IsFibrewiseSubmanifold d S)
    (c : C(P, E)) (hc : ∀ p, (c p, p) ∈ S) (v : C(P, (Fin d → ℝ) →L[ℝ] E))
    (hv : ∀ p, Function.Injective (v p))
    (hvT : ∀ p y, v p y ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p) ∈ S} (c p))) :
    ∃ (ρ : ℝ) (φ : (Fin d → ℝ) × P → E), 0 < ρ ∧
      IsSmoothAlongFibres φ (ball 0 ρ ×ˢ univ) ∧ (∀ p, φ (0, p) = c p) ∧
      (∀ p, fibreDeriv φ (0, p) = v p) ∧ (∀ q ∈ ball 0 ρ ×ˢ univ, (φ q, q.2) ∈ S) ∧
      InjOn (fun q ↦ (φ q, q.2)) (ball 0 ρ ×ˢ univ) ∧
      (∀ q ∈ ball 0 ρ ×ˢ univ, Function.Injective (fibreDeriv φ q)) ∧
      ∀ ε > 0, ∃ W : Set (E × P), IsOpen W ∧ (∀ p, (c p, p) ∈ W) ∧
        ∀ x ∈ W, x ∈ S → ∃ y ∈ ball (0 : Fin d → ℝ) ε, φ (y, x.2) = x.1 := by
  -- a retraction near the point, read along the linear maps
  have hK : IsCompact (range fun p ↦ (c p, p)) :=
    isCompact_range (c.continuous.prodMk continuous_id)
  obtain ⟨U, r, hr, -, hKU, -⟩ := exists_retraction_extend hS hK
    (by rintro _ ⟨p, rfl⟩; exact hc p) isOpen_univ (subset_univ _)
    (U := ∅) (r := fun x ↦ x.1) ⟨isOpen_empty,
      IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  obtain ⟨hU, hrs, hrS, hrid⟩ := id hr
  let g : (Fin d → ℝ) × P → E := fun q ↦ c q.2 + v q.2 q.1
  have hg : IsSmoothAlongFibres g univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : (Fin d → ℝ) × E × ((Fin d → ℝ) →L[ℝ] E) ↦ x.2.1 + x.2.2 x.1)
      (by fun_prop) (c.continuous.prodMk v.continuous) univ
  let U₀ : Set ((Fin d → ℝ) × P) := {q | (g q, q.2) ∈ U}
  have hU₀ : IsOpen U₀ := hU.preimage (by fun_prop)
  let φ : (Fin d → ℝ) × P → E := fun q ↦ r (g q, q.2)
  have hφ : IsSmoothAlongFibres φ U₀ :=
    hrs.comp (hg.mono (subset_univ _)) hU₀ hU fun q hq ↦ hq
  have h0 : ∀ p, ((0 : Fin d → ℝ), p) ∈ U₀ ∧ φ (0, p) = c p := fun p ↦ by
    have h : g (0, p) = c p := by simp [g]
    refine ⟨by simpa [U₀, h] using hKU ⟨p, rfl⟩, ?_⟩
    show r (g (0, p), p) = c p
    rw [h]
    exact hrid _ (hKU ⟨p, rfl⟩) (hc p)
  have hd0 : ∀ p, fibreDeriv φ (0, p) = v p := fun p ↦ by
    have hg' : HasFDerivAt (fun y ↦ g (y, p)) (v p) 0 :=
      (v p).hasFDerivAt.const_add (c p)
    have hr' := hrs.hasFDerivAt (hKU ⟨p, rfl⟩)
    have hg0 : g (0, p) = c p := by simp [g]
    have h : HasFDerivAt (fun y ↦ φ (y, p)) ((fibreDeriv r (c p, p)).comp (v p)) 0 := by
      refine HasFDerivAt.comp (g := fun e ↦ r (e, p)) (0 : Fin d → ℝ) ?_ hg'
      rw [hg0]
      exact hr'
    refine h.fderiv.trans (ContinuousLinearMap.ext fun y ↦ ?_)
    exact fibreDeriv_retraction_eq_self hr (hKU ⟨p, rfl⟩) (hc p) (hvT p y)
  -- near each parameter: injective, immersive, and onto a neighbourhood
  have hloc := fun p₀ ↦ exists_chart_nhds hS hU₀ hφ (fun q hq ↦ (hrS _ hq).1) (h0 p₀).1 (hv p₀)
    (hd0 p₀) (by rw [(h0 p₀).2]; exact hvT p₀)
  simp only [(h0 _).2] at hloc
  choose O hO hpO hOU hinj himm hW using hloc
  -- one radius for all parameters
  have hev : ∀ᶠ x : (Fin d → ℝ) × (Fin d → ℝ) in 𝓝 0, ∀ p ∈ (univ : Set P),
      ∃ p₀, (x.1, p) ∈ O p₀ ∧ (x.2, p) ∈ O p₀ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ ↦ ?_
    have h₁ : Continuous fun z : ((Fin d → ℝ) × (Fin d → ℝ)) × P ↦ (z.1.1, z.2) := by fun_prop
    have h₂ : Continuous fun z : ((Fin d → ℝ) × (Fin d → ℝ)) × P ↦ (z.1.2, z.2) := by fun_prop
    filter_upwards [h₁.continuousAt.eventually ((hO p).mem_nhds (hpO p)),
      h₂.continuousAt.eventually ((hO p).mem_nhds (hpO p))] with z hz₁ hz₂
    exact ⟨p, hz₁, hz₂⟩
  obtain ⟨ρ, hρ, hρO⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ a b : (Fin d → ℝ), a ∈ ball 0 ρ → b ∈ ball 0 ρ → ∀ p,
      ∃ p₀, (a, p) ∈ O p₀ ∧ (b, p) ∈ O p₀ := fun a b ha hb p ↦
    hρO (y := (a, b)) (by
      rw [← Prod.mk_zero_zero, Prod.dist_eq]
      exact max_lt ha hb) p trivial
  refine ⟨ρ, φ, hρ, hφ.mono fun q hq ↦ ?_, fun p ↦ (h0 p).2, hd0, fun q hq ↦ ?_,
    ?_, fun q hq ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨p₀, h, -⟩ := hmem q.1 q.1 hq.1 hq.1 q.2
    exact hOU p₀ h
  · obtain ⟨p₀, h, -⟩ := hmem q.1 q.1 hq.1 hq.1 q.2
    exact (hrS _ (hOU p₀ h)).1
  · rintro ⟨a, p⟩ ha ⟨b, p'⟩ hb hab
    obtain rfl : p = p' := (Prod.ext_iff.1 hab).2
    obtain ⟨p₀, h₁, h₂⟩ := hmem a b ha.1 hb.1 p
    exact hinj p₀ h₁ h₂ hab
  · obtain ⟨p₀, h, -⟩ := hmem q.1 q.1 hq.1 hq.1 q.2
    exact himm p₀ q h
  · choose W hWo hpW hWS using fun p₀ ↦ hW p₀ ε hε
    refine ⟨⋃ p₀, W p₀, isOpen_iUnion hWo, fun p ↦ mem_iUnion.2 ⟨p, hpW p⟩, fun x hx hxS ↦ ?_⟩
    obtain ⟨p₀, hp₀⟩ := mem_iUnion.1 hx
    exact hWS p₀ x hp₀ hxS

end CobordismLow.Sites
