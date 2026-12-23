/-
Normal sections of a curve near a node.
-/
import Canon.Lemmas.BareCurves.Linear.Continuation
import Canon.Lemmas.BareCurves.Linear.FlatSections
import Canon.Lemmas.BareCurves.Linear.NormalBundle
import Canon.Lemmas.BareCurves.Linear.TangentFields
import Canon.Lemmas.BareCurves.Neck.FlatParts

/-!
# Fields with poles, and fields over a part of a curve

## Main results

* `BareCurves.IsFlatPart.exists_polar_section`: a solution of the linearised equation with simple
  poles over a flat part gives a normal section with a given image.
* `BareCurves.IsFlatPart.exists_forms`, `BareCurves.IsFlatPart.exists_solution`: linear forms that
  bound normal vectors, and sections that solve the normal equation over a flat part.
* `BareCurves.eq_zero_of_normalOperator_eq_zero`: solutions over a part of a curve that are zero off
  it are zero.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {J : EndoField E X} {u : S → X}
  {I : S → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
/-- The normal operator is an operator of the bundle of normal planes. -/
theorem normalOperator_zero (w : S → E) (p : S) : normalOperator J u I 0 w p =
    bundleOperator J u (fun p => -(I p).comp (I p)) 0 w p := by
  ext a
  simp [normalOperator, bundleOperator]

/-- The normal part of a solution of the linearised equation, up to tangent vectors, solves the
normal equation. -/
theorem normalOperator_normal_eq_zero (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {n : S → E} {p : S} (hn : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, n q⟩ : TangentBundle 𝓘(ℝ, E) X)) q)
    (he : ∀ a, linearisedEquation J u n p a ∈ range (curveDeriv (E := E) u p)) :
    normalOperator J u I 0 (fun q => -I q (I q (n q))) p = 0 := by
  obtain ⟨n', hn', -, hnn'⟩ := exists_isSmoothAlong_eventuallyEq (π := fun _ => .id ℝ E)
    hu.contMDiff (hn.mono fun q hq => ⟨hq, rfl⟩)
  have h1 : IsSmoothAlong u fun q => -I q (I q (n' q)) := by
    simpa [IsSmoothAlong] using contMDiff_field_smul (-1) (hI.1 _ (hI.1 _ hn'))
  have h2 : IsSmoothAlong u fun q => n' q + I q (I q (n' q)) :=
    contMDiff_field_add hn' (hI.1 _ (hI.1 _ hn'))
  have h3 := linearisedEquation_mem_range hu.isAlmostComplexStructure hu.isHolomorphic hu.injective
    h2 (fun q => (hI.2 q _).1.1 (by rw [map_add, (hI.2 q _).2.1, add_neg_cancel])) p
  have h4 := linearisedEquation_add (J := J) h1 h2 p
  have h5 : (fun q => -I q (I q (n' q))) + (fun q => n' q + I q (I q (n' q))) = n' := by
    ext q
    simp
  have h6 : linearisedEquation J u n' p = linearisedEquation J u n p := by
    have h7 := bundleOperator_congr (J := J) (u := u) (π := fun _ => .id ℝ E) (A := 0) hnn'
    simpa [bundleOperator] using h7
  rw [normalOperator_zero, bundleOperator_congr (w' := fun q => -I q (I q (n' q)))
    (hnn'.symm.mono fun q hq => by
      beta_reduce
      rw [hq]), ← normalOperator_zero]
  ext a
  have h7 : I p (linearisedEquation J u (fun q => -I q (I q (n' q))) p a) = 0 := by
    rw [h5, h6] at h4
    have h8 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => I p (L a)) h4
    rw [add_apply, map_add, (hI.2 p _).1.2 (h3 a), add_zero, (hI.2 p _).1.2 (he a)] at h8
    exact h8.symm
  simp [normalOperator, h7]

omit [BorderedRiemannSurface S] in
/-- The Cauchy-Riemann operator on sums of functions. -/
private theorem dbar_of_eventually_eq_add {m : ℕ} {F G Z : S → Fin m → ℂ} {p : S}
    (hF : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin m → ℂ) F p)
    (hG : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin m → ℂ) G p) (hZ : ∀ᶠ q in 𝓝 p, Z q = F q + G q) :
    dbar Z p = dbar F p + dbar G p := by
  have h1 (a) : mvfderiv (𝓡∂ 2) Z p a = mvfderiv (𝓡∂ 2) F p a + mvfderiv (𝓡∂ 2) G p a := by
    have h2 : mvfderiv (𝓡∂ 2) Z p = mvfderiv (𝓡∂ 2) (F + G) p :=
      Filter.EventuallyEq.mfderiv_eq (hZ : Z =ᶠ[𝓝 p] F + G)
    rw [h2, mvfderiv_add hF hG, add_apply]
  refine ContinuousLinearMap.ext fun a =>
    (congrArg₂ (fun a b => a + Complex.I • b) (h1 a) (h1 (turn a))).trans ?_
  rw [smul_add]
  exact add_add_add_comm _ _ _ _

/-- The Cauchy-Riemann equation at limit points. -/
theorem dbar_eq_zero_of_frequently {m : ℕ} {G : S → Fin m → ℂ} {p : S}
    (hG : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin m → ℂ) ∞ G p) (h : ∃ᶠ q in 𝓝 p, dbar G q = 0) :
    dbar G p = 0 := by
  have hp := mem_extChartAt_source (I := 𝓡∂ 2) p
  refine eq_of_apply_inward hp (dbar_turn _ p) (fun v => by simp) ?_
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin m → ℂ) ∞ (fun r => dbar G r (inward p r)) p := by
    have h2 := contMDiffAt_mfderiv (v := ⟨p, inward p p⟩) hG
    have h3 := (contMDiffAt_mfderiv (v := ⟨p, turn (inward p p)⟩) hG).comp
      (⟨p, inward p p⟩ : TangentBundle (𝓡∂ 2) S) contMDiff_turn.contMDiffAt
    exact (h2.add ((contDiff_const_smul Complex.I).contMDiff.contMDiffAt.comp _ h3)).comp p
      (contMDiffAt_inward hp)
  exact tendsto_nhds_unique_of_frequently_eq h1.continuousAt tendsto_const_nhds
    (h.mono fun q hq => by simp [hq])

/-- **Fields with poles.**  The field `n` solves the linearised equation, up to tangent vectors, and
is tangent to the threefold at the boundary, but for points of a flat part, where it has poles:
there its normal part is `H - σ ξ` with `H` smooth and `σ` holomorphic.  Then `σ ξ dbar β` is the
image of a normal section, the normal part of `H` at these points. -/
theorem IsFlatPart.exists_polar_section {φ : X → Fin 3 → ℂ} {ξ : Fin 3 → ℂ}
    {l : S → (Fin 3 → ℂ) →L[ℂ] ℂ} {V : Set S} (h : IsFlatPart J i u I φ ξ l V)
    (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) {β : S → ℝ}
    (hβ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ β) (hβV : tsupport β ⊆ V) {P : Set S} (hP : P.Finite)
    (hβP : ∀ p ∈ P, β =ᶠ[𝓝 p] 1) {n : S → E}
    (hn : ∀ p ∉ P, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, n q⟩ : TangentBundle 𝓘(ℝ, E) X)) p)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, p ∉ P → ∃ m v, i m = u p ∧ n p = threefoldDeriv i m v)
    (he : ∀ p ∉ P, ∀ a, linearisedEquation J u n p a ∈ range (curveDeriv (E := E) u p))
    {H : S → Fin 3 → ℂ} (hH : ∀ p ∈ V, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ H p)
    (hHb : ∀ p ∈ V, p ∈ (𝓡∂ 2).boundary S → (l p (H p)).im = 0 ∧ (H p 2).im = 0) {σ : S → ℂ}
    (hσ : ∀ p ∈ V \ P, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => σ q • ξ) p ∧
      dbar (fun q => σ q • ξ) p = 0)
    (hnH : ∀ p ∈ V \ P, l p (chartVector (E := E) φ (u p) (n p)) = l p (H p) - σ p ∧
      chartVector (E := E) φ (u p) (n p) 2 = H p 2) :
    ∃ z ∈ normalSections u i I,
      (∀ p, normalOperator J u I 0 z p = flatForm φ u β (fun q => σ q • ξ) p) ∧
      ∀ p ∈ P, chartVector φ (u p) (z p) = l p (H p) • ξ + H p 2 • ![0, 0, 1] := by
  have hE := hu.finrank_eq
  have hPo : IsOpen Pᶜ := hP.isClosed.isOpen_compl
  have hPV : P ⊆ V := fun p hp => hβV (subset_tsupport _ (by simp [(hβP p hp).eq_of_nhds]))
  -- the normal part of the field
  let z (p : S) : E := -I p (I p (n p))
  let G (p : S) : Fin 3 → ℂ := l p (H p) • ξ + H p 2 • ![0, 0, 1]
  have hloc (p) (hp : p ∉ P) : ∃ z' : S → E, IsSmoothAlong u z' ∧ (∀ q, I q (I q (z' q)) = -z' q) ∧
      z' =ᶠ[𝓝 p] z := by
    obtain ⟨n', hn', -, hnn'⟩ := exists_isSmoothAlong_eventuallyEq (π := fun _ => .id ℝ E) (w := n)
      hu.contMDiff (by filter_upwards [hPo.mem_nhds hp] with q hq using ⟨hn q hq, rfl⟩)
    refine ⟨fun q => -I q (I q (n' q)), ?_, fun q => ?_, hnn'.mono fun q hq => ?_⟩
    · simpa [IsSmoothAlong] using contMDiff_field_smul (-1) (hI.1 _ (hI.1 _ hn'))
    · simp [(hI.2 q _).2.1]
    · simp only [z, hq]
  have hz0 (p) (hp : p ∉ P) : normalOperator J u I 0 z p = 0 :=
    normalOperator_normal_eq_zero hu hI (by
      filter_upwards [hPo.mem_nhds hp] with q hq using hn q hq) (he p hp)
  have hzG (p) (hp : p ∈ V \ P) : chartVector φ (u p) (z p) = G p - σ p • ξ := by
    rw [h.chartVector_normal hp.1, (hnH p hp).1, (hnH p hp).2]
    module
  have hdz (p) (hp : p ∈ V \ P) :
      MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => chartVector φ (u q) (z q)) p ∧
        dbar (fun q => chartVector φ (u q) (z q)) p = 0 := by
    obtain ⟨z', hz', hn', hzz'⟩ := hloc p hp.2
    have h1 : (fun q => chartVector φ (u q) (z q)) =ᶠ[𝓝 p] fun q => chartVector φ (u q) (z' q) :=
      hzz'.mono fun q hq => by
        beta_reduce
        rw [hq]
    refine ⟨(h.mdifferentiableAt_chartVector hz' hp.1).congr_of_eventuallyEq h1, ?_⟩
    rw [dbar, h1.mfderiv_eq]
    refine ContinuousLinearMap.ext fun a =>
      (h.chartVector_normalOperator hz' hp.1 hu hn' a).symm.trans ?_
    rw [normalOperator_zero, bundleOperator_congr hzz', ← normalOperator_zero, hz0 p hp.2]
    exact map_zero _
  have hG (p) (hp : p ∈ V) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ G p := by
    let N : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := (l p).smulRight ξ +
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℂ) →L[ℂ] ℂ).smulRight ![0, 0, 1]
    refine ((N.restrictScalars ℝ).contMDiff.contMDiffAt.comp p (hH p hp)).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually_eq p hp] with q hq
    simp only [G, hq]
    rfl
  have hVo : IsOpen (V \ P) := h.isOpen.sdiff hP.isClosed
  have hG0 (p) (hp : p ∈ V \ P) : dbar G p = 0 := by
    rw [dbar_of_eventually_eq_add (hdz p hp).1 (hσ p hp).1 (Z := G) (by
      filter_upwards [hVo.mem_nhds hp] with q hq
      rw [hzG q hq, sub_add_cancel]), (hdz p hp).2, (hσ p hp).2, add_zero]
  have hG0' (p) (hp : p ∈ V) : dbar G p = 0 := by
    by_cases hpP : p ∈ P
    · have := BorderedFloer.CurvePunctures.neBot_punctured p
      refine dbar_eq_zero_of_frequently (hG p hp)
        ((eventually_nhdsWithin_iff.2 ?_ : ∀ᶠ q in 𝓝[≠] p, _).frequently.filter_mono
          nhdsWithin_le_nhds)
      filter_upwards [h.isOpen.mem_nhds hp,
        (hP.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with q hq hq' hqp
      exact hG0 q ⟨hq, fun hqP => hq' ⟨hqP, hqp⟩⟩
    · exact hG0 p ⟨hp, hpP⟩
  have hGb (p) (hp : p ∈ V) (hp' : p ∈ (𝓡∂ 2).boundary S) (k) : (G p k).im = 0 := by
    have h1 : ((![0, 0, 1] : Fin 3 → ℂ) k).im = 0 := by fin_cases k <;> simp
    change (l p (H p) * ξ k + H p 2 * (![0, 0, 1] : Fin 3 → ℂ) k).im = 0
    rw [Complex.add_im, Complex.mul_im, Complex.mul_im, (hHb p hp hp').1, (hHb p hp hp').2,
      h.im_eq_zero p hp hp' k, h1]
    ring
  have hz' : (fun p => (1 - β p) • z p) ∈ normalSections u i I := by
    have h1 : IsSmoothAlong u fun p => (1 - β p) • n p := by
      refine contMDiff_field_iff.2 fun p => ⟨hu.contMDiff p, ?_⟩
      simp only [map_smul]
      refine contMDiffAt_smul_of_tsupport (contMDiffAt_const.sub (hβ p)) fun hp =>
        (contMDiffAt_field_iff.1 (hn p fun hpP => ?_)).2
      exact (notMem_tsupport_iff_eventuallyEq.2 ((hβP p hpP).mono fun q hq => by simp [hq])) hp
    refine ⟨?_, fun p => ?_, fun p hp => ?_⟩
    · simpa [IsSmoothAlong, z] using contMDiff_field_smul (-1) (hI.1 _ (hI.1 _ h1))
    · simp [z, (hI.2 p _).2.1]
    · by_cases hpP : p ∈ P
      · obtain ⟨m, hm⟩ := hu.mapsTo hp
        exact ⟨m, hm, 0, by simp [(hβP p hpP).eq_of_nhds]⟩
      · obtain ⟨m, v, hm, hv⟩ := hb p hp hpP
        exact ⟨m, hm, (1 - β p) • v, by simp [z, hv]⟩
  obtain ⟨h1, h2⟩ := h.exists_section hu hβ hβV hz' (G := G) (fun p hp => ⟨hG p hp, ⟨_, _, rfl⟩,
    hGb p hp⟩) hG0' fun p hp => (em (p ∈ P)).imp (hβP p) fun hpP => hdz p ⟨hp, hpP⟩
  refine ⟨_, h1, fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : p ∈ V
    · rw [h2 p hp]
      by_cases hpP : p ∈ P
      · simp [flatForm, gradTerm_eq_zero (hβP p hpP)]
      · simp [flatForm, hzG p ⟨hp, hpP⟩]
    · have h3 : β =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hβV h)
      rw [normalOperator_zero, bundleOperator_congr (w' := z) (h3.mono fun q hq => by simp [hq]),
        ← normalOperator_zero, hz0 p fun h => hp (hPV h)]
      simp [flatForm, gradTerm_eq_zero h3]
  · simp [(hβP p hp).eq_of_nhds, h.chartVector_flatField (hPV hp) hE, G]

variable [CompactSpace S]

/-- **Unique continuation.**  A normal section that solves the normal equation on a part of the
curve and is zero off it is zero, if every component of the curve has other points. -/
theorem eq_zero_of_normalOperator_eq_zero (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) {D : Set S}
    (hD : ∀ p, (connectedComponent p ∩ (closure D)ᶜ).Nonempty) {z : S → E}
    (hz : z ∈ normalSections u i I) (h0 : ∀ p ∈ D, normalOperator J u I 0 z p = 0)
    (h1 : ∀ p ∉ D, z p = 0) : z = 0 := by
  have hπ := (isSubbundle_normal hu hI).1
  have hA : (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈
      bundlePotentials J u fun p => -(I p).comp (I p) := fun _ _ =>
    ⟨contMDiff_field_zero (hu.contMDiff.comp (Bundle.contMDiff_proj _)), by simp⟩
  have h2 (p) : bundleOperator J u (fun p => -(I p).comp (I p)) 0 z p = 0 := by
    by_cases hp : p ∈ closure D
    · have hps := mem_extChartAt_source (I := 𝓡∂ 2) p
      have h3 := bundleOperator_mem hu hπ hA hz.1
      have h4 := eq_zero_of_frequently_eq_zero ((h3.1.contMDiffAt).comp p (contMDiffAt_inward hps))
        ((mem_closure_iff_frequently.1 hp).mono fun q hq => by
          rw [← normalOperator_zero, h0 q hq]
          rfl)
      ext v
      rw [eq_inward hps v, map_add, map_smul, map_smul, (h3.2 p _).2]
      simp [h4]
    · have h3 : z =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with r hr using
          h1 r fun h => hr (subset_closure h)
      have h4 : alongDeriv u (fun _ : S => (0 : E)) p = 0 :=
        (Filter.EventuallyEq.mfderiv_eq (f₁ := fun _ : S => (0 : E))
          (.of_forall fun q => (map_zero _).symm)).symm.trans mfderiv_const
      rw [bundleOperator_congr h3]
      simp [bundleOperator, linearisedEquation, h4]
  funext p
  obtain ⟨q, hq, hqD⟩ := hD p
  have h3 : ∀ᶠ r in 𝓝 q, z r = 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hqD] with r hr using
      h1 r fun h => hr (subset_closure h)
  exact eq_zero_of_eventually_eq_zero hu hπ hA finite_empty (fun p _ => hz.1 p)
    (fun p _ => by simp [hz.2.1 p]) (fun p _ => h2 p) (h3.mono fun r hr _ => hr) p
      (connectedComponent_eq hq ▸ mem_connectedComponent) (notMem_empty p)

namespace IsFlatPart

variable {φ : X → Fin 3 → ℂ} {ξ : Fin 3 → ℂ} {l : S → (Fin 3 → ℂ) →L[ℂ] ℂ} {V D : Set S}
  (h : IsFlatPart J i u I φ ξ l V) (hD : closure D ⊆ V)
include h hD

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Linear forms that bound the normal parts of vectors over a flat part. -/
theorem exists_forms : ∃ L : Fin 4 → S → E →L[ℝ] ℝ,
    (∀ k w, IsSmoothAlong u w → Continuous fun p => L k p (w p)) ∧
      ∀ p ∈ D, ∀ (v : E) (c : ℝ), (∀ k, |L k p v| ≤ c) →
        ‖l p (chartVector (E := E) φ (u p) v)‖ ≤ 2 * c ∧
          ‖chartVector (E := E) φ (u p) v 2‖ ≤ 2 * c := by
  obtain ⟨χ, hχ, hχV, hχ1⟩ := exists_contMDiff_cutoff (I := 𝓡∂ 2) isClosed_closure h.isOpen hD
  let A (L : (Fin 3 → ℂ) →L[ℂ] ℂ) : Fin 4 → (Fin 3 → ℂ) →L[ℝ] ℝ :=
    ![Complex.reCLM.comp (L.restrictScalars ℝ), Complex.imCLM.comp (L.restrictScalars ℝ),
      Complex.reCLM.comp (.proj 2), Complex.imCLM.comp (.proj 2)]
  refine ⟨fun k p => χ p • (A (l p) k).comp (chartVector φ (u p)), fun k w hw => ?_,
    fun p hp v c hc => ?_⟩
  · refine ContMDiff.continuous (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (n := ∞) fun p =>
      contMDiffAt_smul_of_tsupport (hχ p) fun hp => ?_
    obtain ⟨J₀, ψ, U, t, rfl, rfl, h1, h2⟩ := h.exists_isFlatChart
    refine ((A (l p) k).contMDiff.contMDiffAt.comp p
      (h1.contMDiffAt_chartVector (h2 p (hχV hp)) (hw p))).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually_eq p (hχV hp)] with q hq
    rw [hq]
    rfl
  · have h1 : χ p = 1 := (eventually_nhdsSet_iff_forall.1 hχ1 p (subset_closure hp)).self_of_nhds
    have h2 (k) : |A (l p) k (chartVector φ (u p) v)| ≤ c := by simpa [h1] using hc k
    have h3 {z : ℂ} (h : |z.re| ≤ c) (h' : |z.im| ≤ c) : ‖z‖ ≤ 2 * c := by
      linarith [Complex.norm_le_abs_re_add_abs_im z]
    exact ⟨h3 (h2 0) (h2 1), h3 (h2 2) (h2 3)⟩

omit [FiniteDimensional ℝ E] in
/-- Solutions over a flat part, cut off. -/
theorem exists_solution (hu : IsBorderedCurve J i u) (hDo : IsOpen D) {F : S → Fin 3 → ℂ}
    (hF : ∀ p ∈ V, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ F p ∧
      (∃ c d : ℂ, F p = c • ξ + d • ![0, 0, 1]) ∧ (p ∈ (𝓡∂ 2).boundary S → ∀ k, (F p k).im = 0))
    (hF0 : ∀ p ∈ D, dbar F p = 0) : ∃ z ∈ normalSections u i I,
      ∀ p ∈ D, normalOperator J u I 0 z p = 0 ∧ chartVector φ (u p) (z p) = F p := by
  obtain ⟨χ, hχ, hχV, hχ1⟩ := exists_contMDiff_cutoff (I := 𝓡∂ 2) isClosed_closure h.isOpen hD
  have hz := h.smul_flatField_mem hu hχ hχV fun p hp => hF p (hχV hp)
  have h1 (p) (hp : p ∈ D) : chartVector (E := E) φ (u p) (χ p • flatField φ u F p) = F p := by
    have h2 : χ p = 1 := (eventually_nhdsSet_iff_forall.1 hχ1 p (subset_closure hp)).self_of_nhds
    rw [h2, one_smul, h.chartVector_flatField (hD (subset_closure hp)) hu.finrank_eq]
  refine ⟨_, hz, fun p hp => ⟨?_, h1 p hp⟩⟩
  have hpV := hD (subset_closure hp)
  refine ContinuousLinearMap.ext fun a => h.injective hpV hu.finrank_eq
    ((h.chartVector_normalOperator hz.1 hpV hu hz.2.1 a).trans ?_)
  have h2 : (fun q => chartVector (E := E) φ (u q) (χ q • flatField φ u F q)) =ᶠ[𝓝 p] F := by
    filter_upwards [hDo.mem_nhds hp] with q hq using h1 q hq
  rw [dbar, h2.mfderiv_eq]
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 3 → ℂ) => L a) (hF0 p hp)).trans
    (map_zero (chartVector φ (u p))).symm

end IsFlatPart

end BareCurves

end
