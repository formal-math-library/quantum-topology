/-
The end at two merging sheets from a regular model.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleCurve
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleEnd
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleEquation
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueTautological
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSetup
import Canon.Lemmas.BorderedFloer.Strips.Generic.CentredRegular
import Canon.Lemmas.BorderedFloer.Strips.Generic.Constancy
import Canon.Lemmas.BorderedFloer.Strips.Generic.Immersed
import Canon.Lemmas.BorderedFloer.Strips.Generic.ModelPiece
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelStructure
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedReference
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.StructureZeros

/-!
# The end at two merging sheets from a regular model

In a model at a curve with two merging sheets the unknowns of an end are the parameters of the
deformations and the sections, at the fixed structure.  Where the equation is regular with a line
as kernel, on which the height of the level does not vanish, the equation with the terms of the
pair and this height have bijective derivative, so the glued curves form one end.

## Main results

* `BorderedFloer.Strips.East.DoublePair.exists_regular_equation`: the equation in the unknowns.
* `BorderedFloer.Strips.East.DoublePair.exists_isEndAt_of_regular`: **the end**.
* `BorderedFloer.Strips.CurveModel.eq_zero_of_height_of_motion`: the height sees the kernel.
* `BorderedFloer.Strips.CurveModel.exists_isEndAt_of_set`: the end at a weak splitting or shuffle.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis Function

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear CurveModel

set_option maxSynthPendingDepth 3

/-- The composition of a map on an open set with a smooth reading and a projection is smooth. -/
private theorem contDiffAt_projected {A B W B' L : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B'] [NormedSpace ℝ B']
    [NormedAddCommGroup L] [NormedSpace ℝ L] {Φ : A × B → B'} {O : Set (A × B)} {e : W → B}
    {w₀ : W} (hΦ : ContDiffOn ℝ ∞ Φ O) (hO : O ∈ 𝓝 (0, e w₀)) (he : ContDiff ℝ ∞ e)
    (π : B' →L[ℝ] L) : ContDiffAt ℝ 1 (fun a : A × W => π (Φ (a.1, e a.2))) (0, w₀) :=
  (π.contDiff.contDiffAt.comp _ ((hΦ.contDiffAt hO).comp (f := fun a : A × W => (a.1, e a.2)) _
    (contDiff_fst.prodMk (he.comp contDiff_snd)).contDiffAt)).of_le (by simp)

/-- A map whose part without `s` has, at `w₀`, a derivative that is onto and has a kernel on which
`ℓ` is injective, has with `ℓ` bijective derivative in `w`. -/
private theorem bijective_fderiv_prod {A W L : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {Ψ : A × W → L} {w₀ : W} (hΨ : ContDiffAt ℝ 1 Ψ (0, w₀)) {F : W → L}
    (hF : ∀ w, Ψ (0, w) = F w) {F' : W →L[ℝ] L} (hF' : HasFDerivAt F F' w₀) {ℓ : W →L[ℝ] ℝ}
    (hsurj : Surjective F') (hg : ∃ g, F' g = 0 ∧ g ≠ 0)
    (hinj : ∀ z, F' z = 0 → ℓ z = 0 → z = 0) :
    Bijective ((fderiv ℝ Ψ (0, w₀) ∘L .inr ℝ A W).prod ℓ) := by
  have hderiv : fderiv ℝ Ψ (0, w₀) ∘L .inr ℝ A W = F' := by
    have h1 := ((hΨ.differentiableAt (by simp)).hasFDerivAt).comp w₀
      (hasFDerivAt_prodMk_right (0 : A) w₀)
    exact h1.unique (hF'.congr_of_eventuallyEq (Eventually.of_forall hF))
  rw [hderiv]
  obtain ⟨g, hg, hg'⟩ := hg
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun ⟨l, r⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
    exact hinj z h1 h2
  · obtain ⟨z, rfl⟩ := hsurj l
    have hg0 : ℓ g ≠ 0 := fun h0 => hg' (hinj g hg h0)
    refine ⟨z + ((r - ℓ z) / ℓ g) • g, Prod.ext ?_ ?_⟩
    · simp [hg]
    · simp [div_mul_cancel₀ _ hg0]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cX : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

omit [BorderedRiemannSurface X] [CompactSpace X] [FiniteDimensional ℝ P] in
/-- The equation of a chart of the model at the fixed structure is that of its path. -/
private theorem stripMap_fixed (i : Fin M.cover.size) {K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hK : J p₀ = K) (b : M.data.Parameter) (ξ : TR.StripSections 1 p) :
    TR.stripMap (M.lead i) (M.zero i) ((p₀, b), ξ) =
      TR.stripMap (M.pathLead K i) (M.pathZero K i) (b, ξ) := by
  subst hK
  rw [M.lead_eq_pathLead, M.zero_eq_pathZero]
  rfl

/-- The unknowns at the fixed structure, seen among all parameters and families. -/
def unknowns (w : M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p) :
    (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) :=
  ((p₀, w.1), w.2.1)

omit [FiniteDimensional ℝ P] in
/-- The unknowns depend smoothly on themselves. -/
theorem contDiff_unknowns {m : ℕ∞ω} : ContDiff ℝ m (unknowns (M := M) (p := p) hv hbd) := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  exact (contDiff_const.prodMk contDiff_fst).prodMk
    (((M.cover.system hv (M.isFrame hbd hv)).sections p).subtypeL.contDiff.comp contDiff_snd)

/-- The equation with the terms of the pair in the unknowns: smooth, without merging that of the
structure, vanishing exactly at the solutions. -/
theorem exists_unknowns_equation (hp : 2 < p) (hp' : p ≠ ⊤) {Js : H.structuresSplitOver V}
    (hJs : J p₀ = Js.1) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ) :
    ∀ ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p,
      (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) x‖ ≤ c) →
      ∀ K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
      ∀ hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K,
      (∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
        M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
          (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q) →
      let L' := SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK
      ∃ Φ : (ℝ × ℝ) × (M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p) →
          (M.cover.system hv L').values p,
        ((0 : M.data.Parameter), ξ) ∈
          M.structureDomain (p := p) hv (M.isFrame hbd hv) (.id ℝ M.data.Parameter) ∧
        ContDiffAt ℝ 1 Φ (0, (0, ξ)) ∧
        (∀ w, Φ (0, w) =
          M.structureEquation hv (M.isFrame hbd hv) L' hp' (.id ℝ M.data.Parameter) Js w) ∧
        ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)),
          Φ a = 0 ↔ D.SolvesEquations hv hbd a.1 (unknowns hv hbd a.2) := by
  intro ξ hξ K hK hKeq L'
  have hδr : c < M.radius := hc.trans_le hδ.le_radius
  have hL := M.isFrame hbd hv
  let idP := ContinuousLinearMap.id ℝ M.data.Parameter
  refine Exists.elim (D.exists_doubleMap hv hbd hp hp' hδ hc ξ.1 hξ K hK hKeq) fun ε h₁ =>
    Exists.elim h₁.2 fun Φ h₂ => ?_
  have hε := h₁.1
  have hΦ := h₂.1
  have hΦ0 := h₂.2.1
  have hΦv := h₂.2.2.1
  have hΦz := h₂.2.2.2
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  let π := M.valueProjection (p := p) (hv := hv) L'
  let e := unknowns (M := M) (p := p) hv hbd
  have hec : ContDiff ℝ ∞ e := contDiff_unknowns hv hbd
  have hdom' : (M.base, ξ.1) ∈
      gluedDomain (M.cover.reading hv hL) M.domain fun _ => M.radius :=
    mem_gluedDomain_of_bound M.isOpen_domain.2 (fun _ => hδr) hξ
  have hdom : ((0 : M.data.Parameter), ξ) ∈ M.structureDomain (p := p) hv hL idP :=
    mem_gluedDomain_of_bound M.isOpen_params.2.2.2 (fun _ => hδr) hξ
  have hO : ball (0 : ℝ × ℝ) ε ×ˢ gluedDomain (M.cover.reading hv hL) M.domain
      (fun _ => M.radius) ∈ 𝓝 ((0 : ℝ × ℝ), e (0, ξ)) :=
    (isOpen_ball.prod (isOpen_gluedDomain hp hp' _ M.isOpen_domain.1 _)).mem_nhds
      ⟨mem_ball_self hε, hdom'⟩
  -- without merging it is the equation of the structure
  have hslice : ∀ w, π (Φ (0, e w)) = M.structureEquation hv hL L' hp' idP Js w := fun w => by
    rw [hΦ0]
    refine Eq.trans (congrArg π ?_)
      (valueProjection_coe hp' _)
    refine Eq.trans ?_ (M.coe_structureEquation Js w).symm
    show combineValue _ p _ = combineValue _ p _
    refine congrArg _ (funext fun j => ?_)
    exact stripMap_fixed j hJs w.1 (combine (M.cover.reading hv hL) p w.2.1 j)
  refine Exists.intro (fun a => π (Φ (a.1, e a.2))) (And.intro hdom
    (And.intro (contDiffAt_projected hΦ hO hec π) (And.intro hslice ?_)))
  have hb : ∀ᶠ a : (ℝ × ℝ) × (M.data.Parameter × (M.cover.system hv hL).sections p) in
      𝓝 (0, (0, ξ)), a.1 ∈ ball (0 : ℝ × ℝ) ε :=
    continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  have hz := ((hec.continuous.comp continuous_snd).tendsto'
    ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)) (M.base, ξ.1) rfl).eventually hΦz
  filter_upwards [hb, hz] with a ha hz
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hz.2 a.1 ha)
  · have := congrArg Subtype.val h
    exact (congrArg Subtype.val (valueProjection_coe hp' ⟨_, hΦv a.1 (e a.2)⟩)).symm.trans this
  · show π _ = 0
    rw [show Φ (a.1, e a.2) = 0 from h, map_zero]

/-- **The equation in the unknowns.**  At a regular zero with a kernel, on which the height
of the level `c₀` is injective, the equation with the terms of the pair is smooth in
the unknowns and has, with that height, a bijective derivative in them. -/
theorem exists_regular_equation (hp : 2 < p) (hp' : p ≠ ⊤) {Js : H.structuresSplitOver V}
    (hJs : J p₀ = Js.1) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ) (c₀ : κ) :
    ∀ ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p,
      (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) x‖ ≤ c) →
      ∀ K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
      ∀ hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K,
      (∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
        M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
          (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q) →
      let L' := SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK
      let A := M.structureDeriv hv (M.isFrame hbd hv) L' hp' (.id ℝ M.data.Parameter) Js (0, ξ)
      M.structureEquation hv (M.isFrame hbd hv) L' hp' (.id ℝ M.data.Parameter) Js (0, ξ) = 0 →
      Surjective A → (∃ z, A z = 0 ∧ z ≠ 0) →
      (∀ z, A z = 0 → z.1.2 c₀ = 0 → z = 0) →
      ∃ Φ : (ℝ × ℝ) × (M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p) →
          (M.cover.system hv L').values p,
        ContDiffAt ℝ 1 Φ (0, (0, ξ)) ∧ Φ (0, (0, ξ)) = 0 ∧
        Bijective ((fderiv ℝ Φ (0, (0, ξ)) ∘L .inr ℝ (ℝ × ℝ) _).prod
          (((ContinuousLinearMap.proj c₀).comp (ContinuousLinearMap.snd ℝ _ _)).comp
            (ContinuousLinearMap.fst ℝ M.data.Parameter
              ((M.cover.system hv (M.isFrame hbd hv)).sections p)))) ∧
        ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)),
          Φ a = 0 ↔ D.SolvesEquations hv hbd a.1 (unknowns hv hbd a.2) := by
  intro ξ hξ K hK hKeq L' A hzero hsurj hker hheight
  refine (D.exists_unknowns_equation hv hbd hp hp' hJs hδ hc ξ hξ K hK hKeq).imp fun Φ g => ?_
  exact And.intro g.2.1 <| And.intro ((g.2.2.1 _).trans hzero) <| And.intro
    (bijective_fderiv_prod g.2.1 g.2.2.1 (M.hasFDerivAt_structureEquation hp Js g.1)
      hsurj hker hheight) g.2.2.2

omit [FiniteDimensional ℝ P] in
/-- The tautological maps of the zeros, in the unknowns. -/
private theorem exists_tautological_unknowns {Js : H.StructureFamily} {x y : H.Generator}
    {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hs : IsSimpleCurve H Js x y ρ' Pm Pp E u v)
    {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv₀ : IsTautological H Pm Pp u v v₀) (hp : 2 < p) (hp' : p ≠ ⊤) (hR : D.radius ≤ 1 / 2)
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hcδ : c < δ)
    {ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) a‖ ≤ c)
    (hu : M.curve ξ.1 = u) :
    ∃ O ∈ 𝓝 ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)),
      ∃ T : (ℝ × ℝ) × (M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p) →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
        ContinuousOn T (O ∩ {a | (a.1, unknowns hv hbd a.2) ∈ D.zeroSet hv hbd}) ∧
        T (0, 0, ξ) = v₀ ∧
        (∀ a ∈ O, a.1 = 0 → IsTautological H Pm Pp (M.curve (unknowns hv hbd a.2).2)
          (M.data.deform (unknowns hv hbd a.2).1.2) (T a)) ∧
        ∀ a ∈ O, D.IsMatchedZero hv hbd a.1 (unknowns hv hbd a.2) →
          ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
            (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
            D.IsGlued (unknowns hv hbd a.2).1.2 β a.1 f i j →
            IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve a.1 (unknowns hv hbd a.2).2 i j)
              (gluedProj f) (T a) := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  refine Exists.elim (D.exists_continuousOn_tautological hv hbd hp hp' hR hs hδ hcδ hξ hu)
    fun O hOT => Exists.elim hOT.2 fun T₀ hT₀ => ?_
  let E' := fun a : (ℝ × ℝ) × (M.data.Parameter ×
    (M.cover.system hv (M.isFrame hbd hv)).sections p) => (a.1, unknowns hv hbd a.2)
  have he : Continuous E' :=
    continuous_fst.prodMk
      ((contDiff_unknowns (M := M) (p := p) (m := 1) hv hbd).continuous.comp continuous_snd)
  have he0 := he.tendsto' ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)) (0, M.base, ξ.1) rfl
  refine ⟨E' ⁻¹' O, he0 hOT.1, fun a => T₀ (E' a), ?_, ?_, fun a ha h0 => hT₀.2.1 (E' a) ha h0,
    fun a ha hm => hT₀.2.2 (E' a) ha hm⟩
  · exact ContinuousOn.comp hT₀.1 he.continuousOn fun a ha => ha
  · refine (hT₀.2.1 (E' (0, 0, ξ)) (mem_of_mem_nhds hOT.1) rfl).unique ?_
    show IsTautological H Pm Pp (M.curve ξ.1) (M.data.deform 0) v₀
    rw [hu, M.data.deform_zero]
    exact hv₀

omit [FiniteDimensional ℝ P] in
/-- Without merging nearby zeros are curves with the old chords and the old domain. -/
private theorem eventually_isCurve_rest {Js : H.structuresSplitOver V} (hJs : J p₀ = Js.1)
    (hV : V ∈ 𝓝 H.puncture) {x y : H.Generator} {n : H.Surface → ℤ}
    {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hc : H.IsEmbeddedCurve (Js.1 : H.StructureFamily) x y ρ' Pm Pp E u v) (hn : H.IsDomain u n)
    {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv₀ : IsTautological H Pm Pp u v v₀) (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hcδ : c < δ)
    {ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) a‖ ≤ c)
    (hu : M.curve ξ.1 = u)
    {T : (ℝ × ℝ) × (M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p) →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {S : Set ((ℝ × ℝ) × (M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p))}
    (hT : ContinuousWithinAt T S (0, 0, ξ)) (hTv : T (0, 0, ξ) = v₀) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)),
      D.SolvesEquations hv hbd a.1 (unknowns hv hbd a.2) → a.1 = 0 → a ∈ S →
      IsTautological H Pm Pp (M.curve a.2.2.1) (M.data.deform a.2.1) (T a) →
      let U := M.curve a.2.2.1
      let w := M.data.deform a.2.1
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        @AnalyticBorderedDiagram.IsEmbeddedCurve k Z H X _ C
          (Js.1 : H.StructureFamily) x y ρ' Pm Pp E U w ∧ H.IsDomain U n := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have hs := isSimpleCurve_of_isCurve hc
  have hb : Tendsto (fun a : (ℝ × ℝ) × (M.data.Parameter ×
      (M.cover.system hv (M.isFrame hbd hv)).sections p) => a.2.1) (𝓝 (0, 0, ξ)) (𝓝 0) :=
    (continuous_fst.comp continuous_snd).tendsto' _ _ rfl
  have hpath : Tendsto (fun a : (ℝ × ℝ) × (M.data.Parameter ×
      (M.cover.system hv (M.isFrame hbd hv)).sections p) =>
        ((⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ : H.structuresSplitOver V), (a.2.1, a.2.2.1)))
      (𝓝 (0, 0, ξ)) (𝓝 (⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩, (0, ξ.1))) :=
    tendsto_const_nhds.prodMk_nhds (hb.prodMk_nhds
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).tendsto' _ _ rfl))
  have hT' : Tendsto T (𝓝[S] (0, 0, ξ)) (𝓝 v₀) := hTv ▸ hT.tendsto
  filter_upwards [eventually_nhdsWithin_iff.1 (hT'.eventually (hs.eventually_isDomain hv₀ Js.2 hn)),
    hb.eventually (M.data.eventually_exists_adapted hv),
    hpath.eventually (M.eventually_isCurve_path hv hbd hV
      (isEmbeddedReference_of_isCurve M.data hc hV Js.2 rfl) hp hp' hδ hcδ hξ hu)]
    with a hn' had hcur hsol h0 haS hTa
  intro U w
  rw [h0] at hsol
  have hz := (M.solvesEquations_iff hv hbd _).1 ((D.solvesEquations_zero_iff hv hbd).1 hsol)
  refine Exists.elim had fun C hC => ?_
  have hcC := hcur hz C hC.1
  simp only [hJs] at hcC
  exact ⟨C, hcC, @hn' haS X _ C (Js.1 : H.StructureFamily) x y ρ' Pm Pp E U w
    (@isSimpleCurve_of_isCurve k Z H X _ C _ _ _ _ _ _ _ _ _ hcC) Js.2 hTa⟩

omit [FiniteDimensional ℝ P] in
/-- Matched zeros near the reference have glued surfaces. -/
private theorem eventually_exists_glued (hEb : E ⊆ (𝓡∂ 2).boundary X) (hR : D.radius ≤ 1 / 2)
    {ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p} :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)),
      D.IsMatchedZero hv hbd a.1 (unknowns hv hbd a.2) →
      ∃ (β : ℝ) (X' : Type) (_ : TopologicalSpace X')
        (_ : ChartedSpace (EuclideanHalfSpace 2) X') (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
        D.IsGlued (unknowns hv hbd a.2).1.2 β a.1 f i j := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  filter_upwards [((continuous_fst.comp continuous_snd).tendsto' _ (0 : M.data.Parameter)
    rfl).eventually (M.data.eventually_exists_adapted hv)] with a had hm
  exact D.exists_isGlued hEb hm.regular.1.2 hR hm.small.1 hm.small.2.1 hm.small.2.2.1
    hm.small.2.2.2 (had.imp fun C hC =>
      ⟨@BorderedRiemannSurface.IsAdapted.surface X _ C cX _ hC.1, hC.2⟩)

/-- **The end from a regular model.**  At an embedded curve with two merging sheets let the
equation be regular with a line as kernel, on which the height of the level is injective, let the
glued curves of nearby matched zeros be curves with the new chords and let every map of these near
the tautological map of the curve be that of a nearby matched zero.  Then the orbits near it are
one end. -/
theorem exists_isEndAt_of_regular {Js : H.structuresSplitOver V} (hJs : J p₀ = Js.1)
    (hV : V ∈ 𝓝 H.puncture) {x y : H.Generator} {n : H.Surface → ℤ}
    {ρ' ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hc : H.IsEmbeddedCurve (Js.1 : H.StructureFamily) x y ρ' Pm Pp E u v) (hn : H.IsDomain u n)
    {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv₀ : IsTautological H Pm Pp u v v₀) (hne : ρ' ≠ ρs)
    (hindex : H.embeddedIndex x y n ρs ≠ 0) (hindex' : H.embeddedIndex x y n ρ' ≠ 0)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hR : D.radius ≤ 1 / 2) {δ c : ℝ} (hδ : M.IsChangeRadius δ)
    (hcδ : c < δ) {ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) a‖ ≤ c)
    (hu : M.curve ξ.1 = u) {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    {c₀ : κ} (hc₀ : M.data.centre c₀ = 1 + t₀ * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hzero : M.structureEquation hv (M.isFrame hbd hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ) = 0)
    (hsurj : Surjective (M.structureDeriv hv (M.isFrame hbd hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ)))
    (hker : ∃ z, M.structureDeriv hv (M.isFrame hbd hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ) z = 0 ∧ z ≠ 0)
    (hheight : ∀ z, M.structureDeriv hv (M.isFrame hbd hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ) z = 0 → z.1.2 c₀ = 0 → z = 0)
    (hcurve : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, ξ.1)),
      D.IsMatchedZero hv hbd a.1 a.2 → ∀ (β : ℝ) (X' : Type) [TopologicalSpace X']
        [ChartedSpace (EuclideanHalfSpace 2) X'] (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
        D.IsGlued a.2.1.2 β a.1 f i j →
        H.IsEmbeddedCurve (J a.2.1.1 : H.StructureFamily) x y ρs (i '' Pm) (i '' Pp)
          (D.gluedEast a.1 i j) (D.gluedCurve a.1 a.2.2 i j) (gluedProj f) ∧
          H.IsDomain (D.gluedCurve a.1 a.2.2 i j) n)
    (hnear : ∀ U ∈ 𝓝 ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)), ∀ᶠ w' in 𝓝 v₀,
      w' ∈ tautMaps H (Js.1 : H.StructureFamily) x y n ρs →
      ∃ a ∈ U, D.IsMatchedZero hv hbd a.1 (unknowns hv hbd a.2) ∧
        ∃ (β : ℝ) (X' : Type) (_ : TopologicalSpace X') (_ : ChartedSpace (EuclideanHalfSpace 2) X')
          (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1 β a.1 f i j ∧
          IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2.1 i j) (gluedProj f) w') :
    ∃ N L, Orbits.IsEndAt (M := tautMaps H (Js.1 : H.StructureFamily) x y n ρs) v₀ N L := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  let L' := SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK
  have := (M.cover.system hv (M.isFrame hbd hv)).completeSpace_sections hp hp'
  have := (M.cover.system hv L').completeSpace_values (p := p) hp'
  have : CompleteSpace M.data.Parameter := FiniteDimensional.complete ℝ _
  have hs := isSimpleCurve_of_isCurve hc
  refine Exists.elim (D.exists_regular_equation hv hbd hp hp' hJs hδ hcδ c₀ ξ hξ K hK hKeq hzero
    hsurj hker hheight) fun Φ hΦ => ?_
  refine Exists.elim (D.exists_tautological_unknowns hv hbd hs hv₀ hp hp' hR hδ hcδ hξ hu)
    fun O hOT => Exists.elim hOT.2 fun T hT => ?_
  have hO := hOT.1
  have h00 : ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)) ∈
      O ∩ {a | (a.1, unknowns hv hbd a.2) ∈ D.zeroSet hv hbd} := ⟨mem_of_mem_nhds hO, .inl rfl⟩
  have hEb : E ⊆ (𝓡∂ 2).boundary X := fun q hq => hc.punctures.2.1 (.inr hq)
  have hglue := D.eventually_exists_glued hv hbd (ξ := ξ) hEb hR
  have he0 : Tendsto (fun a : (ℝ × ℝ) × (M.data.Parameter ×
      (M.cover.system hv (M.isFrame hbd hv)).sections p) => (a.1, unknowns hv hbd a.2))
      (𝓝 (0, 0, ξ)) (𝓝 (0, M.base, ξ.1)) :=
    (continuous_fst.prodMk ((contDiff_unknowns (M := M) (p := p) (m := 1) hv hbd).continuous.comp
      continuous_snd)).tendsto' _ _ rfl
  refine D.exists_isEndAt hs hne hindex hindex' ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, hv₀⟩ hv hbd hp
    hp' hsep hc₀ (contDiff_unknowns (M := M) (p := p) hv hbd) (w₀ := (0, ξ)) rfl
    (ℓ := ((ContinuousLinearMap.proj c₀).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.fst ℝ M.data.Parameter _))
    (fun w => by simp [unknowns]) hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2 hO hT.1 hT.2.1 ?_ ?_ ?_
  · filter_upwards [hΦ.2.2.2, hO, D.eventually_isCurve_rest hv hbd hJs hV hc hn hv₀ hp hp' hδ hcδ
      hξ hu (hT.1 _ h00) hT.2.1] with a hiff haO hcur h0 hz
    exact (hcur (hiff.1 hz) h0 ⟨haO, .inl h0⟩ (hT.2.2.1 a haO h0)).imp fun C hC =>
      ⟨hC.1, hC.2, hT.2.2.1 a haO h0⟩
  · filter_upwards [hglue, hO, he0.eventually hcurve] with a hg haO hcu hm
    obtain ⟨β, X', _, _, f, i, j, hg⟩ := hg hm
    have hcu' := hcu hm β X' f i j hg
    exact ⟨β, X', _, _, f, i, j, hg, hJs ▸ hcu'.1, hcu'.2,
      hT.2.2.2 a haO hm β X' f i j hg⟩
  · intro U hU
    refine (hnear _ (inter_mem hU hO)).mono fun w' hw' hmem => ?_
    refine Exists.elim (hw' hmem) fun a ha => ⟨a, ha.1.1, ha.2.1, ?_⟩
    obtain ⟨β, X', _, _, f, i, j, hg, hw⟩ := ha.2.2
    exact (hT.2.2.2 a ha.1.2 ha.2.1 β X' f i j hg).unique hw

end BorderedFloer.Strips.East.DoublePair

namespace BorderedFloer.Strips.CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cX : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The height sees the kernel.**  If every vector of the kernel is the velocity of maps that
are translates of the curve up to less than the time, a vector of the kernel with the height of a
level at rest is zero. -/
theorem eq_zero_of_height_of_motion (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hp : 2 < p) (hp' : p ≠ ⊤) {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hs : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L') {ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hu : M.curve ξ.1 = u)
    (hmotion : ∀ a, M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ) a = 0 →
      ∃ (b : ℝ → M.data.Parameter) (η : ℝ → Fin M.cover.size → TR.StripSections 1 p) (τ : ℝ → ℝ),
        b 0 = 0 ∧ η 0 = ξ.1 ∧ τ 0 = 0 ∧ ContinuousAt τ 0 ∧ HasDerivAt b a.1 0 ∧
        HasDerivAt η a.2.1 0 ∧
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, ∀ q ∈ (M.cover.chart i).source, M.curve (η s) q =
          M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η s) i q)) ∧
        ∀ c : StripChart v, Disjoint c.source (Pm ∪ Pp) → EqOn c.toFun v c.source →
          ∀ r ∈ c.source, r ∉ (𝓡∂ 2).boundary X →
            ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u r ∈ φ.source →
              (fun s => φ (M.curve (η s) r) -
                φ (u (c.invFun (M.data.deform (b s) r + τ s * Complex.I)))) =o[𝓝 0]
                  fun s : ℝ => s)
    (hlevel : ∀ l, ∃ q ∈ E, v q = M.data.centre l)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hpatch : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < M.radius)
    (himm : ∀ i, 2 ≤ M.data.order i →
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.data.disc i).symm) 0))
    {c : StripChart v} (hcP : Disjoint c.source (Pm ∪ Pp)) (hcv : EqOn c.toFun v c.source)
    {r : X} (hr : r ∈ c.source) (hrb : r ∉ (𝓡∂ 2).boundary X)
    (hI : ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u r ∈ ψ.source →
      fderiv ℝ (fun ζ => ψ (u (c.invFun ζ))) (v r) Complex.I ≠ 0) (l : κ)
    {a : M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (ha : M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ) a = 0)
    (hal : a.1.2 l = 0) : a = 0 := by
  obtain ⟨i, hri, -⟩ := M.exists_psi_ne_zero (disjoint_left.1 hcP hr)
  have hψ : M.cover.readingChart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    (M.cover.readingChart i).mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2
  obtain ⟨b, η, τ, hb0, hη0, hτ0, hτ, hb, hη, hcurve, hmove⟩ := hmotion a ha
  have hsm : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) (η 0) i q‖ < M.radius := hη0 ▸ hpatch
  have hu' : M.curve (η 0) = u := by rw [hη0]; exact hu
  obtain ⟨θ, hθ, hrest⟩ := M.exists_speed hp hp' hη hcurve hsm hJ hs hb hb0 hu' hτ0 hmove hlevel
    hsep himm hτ hcP hcv hr hrb hri (hI _ hψ (M.cover.mapsTo_readingChart i (M.cover.mem_nbhd hri)))
  have hl := M.shift_add_eq_zero hp hp' hη hcurve hsm hJ hs hb hb0 hu' hτ0 hmove hlevel hsep hθ l
  rw [hal, zero_add] at hl
  obtain ⟨h1, h2⟩ := hrest hl
  exact Prod.ext h1 (M.cover.section_eq_zero_of_patch hv (M.isFrame hbd hv) hp hp' h2)

end BorderedFloer.Strips.CurveModel

namespace BorderedFloer.Strips.CurveModel

open Linear East

set_option maxSynthPendingDepth 3

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cX : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The end at a weak splitting or shuffle.**  Let an embedded curve with the chords `ρs.set l τ`,
`τ` a weak splitting or shuffle of `ρs[l]`, of index one, one less than that of `ρs`, carry a model
with moving heights in which the equation is regular with a line as kernel, whose vectors move by
translation.  If for the small pairs of its merging sheets the maps with chords `ρs` near its
tautological map are those of nearby matched zeros, the orbits near it are one end. -/
theorem exists_isEndAt_of_set (hv : IsStripMap v Pm Pp) {Js : H.structuresSplitOver V}
    (hJs : J p₀ = Js.1) (hV : V ∈ 𝓝 H.puncture) {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ} {hl : l < ρs.length}
    {τ : Finset (Fin (4 * k) × Fin (4 * k))} (hτ : IsWeakSplitting ρs[l] τ ∨ IsWeakShuffle ρs[l] τ)
    (hρs : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hc : H.IsEmbeddedCurve (Js.1 : H.StructureFamily) x y (ρs.set l τ) Pm Pp E u v)
    (hn : H.IsDomain u n)
    {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv₀ : IsTautological H Pm Pp u v v₀) (hone : H.embeddedIndex x y n (ρs.set l τ) = 1)
    (htwo : H.embeddedIndex x y n ρs = 2) (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hcδ : c < δ)
    {ξ : (M.cover.system hv (M.isFrame hc.boundary hv)).sections p}
    (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hc.boundary hv)) p ξ.1 i) a‖ ≤ c)
    (hu : M.curve ξ.1 = u)
    (hpatch : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < M.radius)
    {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    (hlevel : ∀ c₀, ∃ q ∈ E, v q = M.data.centre c₀) (hE : ∀ q ∈ E, ∃ c₀, M.data.centre c₀ = v q)
    (hsep : Pairwise fun c₀ c₁ => Disjoint (closedBall (M.data.centre c₀) (M.data.bump c₀).rOut)
      (closedBall (M.data.centre c₁) (M.data.bump c₁).rOut))
    (hzero : M.structureEquation hv (M.isFrame hc.boundary hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ) = 0)
    (hreg : Surjective (M.structureDeriv hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (.id ℝ M.data.Parameter) Js (0, ξ)) ∧
      Module.finrank ℝ (M.structureDeriv hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (.id ℝ M.data.Parameter) Js (0, ξ)).ker = 1)
    (hmotion : ∀ a, M.structureDeriv hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (.id ℝ M.data.Parameter) Js (0, ξ) a = 0 →
      ∃ (b : ℝ → M.data.Parameter) (η : ℝ → Fin M.cover.size → TR.StripSections 1 p) (s : ℝ → ℝ),
        b 0 = 0 ∧ η 0 = ξ.1 ∧ s 0 = 0 ∧ ContinuousAt s 0 ∧ HasDerivAt b a.1 0 ∧
        HasDerivAt η a.2.1 0 ∧
        (∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, ∀ q ∈ (M.cover.chart i).source, M.curve (η r) q =
          M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η r) i q)) ∧
        ∀ ch : StripChart v, Disjoint ch.source (Pm ∪ Pp) → EqOn ch.toFun v ch.source →
          ∀ q ∈ ch.source, q ∉ (𝓡∂ 2).boundary X →
            ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u q ∈ φ.source →
              (fun r => φ (M.curve (η r) q) -
                φ (u (ch.invFun (M.data.deform (b r) q + s r * Complex.I)))) =o[𝓝 0]
                  fun r : ℝ => r)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hnear : ∀ (t : Fin (ρs.set l τ).length → ℝ)
      (lab : E → Fin (ρs.set l τ).length × (Fin (4 * k) × Fin (4 * k)))
      (i₀ : Fin (ρs.set l τ).length) (D : DoublePair M (t i₀))
      (cs : Bool → Fin (4 * k) × Fin (4 * k)), StrictMono t →
      BijOn lab univ {e : Fin (ρs.set l τ).length × (Fin (4 * k) × Fin (4 * k)) |
        e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]'e.1.2} →
      (∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2) →
      (i₀ : ℕ) = l → D.radius ≤ R₀ → D.HasChords (ρs[l]'hl) τ cs →
      (∀ b, ∃ hb : D.puncture b ∈ E, lab ⟨D.puncture b, hb⟩ = (i₀, cs b)) →
      ∀ U ∈ 𝓝 ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)), ∀ᶠ w' in 𝓝 v₀,
      w' ∈ tautMaps H (Js.1 : H.StructureFamily) x y n ρs →
      ∃ a ∈ U,
        D.IsMatchedZero hv hc.boundary a.1
          (DoublePair.unknowns (M := M) (p := p) hv hc.boundary a.2) ∧
        ∃ (β : ℝ) (X' : Type) (_ : TopologicalSpace X') (_ : ChartedSpace (EuclideanHalfSpace 2) X')
          (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1 β a.1 f i j ∧
          IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2.1 i j)
            (DoublePair.gluedProj f) w') :
    ∃ N L, Orbits.IsEndAt (M := tautMaps H (Js.1 : H.StructureFamily) x y n ρs) v₀ N L := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have hs := isSimpleCurve_of_isCurve hc
  obtain ⟨t, lab, ht, hlab, hch⟩ := hc.chords
  obtain ⟨i₀, D, cs, hi₀, hR, hD, hpair⟩ := exists_doublePair M hl hs hV Js.2 hτ hlab hch
    (lt_min hR₀ (show (0 : ℝ) < 1 / 2 by norm_num))
  have hq := D.spec true
  obtain ⟨c₀, hc₀⟩ := hE _ hq.puncture.1
  rw [hq.puncture.2.2] at hc₀
  have hne : ρs.set l τ ≠ ρs := fun h => by
    rw [h, htwo] at hone
    norm_num at hone
  have hne₀ : ∃ q, u q ∉ x.1 := by
    refine ⟨D.puncture true, fun hx => ?_⟩
    rw [← hc.asymptotic.1.2] at hx
    obtain ⟨q', hq', he⟩ := hx
    exact disjoint_left.1 hc.punctures.2.2.2 (.inl hq')
      ((hc.eq_puncture_iff q').1 (he.trans ((hc.eq_puncture_iff _).2 hq.puncture.1)))
  obtain ⟨ch, hchP, hchv, r, hr, hrb, hI⟩ := hs.exists_moving_point Js.2 M.data hne₀
  refine D.exists_isEndAt_of_regular hv hc.boundary hJs hV hc hn hv₀ hne
    (by norm_num [htwo]) (by norm_num [hone])
    hp hp' (hR.trans (min_le_right _ _)) hδ hcδ hξ hu hK hKeq hc₀ hsep hzero hreg.1 ?_ ?_
    (D.eventually_isCurve_gluedCurve hv hc.boundary hc hn hV Js.2 (by norm_num [hone, htwo])
      hρs hp hp' ht hlab hch hi₀ hD hpair hδ hcδ hξ hu)
    (hnear t lab i₀ D cs ht hlab hch hi₀ (hR.trans (min_le_left _ _)) hD hpair)
  · refine Exists.elim (Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (M.structureDeriv hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (.id ℝ M.data.Parameter) Js (0, ξ)).ker) fun h0 => ?_) fun g hg => ⟨g, hg⟩
    exact one_ne_zero (hreg.2.symm.trans (by rw [h0, finrank_bot]))
  · exact fun z hz hz0 => M.eq_zero_of_height_of_motion hv hc.boundary hp hp' hs Js.2 _ hu hmotion
      hlevel hsep hpatch (fun i hi => injective_mfderiv_centre M.data hc
        (fun s hs' => (Js.2.2 s hs').1) hi) hchP hchv hr hrb hI c₀ hz hz0

end BorderedFloer.Strips.CurveModel
