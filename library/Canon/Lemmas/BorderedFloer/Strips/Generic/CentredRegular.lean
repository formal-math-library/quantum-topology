/-
Regularity in a model centred at a curve from a regular piece near it.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.CentredMotion
import Canon.Lemmas.BorderedFloer.Strips.Generic.KernelCurve
import Canon.Lemmas.BorderedFloer.Strips.Generic.ModelPiece
import Canon.Lemmas.BorderedFloer.Strips.Generic.Translate
import Canon.Lemmas.BorderedFloer.Strips.Gluing.TranslateMotion
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedMap

/-!
# Regularity centred at a curve

An embedded curve of index one may be covered regularly by the zeros of a model centred elsewhere.
Then in its own model, if finitely many directions complete the derivative at its zero, every
vector of the kernel is the velocity of zeros that are, up to less than the time, translates of
the curve.  So the kernel is at most a line, seen by the speed of translation, and as the index is
one the derivative is onto.

## Main results

* `BorderedFloer.Strips.CurveModel.exists_translate_motion`: the motion of a kernel vector.
* `BorderedFloer.Strips.CurveModel.finrank_ker_le_one_of_motion`: the kernel.
* `BorderedFloer.Strips.CurveModel.surjective_and_finrank_ker_of_motion`: **regularity**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Asymptotics Function HeegaardFloer FloerAnalysis StripCover

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **The values over a point** of the tautological map of a deformed pair. -/
theorem DeformationData.mem_fibreValues_deform {X : Type} [TopologicalSpace X]
    [cs : ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] {v : X → ℂ} {ι κ : Type}
    [Fintype κ] (D : DeformationData v ι κ) {Pm Pp : Set X} (hPm : Pm.ncard = H.genus)
    {b : D.Parameter} (hb : let w := D.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp)
    {u : X → H.Surface} (hu : Continuous u)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u (D.deform b) w) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (a : H.Surface) :
    a ∈ SymmetricProductSpace.points (fibreValues H w ζ) ↔
      ∃ q, completion (D.deform b) Pm Pp q = ζ ∧ u q = a := by
  obtain ⟨-, -, G, hG, -, hval⟩ := D.exists_deformTuple hPm hb
  obtain ⟨w', hw', hval⟩ := hval u hu
  rw [hw.unique hw', fibreValues]
  have hz : -(Complex.I * ζ) ∈ closedBall (0 : ℂ) 1 := by simpa using hζ
  rw [diskExtension, dif_pos hz, hval ⟨_, hz⟩ ⟨ζ, mem_closedBall_zero_iff.2 hζ⟩
    (by rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]),
    SymmetricProductSpace.points_map, Multiset.mem_map]
  simp only [hG]

namespace CurveModel

open Linear

variable {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hp : 2 < p) (hp' : p ≠ ⊤)

include hp in
/-- Near a small family the map is continuous. -/
theorem eventually_continuous_curve {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc0 : 0 ≤ c) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hp' : p ≠ ⊤) :
    ∀ᶠ η in 𝓝 η₀, Continuous (M.curve η) ∧ ∀ q, ContinuousAt
      (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X => M.curve a.1 a.2) (η, q) := by
  obtain ⟨c', hc', hc'δ⟩ := exists_between hc
  filter_upwards [M.eventually_rep_le hv hbd hp hp' hc0 hc' hη₀] with η hη
  have h : ∀ q, ContinuousAt (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
      M.curve a.1 a.2) (η, q) := M.continuousAt_curve hv hbd hp hp' hδ hc'δ hη
  exact ⟨continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (x := q) (f := fun r => (η, r))
    (h q) (continuous_const.prodMk continuous_id).continuousAt, h⟩

variable {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hc : H.IsEmbeddedCurve Js x y ρs Pm Pp E u v)
  (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL' : M.cover.IsFrame L')
  {δ δ₁ : ℝ} (hδ : M.IsChangeRadius δ) (hδ₁ : 0 ≤ δ₁) (hlt : δ₁ < δ)
  {ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
  (hread : ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) a‖ ≤ δ₁)
  (hu : M.curve ξ.1 = u)
  (hdom : ((0 : M.data.Parameter), ξ) ∈
    M.structureDomain hv (M.isFrame hbd hv) (ContinuousLinearMap.id ℝ M.data.Parameter))
  (hzero : M.structureEquation hv (M.isFrame hbd hv) hL' hp'
    (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ) = 0)
  (hfred : ((M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
    (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ M.data.Parameter _)).IsFredholm)
  {m : ℕ} (Y : Fin m → DirectionOf H V)
  (hdir : ∀ l, ∃ (c : Fin m → ℝ)
    (a : M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p),
      M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ) a +
        ∑ i, c i • M.structureDirection hv (M.isFrame hbd hv) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) (Y i) ⟨_, hJ⟩ (0, ξ) = l)
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  (hw : IsTautological H Pm Pp u v w)
  -- the model of the piece
  {X' : Type} [TopologicalSpace X'] [cs' : ChartedSpace (EuclideanHalfSpace 2) X']
  [BorderedRiemannSurface X'] [CompactSpace X'] {P' : Type} [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {J' : P' → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀' : Set P'} {p₀' : P'}
  {u' : X' → H.Surface} {v' : X' → ℂ} {Pm' Pp' E' : Set X'} {ι' κ' : Type} [Fintype ι']
  [Fintype κ'] (M' : CurveModel H V J' U₀' p₀' u' v' Pm' Pp' E' ι' κ')
  (hv' : IsStripMap v' Pm' Pp')
  (hbd' : ∀ q ∈ (𝓡∂ 2).boundary X' \ (Pm' ∪ Pp' ∪ E'),
    ((v' q).re = 1 ∧ u' q ∈ H.alphaSet) ∨ ((v' q).re = 0 ∧ u' q ∈ H.betaSet))
  (hPm' : Pm'.ncard = H.genus) (hEb' : E' ⊆ (𝓡∂ 2).boundary X')
  {L'' : Fin M'.cover.size → Fin M'.cover.size → X' → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL'' : M'.cover.IsFrame L'') {δ' δ₁' : ℝ} (hδ' : M'.IsChangeRadius δ') (hδ₁' : 0 ≤ δ₁')
  (hlt' : δ₁' < δ')
  {z₀ : M'.data.Parameter × (M'.cover.system hv' (M'.isFrame hbd' hv')).sections p}
  (hread' : ∀ i a,
    ‖CR.rep (combine (M'.cover.reading hv' (M'.isFrame hbd' hv')) p z₀.2.1 i) a‖ ≤ δ₁')
  (hadapt' : ∀ᶠ b in 𝓝 z₀.1, let g := M'.data.deform b
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) X',
      BorderedRiemannSurface.IsAdapted C (cy := cs') g ∧ @IsStripMap X' _ C g Pm' Pp')
  (hdom' : z₀ ∈
    M'.structureDomain hv' (M'.isFrame hbd' hv') (ContinuousLinearMap.id ℝ M'.data.Parameter))
  (hzero' : M'.structureEquation hv' (M'.isFrame hbd' hv') hL'' hp'
    (ContinuousLinearMap.id ℝ M'.data.Parameter) ⟨_, hJ⟩ z₀ = 0)
  (hsurj' : Surjective (M'.structureDeriv hv' (M'.isFrame hbd' hv') hL'' hp'
    (ContinuousLinearMap.id ℝ M'.data.Parameter) ⟨_, hJ⟩ z₀))
  [FiniteDimensional ℝ (M'.structureDeriv hv' (M'.isFrame hbd' hv') hL'' hp'
    (ContinuousLinearMap.id ℝ M'.data.Parameter) ⟨_, hJ⟩ z₀).ker]
  (hw' : IsTautological H Pm' Pp' (M'.curve z₀.2.1) (M'.data.deform z₀.1) w)
  (hlift : ∀ ε > 0, ∀ᶠ a in 𝓝 ((⟨_, hJ⟩ : H.structuresSplitOver V),
      ((0 : M.data.Parameter), ξ)),
    M.structureEquation hv (M.isFrame hbd hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) a.1 a.2 = 0 →
      ∃ z, dist z z₀ < ε ∧ M'.structureEquation hv' (M'.isFrame hbd' hv') hL'' hp'
          (ContinuousLinearMap.id ℝ M'.data.Parameter) a.1 z = 0 ∧
        ∃ w'', IsTautological H Pm Pp (M.curve a.2.2.1) (M.data.deform a.2.1) w'' ∧
          IsTautological H Pm' Pp' (M'.curve z.2.1) (M'.data.deform z.1) w'')
  (horbit : ∀ ε > 0, ∀ᶠ z in 𝓝 z₀,
    M'.structureEquation hv' (M'.isFrame hbd' hv') hL'' hp'
        (ContinuousLinearMap.id ℝ M'.data.Parameter) ⟨_, hJ⟩ z = 0 →
      ∃ τ : ℝ, |τ| < ε ∧
        IsTautological H Pm' Pp' (M'.curve z.2.1) (M'.data.deform z.1) (translate τ w))

include hp hp' hc hJ hδ hδ₁ hlt hread hu hw hPm' hEb' hδ' hδ₁' hlt' hread' hadapt' in
/-- **The values of tracked zeros** are those of the translates up to less than the time. -/
theorem isLittleO_values_of_tracked {b : ℝ → M.data.Parameter}
    {η : ℝ → Fin M.cover.size → TR.StripSections 1 p} (hb : Tendsto b (𝓝 0) (𝓝 0))
    (hη : Tendsto η (𝓝 0) (𝓝 ξ.1))
    {b' b'' : ℝ → M'.data.Parameter} {η' η'' : ℝ → Fin M'.cover.size → TR.StripSections 1 p}
    (hb' : Tendsto b' (𝓝 0) (𝓝 z₀.1)) (hη' : Tendsto η' (𝓝 0) (𝓝 z₀.2.1))
    (hb'' : Tendsto b'' (𝓝 0) (𝓝 z₀.1)) (hη'' : Tendsto η'' (𝓝 0) (𝓝 z₀.2.1))
    (hrate : (fun s => (b' s, η' s) - (b'' s, η'' s)) =o[𝓝 0] fun s : ℝ => s)
    {τ : ℝ → ℝ} (hτ : Tendsto τ (𝓝 0) (𝓝 0))
    (hsame : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ w'', IsTautological H Pm Pp (M.curve (η s))
      (M.data.deform (b s)) w'' ∧
      IsTautological H Pm' Pp' (M'.curve (η' s)) (M'.data.deform (b' s)) w'')
    (hmoves : ∀ᶠ s in 𝓝 (0 : ℝ),
      IsTautological H Pm' Pp' (M'.curve (η'' s)) (M'.data.deform (b'' s)) (translate (τ s) w))
    {c : StripChart v} (hcP : Disjoint c.source (Pm ∪ Pp)) (hcv : EqOn c.toFun v c.source)
    {r : X} (hr : r ∈ c.source) (hrb : r ∉ (𝓡∂ 2).boundary X)
    {φ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (hφr : u r ∈ φ.source) :
    (fun s => φ (M.curve (η s) r) -
      φ (u (c.invFun (M.data.deform (b s) r + τ s * Complex.I)))) =o[𝓝 0] fun s : ℝ => s := by
  have hs := isSimpleCurve_of_isCurve hc
  have hPm : Pm.ncard = H.genus := by
    rw [← hc.asymptotic.1.1.ncard_image, hc.asymptotic.1.2, CurveProjection.ncard_generator]
  have hrP : r ∉ Pm ∪ Pp := disjoint_left.1 hcP hr
  have hcont := M.eventually_continuous_curve hv hbd hp hδ hδ₁ hlt hread hp'
  have hcont' := M'.eventually_continuous_curve hv' hbd' hp hδ' hδ₁' hlt' hread' hp'
  refine M'.isLittleO_values_of_translates hv' hbd' hp hp' hδ' hδ₁' hlt' hread' hJ hc hcP hcv hr
    hrb hφ hφr hτ (d := fun s => M.data.deform (b s) r) ?_
    (a := fun s => M.curve (η s) r) ?_ hadapt'.self_of_nhds hEb'
    (z := fun s => (b' s, η' s)) (z' := fun s => (b'' s, η'' s)) (hb'.prodMk_nhds hη') hrate ?_ ?_
  · obtain ⟨C₁, hC₁⟩ := M.data.exists_norm_deform_sub_le
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun s => ?_) (by simpa using hb.norm.const_mul C₁)
    simpa using hC₁ (b s) 0 r
  · have h1 : Tendsto (fun s => (η s, r)) (𝓝 0) (𝓝 (ξ.1, r)) :=
      hη.prodMk_nhds tendsto_const_nhds
    exact congrFun hu r ▸ ((hcont.self_of_nhds.2 r).tendsto.comp h1)
  · filter_upwards [hsame, hb'.eventually hadapt', hη'.eventually hcont',
      hb.eventually (M.data.eventually_exists_adapted hv), hη.eventually hcont]
      with s ⟨w'', hT, hT'⟩ had' hcy had hcz
    have hle : ‖completion (M.data.deform (b s)) Pm Pp r‖ ≤ 1 :=
      (M.data.exists_deformTuple (H := H) hPm had).1 r
    have hmem := (M.data.mem_fibreValues_deform hPm had hcz.1 hT hle
      (M.curve (η s) r)).2 ⟨r, rfl, rfl⟩
    rw [IsStripMap.completion_of_notMem hrP] at hmem hle
    exact (M'.data.mem_fibreValues_deform hPm' had' hcy.1 hT' hle _).1 hmem
  · filter_upwards [hmoves, hb''.eventually hadapt', hη''.eventually hcont']
      with s hT had' hcy q hq hre
    have hle := norm_toDisc_le hre
    have hmem := (M'.data.mem_fibreValues_deform hPm' had' hcy.1 hT hle
      (M'.curve (η'' s) q)).2 ⟨q, IsStripMap.completion_of_notMem hq, rfl⟩
    obtain ⟨o, ho, hou⟩ :=
      ((hs.translate (-τ s)).mem_fibreValues_iff (hw.translate (τ s)) hle _).1 hmem
    obtain ⟨hoP, hov⟩ :=
      (Set.ext_iff.1 ((hs.translate (-τ s)).isStripMap.completion_fibre hre) o).1 ho
    refine ⟨o, hoP, ?_, hou⟩
    rw [← hov]
    push_cast
    ring

-- unifying the spaces of sections of both models is slow
set_option maxHeartbeats 400000 in
include hp hc hδ hδ₁ hlt hread hu hdom hzero hfred hdir hw hPm' hEb' hδ' hδ₁' hlt' hread'
  hadapt' hdom' hzero' hsurj' hw' hlift horbit in
/-- **The motion of a kernel vector.**  It is the velocity of parameters and sections whose maps
are, up to less than the time, translates of the curve. -/
theorem exists_translate_motion {a : M.data.Parameter ×
      (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (ha : M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ) a = 0) :
    ∃ (b : ℝ → M.data.Parameter) (η : ℝ → Fin M.cover.size → TR.StripSections 1 p) (τ : ℝ → ℝ),
      b 0 = 0 ∧ η 0 = ξ.1 ∧ τ 0 = 0 ∧ ContinuousAt τ 0 ∧ HasDerivAt b a.1 0 ∧
      HasDerivAt η a.2.1 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, ∀ q ∈ (M.cover.chart i).source,
        M.curve (η s) q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η s) i q)) ∧
      ∀ c : StripChart v, Disjoint c.source (Pm ∪ Pp) → EqOn c.toFun v c.source →
        ∀ r ∈ c.source, r ∉ (𝓡∂ 2).boundary X →
          ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u r ∈ φ.source →
            (fun s => φ (M.curve (η s) r) -
              φ (u (c.invFun (M.data.deform (b s) r + τ s * Complex.I)))) =o[𝓝 0]
                fun s : ℝ => s := by
  obtain ⟨-, -, hfam0, hfamc, -⟩ := directionFamily_spec (⟨_, hJ⟩ : H.structuresSplitOver V) Y
  have := (M.cover.system hv (M.isFrame hbd hv)).completeSpace_sections hp hp'
  have := (M.cover.system hv hL').completeSpace_values (p := p) hp'
  have := (M'.cover.system hv' (M'.isFrame hbd' hv')).completeSpace_sections hp hp'
  have := (M'.cover.system hv' hL'').completeSpace_values (p := p) hp'
  have : CompleteSpace M.data.Parameter := FiniteDimensional.complete ℝ _
  have : CompleteSpace M'.data.Parameter := FiniteDimensional.complete ℝ _
  have := hfred.finite_ker
  have : FiniteDimensional ℝ (M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)).ker :=
    finiteDimensional_ker_of_comp_inr _
  obtain ⟨z, y, y', τ, hz0, hτ0, hzd, hyt, hy't, hτt, hrate, hsame, hmoves⟩ :=
    exists_tracked_zeros_of_directions
      (W := M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p)
      (L := (M.cover.system hv hL').values p)
      (W' := M'.data.Parameter × (M'.cover.system hv' (M'.isFrame hbd' hv')).sections p)
      (L' := (M'.cover.system hv' hL'').values p)
      (Φ := fun c => M.structureEquation hv (M.isFrame hbd hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) (directionFamily ⟨_, hJ⟩ Y c))
      (D := M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ))
      (B := fun i => M.structureDirection hv (M.isFrame hbd hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) (Y i) ⟨_, hJ⟩ (0, ξ))
      (M.exists_smooth_structureEquation (hv := hv) (hL := M.isFrame hbd hv) (hL' := hL')
        (hp' := hp') (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) hp ⟨_, hJ⟩ Y hdom)
      hdir (by rw [hfam0]; exact hzero) (v := a) ha
      (Ψ := fun c => M'.structureEquation hv' (M'.isFrame hbd' hv') hL'' hp'
        (ContinuousLinearMap.id ℝ M'.data.Parameter) (directionFamily ⟨_, hJ⟩ Y c))
      (D' := M'.structureDeriv hv' (M'.isFrame hbd' hv') hL'' hp'
        (ContinuousLinearMap.id ℝ M'.data.Parameter) ⟨_, hJ⟩ z₀)
      (B' := fun i => M'.structureDirection hv' (M'.isFrame hbd' hv') hL'' hp'
        (ContinuousLinearMap.id ℝ M'.data.Parameter) (Y i) ⟨_, hJ⟩ z₀)
      (M'.exists_smooth_structureEquation (hv := hv') (hL := M'.isFrame hbd' hv') (hL' := hL'')
        (hp' := hp') (ℓ := ContinuousLinearMap.id ℝ M'.data.Parameter) hp ⟨_, hJ⟩ Y hdom')
      hsurj' (by rw [hfam0]; exact hzero')
      (Same := fun z y => ∃ w'', IsTautological H Pm Pp (M.curve z.2.1) (M.data.deform z.1) w'' ∧
        IsTautological H Pm' Pp' (M'.curve y.2.1) (M'.data.deform y.1) w'')
      ⟨w, by rw [M.data.deform_zero]; exact hu.symm ▸ hw, hw'⟩
      (fun ε hε => by
        have h1 : Tendsto (fun b : EuclideanSpace ℝ (Fin m) ×
            (M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p) =>
              (directionFamily (⟨_, hJ⟩ : H.structuresSplitOver V) Y b.1, b.2))
            (𝓝 (0, 0, ξ)) (𝓝 (⟨_, hJ⟩, 0, ξ)) :=
          Tendsto.prodMk_nhds ((hfam0 ▸ hfamc.tendsto).comp (continuous_fst.tendsto _))
            (continuous_snd.tendsto _)
        exact h1.eventually (hlift ε hε))
      (Moves := fun y t =>
        IsTautological H Pm' Pp' (M'.curve y.2.1) (M'.data.deform y.1) (translate t w))
      (by rw [Orbits.translate_zero]; exact hw')
      (fun ε hε => by rw [hfam0]; exact horbit ε hε)
  let π := ((M.cover.system hv (M.isFrame hbd hv)).sections p).subtypeL.comp
    (ContinuousLinearMap.snd ℝ M.data.Parameter
      ((M.cover.system hv (M.isFrame hbd hv)).sections p))
  let π₁ := ContinuousLinearMap.fst ℝ M.data.Parameter
    ((M.cover.system hv (M.isFrame hbd hv)).sections p)
  have hbd₁ : HasDerivAt (fun s => (z s).1) a.1 0 := π₁.hasFDerivAt.comp_hasDerivAt 0 hzd
  have hηd : HasDerivAt (fun s => (z s).2.1) a.2.1 0 := π.hasFDerivAt.comp_hasDerivAt 0 hzd
  have hb0 : (z 0).1 = 0 := by rw [hz0]
  have hbt : Tendsto (fun s => (z s).1) (𝓝 0) (𝓝 0) :=
    Eq.subst (motive := fun x => Tendsto (fun s => (z s).1) (𝓝 0) (𝓝 x)) hb0
      hbd₁.continuousAt.tendsto
  have hη0 : (z 0).2.1 = ξ.1 := by rw [hz0]
  have hηt : Tendsto (fun s => (z s).2.1) (𝓝 0) (𝓝 ξ.1) := hη0 ▸ hηd.continuousAt.tendsto
  have hc1 := (continuous_fst (X := M'.data.Parameter)
    (Y := (M'.cover.system hv' (M'.isFrame hbd' hv')).sections p)).tendsto z₀
  have hc2 := (continuous_subtype_val.comp (continuous_snd (X := M'.data.Parameter)
    (Y := (M'.cover.system hv' (M'.isFrame hbd' hv')).sections p))).tendsto z₀
  refine ⟨fun s => (z s).1, fun s => (z s).2.1, τ, hb0, hη0, hτ0,
    show Tendsto τ (𝓝 0) (𝓝 (τ 0)) from hτ0.symm ▸ hτt, hbd₁, hηd,
    (hηt.eventually (M.eventually_curve_eq hv hbd hp hp' hδ hδ₁ hlt hread)).mono
      fun s h i q hq => (h i q hq).1, fun c hcP hcv r hr hrb φ hφ hφr => ?_⟩
  refine M.isLittleO_values_of_tracked hv hbd hp hp' hc hJ hδ hδ₁ hlt hread hu hw M' hv' hbd'
    hPm' hEb' hδ' hδ₁' hlt' hread' hadapt' hbt hηt
    (hc1.comp hyt) (hc2.comp hyt) (hc1.comp hy't) (hc2.comp hy't) ?_ hτt hsame hmoves hcP hcv hr
    hrb hφ hφr
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)) hrate
  simp [Prod.norm_def]

-- unifying the structures of the space of sections is slow
set_option maxHeartbeats 800000 in
include hp hc hu in
/-- **The kernel is at most a line.**  If every vector of the kernel is the velocity of maps that
are translates of the curve up to less than the time, translation moves some point inside and the
curve is immersed at the branch points, the vector is determined by the speed of translation. -/
theorem finrank_ker_le_one_of_motion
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
      fderiv ℝ (fun ζ => ψ (u (c.invFun ζ))) (v r) Complex.I ≠ 0) :
    Module.finrank ℝ (M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)).ker ≤ 1 := by
  have hs := isSimpleCurve_of_isCurve hc
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let D := M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
    (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)
  refine (M.exists_psi_ne_zero (disjoint_left.1 hcP hr)).elim fun i hi => ?_
  have hri := hi.1
  have hψ : M.cover.readingChart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    (M.cover.readingChart i).mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2
  have hψr : u r ∈ (M.cover.readingChart i).source :=
    M.cover.mapsTo_readingChart i (M.cover.mem_nbhd hri)
  let L : ℂ →L[ℝ] ℂ := fderiv ℝ (fun ζ => M.cover.readingChart i (u (c.invFun ζ))) (v r)
  have hLI : L Complex.I ≠ 0 := hI _ hψ hψr
  -- the velocity in the reading is linear
  have hre : ((M.cover.chart i).toFun r).re ∈ Ioo (0 : ℝ) 1 :=
    not_not.1 fun h' => hrb (((M.cover.chart i).mem_boundary_iff r hri).2 h')
  let x₀ := Complex.equivRealProdCLM ((M.cover.chart i).toFun r)
  have hcp : chartPoint (M.cover.chart i) x₀ = r := M.chartPoint_coord hri
  have hx₀ : x₀ ∈ M.offEast i := by
    refine ⟨⟨?_, (M.coord_mem hri).2⟩, ?_⟩
    · rw [mem_interior_iff_mem_nhds]
      exact mem_of_superset (((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
        continuous_fst).mem_nhds hre) fun a ha => ⟨Ioo_subset_Icc_self ha, mem_univ _⟩
    · show chartPoint (M.cover.chart i) x₀ ∉ E
      rw [hcp]
      exact fun hE => hrb (hc.punctures.2.1 (.inr hE))
  refine (M.cover.exists_patchEval (M.cover.frameChange M.centre) hp hp' hri).elim fun T hT => ?_
  let g := scalarEquiv.toContinuousLinearMap.comp
    ((fderiv ℝ (M.fibre i x₀) (M.cover.patch (M.cover.frameChange M.centre) ξ.1 i r)).comp
      (T.comp (((M.cover.system hv (M.isFrame hbd hv)).sections p).subtypeL.comp
        (ContinuousLinearMap.snd ℝ M.data.Parameter
          ((M.cover.system hv (M.isFrame hbd hv)).sections p)))))
  let D₁ := M.data.deform
  -- the velocity of the deformed projection is linear in the parameters
  let d : M.data.Parameter →ₗ[ℝ] ℂ :=
    { toFun := fun b => L (D₁ b r - v r)
      map_add' := fun b b' => by
        have h := deform_smul_add M.data r b b' 1
        simp only [one_smul] at h
        show L (M.data.deform _ r - v r) = _
        rw [h, map_add]
      map_smul' := fun t b => by
        have h := deform_smul_add M.data r b 0 t
        simp only [add_zero, M.data.deform_zero, sub_self] at h
        show L (M.data.deform _ r - v r) = _
        rw [h, map_smul]
        rfl }
  -- every kernel vector has a speed, linearly, and speed zero only at rest
  have hspeed : ∀ a, D a = 0 → ∃ θ : ℝ, (θ = 0 → a = 0) ∧
      g.toLinearMap a = d.comp (LinearMap.fst ℝ M.data.Parameter _) a + θ • L Complex.I := by
    intro a ha
    obtain ⟨b, η, τ, hb0, hη0, hτ0, hτ, hbd', hη, hcurve, hmove⟩ := hmotion a ha
    have hsm : ∀ i, ∀ q ∈ (M.cover.chart i).source,
        ‖M.cover.patch (M.cover.frameChange M.centre) (η 0) i q‖ < M.radius := by
      rw [hη0]
      exact hpatch
    obtain ⟨θ, hθ, hrest⟩ := M.exists_speed hp hp' hη hcurve hsm hJ hs hbd' hb0
      (by rw [hη0]; exact hu) hτ0 hmove hlevel hsep himm hτ hcP hcv hr hrb hri hLI
    refine ⟨θ, fun h0 => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hrest h0
      exact Prod.ext h1 (M.cover.section_eq_zero_of_patch hv (M.isFrame hbd hv) hp hp' h2)
    · have hd := M.hasDerivAt_curve hp hp' hη hcurve hsm hx₀
      simp only [hcp, hη0] at hd
      have hg : g a = scalarEquiv (fderiv ℝ (M.fibre i x₀)
          (M.cover.patch (M.cover.frameChange M.centre) ξ.1 i r)
            (M.cover.patch (M.cover.frameChange M.centre) a.2.1 i r)) := by
        simp [g, hT]
      show g a = L (M.data.deform a.1 r - v r) + θ • L Complex.I
      rw [hg, velocity_eq M.data hJ hs hbd' hb0 hτ0 hmove hcP hcv hr hrb hψ hψr hd hθ, map_add,
        ← Complex.real_smul, map_smul]
  exact finrank_ker_le_one_of_speeds hLI hspeed

-- unifying the structures of the space of sections is slow
set_option maxHeartbeats 400000 in
include hp hc hu hfred hdir in
/-- **Regularity centred at the curve.**  If every vector of the kernel is the velocity of maps
that are translates of the curve up to less than the time, translation moves some point inside,
the curve is immersed at the branch points and the index is one, the derivative is onto and its
kernel is a line. -/
theorem surjective_and_finrank_ker_of_motion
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
    (hindex : (((M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ M.data.Parameter _)).toLinearMap.index : ℤ) +
      Module.finrank ℝ M.data.Parameter = 1)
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
      fderiv ℝ (fun ζ => ψ (u (c.invFun ζ))) (v r) Complex.I ≠ 0) :
    Surjective (M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)) ∧
      Module.finrank ℝ (M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)).ker = 1 := by
  have hle := M.finrank_ker_le_one_of_motion hv hbd hp hp' hc hJ hL' hu hmotion hlevel hsep hpatch
    himm hcP hcv hr hrb hI
  have hsurj := surjective_of_finrank_ker_le hfred hdir
    (le_of_le_of_eq (by exact_mod_cast hle) hindex.symm)
  refine ⟨hsurj, ?_⟩
  have h5 := (finrank_ker_of_surjective _ hsurj hfred).2
  exact_mod_cast h5.trans hindex

end CurveModel

end BorderedFloer.Strips
