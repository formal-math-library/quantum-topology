/-
The family of zeros through a collision.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsZeros
import Canon.Lemmas.BorderedFloer.Strips.East.Families

/-!
# The zeros through a collision are a graph over the offset

Where the derivative of the equation of the merged curve and the height component of the level
together are bijective, the zeros of the equations with the offsets `(0, d)` near the curve that
keep that component zero are one continuous family over the small offsets `d` of both signs.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.exists_splitFamily`: the family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.LevelSplit

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
  [CompactSpace X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A map with a smooth zero slice and bijective derivative there has an invertible partial
derivative. -/
private theorem isInvertible_of_slice {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {Ψ : ℝ × W → L} {F : W → L} {D : W →L[ℝ] L} {w : W} (hΨ : ContDiffAt ℝ 1 Ψ (0, w))
    (hF : ∀ e, Ψ (0, e) = F e) (hFD : HasFDerivAt F D w) (hD : Function.Bijective D) :
    (fderiv ℝ Ψ (0, w) ∘L .inr ℝ ℝ W).IsInvertible := by
  have h := (hΨ.differentiableAt one_ne_zero).hasFDerivAt.comp w (hasFDerivAt_prodMk_right 0 w)
  rw [(h.congr_of_eventuallyEq (.of_forall fun e => (hF e).symm)).unique hFD]
  exact ⟨.ofBijective D (LinearMap.ker_eq_bot.2 hD.1) (LinearMap.range_eq_top.2 hD.2), rfl⟩

/-- Zeros of a map that are cut out by a functional are a graph over the first variable where the
slice of the map and the functional together have bijective derivative. -/
private theorem exists_graph_of_slice {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {Φ : ℝ × W → L} {ℓ : W →L[ℝ] ℝ} {D : W →L[ℝ] L} {F : W → L} {w : W} {Pred : ℝ → W → Prop}
    (hΦ : ContDiffAt ℝ 1 Φ (0, w)) (hF : ∀ e, Φ (0, e) = F e) (hFD : HasFDerivAt F D w)
    (h0 : F w = 0) (hℓ : ℓ w = 0) (hbij : Function.Bijective (D.prod ℓ))
    (hiff : ∀ᶠ a in 𝓝 ((0 : ℝ), w), Φ a = 0 ↔ Pred a.1 a.2) :
    ∃ g : ℝ → W, g 0 = w ∧ ∃ ρ > (0 : ℝ), ∃ R > (0 : ℝ), ContinuousOn g (ball 0 R) ∧
      ∀ d ∈ ball (0 : ℝ) R, ℓ (g d) = 0 ∧ Pred d (g d) ∧
        ∀ e ∈ ball w ρ, ℓ e = 0 → Pred d e → e = g d := by
  obtain ⟨g, hg0, -, ρ, hρ, R, hR, hgc, hgu⟩ := exists_family
    (hΦ.prodMk ((ℓ.contDiff.comp contDiff_snd).contDiffAt))
    (Prod.ext ((hF w).trans h0) hℓ)
    (isInvertible_of_slice (hΦ.prodMk ((ℓ.contDiff.comp contDiff_snd).contDiffAt))
      (F := fun e => (F e, ℓ e)) (fun e => Prod.ext (hF e) rfl) (hFD.prodMk ℓ.hasFDerivAt) hbij)
  obtain ⟨σ, hσ, hiff⟩ := Metric.eventually_nhds_iff_ball.1 hiff
  have hgc0 : Tendsto g (𝓝 0) (𝓝 w) := hg0 ▸ (hgc.continuousAt (ball_mem_nhds _ hR)).tendsto
  obtain ⟨R', hR', hgσ⟩ := Metric.eventually_nhds_iff_ball.1
    (hgc0.eventually (ball_mem_nhds _ (lt_min hρ hσ)))
  refine ⟨g, hg0, min ρ σ, lt_min hρ hσ, min (min R R') σ, lt_min (lt_min hR hR') hσ,
    hgc.mono (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))), fun d hd => ?_⟩
  have hdR := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hd
  have hgd := hgσ d (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hd)
  have hmem : ∀ e ∈ ball w (min ρ σ), (d, e) ∈ ball ((0 : ℝ), w) σ := fun e he => by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_right _ _) hd, ball_subset_ball (min_le_right _ _) he⟩
  obtain ⟨hgρ, huniq⟩ := hgu d hdR
  have hz := Prod.ext_iff.1 ((huniq _ hgρ).2 rfl)
  refine ⟨hz.2, (hiff _ (hmem _ hgd)).1 hz.1, fun e he hec hes => ?_⟩
  exact (huniq e (ball_subset_ball (min_le_left _ _) he)).1
    (Prod.ext ((hiff _ (hmem e he)).2 hes) hec)

variable (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- The height component of a parameter and a section. -/
def levelComponent (c₀ : κ) :
    M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) c₀).comp
    (ContinuousLinearMap.snd ℝ _ (κ → ℝ))).comp (ContinuousLinearMap.fst ℝ M.data.Parameter _)

/-- Its value. -/
theorem levelComponent_apply (c₀ : κ)
    (e : M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p) :
    levelComponent hv hbd c₀ e = e.1.2 c₀ := rfl

/-- **The family of zeros.** -/
theorem exists_splitFamily (hp : 2 < p) (hp' : p ≠ ⊤) {r c : ℝ} (hr : M.IsChangeRadius r)
    (hc : c < r) (c₀ : κ) {ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hξ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) x‖ ≤ c)
    {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    (Js : H.structuresSplitOver V) (hJs : J p₀ = Js.1)
    (hdom : ((0 : M.data.Parameter), ξ) ∈ M.structureDomain (p := p) hv (M.isFrame hbd hv)
      (ContinuousLinearMap.id ℝ M.data.Parameter))
    (hzero : M.structureEquation hv (M.isFrame hbd hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK) hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) Js (0, ξ) = 0)
    (hbij : Function.Bijective ((M.structureDeriv hv (M.isFrame hbd hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK) hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) Js (0, ξ)).prod
        (levelComponent hv hbd c₀))) :
    ∃ g : ℝ → M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p,
      g 0 = (0, ξ) ∧ ∃ ρ > (0 : ℝ), ∃ R > (0 : ℝ), ContinuousOn g (ball 0 R) ∧
        ∀ d ∈ ball (0 : ℝ) R, (g d).1.2 c₀ = 0 ∧
          S.SolvesEquations hv hbd ![0, d] ((p₀, (g d).1), (g d).2.1) ∧
          ∀ e ∈ ball ((0 : M.data.Parameter), ξ) ρ, e.1.2 c₀ = 0 →
            S.SolvesEquations hv hbd ![0, d] ((p₀, e.1), e.2.1) → e = g d := by
  classical
  have hL := M.isFrame hbd hv
  have hL' := SourceCover.isFrame_valueFrame hv hL hK
  let iG : NormedAddCommGroup ((M.cover.system hv hL).sections p) := inferInstance
  let iS : NormedSpace ℝ ((M.cover.system hv hL).sections p) := inferInstance
  have := (M.cover.system hv hL).completeSpace_sections hp hp'
  have := (M.cover.system hv hL').completeSpace_values (p := p) hp'
  have : CompleteSpace M.data.Parameter := FiniteDimensional.complete ℝ _
  exact exists_graph_of_slice (Φ := S.splitEquation hv hL hL' hp' Js)
    (ℓ := levelComponent hv hbd c₀)
    (Pred := fun d e => S.SolvesEquations hv hbd ![0, d] ((p₀, e.1), e.2.1))
    (S.contDiffAt_splitEquation hv hL hL' hp' hp Js hdom)
    (S.splitEquation_zero hv hL hL' hp' Js) (M.hasFDerivAt_structureEquation hp Js hdom) hzero
    (by simp [levelComponent_apply]) hbij
    (S.eventually_splitEquation_eq_zero_iff hv hbd hp hp' hr hc hξ hK hKeq Js hJs)

end BorderedFloer.Strips.East.LevelSplit
