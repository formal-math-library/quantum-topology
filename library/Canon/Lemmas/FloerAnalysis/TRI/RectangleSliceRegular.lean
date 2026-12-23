/-
Rectangles that are regular at their own height are regular with a free height for every family
with the same values at that height.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEquationDerivative
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting

/-!
# Rectangles regular at a fixed height

A rectangle is regular at its height when at one of its sections the linearisation at that height
is onto.  This sees only the values of the family at that height, and it gives regularity with a
free height.  So a family that is changed only in an interval of heights keeps regular all
rectangles of the given family that are regular at their heights outside it, the two ends of the
interval included.  So it does with rectangles regular with a free height: on the side away from
the interval the two equations agree, so their derivatives agree at its ends as well.

## Main definitions

* `FloerAnalysis.IsSliceRegularRectangle`: regularity at a fixed height.

## Main results

* `FloerAnalysis.IsSliceRegularRectangle.congr`: it depends only on the values at the height.
* `FloerAnalysis.IsSliceRegularRectangle.isRegularRectangle`: it gives regularity.
* `FloerAnalysis.IsRegularRectangle.congr_heights`: regularity is that of the families on one
  side of the height.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- A bound on the values of a section on the strip is one on the whole plane. -/
theorem exists_norm_rep_le {d : ℕ} {h ρ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hC : IsSpaced ({0, h} : Finset ℝ)} {ξ : Punctured.PuncturedSections d hC p}
    (hξ : ∃ r < ρ, ∀ q ∈ rectangleStrip h, ‖Punctured.rep ξ q‖ ≤ r) :
    ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r := by
  obtain ⟨r, hr, hle⟩ := hξ
  have hmem : ((1 / 2 : ℝ), (0 : ℝ)) ∈ rectangleStrip h :=
    ⟨⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, fun h => by simp [Prod.ext_iff] at h⟩
  refine ⟨r, hr, fun q => ?_⟩
  by_cases hq : q ∈ rectangleStrip h
  · exact hle q hq
  · rw [Punctured.rep_of_notMem ξ (rectangleStrip_eq h ▸ hq), norm_zero]
    exact (norm_nonneg _).trans (hle _ hmem)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b c e : Fin d → Circle → S)

/-- The rectangle `q` is regular for the family `J` at its height: at one of its sections in a
chart family of that height the linearisation in the section is onto. -/
def IsSliceRegularRectangle (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : RectangleFields S d)
    (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Prop :=
  ∃ (x y z v : SymmetricProductSpace S d)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ)
    (hC : IsSpaced ({0, q.1} : Finset ℝ)) (ξ : Punctured.PuncturedSections d hC p),
    IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) q.1 x y z v Φ Ψ V₀ W₀ ρ R ∧
    IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v q.1 q.2 ∧
    IsRectangleSection q.1 Φ ρ (Punctured.rep ξ) q.2 ∧
    Punctured.puncturedMap (triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (q.1, w))
        (triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (q.1, w)) (0, ξ) = 0 ∧
    Function.Surjective ((fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (q.1, w))
        (triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (q.1, w))) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
        (Punctured.PuncturedSections d hC p)))

variable {a b c e} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J J' : RectangleFields S d}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **Regularity at a height sees only the family at that height.** -/
theorem IsSliceRegularRectangle.congr (hq : IsSliceRegularRectangle a b c e p J q)
    (hJ : ∀ w, J' (q.1, w) = J (q.1, w)) : IsSliceRegularRectangle a b c e p J' q := by
  obtain ⟨x, y, z, v, Φ, Ψ, V₀, W₀, ρ, R, hC, ξ, hch, hu, hξ, heq, hsurj⟩ := hq
  have he : (fun w => J' (q.1, w)) = fun w => J (q.1, w) := funext hJ
  have hk : (fun (_ : EuclideanSpace ℝ (Fin 0)) w => J' (q.1, w)) =
      fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (q.1, w) := funext fun _ => he
  refine ⟨x, y, z, v, Φ, Ψ, V₀, W₀, ρ, R, hC, ξ, hch, ?_, hξ, ?_, ?_⟩
  · rw [IsSmoothRectangle, he]
    exact hu
  · rw [hk]
    exact heq
  · rw [hk]
    exact hsurj

variable {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ}

/-- **Regularity at a fixed height gives regularity with a free height**, for any family with the
same values at that height. -/
theorem IsSliceRegularRectangle.isRegularRectangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ' : IsMovedRectangleFamily V g P σ J') (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hfred : HasRectangleFredholmIndex a b c e V g P σ p) (hh : 1 / 5 ≤ q.1)
    (hJJ : ∀ w, J' (q.1, w) = J (q.1, w)) (hq : IsSliceRegularRectangle a b c e p J q) :
    IsRegularRectangle a b c e p J' q := by
  obtain ⟨x, y, z, v, Φ, Ψ, V₀, W₀, ρ, R, hC, ξ, hch, hu, hξ, heq, hsurj⟩ := hq.congr hJJ
  obtain ⟨R', hco⟩ := hcoef x y z v q.1 hh Φ Ψ V₀ W₀ ρ R hch
    (univ : Set (EuclideanSpace ℝ (Fin 0))) (fun _ => J') isOpen_univ
    (hJ'.isSmoothRectangleFamilies 0)
  have hr : 0 < bandRadius q.1 := bandRadius_pos (by linarith)
  obtain ⟨hF, hind⟩ := hfred J' hJ' x y z v q.1 hC q.2 hh hu Φ Ψ V₀ W₀ ρ R hch ξ hξ
  have hz : (((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)), ξ) ∈
      Punctured.puncturedDomain (p := p) (univ ×ˢ Ioo (-bandRadius q.1) (bandRadius q.1)) ρ :=
    ⟨mk_mem_prod (mem_univ _)
      (show (0 : ℝ) ∈ Ioo (-bandRadius q.1) (bandRadius q.1) from ⟨neg_lt_zero.2 hr, hr⟩),
      exists_norm_rep_le hξ.1⟩
  have hcd := contDiffAt_rectangleEquation (P := EuclideanSpace ℝ (Fin 0)) hp hp' hco hz
  have hd := hcd.differentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  have hfix := fderiv_rectangleEquation_section (J := fun _ : EuclideanSpace ℝ (Fin 0) => J') hd
  have hsurj' : Function.Surjective (fderiv ℝ (Punctured.puncturedMap
      (triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J' (q.1, w))
      (triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J' (q.1, w))) (0, ξ)) := fun η =>
    let ⟨η', hη'⟩ := hsurj η
    ⟨_, hη'⟩
  refine ⟨x, y, z, v, q.1, 0, Φ, Ψ, V₀, W₀, ρ, R, hC, ξ, hu, hch, (add_zero _).symm, hh,
    by rwa [abs_zero], isBandSection_zero.2 hξ, (rectangleEquation_zero q.1 Φ _ 0 ξ).trans heq,
    surjective_fderiv_rectangleEquation hd hsurj', hfix.symm ▸ hF, fun h₁ h₂ μ hμ => ?_⟩
  rw [hfix]
  exact hind h₁ h₂ μ hμ

/-- The equation sees only the family at the height it is at. -/
theorem rectangleEquation_congr {h : ℝ} {hC : IsSpaced ({0, h} : Finset ℝ)}
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d) {Q : Type*}
    {F F' : Q → RectangleFields S d} (z : (Q × ℝ) × Punctured.PuncturedSections d hC p)
    (hF : ∀ w, F' z.1.1 (h + z.1.2, w) = F z.1.1 (h + z.1.2, w)) :
    rectangleEquation h Φ F' z = rectangleEquation h Φ F z := by
  classical
  have hj : (fun x => TR.jetExpr (rectangleLead h Φ F')
      (Punctured.scaledZero ({0, h} : Finset ℝ) (rectangleZero h Φ F')) x
        (z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure ({0, h} : Finset ℝ))) x)) =
      fun x => TR.jetExpr (rectangleLead h Φ F) (Punctured.scaledZero ({0, h} : Finset ℝ) (rectangleZero h Φ F)) x
        (z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure ({0, h} : Finset ℝ))) x) := funext fun x => by
    simp only [TR.jetExpr, Punctured.scaledZero, rectangleLead, rectangleZero, rectanglePoint, hF]
  have key : ∀ {G G' : ℝ × ℝ → Fin d → ℂ}, G = G' →
      (if hG : MemLp G p (puncturedMeasure ({0, h} : Finset ℝ)) then hG.toLp G else 0) =
        if hG : MemLp G' p (puncturedMeasure ({0, h} : Finset ℝ)) then hG.toLp G' else 0 := by
    rintro _ _ rfl
    rfl
  simp only [rectangleEquation, Punctured.puncturedMap]
  exact congrArg (· + _) (key hj)

/-- Maps that are differentiable at a point and agree on a half space through it have the same
derivative there. -/
theorem fderiv_eq_of_eqOn_halfSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : E → F} {x : E} (ℓ : E →L[ℝ] ℝ)
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' x)
    (he : EqOn f f' {y | ℓ x ≤ ℓ y}) : fderiv ℝ f x = fderiv ℝ f' x := by
  have key : ∀ v, 0 ≤ ℓ v → fderiv ℝ f x v = fderiv ℝ f' x v := fun v hv => by
    have hline : HasDerivWithinAt (fun t : ℝ => x + t • v) v (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).hasDerivWithinAt
    have hmem : ∀ t ∈ Ici (0 : ℝ), f' (x + t • v) = f (x + t • v) := fun t ht =>
      (he (by simpa using mul_nonneg ht hv)).symm
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      (hf.hasFDerivAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hline (by simp))
      ((hf'.hasFDerivAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hline (by simp)).congr
        (fun t ht => (hmem t ht).symm) (hmem 0 (mem_Ici.2 le_rfl)).symm)
  refine ContinuousLinearMap.ext fun v => ?_
  rcases le_total 0 (ℓ v) with hv | hv
  · exact key v hv
  · have := key (-v) (by simpa using hv)
    simpa using this

/-- **Regularity with a free height sees the family on one side of the height only**: it passes
to every family with the same values at the heights on the side `s = 1` or `s = -1`. -/
theorem IsRegularRectangle.congr_heights (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsMovedRectangleFamily V g P σ J) (hJ' : IsMovedRectangleFamily V g P σ J')
    (hcoef : HasRectangleCoefficients a b c e V g P σ) {s : ℝ}
    (hJJ : ∀ t, 0 ≤ s * (t - q.1) → ∀ w, J' (t, w) = J (t, w))
    (hq : IsRegularRectangle a b c e p J q) : IsRegularRectangle a b c e p J' q := by
  obtain ⟨x, y, z, v, h, δ, Φ, Ψ, V₀, W₀, ρ, R, hC, ξ, hu, hch, hqh, hh, hδ, hξ, heq, hsurj, hF,
    hind⟩ := hq
  have hh0 : ∀ w, J' (q.1, w) = J (q.1, w) := hJJ q.1 (by simp)
  have hu' : IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) J' x y z v q.1 q.2 := by
    rw [IsSmoothRectangle, show (fun w => J' (q.1, w)) = fun w => J (q.1, w) from funext hh0]
    exact hu
  have hz : (((0 : EuclideanSpace ℝ (Fin 0)), δ), ξ) ∈
      Punctured.puncturedDomain (p := p) (univ ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ :=
    ⟨mk_mem_prod (mem_univ _) (show δ ∈ Ioo (-bandRadius h) (bandRadius h) from abs_lt.1 hδ), exists_norm_rep_le hξ.1⟩
  have hdiff : ∀ {K : RectangleFields S d}, IsMovedRectangleFamily V g P σ K → DifferentiableAt ℝ
      (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) ((0, δ), ξ) := fun {K} hK => by
    obtain ⟨R', hco⟩ := hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hch
      (univ : Set (EuclideanSpace ℝ (Fin 0))) (fun _ => K) isOpen_univ
      (hK.isSmoothRectangleFamilies 0)
    exact (contDiffAt_rectangleEquation (P := EuclideanSpace ℝ (Fin 0)) hp hp' hco hz
      ).differentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  set ℓ : (EuclideanSpace ℝ (Fin 0) × ℝ) × Punctured.PuncturedSections d hC p →L[ℝ] ℝ :=
    s • ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) ℝ).comp
      (ContinuousLinearMap.fst ℝ _ (Punctured.PuncturedSections d hC p)))
  have hfd := fderiv_eq_of_eqOn_halfSpace ℓ (hdiff hJ') (hdiff hJ) fun w hw =>
    rectangleEquation_congr Φ w (hJJ (h + w.1.2) (by
      simp only [ℓ, mem_ofPred_eq, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at hw
      rw [hqh]
      linarith [mul_sub s (h + w.1.2) (h + δ), mul_add s h w.1.2, mul_add s h δ]))
  refine ⟨x, y, z, v, h, δ, Φ, Ψ, V₀, W₀, ρ, R, hC, ξ, hu', hch, hqh, hh, hδ, hξ, ?_, ?_⟩
  · exact (rectangleEquation_congr (F := fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (F' := fun _ : EuclideanSpace ℝ (Fin 0) => J') Φ ((0, δ), ξ)
      (hJJ (h + δ) (by simp [hqh]))).trans heq
  · rw [hfd]
    exact ⟨hsurj, hF, hind⟩

end FloerAnalysis
