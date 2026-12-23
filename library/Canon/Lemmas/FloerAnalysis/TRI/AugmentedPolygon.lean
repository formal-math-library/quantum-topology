/-
Finitely many directions make the parametrised equation of a polygon onto.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleAugmentation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartDerivative

/-!
# The parametrised equation at a polygon

Let a section of a chart family over a strip with finitely many punctures give a non-constant
solution `f` of a family over the disc, and let the linearised equation be Fredholm.  Given a
non-empty open set of the disc on which the values of `f` are off a closed set, finitely many
pairs of a cut off function supported there and a field zero on the closed set complete the range;
so for every family of families whose derivative contains these directions the derivative of the
equation in the parameters and the section is onto.  No structure at the punctures is used, so this
serves triangles and rectangles of a fixed height.

## Main results

* `FloerAnalysis.exists_polygon_directions_span`: the directions.
* `FloerAnalysis.surjective_fderiv_polygonFamily`: families containing them have an onto
  derivative.
-/

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer
open HeegaardFloer.PathCoefficients (coefficients)
open FloerAnalysis.GLUB (fibreDeriv)

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ}
  {hC : IsSpaced C} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ : ℝ}
  {ξ : Punctured.PuncturedSections d hC p} {f : ℂ → X} {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **Directions at a polygon.**  Finitely many pairs of a cut off function supported in `O` and a
field zero on `Cs` complete the range of the linearised equation at a non-constant solution. -/
theorem exists_polygon_directions_span [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1 ×ˢ univ))
    (hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (x : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      J z x (J z x w) = -w)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f z Complex.I =
      J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f z (1 : ℂ)))
    (hne : ∃ z ∈ ball (0 : ℂ) 1, ∃ z' ∈ ball (0 : ℂ) 1, f z ≠ f z')
    {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty) (hOb : O ⊆ ball 0 1) {Cs : Set X}
    (hCs : IsClosed Cs) (hOC : ∀ z ∈ O, f z ∉ Cs)
    (hΦ : ∀ q ∈ openStrip, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ
      (q, Punctured.rep ξ q))
    (hΦf : ∀ q ∈ openStrip, (fibreDeriv Φ (q, Punctured.rep ξ q)).IsInvertible)
    (hu : ∀ q ∈ openStrip, Φ (q, Punctured.rep ξ q) = cornerForm 1 f q)
    (hξ : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip)
    (hr : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) {R : ℝ}
    (hab : Punctured.IsPuncturedCoeff C (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R
      (triangleLead Φ fun _ => J) (triangleZero Φ fun _ => J))
    (hfred : ((fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
        (Punctured.PuncturedSections d hC p))).IsFredholm) :
    ∃ (n : ℕ) (ψ : Fin n → ℂ → ℝ) (Y : Fin n → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X),
      (∀ i x₁, ContDiffOn ℝ ∞ (coefficients (Y i) x₁)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target)) ∧
      (∀ i, ∀ x ∈ Cs, Y i 0 x = 0) ∧ (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
      (∀ i z, ψ i z ∈ Icc (0 : ℝ) 1) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ O) ∧
      ∃ hm : ∀ i, MemLp (fun q => Punctured.scale C q • chartPerturbation Φ
          (fun _ => J (trianglePoint q)) (fun _ x => ψ i (trianglePoint q) • Y i 0 x)
          (cornerForm 1 f) (Punctured.rep ξ) q) p (puncturedMeasure C),
        ∀ η, ∃ ξ', ∃ c : Fin n → ℝ, fderiv ℝ (Punctured.puncturedMap
            (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (0, ξ) (0, ξ') +
          ∑ i, c i • (hm i).toLp _ = η := by
  set P₀ := EuclideanSpace ℝ (Fin 0)
  obtain ⟨r, hrρ, hb⟩ := hr
  have hρ : ∀ q ∈ openStrip, Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hrρ)
  have hdom : ((0 : P₀), ξ) ∈
      Punctured.puncturedDomain (d := d) (p := p) (univ : Set P₀) ρ :=
    ⟨mem_univ _, r, hrρ, hb⟩
  obtain ⟨B, hB, hker⟩ := Punctured.exists_testOperator hp' hab (mem_univ _) hξ hρ
    fun w => Punctured.fderiv_puncturedMap_ae hp hp' hab hdom w
  have hlead : ContDiffOn ℝ 1
      (fun q => triangleLead Φ (fun _ : P₀ => J) q (0, Punctured.rep ξ q)) openStrip :=
    (hab.contDiffOn_lead.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk hξ))
      fun q hq => ⟨Punctured.openStrip_subset_puncturedStrip hq, mem_univ _, hρ q hq⟩).of_le
        (by simp)
  obtain ⟨n, ψ, Y, hYs, hY0, hψs, hψI, hψc, hψO, hm, hspan⟩ :=
    exists_finite_perturbations_on hJ hsq hf heq hne hO hOne hOb hCs hOC hΦ hΦf hu
      hξ.continuousOn hp.le hp' hfred.isClosed_range hfred.finite_coker hlead
      (fun q hq w => hab.sq_lead q (Punctured.openStrip_subset_puncturedStrip hq)
        ((0 : P₀), Punctured.rep ξ q) ⟨mem_univ _, hρ q hq⟩ w) hB hker
  refine ⟨n, ψ, Y, hYs, hY0, hψs, hψI, hψc, hψO, hm, fun η => ?_⟩
  obtain ⟨g, ⟨ξ', hξ'⟩, c, hc⟩ := hspan η
  exact ⟨ξ', c, by rw [← hc, ← hξ']; rfl⟩

/-- The parametrised equation of a family of families is onto when, with the linearisation at its
member at `0`, the perturbation terms of some of its directions span. -/
theorem surjective_fderiv_polygonFamily (hp : 2 < p) (hp' : p ≠ ⊤) {u : ℝ × ℝ → X}
    (hΦ : ∀ q ∈ openStrip, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q, Punctured.rep ξ q))
    (hu : ∀ q ∈ openStrip, Φ (q, Punctured.rep ξ q) = u q)
    (hξ : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip)
    (hr : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) {R₀ : ℝ}
    (hab : Punctured.IsPuncturedCoeff C (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
      (triangleLead Φ fun _ => J) (triangleZero Φ fun _ => J))
    {n m : ℕ} {ψ : Fin n → ℂ → ℝ} {Y : Fin n → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {ψ' : Fin m → ℂ → ℝ} {Y' : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hY' : ∀ i, ∃ j, (∀ q ∈ openStrip, ψ' j (trianglePoint q) = ψ i (trianglePoint q)) ∧
      Y' j = Y i)
    (hm : ∀ i, MemLp (fun q => Punctured.scale C q • chartPerturbation Φ
      (fun _ => J (trianglePoint q)) (fun _ x => ψ i (trianglePoint q) • Y i 0 x) u
      (Punctured.rep ξ) q) p (puncturedMeasure C))
    (hspan : ∀ η, ∃ ξ', ∃ c : Fin n → ℝ, fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (0, ξ) (0, ξ') +
      ∑ i, c i • (hm i).toLp _ = η)
    {Jt : EuclideanSpace ℝ (Fin m) → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (EuclideanSpace ℝ (Fin m))} {R' : ℝ} (h0 : 0 ∈ U) (hJ0 : Jt 0 = J)
    (habF : Punctured.IsPuncturedCoeff C U ρ R' (triangleLead Φ Jt) (triangleZero Φ Jt))
    (hder : ∀ q ∈ openStrip, ∀ a : EuclideanSpace ℝ (Fin m), HasDerivAt
      (fun r : ℝ => coefficients (fun _ => Jt (r • a) (trianglePoint q)) (u q)
        (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q)))
      (∑ i, (a i * ψ' i (trianglePoint q)) •
        ((coefficients (Y' i) (u q) (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))).comp
            (coefficients (fun _ => J (trianglePoint q)) (u q)
              (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))) -
          (coefficients (fun _ => J (trianglePoint q)) (u q)
              (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))).comp
            (coefficients (Y' i) (u q) (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))))) 0) :
    Function.Surjective
      (fderiv ℝ (Punctured.puncturedMap (hC := hC) (p := p) (triangleLead Φ Jt)
        (triangleZero Φ Jt)) (0, ξ)) := by
  set P₀ := EuclideanSpace ℝ (Fin 0)
  obtain ⟨r, hrρ, hb⟩ := hr
  have hρ : ∀ q ∈ openStrip, Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hrρ)
  have hdom : ((0 : P₀), ξ) ∈
      Punctured.puncturedDomain (d := d) (p := p) (univ : Set P₀) ρ :=
    ⟨mem_univ _, r, hrρ, hb⟩
  have hdomF : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈
      Punctured.puncturedDomain (d := d) (p := p) U ρ := ⟨h0, r, hrρ, hb⟩
  intro η
  set D := fderiv ℝ (Punctured.puncturedMap (hC := hC) (p := p)
    (triangleLead Φ Jt) (triangleZero Φ Jt)) (0, ξ)
  have hdiffF : DifferentiableAt ℝ (Punctured.puncturedMap (hC := hC) (p := p)
      (triangleLead Φ Jt) (triangleZero Φ Jt)) (0, ξ) :=
    ((Punctured.contDiffOn_puncturedMap hp hp' habF).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' habF.isOpen ρ).mem_nhds hdomF)).differentiableAt
        (by simp)
  have hdiff₀ : DifferentiableAt ℝ (Punctured.puncturedMap (hC := hC) (p := p)
      (triangleLead Φ fun _ : P₀ => Jt 0) (triangleZero Φ fun _ : P₀ => Jt 0)) ((0 : P₀), ξ) := by
    rw [hJ0]
    exact ((Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt
        (by simp)
  have hslice := fderiv_puncturedMap_const Φ Jt 0 (0 : P₀) ξ hdiffF hdiff₀
  rw [hJ0] at hslice
  choose j hjψ hjY using hY'
  have hcol : ∀ i, D (EuclideanSpace.single (j i) 1, 0) = (hm i).toLp _ := fun i => by
    refine Lp.ext ((fderiv_puncturedMap_parameter (J := J) (Y := Y') (ψ := ψ')
      habF h0 hder hΦ hξ hρ hu
      (fun w => Punctured.fderiv_puncturedMap_ae hp hp' habF hdomF w) _).trans
        (EventuallyEq.trans ?_ (hm i).coeFn_toLp.symm))
    filter_upwards [Punctured.ae_mem_interior C] with q hq
    have hq' : q ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hq
    simp [ite_smul, hjψ i q hq', hjY i]
  obtain ⟨ξ', c, hc⟩ := hspan η
  refine ⟨(∑ i, c i • EuclideanSpace.single (j i) (1 : ℝ), ξ'), ?_⟩
  have hsplit : ((∑ i, c i • EuclideanSpace.single (j i) (1 : ℝ), ξ') :
      EuclideanSpace ℝ (Fin m) × Punctured.PuncturedSections d hC p) =
      (0, ξ') + ∑ i, c i • (EuclideanSpace.single (j i) (1 : ℝ),
        (0 : Punctured.PuncturedSections d hC p)) := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rw [hsplit, map_add, map_sum, ← hc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => by rw [map_smul, hcol i])
  exact (DFunLike.congr_fun hslice ξ').symm

end FloerAnalysis
