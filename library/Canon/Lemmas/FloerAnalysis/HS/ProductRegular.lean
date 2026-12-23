/-
The product of small triangles is a regular triangle of the constant family.
-/
import Canon.Lemmas.FloerAnalysis.HS.ProductKernel
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedKernel

/-!
# The product of small triangles is regular

An element of the kernel of the linearised equation in the sections is smooth inside by interior
regularity, so at a product of small triangles, or of immersed ones, it is zero; an operator of
index zero without kernel is an isomorphism.

## Main results

* `FloerAnalysis.eq_zero_of_fderiv_slice_productTriangle`: the kernel is zero.
* `FloerAnalysis.bijective_fderiv_slice_productTriangle`: index zero makes it an isomorphism.
-/

noncomputable section

open Set Filter MeasureTheory Complex HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal Real

namespace FloerAnalysis

open SymmetricProductSpace HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov Punctured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {h : Fin d → ℂ → S} {O : Fin d → Set ℂ}
  {χ : Fin d → ℂ → OpenPartialHomeomorph S ℂ} {w : Fin d → ℂ → ℂ}
  {α β γ : Fin d → Circle → S}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R R₀ : ℝ}
  {x y v : SymmetricProductSpace S d} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : PuncturedSections d isSpaced_zero p}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

variable (S d) in
/-- The complex structure as a family over a point that is constant on the triangle. -/
abbrev smulIFamily : EuclideanSpace ℝ (Fin 0) →
    EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
  fun _ _ => StandardDisk.smulI 0

/-- **The kernel at a product of small triangles is zero.** -/
theorem eq_zero_of_fderiv_slice_productTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (hχ : ∀ k, IsImmersedChart (h k) (O k) (χ k))
    (hwc : ∀ k, ContinuousOn (w k) (Metric.closedBall 0 1))
    (hwO : ∀ k, MapsTo (w k) (Metric.closedBall 0 1) (O k))
    (hdisj : Pairwise (Function.onFun Disjoint fun k => (h k ∘ w k) '' Metric.closedBall 0 1))
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (πa πb πc : Equiv.Perm (Fin d))
    {σa σb σc : ℝ → Fin d → Circle} {La Lb Lc : ℝ → Fin d → ℝ}
    (hσa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k, α (πa k) (σa t k) = h k (w k (exp (t * I))))
    (hσc : ∀ t ∈ Icc (π / 2) π, ∀ k, γ (πc k) (σc t k) = h k (w k (exp (t * I))))
    (hσb : ∀ t ∈ Icc π (3 * π / 2), ∀ k, β (πb k) (σb t k) = h k (w k (exp (t * I))))
    (hLac : ∀ k, ContinuousOn (fun t => La t k) (Icc (-(π / 2)) (π / 2)))
    (hLcc : ∀ k, ContinuousOn (fun t => Lc t k) (Icc (π / 2) π))
    (hLbc : ∀ k, ContinuousOn (fun t => Lb t k) (Icc π (3 * π / 2)))
    (hLa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (α (πa k)) (σa t k)) =
        exp ((2 * La t k : ℝ) * I))
    (hLc : ∀ t ∈ Icc (π / 2) π, ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (γ (πc k)) (σc t k)) =
        exp ((2 * Lc t k : ℝ) * I))
    (hLb : ∀ t ∈ Icc π (3 * π / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (β (πb k)) (σb t k)) =
        exp ((2 * Lb t k : ℝ) * I))
    {mx my mv : Fin d → ℤ}
    (hmx : ∀ k, Lb (3 * π / 2) k - La (-(π / 2)) k + mx k * π ∈ Ioo 0 π)
    (hmy : ∀ k, Lc π k - Lb π k + my k * π ∈ Ioo 0 π)
    (hmv : ∀ k, Lc (π / 2) k - La (π / 2) k + mv k * π ∈ Ioo 0 π)
    (hm : ∀ k, mv k = mx k + my k)
    (hΦ : IsTriangleChart (torus fun k => range (α k)) (torus fun k => range (β k))
      (torus fun k => range (γ k)) x y v Φ Ψ V W ρ R)
    (hab : IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
      (triangleLead Φ (smulIFamily S d)) (triangleZero Φ (smulIFamily S d)))
    (hu : ∀ z, u z = mk fun k => h k (w k z)) (hξ : IsTriangleSection Φ ρ (rep ξ) u)
    (h0 : puncturedMap (triangleLead Φ (smulIFamily S d))
      (triangleZero Φ (smulIFamily S d)) (0, ξ) = 0) {δ : PuncturedSections d isSpaced_zero p}
    (hδ : fderiv ℝ (fun η => puncturedMap (triangleLead Φ (smulIFamily S d))
      (triangleZero Φ (smulIFamily S d)) (0, η)) ξ δ = 0) : δ = 0 := by
  obtain ⟨⟨r₀, hr₀, hle⟩, hform⟩ := hξ
  set r := max r₀ 0
  have hrρ : r < ρ := max_lt hr₀ hΦ.radius_pos
  have hr : ∀ q, ‖rep ξ q‖ ≤ r := fun q => by
    by_cases hq : q ∈ puncturedStrip ({0} : Finset ℝ)
    · exact (hle q (puncturedStrip_zero ▸ hq)).trans (le_max_left _ _)
    · rw [rep_of_notMem ξ hq, norm_zero]; exact le_max_right _ _
  obtain ⟨hξs, hξeq⟩ := contDiffOn_rep_of_zero hp hp' hab (mem_univ _) ⟨r, hrρ, hr⟩ h0
  obtain ⟨hδs, hδeq⟩ := contDiffOn_rep_of_mem_ker_slice hp hp' hab (mem_univ _) ⟨r, hrρ, hr⟩ h0 hδ
  have hopen : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → q ∈ openStrip := fun q hq => ⟨hq, trivial⟩
  have hat : ∀ {f : ℝ × ℝ → Fin d → ℂ}, ContDiffOn ℝ ∞ f openStrip →
      ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ f q := fun hf q hq =>
    (hf.contDiffAt (isOpen_openStrip.mem_nhds (hopen q hq))).differentiableAt (by simp)
  have hkey : EqOn (rep δ) 0 triangleStrip :=
    eqOn_zero_of_linearised_productTriangle hχ hwc hwO hdisj hα hβ hγ πa πb πc hσa hσc hσb hLac
      hLcc hLbc hLa hLc hLb hmx hmy hmv hm hΦ hrρ
      (puncturedStrip_zero ▸ continuousOn_rep ξ) (fun q _ => hr q)
      (fun q _ hq => rep_mem_edge ξ hq)
      (fun q hq => by
        have hm : stripMap ((q.1 : ℂ) + q.2 * I) ∈ Metric.closedBall (0 : ℂ) 1 :=
          (trianglePoint_mem hq).1
        rw [← hform q hq, stripForm, StripDisc.diskExtension_apply hm, hu,
          equivRealProdCLM_symm_apply])
      (hat hξs) (fun q hq => hξeq q (hopen q hq))
      (puncturedStrip_zero ▸ continuousOn_rep δ) (hat hδs)
      (fun q _ hq => rep_mem_edge δ hq)
      (fun ε hε => by
        obtain ⟨T, hT⟩ := exists_norm_rep_le_of_end hp hp' δ hε
        exact ⟨T, fun q hq h => hT q (puncturedStrip_zero ▸ hq)
          (h.imp id fun h => ⟨0, Finset.mem_singleton_self 0, h⟩)⟩)
      fun q hq => hδeq q (hopen q hq)
  have hrep : ∀ q, rep δ q = 0 := fun q => by
    by_cases hq : q ∈ puncturedStrip ({0} : Finset ℝ)
    · exact hkey (puncturedStrip_zero ▸ hq)
    · exact rep_of_notMem δ hq
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [jet_ae_eq_fderiv δ (hδs.of_le (WithTop.coe_le_coe.2 le_top)),
    Lp.coeFn_zero (TR.Jet d) p (puncturedMeasure {0})] with q h₁ h₂
  have hd : fderiv ℝ (rep δ) q = 0 := by
    rw [show rep δ = fun _ => 0 from funext hrep]
    exact fderiv_const_apply _
  rw [h₁, hrep, hd, ZeroMemClass.coe_zero, h₂]
  simp

/-- **The product of small triangles is regular**: an index zero makes the derivative in the
sections an isomorphism. -/
theorem bijective_fderiv_slice_productTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (hχ : ∀ k, IsImmersedChart (h k) (O k) (χ k))
    (hwc : ∀ k, ContinuousOn (w k) (Metric.closedBall 0 1))
    (hwO : ∀ k, MapsTo (w k) (Metric.closedBall 0 1) (O k))
    (hdisj : Pairwise (Function.onFun Disjoint fun k => (h k ∘ w k) '' Metric.closedBall 0 1))
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (πa πb πc : Equiv.Perm (Fin d))
    {σa σb σc : ℝ → Fin d → Circle} {La Lb Lc : ℝ → Fin d → ℝ}
    (hσa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k, α (πa k) (σa t k) = h k (w k (exp (t * I))))
    (hσc : ∀ t ∈ Icc (π / 2) π, ∀ k, γ (πc k) (σc t k) = h k (w k (exp (t * I))))
    (hσb : ∀ t ∈ Icc π (3 * π / 2), ∀ k, β (πb k) (σb t k) = h k (w k (exp (t * I))))
    (hLac : ∀ k, ContinuousOn (fun t => La t k) (Icc (-(π / 2)) (π / 2)))
    (hLcc : ∀ k, ContinuousOn (fun t => Lc t k) (Icc (π / 2) π))
    (hLbc : ∀ k, ContinuousOn (fun t => Lb t k) (Icc π (3 * π / 2)))
    (hLa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (α (πa k)) (σa t k)) =
        exp ((2 * La t k : ℝ) * I))
    (hLc : ∀ t ∈ Icc (π / 2) π, ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (γ (πc k)) (σc t k)) =
        exp ((2 * Lc t k : ℝ) * I))
    (hLb : ∀ t ∈ Icc π (3 * π / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (β (πb k)) (σb t k)) =
        exp ((2 * Lb t k : ℝ) * I))
    {mx my mv : Fin d → ℤ}
    (hmx : ∀ k, Lb (3 * π / 2) k - La (-(π / 2)) k + mx k * π ∈ Ioo 0 π)
    (hmy : ∀ k, Lc π k - Lb π k + my k * π ∈ Ioo 0 π)
    (hmv : ∀ k, Lc (π / 2) k - La (π / 2) k + mv k * π ∈ Ioo 0 π)
    (hm : ∀ k, mv k = mx k + my k)
    (hΦ : IsTriangleChart (torus fun k => range (α k)) (torus fun k => range (β k))
      (torus fun k => range (γ k)) x y v Φ Ψ V W ρ R)
    (hab : IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
      (triangleLead Φ (smulIFamily S d)) (triangleZero Φ (smulIFamily S d)))
    (hu : ∀ z, u z = mk fun k => h k (w k z)) (hξ : IsTriangleSection Φ ρ (rep ξ) u)
    (h0 : puncturedMap (triangleLead Φ (smulIFamily S d))
      (triangleZero Φ (smulIFamily S d)) (0, ξ) = 0)
    (hfred : (fderiv ℝ (fun η => puncturedMap (triangleLead Φ (smulIFamily S d))
      (triangleZero Φ (smulIFamily S d)) (0, η)) ξ).IsFredholm)
    (hindex : (fderiv ℝ (fun η => puncturedMap (triangleLead Φ (smulIFamily S d))
      (triangleZero Φ (smulIFamily S d)) (0, η)) ξ).toLinearMap.index = 0) :
    Function.Bijective (fderiv ℝ (fun η => puncturedMap (triangleLead Φ (smulIFamily S d))
      (triangleZero Φ (smulIFamily S d)) (0, η)) ξ) := by
  have hinj : Function.Injective (fderiv ℝ (fun η => puncturedMap
    (triangleLead Φ (smulIFamily S d)) (triangleZero Φ (smulIFamily S d)) (0, η)) ξ) :=
    (injective_iff_map_eq_zero _).2 fun δ hδ =>
      eq_zero_of_fderiv_slice_productTriangle hp hp' hχ hwc hwO hdisj hα hβ hγ πa πb πc hσa hσc
        hσb hLac hLcc hLbc hLa hLc hLb hmx hmy hmv hm hΦ hab hu hξ h0 hδ
  refine ⟨hinj, LinearMap.range_eq_top.1 ?_⟩
  have := hfred.finite_coker
  rw [LinearMap.index_of_injective hinj, neg_eq_zero, Int.natCast_eq_zero,
    Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at hindex
  exact hindex

end FloerAnalysis
