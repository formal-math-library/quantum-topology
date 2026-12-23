/-
The glued equation near the spliced section at the top vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedSlice
import Canon.Lemmas.FloerApplications.Signs.Triangle.TopKernel
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity

/-!
# The coordinate at the disc along the neck

Let a rigid triangle and a rigid disc be glued at the top vertex.  A form that is positive on the
kernel vector of the disc, with pairing one, read at the point moved to the disc, completes the
linearisation at a glued triangle to a bijection, and it is positive on the kernel vector there
with pairing one.

## Main results

* `FarFloer.Signs.exists_top_slice`: the glued equation near the spliced section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open HeegaardFloer (strip)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ r : ℝ}
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}

/-- A map completed to a bijection by one form is so completed by every form that is positive on
its kernel vector where the first is one. -/
theorem exists_completion {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (D : W →L[ℝ] Y) (f : W →L[ℝ] ℝ)
    (hb : Function.Bijective fun w => (D w, f w)) (g : W →L[ℝ] ℝ)
    (hg : ∀ w, D w = 0 → f w = 1 → 0 < g w) :
    ∃ E : W ≃L[ℝ] Y × ℝ, (∀ w, E w = (D w, f w)) ∧ 0 < g (E.symm (0, 1)) ∧
      Function.Bijective fun w => (D w, g w) := by
  let E := ContinuousLinearEquiv.ofBijective (D.prod f)
    (LinearMap.ker_eq_bot.2 (show Function.Injective (D.prod f) from hb.1))
    (LinearMap.range_eq_top.2 (show Function.Surjective (D.prod f) from hb.2))
  have hE : ∀ w, E w = (D w, f w) := fun w => rfl
  have hk := hE (E.symm (0, 1))
  rw [E.apply_symm_apply] at hk
  obtain ⟨hk0, hk1⟩ := Prod.mk.inj hk
  have hpos := hg _ hk0.symm hk1.symm
  refine ⟨E, hE, hpos, bijective_prod_of_ne_zero D.toLinearMap g.toLinearMap
    (fun y => ⟨E.symm (y, 0), ?_⟩) hk0.symm (fun w hw => ⟨f w, E.injective ?_⟩) hpos.ne'⟩
  · exact (congrArg Prod.fst ((hE _).symm.trans (E.apply_symm_apply (y, (0 : ℝ)))) :)
  · rw [map_smul, E.apply_symm_apply, hE, show D w = 0 from hw]
    simp

/-- **The glued equation near the spliced section.**  Its strict derivative is completed by the
pairing of the disc, and the form at the point of the disc is positive on the kernel vector with
pairing one and completes it as well. -/
theorem exists_top_slice [∀ k, CompleteSpace (G k)] [Subsingleton (G false)] (hr : r < ρ)
    (hC₁ : C false = {0}) (hC₂ : C true = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
    (hp : 2 < p) (hp' : p ≠ ⊤) {R₀ B : ℝ} (hPj : IsJoinedPieces P R₀)
    (hreg : ∀ k, (P k).IsNondegenerate)
    (hcoef : ∀ δ > 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B δ ∧
        (∀ q w, c.a q w =
          triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w)) ∧
        ∀ q w, c.b q w = scaledZero (gluePunctures C T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w))
    (hab : ∀ᶠ T in atTop, ∃ R₁, IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J))
    {π : PuncturedSections d (hC true) p →L[ℝ] ℝ} (hfun : ∀ ξ, (P true).functional ξ = 0 ↔ π ξ = 0)
    {xD : PuncturedSections d (hC true) p}
    (hxD : (P true).coeff.deriv (P true).jets (P true).inBall xD = 0) (hπ1 : π xD = 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (rep xD p₀)) :
    ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hN.isSpaced hC) p), (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) →
      ‖ξ - gluedSection P hN‖ ≤ δ →
      ∃ (D : PuncturedSections d (hN.isSpaced hC) p →L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)))
        (E : PuncturedSections d (hN.isSpaced hC) p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) × ℝ),
        HasStrictFDerivAt (fun η => gluedEquation Φ₁ Φ₂ J T η) D ξ ∧
        (∀ w, E w = (D w, π.comp (shiftSections (hN.isShiftCut_res true)) w)) ∧
        0 < ℓ (rep (E.symm (0, 1)) (p₀ + (0, 2 * T))) ∧
        Function.Bijective fun w : PuncturedSections d (hN.isSpaced hC) p =>
          (fderiv ℝ (fun η => gluedEquation Φ₁ Φ₂ J T η) ξ w, ℓ (rep w (p₀ + (0, 2 * T)))) := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hclosed := isClosed_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional
  obtain ⟨δ, hδ, hlin⟩ := exists_top_linearisation P hp hp' hclosed hC₁ hC₂ hPj hreg B hfun hxD
    hπ1 hp₀ hpos
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((hlin.and (hcoef δ hδ)).and hab)
  refine ⟨δ, hδ, T₀, fun T hT hN ξ hξb hξδ => ?_⟩
  obtain ⟨⟨hlinT, hcT⟩, R₁, habT⟩ := hT₀ T hT.le
  have hC' : gluePunctures C T = {0} := by simp [gluePunctures, hC₁, hC₂]
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun η => by
    filter_upwards [hJt η, rep_ae_eq η] with q h₁ h₂
    exact ⟨h₁.1.trans h₂.symm, h₁.2⟩
  obtain ⟨c, hcg, hca, hcb⟩ := hcT hN
  have hcr : c.radius = r := (hcg.radius_eq false).trans (hrad false)
  have hadd : gluedSection P hN + (ξ - gluedSection P hN) = ξ := add_sub_cancel _ _
  have hb : ∀ q, ‖rep (gluedSection P hN + (ξ - gluedSection P hN)) q‖ ≤ 3 * r / 4 := by
    rwa [hadd]
  have hin : c.InBall Jt (gluedSection P hN + (ξ - gluedSection P hN)) := by
    filter_upwards [hJt (gluedSection P hN + (ξ - gluedSection P hN))] with q hq
    rw [mem_closedBall_zero_iff, hq.1, hcr]
    linarith [hb q]
  obtain ⟨hbij, hkerpos⟩ := hlinT hN Jt hst c hcg (ξ - gluedSection P hN) hξδ hin
  have hstrict : HasStrictFDerivAt (fun η => gluedEquation Φ₁ Φ₂ J T η) (c.deriv Jt hin) ξ :=
    cast (congrArg (HasStrictFDerivAt (fun η => gluedEquation Φ₁ Φ₂ J T η) (c.deriv Jt hin)) hadd)
      (hasStrictFDerivAt_slice hp hp' hC' habT hst hca hcb (hcr ▸ hr) (r := 3 * r / 4)
        (by linarith) hb hin)
  have := (isClosed_puncturedSpace (hN.isSpaced hC) hclosed).completeSpace_coe
  obtain ⟨g, hg⟩ := exists_pointForm (hC := hN.isSpaced hC) hp hp' (p₀ + (0, 2 * T)) ℓ
  obtain ⟨E, hE, hpos', hbij'⟩ := exists_completion (c.deriv Jt hin)
    (π.comp (shiftSections (hN.isShiftCut_res true))) hbij g
    fun w h₁ h₂ => (hg w).symm ▸ hkerpos w h₁ h₂
  refine ⟨c.deriv Jt hin, E, hstrict, hE, hg (E.symm (0, 1)) ▸ hpos', ?_⟩
  rw [hstrict.hasFDerivAt.fderiv]
  simp only [← hg]
  exact hbij'

end FarFloer.Signs
