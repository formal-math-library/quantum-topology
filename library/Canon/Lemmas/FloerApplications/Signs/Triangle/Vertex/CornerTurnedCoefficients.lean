/-
The coefficients glued at the middle vertex in the coordinate at the puncture.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerClose
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerCoefficients
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.DeepShift
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.DiscModulus
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.TurnedPieces

/-!
# The glued coefficients in the coordinate at the puncture

A chart family that is another one after a map of the coordinate at the puncture has the turned
coefficients of that one after the map.  Deep at the middle vertex both the family of the triangle
and the glued one are such families, of the family along the disc after a translation and after a
map near it, so coefficients turned twice are there those of the disc after these two maps.

## Main results

* `FarFloer.Signs.chart_coefficients_turned_comp`: the coefficients after a map of the coordinate.
* `FarFloer.Signs.IsJoinedCorner.deep_turned_coefficients`: the two families deep at the vertex.
* `FarFloer.Signs.ae_turned_back`: coefficients from their turn.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory FloerAnalysis
open FloerAnalysis.Punctured
open HeegaardFloer hiding halfPlanePoint

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- **The coefficients after a map of the coordinate at the puncture.** -/
theorem chart_coefficients_turned_comp {Θ : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ} {w : Fin d → ℂ}
    (hx : x ∈ interior strip) {D : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hΘ : HasFDerivAt Θ D (cornerCoord x))
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (Θ (cornerCoord x), w))
    (hinv : (GLUB.fibreDeriv Φ (Θ (cornerCoord x), w)).IsInvertible)
    (h : Φ' =ᶠ[𝓝 (x, w)] fun a => Φ (Θ (cornerCoord a.1), a.2))
    (P : ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z)
    (hP : ∀ z v, P z (P z v) = -v) :
    GLUB.chartA Φ' (fun _ => P) (x, w) =
        GLUB.chartA (fun a => Φ (Θ a.1, a.2)) (fun _ => P) (cornerCoord x, w) ∧
      scale {(0 : ℝ)} x • GLUB.chartB Φ' (fun _ => P) (x, w) =
        cornerFactor (GLUB.chartA (fun a => Φ (Θ a.1, a.2)) (fun _ => P) (cornerCoord x, w))
          (turnFactor x) (scale {(0 : ℝ)} (cornerCoord x) •
            GLUB.chartB (fun a => Φ (Θ a.1, a.2)) (fun _ => P) (cornerCoord x, w)) := by
  set κ := cornerDeriv 0 (Complex.equivRealProdCLM.symm x) with hκ
  set Ξ : (ℝ × ℝ) × (Fin d → ℂ) → X := fun a => Φ (Θ a.1, a.2)
  have hG : HasFDerivAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (Θ a.1, a.2))
      ((D.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))
      (cornerCoord x, w) :=
    (hΘ.comp (cornerCoord x, w) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hΞ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Ξ (cornerCoord x, w) :=
    MDifferentiableAt.comp (g := Φ) (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (Θ a.1, a.2))
      (cornerCoord x, w) hΦ hG.differentiableAt.mdifferentiableAt
  have hi : (GLUB.fibreDeriv Ξ (cornerCoord x, w)).IsInvertible := by
    convert hinv using 1
    refine ContinuousLinearMap.ext fun v =>
      (flatDeriv_of_eventuallyEq_comp (Φ' := Ξ) (q := (cornerCoord x, w)) hΘ.differentiableAt hΦ
        (EventuallyEq.refl _ _) ((0 : ℝ × ℝ), v)).trans ?_
    rw [map_zero]
    rfl
  have hM : HasFDerivAt cornerCoord (planeMul κ) x :=
    hasFDerivAt_holoMap (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hx))
  obtain ⟨e₁, e₂⟩ := chart_coefficients_of_eventuallyEq_comp (Φ := Ξ) (q := (x, w))
    hM.differentiableAt hΞ hi h P
  refine ⟨e₁, ?_⟩
  have hsq : ∀ v, GLUB.chartA Ξ (fun _ => P) (cornerCoord x, w)
      (GLUB.chartA Ξ (fun _ => P) (cornerCoord x, w) v) = -v :=
    GLUB.chartA_chartA (q := (cornerCoord x, w)) (fun _ _ => hP)
      (interior_subset (turn_mem_interior hx)).1 hi
  set A := GLUB.chartA Ξ (fun _ => P) (cornerCoord x, w)
  set β := fun e : ℝ × ℝ => (GLUB.fibreDeriv Ξ (cornerCoord x, w)).inverse
    (GLUB.baseDeriv Ξ (cornerCoord x, w) e) with hβ
  have hlin : ∀ e : ℝ × ℝ, β e = e.1 • β (1, 0) + e.2 • β (0, 1) := fun e => by
    simp only [hβ, ← map_smul, ← map_add]
    congr 2
    simp
  have hB : GLUB.chartB Ξ (fun _ => P) (cornerCoord x, w) = β (1, 0) + A (β (0, 1)) := by
    simp only [hβ, A, GLUB.chartB, GLUB.chartA, ContinuousLinearMap.comp_apply, map_add,
      hi.self_apply_inverse]
  have hs : scale {(0 : ℝ)} (cornerCoord x) * unscale {(0 : ℝ)} (cornerCoord x) = 1 :=
    (scale_spec {0} _).2.2
  change scale {(0 : ℝ)} x • GLUB.chartB Φ' (fun _ => P) (x, w) = _
  rw [e₂, hM.fderiv, hB]
  change scale {(0 : ℝ)} x • (β (planeMul κ (1, 0)) + A (β (planeMul κ (0, 1)))) = _
  rw [hlin (planeMul κ (1, 0)), hlin (planeMul κ (0, 1))]
  simp only [planeMul_apply, cornerFactor_apply, turnFactor, ← hκ, ← Complex.ofReal_mul,
    Complex.re_mul_ofReal, Complex.im_mul_ofReal, map_add, map_smul, hsq]
  simp only [cornerCoord] at hs ⊢
  match_scalars <;> simp
  · linear_combination (-(scale {(0 : ℝ)} x * κ.re)) * hs
  · linear_combination (-(scale {(0 : ℝ)} x * κ.im)) * hs
  · linear_combination (-(scale {(0 : ℝ)} x * κ.im)) * hs
  · linear_combination (-(scale {(0 : ℝ)} x * κ.re)) * hs

namespace IsJoinedCorner

variable {Tα Tβ Tγ : Set X} {x y' y v : X} {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ} {ρ R N T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Jbc : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The two families deep at the vertex.**  For any map of the coordinate at the puncture that
gives the deep point, the coefficients of the glued family are the turned ones of the family along
the disc after it with the structure of the point; beyond the time `R` of a translation those of
the triangle are the turned ones of that family after the translation. -/
theorem deep_turned_coefficients
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z u, Jbc s z (Jbc s z u) = -u)
    (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) {p : ℝ × ℝ} (hp : p ∈ interior strip)
    (hR : (cornerCoord p).2 < -R) (h1 : (cornerCoord p).2 < -1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hK : K (trianglePoint p) = Jbc s) {w : Fin d → ℂ}
    (hw : w ∈ ball 0 ρ)
    {Θ : ℝ × ℝ → ℝ × ℝ} {D : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hΘ : HasFDerivAt Θ D (cornerCoord p))
    (hdeep : ∀ a ∈ interior strip, deepPoint N T g a = Θ (cornerCoord a)) :
    (Θ (cornerCoord p) ∈ strip ∧
      triangleLead (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, w) =
        GLUB.chartA (fun a => Φ₂ (Θ a.1, a.2)) (fun _ => Jbc s) (cornerCoord p, w) ∧
      scaledZero {(0 : ℝ)} (triangleZero (glueCornerChart N T g Φ₁ Φ₂)
          fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, w) =
        cornerFactor (GLUB.chartA (fun a => Φ₂ (Θ a.1, a.2)) (fun _ => Jbc s) (cornerCoord p, w))
          (turnFactor p) (scale {(0 : ℝ)} (cornerCoord p) •
            GLUB.chartB (fun a => Φ₂ (Θ a.1, a.2)) (fun _ => Jbc s) (cornerCoord p, w))) ∧
    ∀ τ : ℝ, R < (cornerCoord p).2 + τ →
      triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, w) =
        GLUB.chartA Φ₂ (fun _ => Jbc s) (cornerCoord p + (0, τ), w) ∧
      scaledZero {(0 : ℝ)} (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, w) =
        cornerFactor (GLUB.chartA Φ₂ (fun _ => Jbc s) (cornerCoord p + (0, τ), w)) (turnFactor p)
          (scale {(0 : ℝ)} (cornerCoord p) •
            GLUB.chartB Φ₂ (fun _ => Jbc s) (cornerCoord p + (0, τ), w)) := by
  have hint : ∀ a ∈ interior strip, a ∈ FloerAnalysis.triangleStrip := fun a ha =>
    ⟨interior_subset ha, fun e => by
      rw [show a = 0 from e, mem_interior_strip_iff] at ha
      simp [complexStrip] at ha⟩
  have hy := turn_mem_interior hp
  have hpT := hint p hp
  have hO := h.subset_extension hpT
  have hg : (g p).2 < -R := by rwa [h.eq_coordinate hpT]
  have hP : ∀ z u, Jbc s z (Jbc s z u) = -u := hJ _ hs
  have hnear : ∀ᶠ a in 𝓝 (p, w), a.1 ∈ interior strip :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hp)
  refine ⟨?_, fun τ hτ => ?_⟩
  · have hd : deepPoint N T g p ∈ strip := (h.deepPoint_mem hpT h1).2.1
    rw [hdeep p hp] at hd
    have hm : (Θ (cornerCoord p), w) ∈ V₂ := h.snd.subset_source ⟨hd, hw⟩
    obtain ⟨-, he, -⟩ := h.glue_eventuallyEq (N := N) (T := T) h.fst.isOpen_source
      h.snd.isOpen_source hRN hT h.agree
    have hev : glueCornerChart N T g Φ₁ Φ₂ =ᶠ[𝓝 (p, w)]
        fun a => Φ₂ (Θ (cornerCoord a.1), a.2) := by
      filter_upwards [he (p, w) hO hg (by rw [hdeep p hp]; exact hm), hnear] with a ha hai
      rw [ha, hdeep _ hai]
    obtain ⟨e₁, e₂⟩ := chart_coefficients_turned_comp hp hΘ
      ((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt
        (by simp)) (h.snd.isInvertible _ hm) hev _ hP
    refine ⟨hd, ?_, ?_⟩
    · simp only [triangleLead, hK]
      exact e₁
    · simp only [scaledZero, triangleZero, hK]
      exact e₂
  · have hq : cornerCoord p + (0, τ) ∈ strip :=
      ⟨by simpa [cornerCoord] using (interior_subset hy).1, mem_univ _⟩
    have hm₂ : (cornerCoord p + (0, τ), w) ∈ V₂ := h.snd.subset_source ⟨hq, hw⟩
    have hm₁ : (p, w) ∈ V₁ := h.fst.subset_source ⟨hpT, hw⟩
    have hc : ContinuousAt cornerCoord p :=
      (hasFDerivAt_holoMap (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hp))).continuousAt
    have hev : Φ₁ =ᶠ[𝓝 (p, w)] fun a => Φ₂ (cornerCoord a.1 + (0, τ), a.2) := by
      filter_upwards [h.fst.isOpen_source.mem_nhds hm₁, hnear,
        continuous_fst.continuousAt.preimage_mem_nhds (hc.snd.preimage_mem_nhds
          (Ioo_mem_nhds (show R - τ < (cornerCoord p).2 by linarith) hR))] with a ha hai hI
      have haT := hint _ hai
      obtain ⟨-, heq⟩ := h.agree a.1 (h.subset_extension haT)
        (by rw [h.eq_coordinate haT]; exact hI.2) ((cornerCoord a.1).2 + τ)
        (by have := hI.1; linarith) a.2
      rw [h.eq_coordinate haT] at heq
      rw [show cornerCoord a.1 + (0, τ) = ((cornerCoord a.1).1, (cornerCoord a.1).2 + τ) by
        ext <;> simp]
      exact heq ha
    have hdiff := (h.snd.contMDiffOn.contMDiffAt
      (h.snd.isOpen_source.mem_nhds hm₂)).mdifferentiableAt (by simp)
    obtain ⟨e₁, e₂⟩ := chart_coefficients_turned_comp (Θ := fun u => u + (0, τ)) hp
      ((hasFDerivAt_id (cornerCoord p)).add_const (0, τ)) hdiff (h.snd.isInvertible _ hm₂) hev _ hP
    rw [GLUB.chartA_congr_translate (q := (cornerCoord p, w)) hdiff (EventuallyEq.refl _ _)]
      at e₁ e₂
    rw [GLUB.chartB_congr_translate (q := (cornerCoord p, w)) hdiff (EventuallyEq.refl _ _)] at e₂
    simp only [triangleLead, scaledZero, triangleZero, hK]
    exact ⟨e₁, e₂⟩

end IsJoinedCorner

variable {p : ℝ≥0∞}

/-- **Coefficients from their turn**, at a point of the open strip read at the point turned
twice. -/
theorem ae_turned_back
    {c₂ c : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)}
    (h : IsTurnedCoeff c₂ c) :
    ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ),
      cornerCoord (cornerCoord y) ∈ interior strip ∧
        cornerCoord (cornerCoord (cornerCoord y)) = y ∧
        ∀ z ∈ closedBall (0 : Fin d → ℂ) c.radius,
          (∀ u, c.a (cornerCoord (cornerCoord y)) z (c.a (cornerCoord (cornerCoord y)) z u) = -u) ∧
          c₂.a y z = c.a (cornerCoord (cornerCoord y)) z ∧
          c₂.b y z = cornerFactor (c.a (cornerCoord (cornerCoord y)) z)
            (turnFactor (cornerCoord (cornerCoord y)))⁻¹ (c.b (cornerCoord (cornerCoord y)) z) := by
  filter_upwards [ae_mem_interior {0}, h.ae_sq, ae_turn (ae_turn h.ae_eq)] with y hy hsq he
  have hx := turn_mem_interior (turn_mem_interior hy)
  obtain ⟨h3, -⟩ := turnFactor_mul_three hy
  refine ⟨hx, h3, fun z hz => ?_⟩
  rw [h.radius] at hz
  obtain ⟨ea, eb⟩ := he z hz
  rw [h3] at ea eb
  have hne : turnFactor (holoMap (cornerMap 0) (holoMap (cornerMap 0) y)) ≠ 0 := fun e => by
    have := (norm_turnFactor_le hx).2
    rw [e, norm_zero] at this
    norm_num at this
  simp only [cornerCoord] at *
  refine ⟨fun u => by rw [ea]; exact hsq z hz u, ea.symm, ?_⟩
  rw [eb, ea, cornerFactor_cornerFactor (hsq z hz), inv_mul_cancel₀ hne, cornerFactor_apply]
  simp

end FarFloer.Signs

end
