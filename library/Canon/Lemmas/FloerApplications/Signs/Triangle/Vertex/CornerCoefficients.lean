/-
The coefficients in a chart family along a triangle glued with a disc at its middle vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerWindow

/-!
# The coefficients glued at the middle vertex

A family read at the image of a map of the base has the leading coefficient of that family at the
image and, as term of order zero, the base derivative there after the derivative of the map.  So
outside the deep half the coefficients of the glued chart family are those of the triangle, in the
deep half those of the disc at the deep point after the derivative of the deep point, and on the
window those of the disc at the turned strip, the term of order zero multiplied by the inverse of
the derivative of that change of coordinates.

## Main results

* `FarFloer.Signs.chart_coefficients_of_eventuallyEq_comp`: the coefficients after a map of the
  base.
* `FarFloer.Signs.IsJoinedCorner.triangle_coefficients_outer`,
  `FarFloer.Signs.IsJoinedCorner.triangle_coefficients_deep`,
  `FarFloer.Signs.IsJoinedCorner.triangle_coefficients_window`: the three regions.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (cornerCoordinate cornerDerivative)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- A family that near `q` is another one at the image of a map of the base has the derivative of
that family after the derivative of the map. -/
theorem flatDeriv_of_eventuallyEq_comp {D : ℝ × ℝ → ℝ × ℝ} {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hD : DifferentiableAt ℝ D q.1)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (D q.1, q.2))
    (h : Φ' =ᶠ[𝓝 q] fun a => Φ (D a.1, a.2)) (u : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.flatDeriv (E := Fin d → ℂ) Φ' q u =
      GLUB.flatDeriv Φ (D q.1, q.2) (fderiv ℝ D q.1 u.1, u.2) := by
  have hG : HasFDerivAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (D a.1, a.2))
      (((fderiv ℝ D q.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _)) q :=
    (hD.hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hc := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) q
    (g := Φ) (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (D a.1, a.2)) hΦ
    hG.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hG.fderiv] at hc
  simp only [GLUB.flatDeriv]
  rw [h.mfderiv_eq]
  exact (ContinuousLinearMap.ext_iff.1 hc u).trans rfl

/-- **The coefficients after a map of the base.** -/
theorem chart_coefficients_of_eventuallyEq_comp {D : ℝ × ℝ → ℝ × ℝ}
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hD : DifferentiableAt ℝ D q.1)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (D q.1, q.2))
    (hinv : (GLUB.fibreDeriv Φ (D q.1, q.2)).IsInvertible)
    (h : Φ' =ᶠ[𝓝 q] fun a => Φ (D a.1, a.2))
    (P : ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    GLUB.chartA Φ' (fun _ => P) q = GLUB.chartA Φ (fun _ => P) (D q.1, q.2) ∧
      GLUB.chartB Φ' (fun _ => P) q = (GLUB.fibreDeriv Φ (D q.1, q.2)).inverse
          (GLUB.baseDeriv Φ (D q.1, q.2) (fderiv ℝ D q.1 (1, 0))) +
        GLUB.chartA Φ (fun _ => P) (D q.1, q.2)
          ((GLUB.fibreDeriv Φ (D q.1, q.2)).inverse
            (GLUB.baseDeriv Φ (D q.1, q.2) (fderiv ℝ D q.1 (0, 1)))) := by
  have hf : GLUB.fibreDeriv Φ' q = GLUB.fibreDeriv Φ (D q.1, q.2) :=
    ContinuousLinearMap.ext fun w => (flatDeriv_of_eventuallyEq_comp hD hΦ h (0, w)).trans (by
      rw [map_zero]
      rfl)
  have hb : ∀ u : ℝ × ℝ,
      GLUB.baseDeriv Φ' q u = GLUB.baseDeriv Φ (D q.1, q.2) (fderiv ℝ D q.1 u) :=
    fun u => flatDeriv_of_eventuallyEq_comp hD hΦ h (u, 0)
  refine ⟨?_, ?_⟩
  · simp only [GLUB.chartA, hf, h.eq_of_nhds]
    rfl
  · simp only [GLUB.chartB, GLUB.chartA, hf, hb, h.eq_of_nhds, ContinuousLinearMap.comp_apply,
      map_add, hinv.self_apply_inverse]
    rfl

namespace IsJoinedCorner

variable {Tα Tβ Tγ : Set X} {x y' y v : X} {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ} {ρ R N T : ℝ}
  (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {q : ℝ × ℝ}
  {a : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ)}
  (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) (hq : q ∈ FloerAnalysis.triangleStrip)
  (ha : a.2 ∈ ball 0 ρ)

include h hRN hT hq ha

/-- Above the level `-(N + 1)` the coefficients are those of the triangle. -/
theorem triangle_coefficients_outer (hN : -(N + 1) < (cornerCoord q).2) :
    triangleLead (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a =
        triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a ∧
      triangleZero (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a =
        triangleZero Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a := by
  have hm : (q, a.2) ∈ V₁ := h.fst.subset_source ⟨hq, ha⟩
  obtain ⟨-, -, he⟩ := h.glue_eventuallyEq (N := N) (T := T) h.fst.isOpen_source
    h.snd.isOpen_source hRN hT h.agree
  have hev := he (q, a.2) hm
    (Or.inr ⟨h.subset_extension hq, by rwa [h.eq_coordinate hq]⟩)
  simp only [triangleLead, triangleZero, GLUB.chartA, GLUB.chartB, GLUB.fibreDeriv,
    GLUB.baseDeriv, GLUB.flatDeriv, hev.mfderiv_eq, hev.eq_of_nhds, and_self]

/-- In the deep half they are those of the disc at the deep point, the term of order zero after
the derivative of the deep point. -/
theorem triangle_coefficients_deep (hR : (cornerCoord q).2 < -R)
    (hd : deepPoint N T g q ∈ strip) :
    triangleLead (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a =
        GLUB.chartA Φ₂ (fun _ => K (trianglePoint q)) (deepPoint N T g q, a.2) ∧
      triangleZero (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a =
        (GLUB.fibreDeriv Φ₂ (deepPoint N T g q, a.2)).inverse
            (GLUB.baseDeriv Φ₂ (deepPoint N T g q, a.2) (fderiv ℝ (deepPoint N T g) q (1, 0))) +
          GLUB.chartA Φ₂ (fun _ => K (trianglePoint q)) (deepPoint N T g q, a.2)
            ((GLUB.fibreDeriv Φ₂ (deepPoint N T g q, a.2)).inverse
              (GLUB.baseDeriv Φ₂ (deepPoint N T g q, a.2) (fderiv ℝ (deepPoint N T g) q (0, 1))))
        := by
  have hO := h.subset_extension hq
  have hg : (g q).2 < -R := by rwa [h.eq_coordinate hq]
  have hm : (deepPoint N T g q, a.2) ∈ V₂ := h.snd.subset_source ⟨hd, ha⟩
  obtain ⟨-, he, -⟩ := h.glue_eventuallyEq (N := N) (T := T) h.fst.isOpen_source
    h.snd.isOpen_source hRN hT h.agree
  exact chart_coefficients_of_eventuallyEq_comp (q := (q, a.2))
    ((h.contDiffAt_deepPoint hO hg).differentiableAt (by simp))
    ((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt
      (by simp))
    (h.snd.isInvertible _ hm) (he (q, a.2) hO hg hm) (K (trianglePoint q))

/-- **On the window** they are those of the disc at the turned strip, the term of order zero
multiplied by the inverse of the derivative of the coordinates there. -/
theorem triangle_coefficients_window [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {Jbc : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc)
    (hlo : -(2 * T + N + 3) < (cornerCoord q).2) (hhi : (cornerCoord q).2 < -(N + 2))
    (hK : K (trianglePoint q) = Jbc (cornerCoordinate q).1) :
    triangleLead (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a =
        TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (stripPointAtCorner T q) a ∧
      triangleZero (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a =
        Punctured.cornerFactor
          (TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (stripPointAtCorner T q) a)
          (cornerDerivative (cornerCoordinate q))⁻¹
          (TR.chartZero Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc)
            (stripPointAtCorner T q) a) := by
  have hR := h.fst.time_nonneg
  obtain ⟨hlt, hs, -⟩ := deep_facts hq (.inl (by linarith))
  have hd := deepPoint_eq_stripPointAtCorner h hq (by linarith) hlo.le hhi.le
  have hq' : stripPointAtCorner T q ∈ strip := ⟨hs.1, mem_univ _⟩
  have hm : (stripPointAtCorner T q, a.2) ∈ V₂ := h.snd.subset_source ⟨hq', ha⟩
  have hdQ := (h.contDiffAt_deepPoint (N := N) (T := T) (h.subset_extension hq)
    (show (g q).2 < -R by rw [h.eq_coordinate hq]; linarith)).differentiableAt (by simp)
  obtain ⟨-, hQ1, hQ2⟩ := fderivWithin_comp_stripPointAtCorner (f := id) hq hlt
    (show deepPoint N T g =ᶠ[𝓝[strip] q] id ∘ stripPointAtCorner T from
      eventually_deepPoint_eq h hq (by linarith) hlo hhi) differentiableWithinAt_id
  rw [hdQ.hasFDerivAt.hasFDerivWithinAt.fderivWithin (TR.uniqueDiffOn_strip q hq.1)] at hQ1 hQ2
  rw [fderivWithin_id (TR.uniqueDiffOn_strip _ hq')] at hQ1 hQ2
  obtain ⟨e₁, e₂⟩ := h.triangle_coefficients_deep (K := K) hRN hT hq ha (by linarith) (hd ▸ hq')
  rw [hd, hK] at e₁ e₂
  refine ⟨e₁, e₂.trans ?_⟩
  have hsq : ∀ w, GLUB.chartA Φ₂ (fun _ => Jbc (cornerCoordinate q).1)
      (stripPointAtCorner T q, a.2) (GLUB.chartA Φ₂ (fun _ => Jbc (cornerCoordinate q).1)
        (stripPointAtCorner T q, a.2) w) = -w :=
    GLUB.chartA_chartA (q := (stripPointAtCorner T q, a.2)) (fun _ _ => hJ.1 _ hq'.1) hq'.1
      (h.snd.isInvertible _ hm)
  set k := (cornerDerivative (cornerCoordinate q))⁻¹
  have hB : TR.chartZero Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (stripPointAtCorner T q) a =
      (GLUB.fibreDeriv Φ₂ (stripPointAtCorner T q, a.2)).inverse
        (GLUB.baseDeriv Φ₂ (stripPointAtCorner T q, a.2) ((1 : ℝ), (0 : ℝ))) +
        GLUB.chartA Φ₂ (fun _ => Jbc (cornerCoordinate q).1) (stripPointAtCorner T q, a.2)
          ((GLUB.fibreDeriv Φ₂ (stripPointAtCorner T q, a.2)).inverse
            (GLUB.baseDeriv Φ₂ (stripPointAtCorner T q, a.2) ((0 : ℝ), (1 : ℝ)))) := by
    simp only [TR.chartZero, GLUB.chartB, GLUB.chartA, ContinuousLinearMap.comp_apply, map_add,
      (h.snd.isInvertible _ hm).self_apply_inverse]
    rfl
  rw [hQ1, hQ2, hB, Punctured.cornerFactor_apply]
  rw [show TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (stripPointAtCorner T q) a =
    GLUB.chartA Φ₂ (fun _ => Jbc (cornerCoordinate q).1) (stripPointAtCorner T q, a.2) from rfl]
  simp only [ContinuousLinearMap.id_apply, map_add, map_smul, hsq]
  module

end IsJoinedCorner

end FarFloer.Signs

end
