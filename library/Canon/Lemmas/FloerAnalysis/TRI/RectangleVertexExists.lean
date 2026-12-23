/-
Glued zeros near a rectangle with a disc at an infinite end as members of the space of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandZeros
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexEndSet
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexGlue

/-!
# Members from glued zeros

A zero of the band equation in a chart family glued at an infinite end of the strip is read from a
map with the boundary of a rectangle of the nearby height that is holomorphic inside.  When such
maps are smooth up to the edges and those near the splice have one class, it is a member of the
space of rectangles of that class (Ozsváth and Szabó, proof of Theorem 8.16).

## Main results

* `FloerAnalysis.IsJoinedRectangleVertex.exists_member_of_frame_zero`: zeros give members.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter
open HeegaardFloer (strip diskExtension)

noncomputable section

namespace FloerAnalysis

open Punctured
open GLUB (stripPointIn)

namespace IsJoinedRectangleVertex

variable {j : Bool} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Ta Tb Tc Td : Set X} {h ρ R r c₀ : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {U D : C(closedBall (0 : ℂ) 1, X)}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
  {k : RectangleClass Ta Tb Tc Td (bif j then w else x) y z (bif j then v else w)}

include H in
/-- **Zeros give members.**  A small zero of the band equation in the glued family whose maps are
near the splice is read from a rectangle of the class, when the families have coefficients,
rectangles holomorphic inside are smooth up to the edges, and those near the splice have the
class. -/
theorem exists_member_of_frame_zero (hr : r < ρ) (hCj : C j = {0, h}) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : |c₀| < bandRadius h)
    (hab : ∀ᶠ T in atTop, ∃ R', IsPuncturedCoeff ({0, h} : Finset ℝ)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (rectangleLead h (glueVertex j T Φ) fun _ => J)
      (rectangleZero h (glueVertex j T Φ) fun _ => J))
    (hsq : ∀ L > (0 : ℝ), ∀ w ∈ ball (0 : ℂ) 1, ∀ (q : X)
      (ζ : TangentSpace 𝓘(ℝ, Fin d → ℂ) q), J (L, w) q (J (L, w) q ζ) = -ζ)
    (hreg : ∀ L > (0 : ℝ), ∀ u : C(closedBall (0 : ℂ) 1, X),
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * L)) Ta Tb Tc Td (bif j then w else x) y z
        (bif j then v else w)) u →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) →
      (∀ w ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) w Complex.I =
          J (L, w) (diskExtension u w)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) w (1 : ℂ))) →
      IsHolomorphicRectangle Ta Tb Tc Td L (fun w => J (L, w)) (diskExtension u))
    (hclass : ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ)
      (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td (bif j then w else x)
        y z (bif j then v else w)) u), |ℓ - (h + c₀)| ≤ e →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn j u (stripPointIn s t))
        (GLUB.splice (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      rectangleClassAt (tanh_heights hℓ) u hu = k) :
    ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (δ : ℝ) (ξ : PuncturedSections d (hC j) p),
      |δ - c₀| ≤ e → (∀ q, ‖rep ξ q‖ ≤ r) →
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, δ), ξ) = 0 →
      (∀ u' : C(closedBall (0 : ℂ) 1, X),
        (∀ q ∈ rectangleStrip h,
          stripForm u' (bandPoint h δ q) = glueVertex j T Φ (q, rep ξ q)) →
        ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn j u' (stripPointIn s t))
          (GLUB.splice (fun s t => frameTurn j U (stripPointIn s t))
            (fun s t => frameTurn j D (stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      ∃ a : rectangleModuli J k, a.1.1 = h + δ ∧ ∀ q ∈ rectangleStrip h,
        stripForm a.1.2 (bandPoint h δ q) = glueVertex j T Φ (q, rep ξ q) := by
  obtain ⟨e₁, he₁, T₁, hclass⟩ := hclass
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hab
  refine ⟨min e₁ ((bandRadius h - |c₀|) / 2), lt_min he₁ (by linarith),
    max T₁ (max T₂ (|h| + R + 1)), fun T hT δ ξ hδ hξ h0 hclose => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hT
  obtain ⟨hT₁, hT₂', hTR⟩ := hT
  have key : ∀ {C' : Finset ℝ} (hC' : IsSpaced C') (ξ : PuncturedSections d hC' p),
      C' = {0, h} → (∀ q, ‖rep ξ q‖ ≤ r) →
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, δ), ξ) = 0 →
      (∀ u' : C(closedBall (0 : ℂ) 1, X),
        (∀ q ∈ rectangleStrip h,
          stripForm u' (bandPoint h δ q) = glueVertex j T Φ (q, rep ξ q)) →
        ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn j u' (stripPointIn s t))
          (GLUB.splice (fun s t => frameTurn j U (stripPointIn s t))
            (fun s t => frameTurn j D (stripPointIn s t)) 0 (2 * T) s t) ≤ e₁) →
      ∃ a : rectangleModuli J k, a.1.1 = h + δ ∧ ∀ q ∈ rectangleStrip h,
        stripForm a.1.2 (bandPoint h δ q) = glueVertex j T Φ (q, rep ξ q) := by
    rintro C' hC' ξ rfl hξ h0 hclose
    have hδr : |δ| < bandRadius h := by
      linarith [abs_sub_abs_le_abs_sub δ c₀, hδ.trans (min_le_right _ _)]
    have hpos : 0 < h + δ := by
      linarith [(add_mem_Icc_of_abs_lt_bandRadius hδr).1, H.rectangle.height_pos]
    obtain ⟨R', hR'⟩ := hT₂ T hT₂'.le
    obtain ⟨u, ⟨-, hu, hhol⟩, hband⟩ :=
      (H.isRectangleChart_glue hTR.le).exists_smoothRectangle_of_band_zero
        (c := (0 : EuclideanSpace ℝ (Fin 0))) hp hp' hδr hR' ⟨mem_univ _, abs_lt.1 hδr⟩
        (hsq _ hpos) (hreg _ hpos) ⟨r, hr, hξ⟩ h0
    refine ⟨⟨(h + δ, u), hpos, hu, hhol, hclass T hT₁ _ hpos u hu ?_ (hclose u hband.2)⟩, rfl,
      hband.2⟩
    rw [add_sub_add_left_eq_sub]
    exact hδ.trans (min_le_left _ _)
  exact key (hC j) ξ hCj hξ h0 fun u' hu' s t => (hclose u' hu' s t).trans (min_le_left _ _)

end IsJoinedRectangleVertex

end FloerAnalysis
