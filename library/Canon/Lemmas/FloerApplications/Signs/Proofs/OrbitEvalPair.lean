/-
Lemmas only: two regular discs of a diagram as evaluated pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitEvalDisc
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit

/-!
# Two regular discs as evaluated pieces

Two consecutive regular discs of index one of a pointed diagram lie in joined chart families,
so they are evaluated pieces with the signs of their orbits.

## Main results

* `FarFloer.Signs.exists_isEvalPair`: the pieces.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {E : Type*} [MetricSpace E] {e : SymmetricProductSpace D.Surface D.d → E}

/-- **Two discs.**  Two consecutive regular discs of index one are evaluated pieces in joined
chart families, with the signs of their orbits. -/
theorem exists_isEvalPair (he : Topology.IsEmbedding e) (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J) {x y z : D.Generator}
    {φ₁ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
    {φ₂ : WhitneyClass (lowerTorus D) (upperTorus D) y.1 z.1}
    (hμ₁ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₁ 1)
    (hμ₂ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1)
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₁ : u₁ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 y.1 φ₁)
    (hu₂ : u₂ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) y.1 z.1 φ₂)
    (hr₁ : IsRegularDisc p J (lowerTorus D) (upperTorus D) x.1 y.1 u₁)
    (hr₂ : IsRegularDisc p J (lowerTorus D) (upperTorus D) y.1 z.1 u₂)
    {O₁ O₂ : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO₁ : O₁ ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 y.1 φ₁)
    (hO₂ : O₂ ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) y.1 z.1 φ₂)
    (huO₁ : u₁ ∈ O₁) (huO₂ : u₂ ∈ O₂) :
    letI := he.comapMetricSpace e
    ∃ (Kj : ℝ) (hW : GLUA.IsJetSpace (StripSections D.d p) GLUA.isTimeInvariant_strip Kj)
      (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
      (Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ)
      (V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
      (W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R R' r : ℝ)
      (P₁ P₂ : GLUA.Piece hW) (p₁ p₂ : ℝ × ℝ) (ℓ₁ ℓ₂ : (Fin D.d → ℂ) →L[ℝ] ℝ),
      IsEvalPair (lowerTorus D) (upperTorus D) x.1 y.1 z.1 J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r
        P₁ P₂ u₁ u₂ p₁ p₂ ℓ₁ ℓ₂ ∧
      Orientation.familySign o φ₁ (memberRep Φ₁ (fun _ => J) (CR.rep P₁.sol)) (fun _ => J)
        (evalBorder p₁ ℓ₁) = o.diskSign (x := x) (y := y) J φ₁ O₁ ∧
      Orientation.familySign o φ₂ (memberRep Φ₂ (fun _ => J) (CR.rep P₂.sol)) (fun _ => J)
        (evalBorder p₂ ℓ₂) = o.diskSign (x := y) (y := z) J φ₂ O₂ ∧
      (∃ k, HasDerivAt (fun h => Ψ₁ (p₁, stripForm u₁ (p₁.1, p₁.2 + h))) k 0 ∧ 0 < ℓ₁ k) ∧
      ∃ k, HasDerivAt (fun h => Ψ₂ (p₂, stripForm u₂ (p₂.1, p₂.2 + h))) k 0 ∧ 0 < ℓ₂ k := by
  have hd₁ := (mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu₁
  have hd₂ := (mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu₂
  obtain ⟨hsm₁, hends₁⟩ := hasSmoothDiscs A x y ⟨J, hJ⟩ u₁ hd₁.1
  obtain ⟨hsm₂, hends₂⟩ := hasSmoothDiscs A y z ⟨J, hJ⟩ u₂ hd₂.1
  have hne₁ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 hμ₁ one_ne_zero hd₁.1.1 hu₁.2.2.1
  have hne₂ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses y.2 hμ₂ one_ne_zero hd₂.1.1 hu₂.2.2.1
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  have hscaled := fun c (hc : c ∈ Icc (0 : ℝ) 1) =>
    h𝒥 _ (A.toNearlySymmetricData.isPath_scaledPath hJ hc)
  have hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := D.d) (X := SymmetricProductSpace D.Surface D.d) J ▸
      hscaled 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hc₁⟩, ξ₂, hξ₂, hc₂⟩ :=
    GLUA.exists_joinedChart_diagram A p ⟨J, hJ⟩ x y z hd₁.1.1 hsm₁ hends₁ hd₂.1.1 hsm₂ hends₂
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  have hρ := hj.fst.radius_pos
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  obtain ⟨P₁, P₂, p₁, p₂, ℓ₁, ℓ₂, hP, hsg₁, hsg₂, hk₁, hk₂⟩ :=
    exists_isEvalPair_of_joinedChart (o := o) (a := x) (b := y) (c := z) (hW := hW) hI hF hp hp'
      (isStraightJoining_const A.toNearlySymmetricData hJ 0) (h𝒥 J hJ) hscaled hu₁ hu₂ hsm₁ hsm₂
      hends₁ hends₂ hne₁ hne₂ hO₁ hO₂ huO₁ huO₂ hj hξ₁ hξ₂ hc₁ hc₂
      (GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J, hJ⟩) hp hp'
        (A.hasDiscIndex hp hp') hμ₁ hu₁ hr₁ hj.fst hW (half_lt_self hρ) fun q hq =>
          ⟨(hξ₁.eq_inverse hj.fst hq).1,
            (hξ₁.eq_inverse hj.fst hq).2.symm ▸ (hc₁ q).trans (by linarith)⟩)
      (GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J, hJ⟩) hp hp'
        (A.hasDiscIndex hp hp') hμ₂ hu₂ hr₂ hj.snd hW (half_lt_self hρ) fun q hq =>
          ⟨(hξ₂.eq_inverse hj.snd hq).1,
            (hξ₂.eq_inverse hj.snd hq).2.symm ▸ (hc₂ q).trans (by linarith)⟩)
  exact ⟨Kj, hW, Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, R + 1, ρ / 2, P₁, P₂, p₁, p₂, ℓ₁, ℓ₂,
    hP, hsg₁, hsg₂, hk₁, hk₂⟩

end FarFloer.Signs

end
