/-
The rectangles near a pair of triangles at small heights are regular in the turned frame.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndRegular
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLowerNeckEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedIndex

/-!
# Regular rectangles near a pair of triangles at small heights

A rectangle of small height near two regular triangles of index zero of the second kind is, turned,
a zero of large height in the glued chart family at which the linearisation at fixed height is
bijective.  So it is a regular rectangle of index zero of the turned family (Ozsváth and Szabó,
§8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_forall_isRegularRectangle_of_mem_lowerNeckEndSet`: the
  regularity.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter Topology MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {Jij Jjl Jjo Jlo Jio : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}

/-- **The rectangles near a pair of regular rigid triangles of the second kind are regular** in the
turned frame.

Route: in the glued chart family of the turned pieces the linearisation at fixed height is
bijective, and the index of the turned spliced class is zero. -/
theorem exists_forall_isRegularRectangle_of_mem_lowerNeckEndSet (hij : i ≠ j) (hjl : j ≠ l)
    (hjo : j ≠ o) (hlo : l ≠ o) (hio : i ≠ o)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJjo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjo)
    (hJlo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jlo)
    (hJio : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jio)
    {F₃ : TriangleFamilySpace (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T}
    {F₄ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef₃ : HasTriangleCoefficients (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T)
    (hcoef₄ : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T)
    (hfred₃ : HasTriangleFredholm (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T p)
    (hfred₄ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T p)
    (hindex₃ : HasTriangleFredholmIndex (range ∘ D.curve j) (range ∘ D.curve l)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T p)
    (hindex₄ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T p)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {σ : ℝ → ℝ} {Jr : RectangleFields D.Surface D.d}
    (hcoef : HasRectangleCoefficients (D.curve j) (D.curve l) (D.curve o) (D.curve i)
      Δ.nearDiagonal Δ.metric (turnedPaths P)
      (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0]))
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr) {η : ℝ} (hη : 0 < η)
    (hJlow : ∀ h, 0 < h → h < η → ∀ ζ, (h, ζ) ∈ rectangleDomain →
      Jr (h, ζ) = flippedFamily h F₃.1 F₄.1 ζ)
    {x y z v w : SymmetricProductSpace D.Surface D.d}
    {k₃ : TriangleClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) y z w}
    {k₄ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve o)) x w v}
    (hμ₃ : IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) k₃ 0)
    (hμ₄ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) k₄ 0)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v}
    (hk : spliceSecondPair k₃ k₄ = k)
    {U U' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₃.1 k₃)
    (hU' : U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₄.1 k₄)
    (hreg₃ : IsRegularTriangle p F₃.1 (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) y z w U)
    (hreg₄ : IsRegularTriangle p F₄.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve o)) x w v U')
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    ∃ ε > 0, ∀ a ∈ lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U
        (turnedUpperTriangle U') ε,
      IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
        (turnPair a.1) := by
  have hJrT := hJr.moved.turned
  have hμ : Polygon.IsRectangleClassIndex (D.curve j) (D.curve l) (D.curve o) (D.curve i)
      (turnClass k) 0 := by
    subst hk
    exact Polygon.IsRectangleClassIndex.turnClass (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve o) (D.transverse i j hij) (D.transverse i o hio) (by
      simpa using Polygon.isRectangleClassIndex_spliceSecondPair (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
        (D.transverse i j hij) (D.transverse j l hjl) (D.transverse j o hjo) (D.transverse l o hlo)
        (D.transverse i o hio) hμ₃ hμ₄)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, Q, h⟩ := Δ.exists_turnedNeckPieces hij hjl hjo hlo
    hio hJij hJjl hJjo hJlo hJio hp hp' hcoef₃ hcoef₄ hfred₃ hfred₄ hindex₃ hindex₄ hμ₃ hμ₄ hU hU'
    hreg₃ hreg₄
  obtain ⟨R₀, B, hR₀, hB, -⟩ := Δ.exists_turnedNeckModel hij hjl hjo hlo hη hJlow h
  obtain ⟨hw₁, -⟩ := id hU
  obtain ⟨hw', -⟩ := id hU'
  have hw₂ := hw'.rotate.rotate
  obtain ⟨ε, hε, hreg⟩ := Δ.exists_forall_isRegularRectangle_of_pieces hjl hlo hio.symm hij.symm hp
    hp' (isNearlySymmetricPathFor_turnedPaths hP) hcoef hJrT (TJ := 0)
    (K := fun S ζ => turnedFamily Jr (2 * S, ζ)) (fun _ _ _ _ => rfl) h hR₀ hB
    ((hw₂.1 _ (by simp [vertexPoint])).trans (hw₁.2.2.1 _ (by simp [vertexPoint])).symm) hμ he
  exact ⟨ε, hε, fun a ha => hreg (turnHomeomorph k a) ha⟩

end MultiAnalyticData

end FloerAnalysis
