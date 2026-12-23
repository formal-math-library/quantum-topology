/-
Lemmas only: gluing with signs at the three vertices gives the signed ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedTriangles
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.RigidTriangle
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.GluedSigns
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsTop
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedEndsAssembly.Basic

/-!
# The signed ends from the three vertices

The triangles of index zero of a regular family are signed, as their linearised equations are
bijections, and those of index one are oriented by the coordinates of sign one.  So once the
configurations at each vertex are glued with their signs, the signs of the ends add up to zero
(Ozsváth and Szabó, Theorem 8.12, with signs).

## Main results

* `FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily`: rigid triangles are signed.
* `FarFloer.Signs.hasSignedEnds_of_gluedSigns`: the signed ends.
-/

open Set Metric HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → N.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
include hp hp' hJij hJjl hJil hK

end FarFloer.Signs

namespace FarFloer.Signs

/-- **Signed ends from the three vertices.** -/
theorem hasSignedEnds_of_gluedSigns (h : ∀ k, HasGluedSigns k) : HasSignedEnds := by
  intro _ n N Δ i j l hij hjl hil J hJij hJjl hJil K hK oab obc oac 𝒦 G o hKmem
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have htri := fun (x : N.Generator i j) (y : N.Generator j l) (v : N.Generator i l)
      (ψ : N.TriClass x y v) (_ : IsWFreeTriangle N.w ψ)
      (hμ : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0) u
      (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ) =>
    exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp hp' hJij.toIsRegularPath
      hJjl.toIsRegularPath hJil.toIsRegularPath hK o hKmem hμ hu
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  refine ⟨hasSignedBreakings_of_oriented Δ hij hjl hil hp hp' hJij hJjl hJil hK o he htri
    fun x y v c hfree hc => ?_, htri⟩
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  exact ⟨positiveTriangleCoordinates o 4 K c Subtype.val,
    isOrientingFamily_triangleModuli Δ hij hjl hil hp hp' hJij.path hJjl.path hJil.path hfam he o
      hKmem hreg c hc, fun t ht =>
    h _ n N Δ i j l hij hjl hil J hJij hJjl hJil K hK oab obc oac 𝒦 G o hKmem m e he x y v c
      hfree hc t ht rfl⟩

end FarFloer.Signs

end
