/-
Lemmas only: gluing with signs at the three vertices gives the signed ends of based triangles.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.DiagramSpace

/-!
# The signed ends of based triangles from the three vertices

The coordinates of sign one orient the triangles of each class of index one of a regular family and
those of index zero have signs, so all that the signed ends of a based multi-diagram ask for is the
gluing of the configurations at each vertex with their signs (Ozsváth and Szabó, proof of
Theorem 8.12, with signs).

## Main results

* `FarFloer.Based.HasHatGluedSigns`: the input at one vertex.
* `FarFloer.Based.hasHatSignedEnds_of_gluedSigns`: the signed ends.
-/

open Set Metric HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Based

/-- Over good paths and a regular family of a based multi-diagram every configuration at the vertex
`k` over a class of index one that is zero at the basepoints is glued with its sign, read in the
coordinates of sign one. -/
def HasHatGluedSigns (k : Fin 3) : Prop :=
  ∀ [Fact ((1 : ℝ≥0∞) ≤ 4)] (n : ℕ) (D : MultiDiagram n) (Δ : MultiAnalyticData D) (i j l : Fin n)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (J : Fin n → Fin n → D.PathOn),
    Δ.IsGoodPath 4 i j hij (J i j) → Δ.IsGoodPath 4 j l hjl (J j l) →
    Δ.IsGoodPath 4 i l hil (J i l) → ∀ K, Δ.IsRegularFamily 4 J i j l K →
    ∀ (oab : Systems (Δ.pairData i j hij)) (obc : Systems (Δ.pairData j l hjl))
      (oac : Systems (Δ.pairData i l hil))
      (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
      (G : Set (D.Generator i j))
      (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G), K ∈ 𝒦 →
    ∀ (m : ℕ) (e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin m))
      (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve a)) e)
      (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (c : D.TriClass x y v),
      IsWFreeTriangle D.w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 1 →
      ∀ t : D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K)
          x y v,
        D.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K) t = c →
        D.breakingVertex t = k →
        letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
          (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
        Signs.IsGluedWithSign (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c →
            C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
          (D.breakingVertex t) (D.breakingPoint (fun _ _ _ _ a => a.1) t) (D.breakingDisc t)
          (Signs.positiveTriangleCoordinates o 4 K c Subtype.val) (breakingSign o K t)

/-- **The signed ends.**  Gluing with signs at the three vertices gives the signed ends of the hat
triangle maps. -/
theorem hasHatSignedEnds_of_gluedSigns (h : ∀ k, HasHatGluedSigns k) : HasHatSignedEnds := by
  intro _ n D Δ i j l hij hjl hil J hJij hJjl hJil K hK oab obc oac 𝒦 G o hKmem
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  have htri := fun x y v ψ (_ : IsWFreeTriangle D.w ψ) hψ u hu =>
    exists_hasTriangleSign_of_regular Δ hij hjl hil hp hp' hJij hJjl hJil hK x y v ψ o hKmem
      hψ (u := u) hu
  exact ⟨hasSignedBreakings_of_oriented Δ hij hjl hil hp hp' hJij hJjl hJil hK o he htri
    fun x y v c hfree hc => ⟨_,
      isOrientingFamily_positive Δ hij hjl hil hp hp' hJij hJjl hJil hK he x y v c o hKmem hc,
      fun t ht => h _ n D Δ i j l hij hjl hil J hJij hJjl hJil K hK oab obc oac 𝒦 G o hKmem m e he
        x y v c hfree hc t ht rfl⟩, htri⟩

end FarFloer.Based

end
