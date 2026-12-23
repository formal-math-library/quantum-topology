/-
Lemmas only: the configurations of a diagram at the first vertex are glued with their signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.PairFraming
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BottomPieces
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.GluedSigns
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.VertexGluing
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.BottomGluing
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsIncoming

/-!
# Gluing with signs at the first vertex

A triangle of index zero of a regular family and a regular disc of index one that arrives at its
first vertex are pieces in joined chart families, the disc normalised by the value of a form.  So
the configuration is glued with the product of the two signs, which is its sign.

## Main results

* `FarFloer.Signs.isGluedWithSign_first`: one configuration at the first vertex.
* `FarFloer.Signs.hasGluedSigns_first`: gluing with signs at the first vertex.
-/

open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients Manifold3
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → N.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace N.Surface N.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
    (torus (range ∘ N.curve a)) e)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {G : Set (N.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)
include hp hp' hJij hJjl hJil hK hK𝒦

/-- **One configuration at the first vertex.**  A triangle of index zero of a regular family and a
counted disc that arrives at its first vertex are glued with the product of their signs. -/
theorem isGluedWithSign_first {x x' : N.Generator i j} {y : N.Generator j l}
    {v : N.Generator i l} {c : N.TriClass x' y v}
    (hc : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c) {φ : N.DiscClass x x'}
    (hφ : IsMaslovIndex (range ∘ N.curve i) (range ∘ N.curve j) φ 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin N.d → ℂ) (J i j) (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve j)) x.1 x'.1 φ)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) (J i j) (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve j)) x.1 x'.1 φ) (hwO : w ∈ O)
    (hc' : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      (spliceFirst φ c) 1)
    (hne : letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
      Duality.halfTurn w (vertexPoint 2) = u (vertexPoint 2) ∧
      (∃ s t, u (vertexReading 2 s t) ≠ u (vertexPoint (2 - 1))) ∧
        ∃ s t, Duality.halfTurn w (GLUB.stripPointIn s t) ≠
          Duality.halfTurn w (vertexPoint 0)) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsGluedWithSign (Subtype.val : triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K (spliceFirst φ c) →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)) 2 u (Duality.halfTurn w)
      (positiveTriangleCoordinates o p K (spliceFirst φ c) Subtype.val)
      (oab.diskSign (x := x) (y := x') (J i j) φ O * o.triangleSign K c u) := by
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have hpath : (Δ.pairData i j hij).IsPath (J i j) := hJij.path
  obtain ⟨F, hF, hI, hL, hs⟩ := exists_framing_of_pair (Δ.pairData i j hij) hpath
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hJ, m, P, p₀, ℓ, π, xD, ht, hd⟩ :=
    exists_bottomPieces Δ hij hjl hil hp hp' hJij hJjl hJil hK he o hK𝒦 hc hu hφ hw hO hwO
  exact isGluedWithSign_of_bottomPieces o hK𝒦 hp hp' hI hF hL hpath hs
    (isTriangleSetting_family Δ hij hjl hJij.path hJjl.path hJil.path hfam he)
    (isTriangleSetting_family Δ hij hjl hJij.path hJjl.path hJil.path hfam he)
    (isTriangleSpace_triangleModuli Δ hij hjl hil hp hp' hJij.path hJjl.path hJil.path hfam he
      (spliceFirst φ c))
    (exists_chart_triangleModuli Δ hij hjl hil hp hp' hJij hJjl hJil hK he hc') hJ hu hw ht hd
    (Δ.isVertexGluable_breaking_first hij hjl hil hp hp' hJij hJjl
      hJil
      (fun T _ => Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
      (fun T _ => Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
      hK he hc hu hφ hw)
    hne.1 hne.2.1 hne.2.2
    fun Φ Ψ V₀ W₀ ρ R h a r hr' hread => exists_section_triangleModuli Δ hij hjl hil hp'
      hJij.path hJjl.path hJil.path hfam he h a hr' hread

omit hp hp' hJij hJjl hJil hK hK𝒦 in
/-- **Gluing with signs at the first vertex.** -/
theorem hasGluedSigns_first : HasGluedSigns 2 := by
  intro _ n N Δ i j l hij hjl hil J hJij hJjl hJil K hK oab obc oac 𝒦 G o hK𝒦 m e he x y v c
    _ hc t ht hk
  have hneck := breakingDisc_neck hij hjl hil he t
  rcases t with ((⟨q, O, ⟨⟨c₀, hc₀⟩, a⟩⟩ | ⟨q, O, A⟩) | ⟨q, A, O⟩)
  rotate_left
  · simp [MultiDiagram.breakingVertex] at hk
  · simp [MultiDiagram.breakingVertex] at hk
  obtain ⟨hw, hwO⟩ := N.discRep_spec O
  subst ht
  exact isGluedWithSign_first Δ hij hjl hil (by norm_num) (by norm_num) hJij.toIsRegularPath
      hJjl.toIsRegularPath hJil.toIsRegularPath hK he o
    hK𝒦 hc₀.2.1 a.2 O.1.2.2 hw O.2.2 (hwO.symm ▸ IsTranslate.refl _) hc hneck

end FarFloer.Signs

end
