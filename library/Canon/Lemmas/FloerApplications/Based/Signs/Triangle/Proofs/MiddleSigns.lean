/-
Lemmas only: the configurations of a based diagram at the middle vertex are glued with their signs.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.PairFraming
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.MiddlePieces
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.SmallReadings
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.VertexGluing
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.EvenBreakingsIncoming
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.CornerCut
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.MiddleGluing

/-!
# Gluing with signs at the middle vertex, for based multi-diagrams

A triangle of index zero of a regular family of a based multi-diagram and a regular disc of index
one that arrives at its middle vertex lie in joined chart families there, so they are glued with
the product of their signs moved past the first corner, which is the sign of the configuration.

## Main results

* `FarFloer.Based.isGluedWithSign_middle`: one configuration at the middle vertex.
* `FarFloer.Based.hasHatGluedSigns_middle`: gluing with signs at the middle vertex.
-/

open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients
open SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → N.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace N.Surface N.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
    (torus (range ∘ N.curve a)) e)
  {oab : Systems (Δ.pairData i j hij)} {obc : Systems (Δ.pairData j l hjl)}
  {oac : Systems (Δ.pairData i l hil)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {G : Set (N.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)
include hp hp' hJij hJjl hJil hK hK𝒦

/-- **One configuration at the middle vertex.**  A triangle of index zero of a regular family and
a counted disc that arrives at its middle vertex are glued with the product of their signs, moved
past the first corner. -/
theorem isGluedWithSign_middle {x : N.Generator i j} {y y' : N.Generator j l}
    {v : N.Generator i l} {c₀ : N.TriClass x y' v}
    (hc₀ : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c₀ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c₀) {φ : N.DiscClass y y'}
    (hμ : IsMaslovIndex (range ∘ N.curve j) (range ∘ N.curve l) φ 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin N.d → ℂ) (J j l) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) y.1 y'.1 φ)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) (J j l) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) y.1 y'.1 φ) (hwO : w ∈ O)
    (hc : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      (spliceSecond φ c₀) 1)
    (hne : letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
      (∃ s t, u (vertexReading 1 s t) ≠ u (vertexPoint (1 - 1))) ∧
        ∃ s t, Duality.halfTurn w (GLUB.stripPointIn s t) ≠
          Duality.halfTurn w (vertexPoint 0)) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    Signs.IsGluedWithSign (Subtype.val : triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K (spliceSecond φ c₀) →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)) 1 u (Duality.halfTurn w)
      (Signs.positiveTriangleCoordinates o p K (spliceSecond φ c₀) Subtype.val)
      ((-1) ^ (o.degree x).val *
        (obc.diskSign (x := y) (y := y') (J j l) φ O * o.triangleSign K c₀ u)) := by
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hW, hcl, -, -⟩ := id hu
  obtain ⟨-, hWw, hqw, -⟩ := id hw
  obtain ⟨F, hF, hI, hL, hs⟩ := exists_framing_of_pair (Δ.pairData j l hjl) hJjl.path
  have hA := isTriangleSpace Δ hij hjl hil hp hp' hJij hJjl hJil hK he x y v (spliceSecond φ c₀)
  have hglue := Δ.isVertexGluable_breaking_second hij hjl hil hp hp' hJij.toIsRegularPath
    hJjl.toIsRegularPath hJil.toIsRegularPath
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
    (fun T _ => Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
    hK he (c' := c₀) hc₀ hu hμ hw
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, O₁, g, ρ, R, hJ, Qt, m, Qd, p₀, ℓ, π, xD, hQt, hQd⟩ :=
    exists_middlePieces Δ hij hjl hil hp hp' hJij hJjl hJil hK he o hK𝒦 hc₀ hu hμ hw hO hwO
  have hr := half_lt_self hJ.fst.radius_pos
  have hS := isTriangleSetting Δ hij hjl hil hJij hJjl hJil hK he x y v
  obtain ⟨M, C, B, r₀, hr₀, hcut⟩ := Signs.exists_corner_cut (d := N.d) o hK𝒦 hp hp' hI hF hL
    hJjl.path hs (isTriangleSetting Δ hij hjl hil hJij hJjl hJil hK he x y' v) hS hA hJ hr hW hcl
    hWw hqw hglue hQt hQd
  exact Signs.isGluedWithSign_of_joinedCorner o hK𝒦 hp hp' hS hA
    (exists_chart_triangleModuli Δ hij hjl hil hp hp' hJij hJjl hJil hK he hc) hJ
    hr (hW.apply_vertexPoint 1) hWw hQt hQd hglue hne.1 hne.2
    (fun Φ Ψ V₀ W₀ ρ' R' h a r hr' hread =>
      exists_section_of_readings Δ hij hjl hil hp' hJij hJjl hJil hK _ h a hr' hread)
    hr₀ hcut

omit hp hp' hJij hJjl hJil hK hK𝒦 in
/-- **Gluing with signs at the middle vertex.** -/
theorem hasHatGluedSigns_middle : HasHatGluedSigns 1 := by
  intro _ n N Δ i j l hij hjl hil J hJij hJjl hJil K hK oab obc oac 𝒦 G o hK𝒦 m e he x y v c
    _ hc t ht hk
  obtain ⟨-, hne₁, hne₂⟩ := breakingDisc_neck hij hjl hil he t
  rcases t with ((⟨q, O, A⟩ | ⟨q, O, ⟨⟨c₀, hc₀⟩, a⟩⟩) | ⟨q, A, O⟩)
  · simp [MultiDiagram.breakingVertex] at hk
  · obtain ⟨hw, hwO⟩ := N.discRep_spec O
    subst ht
    exact isGluedWithSign_middle Δ hij hjl hil (by norm_num) (by norm_num) hJij hJjl hJil hK he o
      hK𝒦 hc₀.2.1 a.2 O.1.2.2 hw O.2.2 (hwO.symm ▸ IsTranslate.refl _) hc ⟨hne₁, hne₂⟩
  · simp [MultiDiagram.breakingVertex] at hk

end FarFloer.Based

end
