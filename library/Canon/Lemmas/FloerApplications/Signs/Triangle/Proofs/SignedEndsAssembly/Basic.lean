/-
First lemmas: the signed ends from the three vertices.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.RigidTriangle
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsTop

/-!
# The signed ends from the three vertices: first lemmas

## Main results

* `FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily`: rigid triangles are signed.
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

/-- **The triangles of index zero of a regular family have signs.** -/
theorem exists_hasTriangleSign_of_isRegularFamily
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
    {G : Set (N.Generator i j)}
    (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G) (hKmem : K ∈ 𝒦)
    {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l} {ψ : N.TriClass x y v}
    (hμ : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ) : ∃ ε, o.HasTriangleSign K ψ u ε := by
  by_contra hG
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨-, T, -, hfam⟩ := id hK
  have hS := isTriangleSetting_family Δ hij hjl hJij.path hJjl.path hJil.path hfam he
    (x := x) (y := y) (v := v)
  have hA := isTriangleSpace_triangleModuli Δ hij hjl hil hp hp' hJij.path hJjl.path hJil.path
    hfam he ψ
  obtain ⟨hsm, Ku, hKu, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) hfam hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ :=
    Δ.exists_sectionChart_triangle hij hjl hil hJil.path (he i l hil) hp' hu.choose hsm hKu hpc
  have hb := Δ.bijective_linearisation_of_index_zero hij hjl hil hp hp' hJij
    hJjl hJil
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
    (fun T _ => Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
    hK hμ hu hc hξ
  rw [← (contDiffAt_triangleEquation hS hp hp' hc
    (exists_norm_rep_le_of_isTriangleSection hc hξ)).2] at hb
  obtain ⟨ε, -, hε, -⟩ := exists_hasTriangleSign_of_bijective o hS hKmem hp hp' hu hc hξ
    (hA.good _ _ _ _ _ _ hc ⟨u, hu⟩ ξ hξ) hb
  exact hG ⟨ε, hε⟩

end FarFloer.Signs

end
