/-
Lemmas only: the necks of the configurations of a based multi-diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.SignedEndsAssembly
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.EvenBreakingsIncoming

/-!
# Configurations as necks, for based multi-diagrams

The results of `Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.VertexGluing` that concern the
diagram, for a based multi-diagram: a configuration at any of the three vertices has two
non-constant pieces at its neck, and the triangles of a class of index one form a curve.

## Main results

* `FarFloer.Based.exists_chart_triangleModuli`: the curve.
* `FarFloer.Based.breakingDisc_neck`: the node and the two pieces.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}

omit [FiniteDimensional ℝ W] in
include hij hjl hil he in
/-- The disc of a configuration starts at the vertex of the triangle, and neither piece is constant
on its side of the neck. -/
theorem breakingDisc_neck {Jab Jbc Jac : D.PathOn}
    (t : D.TriangleBreakings Jab Jbc Jac (i := i) (j := j) (l := l) (fun _ _ _ _ => True) 0
      (D.ModuliPoints K) x y v) :
    D.breakingDisc t (vertexPoint 2) =
        D.breakingPoint (fun _ _ _ _ a => a.1) t (vertexPoint (D.breakingVertex t)) ∧
      (∃ s r, D.breakingPoint (fun _ _ _ _ a => a.1) t (vertexReading (D.breakingVertex t) s r) ≠
        D.breakingPoint (fun _ _ _ _ a => a.1) t (vertexPoint (D.breakingVertex t - 1))) ∧
      ∃ s r, D.breakingDisc t (GLUB.stripPointIn s r) ≠ D.breakingDisc t (vertexPoint 0) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have h := D.breakingDisc_spec (fun _ _ _ _ a => a.1) (fun _ _ _ _ a => ⟨a.2.fst, a.2.snd.1⟩)
    hij hjl hil t
  obtain ⟨R, hR⟩ := (hasLimits_vertexReading (D.breakingPoint (fun _ _ _ _ a => a.1) t)
    (D.breakingVertex t)).atTop _ (dist_pos.2 h.2.1)
  refine ⟨h.2.2.1, ⟨0, R, fun hc => ?_⟩,
    GLUB.exists_stripCurve_ne (e := id) Function.injective_id h.2.2.2.2 _⟩
  have h' := hR 0 R le_rfl
  rw [hc] at h'
  exact lt_irrefl _ h'

include hij hjl hil hp hp' hJij hJjl hJil hK he

/-- The triangles of a class of index one of a regular family form a curve. -/
theorem exists_chart_triangleModuli {k : D.TriClass x y v}
    (hk : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1)
    (a : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) :
    ∃ θ : OpenPartialHomeomorph (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) ℝ, a ∈ θ.source := by
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  obtain ⟨c, hc⟩ := Δ.exists_chart_regularTriangle (J := ⟨K, hfam⟩) (n := 1) hij hjl hil
    hJij.path hJjl.path hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
    (Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
    (Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T) hreg
    (by exact_mod_cast hk) a
  exact ⟨c.trans ((PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans
    (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hc⟩

end FarFloer.Based

end
