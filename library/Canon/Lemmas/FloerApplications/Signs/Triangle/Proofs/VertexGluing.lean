/-
Lemmas only: the configurations of a multi-diagram are necks, at every vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedBreakings

/-!
# Configurations as necks

A configuration at any of the three vertices is a triangle and a disc, neither constant on its
side of the node they share, and, over regular paths and a regular family, the triangles of a
class of index one form a curve.  These are inputs that gluing with signs needs from the diagram
at each vertex.

## Main results

* `FarFloer.Signs.exists_chart_triangleModuli`: the curve.
* `FarFloer.Signs.breakingDisc_neck`: the node and the two pieces.
-/

open Set Metric Filter HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence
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
  {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l}

omit [FiniteDimensional ℝ W] in
include hij hjl hil he in
/-- The disc of a configuration starts at the vertex of the triangle, and neither piece is constant
on its side of the neck. -/
theorem breakingDisc_neck {Jab Jbc Jac : N.PathOn}
    (t : N.TriangleBreakings Jab Jbc Jac (i := i) (j := j) (l := l) (fun _ _ _ _ => True) 0
      (N.ModuliPoints K) x y v) :
    N.breakingDisc t (vertexPoint 2) =
        N.breakingPoint (fun _ _ _ _ a => a.1) t (vertexPoint (N.breakingVertex t)) ∧
      (∃ s r, N.breakingPoint (fun _ _ _ _ a => a.1) t (vertexReading (N.breakingVertex t) s r) ≠
        N.breakingPoint (fun _ _ _ _ a => a.1) t (vertexPoint (N.breakingVertex t - 1))) ∧
      ∃ s r, N.breakingDisc t (GLUB.stripPointIn s r) ≠ N.breakingDisc t (vertexPoint 0) := by
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have h := N.breakingDisc_spec (fun _ _ _ _ a => a.1) (fun _ _ _ _ a => ⟨a.2.fst, a.2.snd.1⟩)
    hij hjl hil t
  obtain ⟨R, hR⟩ := (hasLimits_vertexReading (N.breakingPoint (fun _ _ _ _ a => a.1) t)
    (N.breakingVertex t)).atTop _ (dist_pos.2 h.2.1)
  refine ⟨h.2.2.1, ⟨0, R, fun hc => ?_⟩,
    GLUB.exists_stripCurve_ne (e := id) Function.injective_id h.2.2.2.2 _⟩
  have h' := hR 0 R le_rfl
  rw [hc] at h'
  exact lt_irrefl _ h'

include hij hjl hil hp hp' hJij hJjl hJil hK he

/-- The triangles of a class of index one of a regular family form a curve. -/
theorem exists_chart_triangleModuli {k : N.TriClass x y v}
    (hk : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) k 1)
    (a : triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k) :
    ∃ θ : OpenPartialHomeomorph (triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k) ℝ, a ∈ θ.source := by
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  obtain ⟨c, hc⟩ := Δ.exists_chart_regularTriangle (J := ⟨K, hfam⟩) (n := 1) hij hjl hil
    hJij.path hJjl.path hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
    (Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
    (Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T) hreg
    (by exact_mod_cast hk) a
  exact ⟨c.trans ((PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans
    (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hc⟩

end FarFloer.Signs

end
