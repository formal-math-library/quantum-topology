/-
Lemmas only: the triangles of one class of a based triple as a space of triangles.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.SignedBreakings
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleRegularity
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.ModuliSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.RigidChart
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.RigidTriangle

/-!
# Spaces of triangles of based multi-diagrams

The holomorphic triangles of one class of a regular family of a based multi-diagram are a space of
triangles for the setting of the family.  So the coordinates of sign one orient those of a class of
index one, and those of a class of index zero have signs (Ozsváth and Szabó, proof of
Theorem 8.12, with signs).

## Main results

* `FarFloer.Based.isTriangleSetting`: the setting.
* `FarFloer.Based.isTriangleSpace`: the space.
* `FarFloer.Based.isOrientingFamily_positive`: the coordinates of sign one orient it.
* `FarFloer.Based.exists_hasTriangleSign_of_regular`: rigid triangles have signs.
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
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)

include hij hjl hil hJij hJjl hJil hK

/-- **The setting of a regular family.** -/
theorem isTriangleSetting :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    Signs.IsTriangleSetting (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 (J i j) (J j l) (J i l) K := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨-, T, -, hfam⟩ := id hK
  exact Signs.isTriangleSetting_of_ends x.2 y.2 v.2 hJij.path.1 hJjl.path.1 hJil.path.1 hfam.1
    (fun z hz => (hfam.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hfam.2.2.1 hfam.2.2.2.1
    hfam.2.2.2.2 fun Φ Ψ V W ρ R h =>
      (Δ.hasTriangleCoefficients hij hjl (J i j) (J j l) (J i l) T).exists_const h ⟨K, hfam⟩ 0

variable [FiniteDimensional ℝ W] (c : D.TriClass x y v)

include hp hp'

/-- **The space of the triangles of one class of a regular family.** -/
theorem isTriangleSpace :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    Signs.IsTriangleSpace p K c (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨-, T, hT, hfam⟩ := id hK
  refine Signs.isTriangleSpace_subtype (fun u hu => ⟨hu.fst, hu.snd.1⟩)
    (fun u hu => Δ.isSmoothTriangle_of_mem (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path
      hJil.path hu)
    (fun z hz => (hfam.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩)
    (fun Φ Ψ V W ρ R hc u hu ξ hξ => ?_) fun Φ Ψ V W ρ R hc u hu ξ hξ O hO =>
      Δ.eventually_exists_section (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path hJil.path he
        hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
        (Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T) hc hu hξ hO
  obtain ⟨hsm, hx, hy, hv⟩ := Δ.triangle_regularity hij hjl hil hJij.path hJjl.path hJil.path hfam
    hu
  exact Signs.rep_mem_triangleSections_of_triangle hc hsm hx hy hv hξ

omit [FiniteDimensional ℝ W] hp hp' in
/-- A triangle of a regular family is smooth off the vertices. -/
private theorem isSmoothTriangle_of_regular
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c) :
    IsSmoothTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K x.1 y.1 v.1 u := by
  obtain ⟨-, T, -, hfam⟩ := id hK
  exact Δ.isSmoothTriangle_of_mem (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path hJil.path hu

variable {oab : Systems (Δ.pairData i j hij)} {obc : Systems (Δ.pairData j l hjl)}
  {oac : Systems (Δ.pairData i l hil)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G) (hKmem : K ∈ 𝒦)

include hKmem

/-- **The coordinates of sign one orient a class of index one.** -/
theorem isOrientingFamily_positive
    (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 1) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    GLUB.IsOrientingFamily (Signs.positiveTriangleCoordinates o p K c
      (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hS := isTriangleSetting Δ hij hjl hil hJij hJjl hJil hK he x y v
  refine Signs.isOrientingFamily_positiveTriangleCoordinates hS
    (isTriangleSpace Δ hij hjl hil hp hp' hJij hJjl hJil hK he x y v c) hKmem hp hp' fun u => ?_
  obtain ⟨hreg, T, -, hfam⟩ := id hK
  obtain ⟨hW, hcls, -⟩ := id u.2
  exact Signs.exists_regular_chart hS hp hp' (hreg _ _ _ _ u.1 u.2) fun Φ Ψ V W ρ R h ξ hξ =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T ⟨K, hfam⟩
      _ _ _ u.1 (isSmoothTriangle_of_regular Δ hij hjl hil hJij hJjl hJil hK x y v c u.2) hW 1
      (by rw [hcls]; exact hc) Φ Ψ V W ρ R h ξ hξ

omit he in
/-- **The triangles of index zero of a regular family have signs.** -/
theorem exists_hasTriangleSign_of_regular
    (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c) : ∃ ε, o.HasTriangleSign K c u ε := by
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hS := isTriangleSetting Δ hij hjl hil hJij hJjl hJil hK he x y v
  obtain ⟨hreg, T, -, hfam⟩ := id hK
  obtain ⟨hW, hcls, -⟩ := id hu
  have hsm := isSmoothTriangle_of_regular Δ hij hjl hil hJij hJjl hJil hK x y v c hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hch, ξ, hξ, hb⟩ :=
    Signs.exists_rigid_chart hS hp hp' (hreg _ _ _ _ u hu) fun Φ Ψ V W ρ R h ξ hξ =>
      ⟨Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T ⟨K, hfam⟩
          _ _ _ u hsm Φ Ψ V W ρ R h ξ hξ,
        Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T ⟨K, hfam⟩
          _ _ _ u hsm hW 0 (by rw [hcls]; exact hc) Φ Ψ V W ρ R h ξ hξ⟩
  obtain ⟨ε, -, hε, -⟩ := Signs.exists_hasTriangleSign_of_bijective o hS hKmem hp hp' hu hch hξ
    ((isTriangleSpace Δ hij hjl hil hp hp' hJij hJjl hJil hK he x y v c).good _ _ _ _ _ _ hch
      ⟨u, hu⟩ ξ hξ) hb
  exact ⟨ε, hε⟩

end FarFloer.Based

end
