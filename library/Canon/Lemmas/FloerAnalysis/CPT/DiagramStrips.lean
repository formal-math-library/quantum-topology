/-
The strip forms of holomorphic discs of a pointed diagram, as bounded strips.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Compactness
import Canon.Lemmas.FloerAnalysis.CPT.DerivBounds
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip

/-!
# Discs of a diagram as bounded strips

For one path `J` of nearly symmetric structures on a pointed diagram the hypotheses of compactness
hold: the coefficients depend continuously on the point, `J_s` squares to `-1`, every generator
is a tamed corner.  Holomorphic discs that are smooth up to the boundary, with small energy on
small squares and one bound on the Dirichlet integral, read on the strip are bounded strips.

## Main results

* `FloerAnalysis.NearlySymmetricData.tendsto_chartCoeff`, `.sq_apply_of_isPath`,
  `.isTamedCorner_of_isPath`: the hypotheses on the path.
* `FloerAnalysis.NearlySymmetricData.exists_isBoundedStrip`: discs are bounded strips.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

namespace NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- The path is a family for compactness, indexed by any type. -/
theorem isStructureFamily_const (hJ : A.IsPath J) (ι : Type*) :
    IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun (_ : ι) z => J z.1) := by
  have h := A.isStructureFamily (ι := Unit) (J := fun _ => J) continuous_const fun _ => hJ
  exact ⟨fun _ => h.sq_apply (), fun φ hφ y r hr hsub => (h.bounded φ hφ y r hr hsub).comp_index
    fun _ => (), fun φ L hφ K hK hKc => (h.totallyReal_zero φ L hφ K hK hKc).imp
      fun c hc _ => hc (), fun φ L hφ K hK hKc => (h.totallyReal_one φ L hφ K hK hKc).imp
      fun c hc _ => hc ()⟩

/-- The structures of the path square to `-1`. -/
theorem sq_apply_of_isPath (hJ : A.IsPath J) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (x : SymmetricProductSpace D.Surface D.d) (a : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    J s x (J s x a) = -a :=
  (A.isStructureFamily_const hJ Unit).sq_apply () (s, 0) ⟨hs, mem_univ _⟩ x a

/-- Every generator is a tamed corner for the path. -/
theorem isTamedCorner_of_isPath (hJ : A.IsPath J) {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.upper) ∩ torus (range ∘ D.lower)) :
    IsTamedCorner (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun (_ : Unit) z => J z.1) x :=
  A.isTamedCorner (ι := Unit) (J := fun _ => J) continuous_const (fun _ => hJ) ⟨x, hx.2, hx.1⟩

/-- The coefficients of the path in a preferred chart depend continuously on the point. -/
theorem tendsto_chartCoeff (hJ : A.IsPath J) (x : SymmetricProductSpace D.Surface D.d)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {y : Fin D.d → ℂ}
    (hy : y ∈ (chartAt (Fin D.d → ℂ) x).target) :
    Tendsto (fun p : ℕ × (Fin D.d → ℂ) =>
      chartCoeff (chartAt (Fin D.d → ℂ) x) (fun z => J z.1) (z, p.2)) (atTop ×ˢ 𝓝 y)
      (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (fun z => J z.1) (z, y))) := by
  refine Tendsto.comp (g := fun y' =>
    chartCoeff (chartAt (Fin D.d → ℂ) x) (fun z => J z.1) (z, y')) ?_ tendsto_snd
  have hc : ContinuousOn (fun y' : Fin D.d → ℂ =>
      chartCoeff (chartAt (Fin D.d → ℂ) x) (fun z => J z.1) (z, y'))
      (chartAt (Fin D.d → ℂ) x).target :=
    (continuousOn_chartCoeff_pathFamily (ι := Unit) (P := fun _ => J) continuous_const
      (fun _ => hJ.1) (IsManifold.chart_mem_maximalAtlas x) z.2).comp
      (f := fun y' => ((), z.1, y')) (by fun_prop) fun y' hy' => ⟨mem_univ _, hz.1, hy'⟩
  exact hc.continuousAt ((chartAt (Fin D.d → ℂ) x).open_target.mem_nhds hy)

/-- **Discs are bounded strips**: discs of the path that are smooth up to the boundary, with small
energy on small squares and Dirichlet integrals at most `B`, have common bounds on all
derivatives. -/
theorem exists_isBoundedStrip (hJ : A.IsPath J) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {ι : Type*} {x y : ι → SymmetricProductSpace D.Surface D.d}
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ i, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x i) (y i) (u i))
    (hhol : ∀ i, IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J (u i))
    (hsm : ∀ i, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u i))
    (hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ s ≤ r, ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u i)) w‖ ^ 2) ≤ ENNReal.ofReal η)
    {B : ℝ} (hB : ∀ i, dirichletIntegral (e ∘ stripForm (u i)) univ ≤ ENNReal.ofReal B) :
    ∃ C : ℕ → ℝ, ∀ i, IsBoundedStrip (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e J B C
      (stripForm (u i)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hsol := fun i => isStripSolution_stripForm (fun s hs => A.sq_apply_of_isPath hJ s hs)
    (hW i) (hhol i) (hsm i)
  obtain ⟨C, hC⟩ := exists_deriv_bounds_on_strip T (A.isStructureFamily_const hJ ι) hsol
    fun η hη => (hsmall η hη).imp fun r hr => ⟨hr.1, fun i z hz s hs _ => hr.2 i z hz s hs⟩
  exact ⟨C, fun i => ⟨hsol i, hB i, fun k => hC i k⟩⟩

end NearlySymmetricData

end FloerAnalysis
