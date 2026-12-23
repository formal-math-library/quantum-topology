/-
Data for nearly symmetric almost complex structures exist on every pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HermitianMetric
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.Grid.NearDiagonalData
import Canon.Lemmas.HeegaardFloer.SmoothCircle

/-!
# Data for nearly symmetric structures exist

On a compact Riemann surface two transverse families of smooth circles cut out finitely many
regions.  With a marked point in each, a Hermitian metric and an open set around the diagonal and
the divisors of the marked points whose closure misses the tori, the complex structure of the
symmetric product is nearly symmetric.

## Main results

* `FloerAnalysis.Diag.exists_analyticData`: marked points meeting every region, a set `V` whose
  closure misses both tori, a metric and a nearly symmetric structure, for two transverse
  families of smooth circles and given basepoints off them.
* `FloerAnalysis.Diag.nonempty_analyticData`: every pointed diagram has analytic data.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FloerAnalysis.Diag

open HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ}

/-- Two transverse families of embedded circles on a compact Riemann surface and finitely many
points off them have analytic data: marked points among which the given ones are, meeting every
region, an open set whose closure misses both tori, a Hermitian metric and a nearly symmetric
structure. -/
theorem exists_analyticData {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b) {W : Set S}
    (hW : W.Finite) (hWoff : Disjoint W (⋃ k, range (a k) ∪ range (b k))) :
    ∃ (B : Set S) (V : Set (SymmetricProductSpace S d))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      W ⊆ B ∧ MeetsEveryRegion (range ∘ a) (range ∘ b) B ∧
        Disjoint (closure V) (torus (range ∘ a) ∪ torus (range ∘ b)) ∧
        ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ b) B V g J := by
  obtain ⟨B, hB, hWB, hoff, hmeet⟩ := exists_finite_meetsEveryRegion ha hb hab hW hWoff
  obtain ⟨g, hg⟩ := exists_hermitianMetric (S := S)
  obtain ⟨V, hJ, hV⟩ := exists_isNearlySymmetric_disjoint_closure (a := range ∘ a) (b := range ∘ b)
    (fun k => (isCompact_range (ha.continuous k)).isClosed)
    (fun k => (isCompact_range (hb.continuous k)).isClosed) ha.disjoint hb.disjoint hB hoff g hg
  exact ⟨B, V, g, hWB, hmeet, hV, hJ⟩

/-- A family of pairwise disjoint smoothly embedded circles on a Riemann surface is a curve
family. -/
theorem isCurveFamily_of_isSmoothEmbedding {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] {c : Fin d → Circle → T}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    CurveFamily.IsCurveFamily c := by
  have hid : ∀ x : T, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x) := fun x => by
    rw [mfderiv_id]
    exact injective_id
  have h := fun k => SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := id) (a := c k) Topology.IsEmbedding.id contMDiff_id hid (fun _ => rfl) (hc k)
  exact ⟨fun k => (hc k).isEmbedding.injective, hdis,
    fun k => (h k).1.of_le (by simp), fun k s => (h k).2 s⟩

/-- Every pointed diagram has analytic data. -/
theorem nonempty_analyticData (D : PointedDiagram) : Nonempty (AnalyticData D) := by
  obtain ⟨B, V, g, hWB, hmeet, hV, hJ⟩ := exists_analyticData
    (isCurveFamily_of_isSmoothEmbedding D.lower_isSmoothEmbedding D.lower_disjoint)
    (isCurveFamily_of_isSmoothEmbedding D.upper_isSmoothEmbedding D.upper_disjoint)
    D.transverse (finite_range D.w)
    (disjoint_left.2 (by
      rintro _ ⟨m, rfl⟩ h
      exact D.w_notMem m (by rwa [← iUnion_union_distrib])))
  exact ⟨⟨⟨B, V, g, hJ.elim fun _ h => h.1, hmeet⟩, hV, fun m => hWB (mem_range_self m)⟩⟩

end FloerAnalysis.Diag
