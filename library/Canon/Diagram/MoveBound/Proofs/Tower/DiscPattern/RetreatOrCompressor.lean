/-
A surface whose discs retreat, or a compressor, in a listed manifold in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutManifold
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandTarget
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ClassNumbers

/-!
# Retreat or a compressor

In a listed manifold in space a surface that crosses every edge once has discs retreating into
its band, or a compressor whose points are bounded by a tower in the list and the complexity times
a power of its points, if a failing retreat leaves an essential disc of such a bound beside it.

## Main results

* `LowDimensionalTopology.Tower.forall_retreat_or_exists_compressor`: the alternative.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open Canon Canon.Chartwise
open Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Retreat or a compressor.** The bounded disc beside numbers into whose band discs do not
retreat gives the alternative of the compressions in a listed manifold in space. -/
theorem forall_retreat_or_exists_compressor {cT : ℕ} (hcT : 9 ≤ cT) {d : ℕ × List (List ℕ)}
    (hd : IsTetrahedronList d) (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)} {h : IsStageData V}
    (hV : ∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a,
      (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (σ a))
    {c : ℕ} (Q : h.simplicialComplex.Pattern) {s : Point Q.count → Bool}
    (hs : Q.IsCoorientation s) (hc : Q.complexity ≤ c)
    (hdisc : ∀ x (hx : CarriesPattern x Q) (hpl : IsPLManifoldSet 3 (cutComplement V x)),
      ¬ DiscsRetreat (tetrahedraSpace d) (placedBand V x {0}) →
      ∃ (b : Bool) (j : (Fin 2 → ℝ) → Fin (d.1 + 1) → ℝ) (m : ℕ)
        (tri : Fin m → Finset (Fin (d.1 + 1) → ℝ)),
        (IsPLDiscIn (cutComplement V x) (sideRegion (P := Q) x s b) j ∨
          IsPiecewiseAffineOn j (plBall 2) ∧ InjOn j (plBall 2) ∧
            j '' plBall 2 ⊆ plBoundary 3 (cutComplement V x)) ∧
        IsEssential (sideRegion (P := Q) x s b)
          (⟨inclusion (sideRegion_subset_closedSide hx.1 hx.2.1 hx.2.2 hpl),
            continuous_inclusion _⟩ : C(sideRegion (P := Q) x s b, closedSide (P := Q) x s b))
          (j '' plSphere 1) ∧
        j '' plBall 2 = ⋃ i, convexHull ℝ (tri i : Set (Fin (d.1 + 1) → ℝ)) ∧
        m ≤ iteratedExp 9 ((tetraList d).length + d.1 + Q.complexity + 10) *
          (Fintype.card (Point Q.count) + 2) ^ 2000) :
    (∀ x, CarriesPattern x Q → DiscsRetreat (tetrahedraSpace d) (placedBand V x {0})) ∨
      ∃ (D : (h.simplicialComplex.cut Q).Pattern) (b : Bool),
        Pattern.IsCompressor D s b ∧ D.IsDisc ∧ ¬ Pattern.IsRimNull D ∧
        Fintype.card (Point D.count) ≤
          (h.simplicialComplex.size + 3 * Fintype.card (Point Q.count)) *
            (2 * (iteratedExp cT (h.simplicialComplex.size + d.1 + c + 10) *
              (Fintype.card (Point Q.count) + 2) ^
                iteratedExp cT (h.simplicialComplex.size + d.1 + c + 10))) := by
  classical
  by_cases hall : ∀ x, CarriesPattern x Q → DiscsRetreat (tetrahedraSpace d) (placedBand V x {0})
  · exact .inl hall
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  -- a failing retreat has a disc in the space
  have : Nonempty (tetrahedraSpace d) := by
    by_contra hne
    exact hall fun x _ f _ hfO _ => absurd ⟨⟨f 0, hfO (Metric.mem_closedBall_self zero_le_one)⟩⟩ hne
  have hX := isOrientableManifold_of_embedding hman hemb
  obtain ⟨V₀, hV₀, -, -, -, -, -⟩ := exists_cornerLabels hd
  have hlink : IsEdgeLinked V := by
    choose σ hσ using hV
    exact (isEdgeLinked_of_manifold hd hV₀ hman).perm
      fun t a => Fin.ext ((hσ t a).trans (hV₀ t _))
  set X := h.simplicialComplex.size + d.1 + c + 10 with hXdef
  have hsize : h.simplicialComplex.size = (tetraList d).length * 12 := rfl
  have hpow : 2000 ≤ iteratedExp cT X := by
    refine le_trans ?_ (iteratedExp_le_iteratedExp (show 2 ≤ cT by omega) (show 4 ≤ X by omega))
    simp only [iteratedExp_succ, iteratedExp_zero]
    norm_num
  refine forall_or_exists_compressor Q hs _ (fun x hx => hx.isPLManifoldSet hd hX hV hlink hs)
    fun x hx hR => ?_
  obtain ⟨b, j, m, tri, hj, hess, hS, hm⟩ := hdisc x hx (hx.isPLManifoldSet hd hX hV hlink hs) hR
  exact ⟨b, j, m, tri, hj, hess, hS, hm.trans (Nat.mul_le_mul
    (iteratedExp_le_iteratedExp hcT (by omega)) (Nat.pow_le_pow_right (by omega) hpow))⟩

end LowDimensionalTopology.Tower
