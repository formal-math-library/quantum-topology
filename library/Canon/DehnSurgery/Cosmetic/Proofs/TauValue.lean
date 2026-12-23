/-
The value of τ for surgeries of opposite signs related by a homeomorphism.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.Pair
import Canon.Lemmas.FloerAnalysis.Diag.TauData
import Canon.Lemmas.FloerAnalysis.Grid.GridToTau
import Canon.Lemmas.FloerAnalysis.Grid.TauToGrid
import Canon.Lemmas.KnotFloer.HatCone.KnotColumn

/-!
# τ of a knot with homeomorphic surgeries of opposite signs

The column of the complex of two such surgeries is a model of the hat complex of the knot, so it
computes the invariant of a grid diagram, and the cones of the two slopes make it zero.  A knot
with grid invariant zero has `τ = 0`: every doubly pointed diagram of the knot is compared with
the grid diagram.

## Main results

* `FarFloer.Cosmetic.isTau_iff_eq_zero_of_isGridTau_zero`: the grid invariant zero is `τ = 0`.
* `FarFloer.Cosmetic.isGridTau_zero_of_mul_neg`: slopes `p / q` and `p / r` with `q r < 0` give
  the grid invariant zero.
-/

noncomputable section

open HeegaardFloer KnotFloer FloerAnalysis
open scoped Manifold ContDiff
open Metric (sphere)
open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.FloerAnalysis

namespace FarFloer.Cosmetic

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- **The grid invariant zero is `τ = 0`.** -/
theorem isTau_iff_eq_zero_of_isGridTau_zero (hK : IsGridTau K 0) (n : ℤ) :
    IsTau K n ↔ n = 0 := by
  obtain ⟨⟨_, G, hG⟩, hall⟩ := hK
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨C, hC⟩ := FloerAnalysis.Grid.exists_isHatKnotComplex hG
  obtain ⟨hG', hcmp⟩ := FloerAnalysis.Grid.exists_gridComparison hG
    (fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ)
    counts_in_nice_diagrams_polygonDomain (hatComplex_equivalent_tensor_vPower_proved K)
  have h0 : G.transpose.IsHatTau 0 :=
    (hC.reverse.isHatTau_iff hG' 0).2 ((hC.isHatTau_iff hG 0).1 (hall _ G hG))
  have hadm := fun (D : PointedDiagram) (z : Fin D.k → D.Surface) (hk : D.k = 1)
      (hD : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) =>
    And.intro (FloerAnalysis.Grid.isAdmissible_of_isKnotDiagramOf_sphere hk hD)
      (FloerAnalysis.Grid.vanishesOnPeriodic_of_isKnotDiagramOf_sphere hk hD)
  refine ⟨fun h => ?_, ?_⟩
  · have h := FloerAnalysis.Grid.isHatTau_of_isTau hcmp areEquivalentForGenericPaths_of_offCurves
      hadm (fun D _ hD => FloerAnalysis.Grid.exists_class_multiplicity_of_isDiagramOf hD)
      (fun _ _ _ _ _ _ _ _ _ _ => h0) hG' h
    exact h.2.unique h0.2
  · rintro rfl
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Manifold.connectedSpace_sphere 3
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    obtain ⟨D, z, hk, hD, hA⟩ := FloerAnalysis.Diag.exists_isKnotDiagramOf_isAdmissible
      (Manifold.sphereOrientation 3) K (FloerAnalysis.Diag.isNullHomologous_of_simplyConnectedSpace K)
    obtain ⟨A⟩ := FloerAnalysis.Diag.nonempty_analyticData D
    have hvp := (hadm D z hk hD).2
    refine FloerAnalysis.Grid.isTau_of_isHatTau hG' D hk z
      (FloerAnalysis.Diag.isKnotFilteredDiagram_of_isKnotDiagramOf D hk hD) A hvp
      (hcmp D z hk hD hA A) ?_ (FloerAnalysis.Grid.exists_class_multiplicity_of_isDiagramOf
        (by obtain ⟨H₁, H₂, ι, hι, -⟩ := hD; exact ⟨H₁, H₂, ι, hι⟩))
      (fun i => FloerAnalysis.Grid.holdsForGenericPath_sq_single_eq i A hk hD) h0
    simpa using areEquivalentForGenericPaths_of_offCurves D D
      (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) (BP.isPointedDiffeomorphism_refl D) hA A A
      (Set.finite_range z).toFinset fun p hp i =>
        ⟨fun h => hvp.mem_offCurves hp (Or.inl (Set.mem_iUnion.2 ⟨i, h⟩)),
          fun h => hvp.mem_offCurves hp (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩))⟩

/-- **Slopes `P / a` and `-P / b`** with an orientation-preserving homeomorphism give the grid
invariant zero. -/
private theorem isGridTau_zero_of_opposite (hT : T.IsZeroFramed) {P a b : ℕ} (hP : 1 ≤ P)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => (a : ℤ)) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -(P : ℤ))
      (fun _ => (b : ℤ)) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : IsGridTau K 0 := by
  obtain ⟨_, C, hC, hcol, hmodel, h0, h1, h2, -, -, π, hπ⟩ :=
    exists_oppositeComplex hT hP ha hb hM hM' he
  obtain ⟨_, G, hG⟩ := hmodel.1
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨τ, hτ⟩ := G.exists_isHatTau hG.comp_eq
  have hleast := (hmodel.isHatTau_iff hG τ).1 hτ
  obtain ⟨-, -, rfl⟩ := PlusCone.tau_eq_zero_of_equiv hC hcol h0 h1 h2 hP ha hb π hπ
    ((HatCone.isLeast_columnPart_iff_knotColumn C τ).2 hleast)
  exact (hmodel.isGridTau_iff 0).2 hleast

/-- **Slopes `p / q` and `p / r` with `q r < 0`** and an orientation-preserving homeomorphism give
the grid invariant zero. -/
theorem isGridTau_zero_of_mul_neg (hT : T.IsZeroFramed) {p q r : ℤ} (hp : p ≠ 0) (hqr : q * r < 0)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => r) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : IsGridTau K 0 := by
  -- negate both slopes so that the numerator is `|p|`, then the slope with negative denominator
  obtain ⟨q', r', hqr', hM, hM'⟩ : ∃ q' r' : ℤ, q' * r' < 0 ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => (p.natAbs : ℤ)) (fun _ => q') oM ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => (p.natAbs : ℤ)) (fun _ => r') oM' := by
    rcases Int.natAbs_eq p with h | h
    · exact ⟨q, r, hqr, h ▸ hM, h ▸ hM'⟩
    · exact ⟨-q, -r, by rwa [neg_mul_neg],
        hM.neg_coefficients fun _ => Or.inr ⟨by omega, rfl⟩,
        hM'.neg_coefficients fun _ => Or.inr ⟨by omega, rfl⟩⟩
  rcases mul_neg_iff.1 hqr' with ⟨hq, hr⟩ | ⟨hq, hr⟩
  · lift q' to ℕ using hq.le with a
    refine isGridTau_zero_of_opposite hT (P := p.natAbs) (a := a) (b := r'.natAbs) (by omega)
      (by omega) (by omega) hM ?_ he
    exact hM'.neg_coefficients fun _ => Or.inr ⟨rfl, by omega⟩
  · lift r' to ℕ using hr.le with b
    refine isGridTau_zero_of_opposite hT (P := p.natAbs) (a := b) (b := q'.natAbs) (by omega)
      (by omega) (by omega) hM' ?_
      (he.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint)
    exact hM.neg_coefficients fun _ => Or.inr ⟨rfl, by omega⟩

end FarFloer.Cosmetic

end
