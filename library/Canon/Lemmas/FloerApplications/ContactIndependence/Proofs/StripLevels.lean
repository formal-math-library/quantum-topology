/-
The signed counts of strips of every multiplicity at the basepoint are finite sums of signs.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.Proofs.StripCount
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerTheory.Naturality.Proofs.RegularStripFamilies

/-!
# Signed counts of strips at all multiplicities

Let a regular family join two generic paths of almost complex structures.  On a diagram that is
admissible for a `Spin^c` structure `s`, finitely many of its strips between generators of `s` have
index zero and multiplicity `n` at the basepoint, whatever `n` is.  So the signed count of these
strips is the finite sum of their signs, which modulo two is their number.  These are the
coefficients of the map `Φ` of Ozsváth and Szabó, (14).

## Main results

* `FarFloer.ContactIndependence.finite_strips`: finitely many strips of each multiplicity.
* `FarFloer.ContactIndependence.signedStripCount_eq_sum_of_mem_genericPaths`: the signed count as a
  sum of signs.
* `FarFloer.ContactIndependence.intCast_signedStripCount_of_mem_genericPaths`: the count modulo two.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer Metric Set
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FarFloer.ContactIndependence

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {om : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram om}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J J' : D.StructurePath} {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}
  (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
    J J' T K)
  {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) M} (hadm : D.IsAdmissibleFor f s)
  (hJ : J ∈ GenericPaths D) (hJ' : J' ∈ GenericPaths D)
include hK hadm hJ hJ'

/-- **Finitely many strips of each multiplicity**: a transverse family that joins two generic paths
has finitely many strips of index zero with multiplicity `n` at the basepoint between two generators
of a `Spin^c` structure for which the diagram is admissible. -/
theorem finite_strips
    (htr : IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s) (n : ℤ) :
    {u | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        φ μ ↔ μ = 0) ∧
      (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint φ m ↔ m = n) ∧
      u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ}.Finite := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have : Subsingleton (SymmetricProductSpace D.Surface (D.genus + 1 - 1)) := by
      rw [hd]
      infer_instance
    have : Subsingleton C(closedBall (0 : ℂ) 1, D.SymProduct) :=
      ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
    exact toFinite _
  obtain ⟨N, R, hjoin, hN, hNK⟩ :=
    FurtherTheory.FloerNaturality.exists_isPathJoining_of_isStripFamily (data D hd) hK
  have hKN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s t = (fun s t => N t s) s t := fun s hs t =>
    (hNK s hs t).symm
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have hfin := finite_familyPoints_of_isTransverseStripFamily D hd hJ hJ' hjoin hN
    (fun x hx y hy φ u hu => FurtherTheory.FloerNaturality.IsTransverseStrip.congr
      (htr x hx y hy φ u
        ((FurtherTheory.FloerNaturality.continuationModuli_congr hKN φ).symm ▸ hu)) hKN) hw x y
  have hpos : ∀ (t : Degeneration.Point (Degeneration.familyPoints (D := pointed D hd) N) x y) i r,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) t.1.1 r → 0 ≤ r := fun t i r =>
    Degeneration.nonneg_familyPoints (data D hd) hN ⟨_, t.2.2⟩
      ((data D hd).mem_offCurves_of_range_eq hw i)
  have := DiscLevels.finite_of_exponent_antichain _ hfin
    (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint t.1.1 n)
    fun t t' ht ht' => (data D hd).exponent_eq_of_le rfl 0 hw
      (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd hadm) hx hy t.1.2 t'.1.2
      (hpos t) (hpos t') ht ht'
  refine (finite_range fun t : {t : Degeneration.Point (Degeneration.familyPoints
      (D := pointed D hd) N) x y // IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint t.1.1 n} => t.1.2.1).subset fun u ⟨φ, hμ, hm, hu⟩ => ?_
  exact ⟨⟨⟨⟨φ, (hμ 0).2 rfl⟩, u,
    (FurtherTheory.FloerNaturality.continuationModuli_congr hKN φ).le hu⟩, (hm n).2 rfl⟩, rfl⟩

/-- **The signed count of strips is a sum of signs.**  Let a regular family join two generic paths
on a diagram that is admissible for a `Spin^c` structure.  Between two generators of that structure
finitely many strips of index zero have the multiplicity `n` at the basepoint, each of them has
exactly one sign, and the signed count is the sum of these signs. -/
theorem signedStripCount_eq_sum_of_mem_genericPaths (o : D.Orientations)
    (hR : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K)
    {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s) (n : ℤ) :
    ∃ (N : Finset C(closedBall (0 : ℂ) 1, D.SymProduct))
      (σ : C(closedBall (0 : ℂ) 1, D.SymProduct) → ℤˣ),
      (∀ u, u ∈ N ↔ ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ m ↔ m = n) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ) ∧
      (∀ u ∈ N, ∀ φ, u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ →
        ∀ ε, HasStripSign o J K T φ u ε ↔ ε = σ u) ∧
      signedStripCount D.basepoint o J K T x y n = ∑ u ∈ N, (σ u : ℤ) := by
  have hfin := finite_strips hK hadm hJ hJ' hR.1 hx hy n
  obtain ⟨σ, hσ⟩ := signedStripCount_eq_sum_of_finite hK o hJ.1 hR.1 hfin
  exact ⟨hfin.toFinset, σ, fun u => hfin.mem_toFinset, hσ⟩

/-- **The signed count modulo two** is the count without signs, for a regular family that joins two
generic paths on a diagram that is admissible for the `Spin^c` structure of the generators. -/
theorem intCast_signedStripCount_of_mem_genericPaths (o : D.Orientations)
    (hR : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K)
    {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s) (n : ℤ) :
    (signedStripCount D.basepoint o J K T x y n : ZMod 2) =
      continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1 y.1 n := by
  obtain ⟨N, σ, hN, -, h⟩ :=
    signedStripCount_eq_sum_of_mem_genericPaths hK hadm hJ hJ' o hR hx hy n
  exact intCast_eq_continuationCount hN h

end FarFloer.ContactIndependence

end
