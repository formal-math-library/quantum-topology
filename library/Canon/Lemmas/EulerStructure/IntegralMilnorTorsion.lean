/-
Lemmas only: an integral Milnor torsion of a closed three-manifold with first Betti number two.
-/
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.CWComplex.MilnorTorsionPush
import Canon.Lemmas.EulerStructure.IntegralityClosed
import Canon.Lemmas.EulerStructure.Quotient
import Canon.Lemmas.HomologyOrientation.Positive
import Canon.Lemmas.Manifold.EulerClosedThree

/-!
# An integral Milnor torsion

A closed connected orientable three-manifold with a finite CW structure has an Euler structure
and a homology orientation, and for first Betti number at least two its maximal abelian torsion
is integral.  So the image in `ℤ[H₁ / Tors]` is an integral Milnor torsion; for `b₁ ≥ 1` some Milnor torsion
times `(g - 1) ^ 2` is integral.

## Main results

* `AlgebraicTopology.nonempty_homologyOrientation`: a finite CW complex has one.
* `Topology.CWComplex.exists_isMilnorTorsion_algebraMap`: the integral torsion.
* `Topology.CWComplex.exists_isMilnorTorsion_mul_sq`: for `b₁ ≥ 1`, times `(g - 1) ^ 2`.
-/

universe u

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology Topology

noncomputable section

namespace AlgebraicTopology

/-- **A finite CW complex has a homology orientation.** -/
theorem nonempty_homologyOrientation (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)] :
    Nonempty (HomologyOrientation X) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  let f := fun k => singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℝ (ULift.{u} ℝ)) k
    (Homeomorph.Set.univ X)
  have hfin : ∀ k, Module.Finite ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)) := fun k =>
    have : Module.Finite ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of (Set.univ : Set X))) :=
      CWComplex.finite_homology ℝ (Set.univ : Set X) k
    Module.Finite.equiv (f k)
  obtain ⟨w, -⟩ := HomologyOrientation.exists_isPositive (X := X)
    (fun k => Module.finBasis ℝ _) ((Set.finite_lt_nat N).subset fun k hk => by
      by_contra hkN
      have : Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
          (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of (Set.univ : Set X))) :=
        CWComplex.subsingleton_homology_of_isEmpty_cell ℝ (Set.univ : Set X) k fun j hj =>
          hN j ((not_lt.1 hkN).trans hj)
      have := (f k).symm.injective.subsingleton
      exact hk Module.finrank_zero_of_subsingleton)
  exact ⟨w⟩

end AlgebraicTopology

namespace Topology.CWComplex

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [BoundarylessManifold (𝓡∂ 3) M] [CWComplex (Set.univ : Set M)]
  [Finite (Set.univ : Set M)]

/-- A closed orientable three-manifold with a finite CW structure has a maximal abelian
torsion. -/
theorem exists_isMaximalAbelianTorsion (hor : Manifold.IsOrientableB (𝓡∂ 3) M) :
    ∃ (e : EulerStructure M) (w : HomologyOrientation M) (q : _),
      IsMaximalAbelianTorsion e w q := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨e⟩ := (nonempty_eulerStructure_iff (X := M)).2 (by
    rw [signedCellSum_eq_finsum]
    simp only [smul_eq_mul, mul_one]
    rw [finsum_sigma_cell_neg_one_pow]
    exact Manifold.finsum_neg_one_pow_card_cell_eq_zero (I := 𝓡∂ 3) (d := 2) hor
      finrank_euclideanSpace_fin (by decide))
  obtain ⟨w⟩ := AlgebraicTopology.nonempty_homologyOrientation M
  obtain ⟨q, hq, -⟩ := IsMaximalAbelianTorsion.existsUnique_of_connectedSpace e w
  exact ⟨e, w, q, hq⟩

/-- **An integral Milnor torsion** of a closed orientable three-manifold with `b₁ ≥ 2`. -/
theorem exists_isMilnorTorsion_algebraMap (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hb : 2 ≤ bettiNumber 1 M) :
    ∃ y : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
      IsMilnorTorsion (X := M) (algebraMap _ (FractionRing _) y) := by
  obtain ⟨e, w, q, hq⟩ := exists_isMaximalAbelianTorsion hor
  obtain ⟨x, rfl⟩ := IsMaximalAbelianTorsion.mem_range_of_boundary_eq_empty hor
    (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 3) (M := M)) e w q hq hb
  exact ⟨_, hq.isMilnorTorsion_milnorHom⟩

/-- **A Milnor torsion times `(g - 1) ^ 2` is integral** for a closed orientable three-manifold
with `b₁ ≥ 1` and every class `g`. -/
theorem exists_isMilnorTorsion_mul_sq (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hb : 1 ≤ bettiNumber 1 M)
    (g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :
    ∃ τ, IsMilnorTorsion (X := M) τ ∧ ∃ x : MonoidAlgebra ℤ (Multiplicative
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
      τ * algebraMap _ (FractionRing _) ((MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd
          (QuotientAddGroup.mk (s := AddCommGroup.torsion _) g)) - 1) ^ 2) =
        algebraMap _ _ x := by
  obtain ⟨e, w, q, hq⟩ := exists_isMaximalAbelianTorsion hor
  obtain ⟨f, hf⟩ := exists_comp_algebraMap_eq_milnorHom M
  obtain ⟨x, hx⟩ := IsMaximalAbelianTorsion.mem_fractionFiltration_two_of_boundary_eq_empty hor
    (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 3) (M := M)) e w q hq hb
    fun _ => Multiplicative.ofAdd g
  refine ⟨f q, hq.isMilnorTorsion_of_comp_eq hf, MonoidAlgebra.mapDomainRingHom ℤ
    (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' (AddCommGroup.torsion _))) x, ?_⟩
  have h : f (algebraMap _ _ x) = milnorHom M x := RingHom.congr_fun hf x
  have h' : ∀ r, f (algebraMap _ _ r) = milnorHom M r := RingHom.congr_fun hf
  rw [Fin.prod_univ_two] at hx
  rw [hx, map_mul, map_mul, h'] at h
  refine Eq.trans ?_ h
  simp only [pow_two, map_mul, map_sub, map_one, milnorHom, RingHom.comp_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

end Topology.CWComplex

end
