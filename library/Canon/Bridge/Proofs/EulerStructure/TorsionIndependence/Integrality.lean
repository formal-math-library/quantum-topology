/-
Integrality of the maximal abelian torsion of a smooth Euler structure.
-/
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.HalfSpace
import Canon.Lemmas.EulerStructure.IntegralityClosed
import Canon.Lemmas.GroupRing.Expansion

/-!
# The torsion `τ(M, e, ω)` as an element of `ℤ[H]` or of the ring of expandable fractions

For a closed connected oriented three-manifold `M` with `H = H₁(M)`, the torsion of a smooth
Euler structure is one element of `ℤ[H]` when `b₁(M) ≥ 2` and one element of
`GroupRing.expansionSubalgebra H` when `b₁(M) ≥ 1`: the first clauses of Turaev's two theorems on
Seiberg-Witten invariants.

* `GroupRing.mem_expansionSubalgebra_of_mem_fractionFiltration`: filtered fractions expand.
* `SmoothEulerStructure.exists_groupRing_eq_maximalAbelianTorsion`: `b₁ ≥ 2`.
* `SmoothEulerStructure.exists_expansionSubalgebra_eq_maximalAbelianTorsion`: `b₁ ≥ 1`.
-/

open CategoryTheory AlgebraicTopology Topology Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace GroupRing

/-- If `H` has an element of infinite order, the fractions in a term of the filtration of `Q(H)`
lie in the ring of fractions that expand into series. -/
theorem mem_expansionSubalgebra_of_mem_fractionFiltration {H : Type u} [CommGroup H] {g : H}
    (hg : ¬ IsOfFinOrder g) {k : ℕ} {q : FractionRing (MonoidAlgebra ℤ H)}
    (hq : q ∈ fractionFiltration H k) : q ∈ expansionSubalgebra H := by
  obtain ⟨x, hx⟩ := hq fun _ => g
  have hs : MonoidAlgebra.of ℤ H g - 1 ∈ expansionDenominators H :=
    Submonoid.subset_closure (Or.inr ⟨g, hg, rfl⟩)
  refine mem_expansionSubalgebra_iff.2 ⟨_, pow_mem hs k, x, ?_⟩
  rw [hx, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]

end GroupRing

namespace SmoothEulerStructure

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]

/-- **Integrality for `b₁ ≥ 2`.**  The torsion `τ(M, e, w)` is one element of the group ring. -/
theorem exists_groupRing_eq_maximalAbelianTorsion (o : Manifold.Orientation (𝓡∂ 3) M)
    (hb : 2 ≤ bettiNumber 1 M) (e : SmoothEulerStructure (𝓡∂ 3) M)
    (w : AlgebraicTopology.HomologyOrientation M) :
    ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
      ∀ q, IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔ q = algebraMap _ _ x := by
  obtain ⟨q₀, hq₀, huniq⟩ := existsUnique_isMaximalAbelianTorsion_halfSpace o e w
  obtain ⟨T, cw, fin, E, -, hq⟩ := hq₀.1
  obtain ⟨x, hx⟩ := Topology.CWComplex.IsMaximalAbelianTorsion.mem_range_of_boundary_eq_empty
    (cw := cw) (fin := fin) ⟨o⟩ (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 3))
    E w q₀ hq hb
  exact ⟨x, fun q => ⟨fun h => (huniq q h).trans hx.symm, fun h => (h.trans hx) ▸ hq₀⟩⟩

/-- **Integrality for `b₁ ≥ 1`.**  The torsion `τ(M, e, w)` is one element of the ring of
fractions that expand into series. -/
theorem exists_expansionSubalgebra_eq_maximalAbelianTorsion (o : Manifold.Orientation (𝓡∂ 3) M)
    (hb : 1 ≤ bettiNumber 1 M) (e : SmoothEulerStructure (𝓡∂ 3) M)
    (w : AlgebraicTopology.HomologyOrientation M) :
    ∃ a : GroupRing.expansionSubalgebra (Multiplicative
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
      ∀ q, IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔ q = a := by
  obtain ⟨q₀, hq₀, huniq⟩ := existsUnique_isMaximalAbelianTorsion_halfSpace o e w
  obtain ⟨T, cw, fin, E, -, hq⟩ := hq₀.1
  have h2 :=
    Topology.CWComplex.IsMaximalAbelianTorsion.mem_fractionFiltration_two_of_boundary_eq_empty
      (cw := cw) (fin := fin) ⟨o⟩ (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 3))
      E w q₀ hq hb
  have hrank : bettiNumber 1 M =
      @Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) _ _ (AddCommGroup.toIntModule _) :=
    (bettiNumber_eq_rank 1 M).trans
      (congrArg (fun inst : Module ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) => @Module.rank ℤ _ _ _ inst)
        (Subsingleton.elim _ _))
  obtain ⟨g, hg⟩ := GroupRing.exists_not_isOfFinOrder_of_rank_pos
    (lt_of_lt_of_le zero_lt_one (hrank ▸ hb))
  exact ⟨⟨q₀, GroupRing.mem_expansionSubalgebra_of_mem_fractionFiltration hg h2⟩,
    fun q => ⟨huniq q, fun h => h ▸ hq₀⟩⟩

end SmoothEulerStructure

end
