/-
Thurston's theorem for knot complements from the torus theorem and hyperbolisation.
-/
import Canon.Bridge.Proofs.Knot.HyperbolisationInput
import Canon.Bridge.Proofs.Knot.HyperbolisationPiece
import Canon.Bridge.Proofs.Manifold3.ProductAbelianization
import Canon.Hyperbolic.FiniteVolume
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold3.AtoroidalPeripheral
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.TopManifold.CollarDouble.Consumers
import Canon.Lemmas.Topology.IBundle
import Canon.Lemmas.Topology.IBundleFundamentalGroup
import Canon.Manifold3.ToroidalBoundary
import Canon.Surface.Nonorientable

/-!
# Hyperbolic knot complements from the torus theorem and hyperbolisation

The torus theorem makes the exterior of a tame knot that is neither a torus knot nor a satellite
knot atoroidal, hence fit for hyperbolisation of Haken manifolds bounded by tori.  The two
exceptional manifolds of that theorem have abelianised groups that are not infinite cyclic, so
they are not knot exteriors.

## Main results

* `Manifold3.exists_abelianization_sq_eq_one_of_nonorientableBundle`
* `Knot.exists_completeStructure_compl_of_torusTheorem_of_hyperbolisation`
-/

open Set Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- An interval bundle over a closed non-orientable surface has an element of order two in its
abelianised group. -/
theorem exists_abelianization_sq_eq_one_of_nonorientableBundle {F : Type*} [TopologicalSpace F]
    {g : ℕ} {p : M → F} (hF : Surface.IsNonorientableOfGenus F g) (hp : IsIBundle p) :
    ∃ (x : M) (a : Abelianization (FundamentalGroup M x)), a ≠ 1 ∧ a ^ 2 = 1 := by
  obtain ⟨y, a, ha, hsq⟩ := hF.exists_abelianization_sq_eq_one
  obtain ⟨x, rfl⟩ := hp.surjective y
  let e := (MulEquiv.ofBijective _ (hp.bijective_fundamentalGroup_map x)).abelianizationCongr
  refine ⟨x, e.symm a, fun h => ha (e.symm.injective (h.trans (map_one _).symm)), ?_⟩
  rw [← map_pow, hsq, map_one]

end Manifold3

namespace Knot

/-- **Thurston's theorem for knot complements from the torus theorem and hyperbolisation.** If
geometrically atoroidal toral pieces without Seifert fibrations are atoroidal, and Haken
manifolds bounded by tori hyperbolise outside the two exceptional bundles, then the complement of
a tame knot that is neither a torus knot nor a satellite knot carries a complete hyperbolic
structure of finite volume. -/
theorem exists_completeStructure_compl_of_torusTheorem_of_hyperbolisation
    (torus : ∀ (X : Type) [TopologicalSpace X], NormalSurfaces.TorusUniqueness.IsToralPiece X →
      NormalSurfaces.TorusUniqueness.IsGeomAtoroidal X →
      IsEmpty (Manifold3.SeifertFibration X) → Manifold3.IsAtoroidal X)
    (hyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
      [CompactSpace M] [ConnectedSpace M],
      Manifold.IsOrientableB (𝓡∂ 3) M → Manifold3.IsIrreducible M →
      Manifold3.HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      Manifold3.IsPi1Injective (TopManifold.boundary 3 M) → ∀ x : M,
      (∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) →
      Nonempty (M ≃ₜ (Circle × Circle) × I) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : IsTame K) (hT : ¬ IsTorusKnot K)
    (hS : ¬ IsSatellite K) : ∃ S : Hyperbolic.CompleteStructure ↥Kᶜ, S.volume < ⊤ := by
  refine exists_completeStructure_compl_of_exterior_hyperbolisation ?_ hK hT hS
  intro M _ _ _ _ _ _ _ hor hirr hbd hinj hat hab hsf
  have hX := NormalSurfaces.TorusUniqueness.isToralPiece_of_torus_boundary hor hirr hbd hinj
  obtain ⟨φ⟩ := hbd
  let a := φ.symm (1, 1)
  have hat' := torus M hX
    (NormalSurfaces.TorusUniqueness.isGeomAtoroidal_of_no_essentialTorus hX ⟨φ⟩ hat)
    ⟨fun F => (Manifold3.nonempty_seifertFibration_compl_boundary F
      (TopManifold.isClosed_boundary (n := 3))).elim hsf.false⟩
  have htori : Manifold3.HasToroidalBoundary M :=
    ⟨1, ⟨φ.trans (Homeomorph.uniqueProd (Fin 1) (Circle × Circle)).symm⟩⟩
  rcases hyp M hor hirr htori ⟨a, a.2⟩ hinj a
    (Manifold3.exists_peripheral_of_isAtoroidal hat' _) with ⟨⟨h⟩⟩ | ⟨F, _, p, hF, hp⟩ | hS'
  · obtain ⟨e⟩ := hab a
    exact absurd (isCyclic_of_surjective e.symm e.symm.surjective)
      (Manifold3.not_isCyclic_abelianization_of_homeomorph_torusProduct h a)
  · obtain ⟨x, b, hb, hb2⟩ :=
      Manifold3.exists_abelianization_sq_eq_one_of_nonorientableBundle hF hp
    obtain ⟨e⟩ := hab x
    refine absurd (e.injective (Multiplicative.toAdd.injective ?_)) hb
    have h := congrArg Multiplicative.toAdd (congrArg e hb2)
    simp only [map_pow, map_one, toAdd_pow, toAdd_one, nsmul_eq_mul] at h ⊢
    omega
  · obtain ⟨S, -, -, -, hv⟩ := hS'
    exact ⟨S, hv⟩

end Knot
