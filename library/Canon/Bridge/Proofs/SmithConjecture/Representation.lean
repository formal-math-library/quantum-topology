/-
The parabolic representation of a geometrically atoroidal periodic exterior.
-/
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold3.ProductAbelianization
import Canon.Bridge.Proofs.SmithConjecture.Parabolic
import Canon.Bridge.Proofs.SmithConjecture.PeriodicExterior
import Canon.Bridge.Proofs.SmithConjecture.Representation.Seifert
import Canon.Bridge.Proofs.TorusTheorem.Homology.Main
import Canon.Lemmas.Manifold3.AtoroidalPeripheral
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.CrosscapPolygon
import Canon.Lemmas.Topology.IBundle
import Canon.Lemmas.Topology.IBundleFundamentalGroup
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.KleinBase
import Canon.Manifold3.ToroidalBoundary

/-!
# The representation of a periodic exterior

A geometrically atoroidal periodic exterior is no Seifert fibred space, so by the torus theorem it
is atoroidal and hyperbolisation applies.  Its abelianised group is cyclic, which the product of
the torus with the interval and the interval bundle over the Klein bottle do not have.  So its
interior is hyperbolic of finite volume, and the holonomy gives the representation.

## Main results

* `Surface.IsNonorientableOfGenus.not_isCyclic_abelianization`: the Klein bottle's group.
* `SmithConjecture.exists_parabolic_representation`: the representation.
-/

open Set Topology Metric Bruschlinsky
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- The abelianised group of the Klein bottle is not cyclic: it maps non-trivially to the
integers and has an element of order two. -/
theorem IsNonorientableOfGenus.not_isCyclic_abelianization {F : Type*} [TopologicalSpace F]
    (hF : IsNonorientableOfGenus F 2) :
    ∃ x₀ : F, ¬ IsCyclic (Abelianization (FundamentalGroup F x₀)) := by
  obtain ⟨x₀, a, ha, ha2⟩ := hF.exists_abelianization_sq_eq_one
  refine ⟨x₀, fun hc => ha ?_⟩
  obtain ⟨-, f, hq, -⟩ := id hF
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall 0 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have := hq.surjective.pathConnectedSpace hq.continuous
  have := hq.locallyPathConnectedSpace
  have : Nontrivial (H1 F) :=
    Module.nontrivial_of_finrank_pos (R := ℤ) (by have := hF.finrank_H1; omega)
  obtain ⟨c, hc0⟩ := exists_ne (0 : H1 F)
  obtain ⟨u, rfl⟩ := cls_surjective c
  obtain ⟨γ, hγ⟩ : ∃ γ, FundamentalGroup.map u x₀ γ ≠ 1 := by
    by_contra h
    push Not at h
    exact hc0 (cls_eq_zero_iff.2 (Canon.isNull_of_map_eq_one u x₀ h))
  let χ : Abelianization (FundamentalGroup F x₀) →* Multiplicative ℤ := Abelianization.lift
    ((Circle.fundamentalGroupEquiv (u x₀)).toMonoidHom.comp (FundamentalGroup.map u x₀))
  obtain ⟨d, hd⟩ := IsCyclic.exists_generator (α := Abelianization (FundamentalGroup F x₀))
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hd a)
  have hχd : (χ d).toAdd ≠ 0 := fun h => hγ ((Circle.fundamentalGroupEquiv (u x₀)).injective (by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hd (Abelianization.of γ))
    have h1 := congrArg χ hk
    rw [map_zpow, show χ d = 1 from Multiplicative.toAdd.injective h, one_zpow] at h1
    rw [map_one]
    exact h1.symm))
  have h2 := congrArg (fun z => (χ z).toAdd) ha2
  simp only [map_pow, map_zpow, toAdd_pow, toAdd_zpow, map_one, toAdd_one, smul_eq_mul,
    nsmul_eq_mul, mul_eq_zero, hχd] at h2
  obtain rfl : i = 0 := by simpa using h2
  exact zpow_zero d

end Surface

namespace SmithConjecture

/-- **The representation of a periodic exterior.**  For a geometrically atoroidal periodic
exterior the hyperbolisation theorem gives a peripheral element as in the definition and a
non-commutative representation that sends it and the peripheral elements to parabolic ones. -/
theorem exists_parabolic_representation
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
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {p : ℕ} (hM : IsPeriodicExterior M p)
    (hg : NormalSurfaces.TorusUniqueness.IsGeomAtoroidal M) :
    ∃ (b : Canon.manifoldBoundary 3 M) (m : FundamentalGroup M (b : M))
      (φ : FundamentalGroup M (b : M) →* Multiplicative (ZMod p)),
      φ m = Multiplicative.ofAdd 1 ∧ φ.ker = Subgroup.normalClosure {m ^ p} ∧
      ∃ ρ : FundamentalGroup M (b : M) →*
          (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
        (∀ g, ρ g ∈ Hyperbolic.moebius.range) ∧
        (∀ A, Hyperbolic.moebius A = ρ m →
          Matrix.trace A.1 = 2 ∨ Matrix.trace A.1 = -2) ∧
        (∀ a A, Hyperbolic.moebius A = ρ (FundamentalGroup.map
            (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 M, M)) b a) →
          Matrix.trace A.1 = 2 ∨ Matrix.trace A.1 = -2) ∧
        ∃ x y, ¬ Commute (ρ x) (ρ y) := by
  obtain ⟨hp, hX, hT, b, a, φ, hφm, hker⟩ := hM
  refine ⟨b, _, φ, hφm, hker, ?_⟩
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.secondCountable
  have : LocallyPathConnectedSpace M := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hTM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have hbe := hTM.boundary_eq_other
  have hinj : Manifold3.IsPi1Injective (TopManifold.boundary 3 M) := by
    rw [hbe]
    exact hX.isPi1Injective
  obtain ⟨φT⟩ := hT
  have htori : Manifold3.HasToroidalBoundary M :=
    ⟨1, ⟨((Homeomorph.setCongr hbe).trans φT).trans
      (Homeomorph.uniqueProd (Fin 1) (Circle × Circle)).symm⟩⟩
  have hsf := isEmpty_seifertFibration hX ⟨φT⟩ ⟨a, rfl⟩ hp hφm hker
  have hat := TorusTheorem.isAtoroidal_of_isGeomAtoroidal hX hg hsf
  -- the abelianised group is cyclic
  have hab : IsCyclic (Abelianization (FundamentalGroup M (b : M))) := by
    refine ⟨Abelianization.of (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 M, M)) b a), fun g => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact mem_zpowers_of_commute (normalClosure_singleton_eq_top hφm hker) Abelianization.of g
  rcases hyp M (Bridge.isOrientableB_halfSpace_of_isOrientableManifold hX.isOrientableManifold)
    ((Manifold3.isIrreducible_iff_other hTM).2 hX.isIrreducible) htori
    ⟨b, hbe.symm.subset b.2⟩ hinj b (Manifold3.exists_peripheral_of_isAtoroidal hat _)
    with ⟨⟨h⟩⟩ | ⟨F, _, π, hF, hπ⟩ | hS
  · exact absurd hab (Manifold3.not_isCyclic_abelianization_of_homeomorph_torusProduct h _)
  · obtain ⟨x₀, hx₀⟩ := hF.not_isCyclic_abelianization
    obtain ⟨z, rfl⟩ := hπ.surjective x₀
    let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (b : M) z)).trans
        (MulEquiv.ofBijective _ (hπ.bijective_fundamentalGroup_map z))
    exact absurd (isCyclic_of_surjective e.abelianizationCongr e.abelianizationCongr.surjective)
      hx₀
  · exact exists_parabolic_of_carriesFiniteVolumeStructure ⟨φT⟩ (hX.isPi1Injective b) hS ⟨a, rfl⟩
      hp.ne_zero hker

end SmithConjecture
