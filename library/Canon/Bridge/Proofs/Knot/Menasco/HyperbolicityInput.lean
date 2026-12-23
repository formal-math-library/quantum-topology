/-
The exterior of a non-split link as input of the hyperbolisation of Haken manifolds.
-/
import Canon.Bridge.Proofs.Knot.Menasco.BoundaryTorusInjective
import Canon.Bridge.Proofs.Knot.Menasco.LinkComplement
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.FundamentalGroup.Peripheral
import Canon.Hyperbolic.FiniteVolume
import Canon.Knot.Hyperbolic
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold3.SeifertVolume.ToroidalBoundary
import Canon.Manifold3.GromovNorm.Proofs.KnotExterior
import Canon.Manifold3.Incompressible
import Canon.Manifold3.ToroidalBoundary
import Canon.Surface.Nonorientable
import Canon.Topology.IBundle

/-!
# The exterior of a non-split link as input of hyperbolisation

The exterior of a tube of a non-split link of the 3-sphere, which if a knot is not trivial, is a
compact, connected, orientable, irreducible 3-manifold whose boundary is one `π₁`-injective torus
for each component, and its interior is the complement of the link.  So the link is hyperbolic
when the free abelian subgroups of rank two of the group of the exterior are peripheral and the
exterior is neither of the two interval bundles.

## Main results

* `Knot.Tube.hasToroidalBoundary_exterior`;
* `Knot.Tube.isPi1Injective_boundary_exterior_of_not_isSplitLink`;
* `Knot.Link.isHyperbolic_of_exterior_hyperbolisation`.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Knot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Tube

/-- The boundary of the exterior of a tube of a link consists of one torus for each component. -/
theorem hasToroidalBoundary_exterior {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L) :
    Manifold3.HasToroidalBoundary ↥T.exterior := by
  let Y : Fin n → Set ↥T.exterior := fun i => Subtype.val ⁻¹' T.boundaryTorus i
  have hY : Pairwise (Function.onFun Disjoint Y) := fun i j hij =>
    (T.disjoint_boundaryTorus hij).preimage _
  have htorus : ∀ i, Nonempty (↥(Y i) ≃ₜ Circle × Circle) := fun i => by
    obtain ⟨e⟩ := T.nonempty_homeomorph_boundaryTorus i
    exact ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
      (by rw [Set.image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 (T.boundaryTorus_subset_exterior i)]))).trans e⟩
  obtain ⟨g⟩ := Manifold3.nonempty_homeomorph_fin_prod hY htorus
  exact ⟨n, ⟨(Homeomorph.setCongr (by rw [T.boundary_exterior, preimage_iUnion])).trans g⟩⟩

/-- The boundary of the exterior of a non-split link, which if a knot is not trivial, is
`π₁`-injective. -/
theorem isPi1Injective_boundary_exterior_of_not_isSplitLink {n : ℕ} {L : Link (𝓡 3) E3 n}
    (T : Tube L.toSphere) (hn : 0 < n) (hs : ¬ L.IsSplitLink)
    (hu : n = 1 → ¬ L.UnorientedEquivalent (trivialLink n)) :
    Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥T.exterior) := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · have hinj := T.isPi1Injective_boundaryTorus_knot (hu rfl)
    let S : Set ↥L.toSphere.complement := Subtype.val ⁻¹' T.boundaryTorus 0
    have hB : ∀ y : ↥T.exterior,
        y ∈ TopManifold.boundary 3 ↥T.exterior ↔ (y : S3) ∈ T.boundaryTorus 0 := fun y => by
      simp [T.boundary_exterior]
    let a : C(TopManifold.boundary 3 ↥T.exterior, S) :=
      ⟨fun y => ⟨T.exteriorInclusion y.1, (hB y.1).1 y.2⟩, by fun_prop⟩
    let b : C(S, TopManifold.boundary 3 ↥T.exterior) :=
      ⟨fun z => ⟨⟨z.1.1, T.boundaryTorus_subset_exterior 0 z.2⟩, (hB _).2 z.2⟩, by fun_prop⟩
    intro x
    refine Canon.fundamentalGroup_map_injective_of_comp (g := T.exteriorInclusion)
      fun p q h => ?_
    rw [show T.exteriorInclusion.comp ⟨Subtype.val, continuous_subtype_val⟩ =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, ↥L.toSphere.complement)).comp a from rfl,
      Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at h
    refine Canon.fundamentalGroup_map_injective_of_comp (g := b) ?_ (hinj (a x) h)
    rw [show b.comp a = ContinuousMap.id _ from rfl]
    exact Canon.fundamentalGroup_map_id_injective x
  · have h := T.isPi1Injective_boundary_exterior h2 (L.isIrreducible_complement hn hs)
    rwa [← T.isTopologicalManifold_exterior.boundary_eq_other] at h

end Tube

namespace Link

/-- **Reduction of hyperbolicity to the hyperbolisation of Haken manifolds.**  A non-split link
of the 3-sphere, which if a knot is not trivial, is hyperbolic if hyperbolisation holds for
manifolds bounded by tori, every free abelian subgroup of rank two of the group of its exterior
is peripheral, and the exterior is neither of the two interval bundles. -/
theorem isHyperbolic_of_exterior_hyperbolisation
    (hyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
      [CompactSpace M] [ConnectedSpace M],
      Manifold.IsOrientableB (𝓡∂ 3) M → Manifold3.IsIrreducible M →
      Manifold3.HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      Manifold3.IsPi1Injective (TopManifold.boundary 3 M) → ∀ x : M,
      (∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) →
      Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    {n : ℕ} {L : Link (𝓡 3) E3 n} (hn : 0 < n) (hs : ¬ L.IsSplitLink)
    (hu : n = 1 → ¬ L.UnorientedEquivalent (trivialLink n)) (T : Tube L.toSphere)
    (x : ↥T.exterior)
    (hperiph : ∀ H : Subgroup (FundamentalGroup ↥T.exterior x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 ↥T.exterior x, ∃ K ∈ C, H ≤ K)
    (hprod : ¬ Nonempty (↥T.exterior ≃ₜ (Circle × Circle) × unitInterval))
    (hklein : ¬ ∃ (F : Type) (_ : TopologicalSpace F) (p : ↥T.exterior → F),
      Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) :
    L.toSphere.IsHyperbolic := by
  obtain ⟨cs, hM, hor⟩ := Manifold3.GromovThurston.exists_orientable_smoothStructure_exterior T
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := T.connectedSpace_exterior_link
  have hne : (TopManifold.boundary 3 ↥T.exterior).Nonempty := by
    obtain ⟨e⟩ := T.nonempty_homeomorph_boundaryTorus ⟨0, hn⟩
    obtain ⟨y, hy⟩ := e.symm (1, 1)
    exact ⟨⟨y, T.boundaryTorus_subset_exterior _ hy⟩, by
      rw [T.boundary_exterior]
      exact mem_iUnion.2 ⟨_, hy⟩⟩
  obtain ⟨S, hΓ, -, -, hv⟩ := ((hyp ↥T.exterior hor
    (T.isIrreducible_exterior (L.isIrreducible_complement hn hs)).toManifold3
    T.hasToroidalBoundary_exterior hne
    (T.isPi1Injective_boundary_exterior_of_not_isSplitLink hn hs hu) x hperiph).resolve_left
      hprod).resolve_left hklein
  obtain ⟨f⟩ := T.nonempty_complement_homeomorph_interior_exterior
  exact ⟨S.transport (f.trans ((Homeomorph.setCongr (T.interior_exterior.trans
    T.range_interior_exterior.symm)).trans
      T.isOpenEmbedding_interior_exterior.isEmbedding.toHomeomorph.symm)), hΓ, hv⟩

end Link

end Knot

end
