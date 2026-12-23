/-
Finite quotients of the group of a hyperbolic piece adapted to its boundary.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Piece
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.FiniteTypeFoundations.Topology.HomologyBallCriterion
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Hyperbolic.PowerQuotients
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Separation
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve

/-!
# Finite quotients of the group of a hyperbolic piece

Let the interior of a compact irreducible orientable 3-manifold with injective boundary of tori
carry a complete hyperbolic structure of finite volume.  No boundary group has finite index, so
each is a maximal abelian subgroup of parabolic elements.  Hence, for large primes `q` and then
large primes `p`, the group has finite quotients whose kernels meet each boundary group in its
`q * p`-th powers and separate given elements from one and from boundary groups.  This is what
gluing along the tori of a torus decomposition needs of a hyperbolic piece.

## Main results

* `NormalSurfaces.TorusUniqueness.IsToralPiece.not_isVirtuallyBoundary`
* `NormalSurfaces.TorusUniqueness.IsToralPiece.hasBoundaryQuotients`
-/

open Set Topology
open FundamentalGroup (peripheralSubgroupB fundamentalGroupMulEquivOfPath)

noncomputable section

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- The holonomy of the interior, read on the group of the piece. -/
theorem IsToralPiece.exists_holonomy (hX : IsToralPiece X)
    (S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) (x : X) :
    S.Γ ≤ Hyperbolic.orientationPreserving ∧
      ∃ r : FundamentalGroup X x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
        Function.Injective r ∧ (∀ g, Hyperbolic.pslIsometry (r g) ∈ S.Γ) ∧
          ∀ g ∈ S.Γ, ∃ h, Hyperbolic.pslIsometry (r h) = g := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have hopen : IsOpen (TopManifold.boundary 3 X)ᶜ :=
    (TopManifold.isClosed_boundary_of_forall_exists_chart
      fun y => hM.exists_halfSpace_chart y).isOpen_compl
  have : Nonempty ↥(TopManifold.boundary 3 X)ᶜ :=
    ⟨S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)⟩
  have hΓ : S.Γ ≤ Hyperbolic.orientationPreserving :=
    S.le_orientationPreserving_of_isOrientableManifold
      (hX.isOrientableManifold.of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal)
  refine ⟨hΓ, ?_⟩
  have := hM.pathConnectedSpace
  obtain ⟨e⟩ := FiniteTypeFoundations.nonempty_homotopyEquiv_compl_boundary hM
  set y := S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
  let f : FundamentalGroup X x ≃* S.Γ :=
    ((((FundamentalGroup.mulEquivOfHomotopyEquiv e y).trans
      (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (e y) x))).symm).trans
        (S.proj_isQuotientCoveringMap.fundamentalGroupEquiv
          ⟨Hyperbolic.UpperHalfSpace.mk 0 1 one_pos, rfl⟩)).trans (MulEquiv.inv' S.Γ).symm
  refine ⟨(Hyperbolic.pslOfMem hΓ).comp f.toMonoidHom, fun a b h => f.injective ?_, fun g => ?_,
    fun g hg => ⟨f.symm ⟨g, hg⟩, ?_⟩⟩
  · have h' := congrArg Hyperbolic.pslIsometry h
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      Hyperbolic.pslIsometry_pslOfMem] at h'
    exact Subtype.ext h'
  · rw [MonoidHom.comp_apply, Hyperbolic.pslIsometry_pslOfMem]
    exact SetLike.coe_mem _
  · rw [MonoidHom.comp_apply, Hyperbolic.pslIsometry_pslOfMem, MulEquiv.coe_toMonoidHom,
      f.apply_symm_apply]

/-- A boundary group, with a basis. -/
theorem IsToralPiece.exists_hom_range_eq (hX : IsToralPiece X) {x : X}
    (a : Canon.manifoldBoundary 3 X) (γ : Path (a : X) x) :
    ∃ e : Multiplicative (Fin 2 → ℤ) →* FundamentalGroup X x, Function.Injective e ∧
      e.range = peripheralSubgroupB (Canon.manifoldBoundary 3 X) a γ := by
  obtain ⟨f⟩ := hX.nonempty_mulEquiv_peripheralSubgroupB rfl a γ
  let g : Multiplicative (Fin 2 → ℤ) ≃* Multiplicative (ℤ × ℤ) :=
    (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv.toMultiplicative
  refine ⟨(Subgroup.subtype _).comp (g.trans f.symm).toMonoidHom,
    (Subgroup.subtype_injective _).comp (g.trans f.symm).injective, ?_⟩
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top_of_surjective _ (g.trans f.symm).surjective,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- No boundary group of a piece with interior of finite volume has finite index. -/
theorem IsToralPiece.not_isVirtuallyBoundary (hX : IsToralPiece X)
    (S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) (hvol : S.volume < ⊤) :
    ¬ IsVirtuallyBoundary X := by
  rintro ⟨a, ha⟩
  obtain ⟨hΓ, r, hr, hrΓ, hsurj⟩ := hX.exists_holonomy S (a : X)
  obtain ⟨e, he, hrange⟩ := hX.exists_hom_range_eq a (Path.refl (a : X))
  refine Hyperbolic.not_finiteIndex_range_of_volume_lt_top S hΓ hvol hr hrΓ hsurj he ?_
  rw [hrange, peripheralSubgroupB]
  exact ⟨(Subgroup.index_map_of_bijective (MulEquiv.bijective _) _).trans_ne ha.index_ne_zero⟩

/-- **Hyperbolic pieces.**  The group of a piece with interior of finite volume has quotients
that meet its boundary groups in the powers by products of two large primes, and separate. -/
theorem IsToralPiece.hasBoundaryQuotients (hX : IsToralPiece X)
    (S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) (hvol : S.volume < ⊤) (x : X) :
    Manifold3.HasBoundaryQuotients x := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  have : T2Space X := hM.2.1
  have : Group.FG (FundamentalGroup X x) := hM.semilocallySimplyConnected.fundamentalGroup_fg x
  have hnv := hX.not_isVirtuallyBoundary S hvol
  obtain ⟨hΓ, r, hr, hrΓ, -⟩ := hX.exists_holonomy S x
  set A := Canon.manifoldBoundary 3 X with hA
  -- the boundary has finitely many path components
  have : CompactSpace A := by
    rw [← isCompact_iff_compactSpace, hA, ← hM.boundary_eq_other]
    exact (TopManifold.isClosed_boundary_of_forall_exists_chart
      fun y => hM.exists_halfSpace_chart y).isCompact
  have : LocallyPathConnectedSpace A :=
    (Canon.DehnLemma.hasPlaneCharts_manifoldBoundary
      hX.isOrientableManifold.1).locallyPathConnectedSpace
  have : Finite (ConnectedComponents A) := finite_of_compact_of_discrete
  let rep : ConnectedComponents A → A := Function.surjInv ConnectedComponents.surjective_coe
  let γ₀ : ∀ j, Path (rep j : X) x := fun j => PathConnectedSpace.somePath _ _
  choose e he hrange using fun j => hX.exists_hom_range_eq (rep j) (γ₀ j)
  have hmax : ∀ j h, (∀ y ∈ (e j).range, Commute h y) → h ∈ (e j).range := by
    intro j h hh
    rw [hrange] at hh ⊢
    refine mem_peripheralSubgroupB_of_map_conj_eq hX hnv rfl (γ₀ j)
      (Subgroup.ext fun y => ⟨?_, fun hy => ⟨y, hy, ?_⟩⟩)
    · rintro ⟨z, hz, rfl⟩
      show h * z * h⁻¹ ∈ _
      rwa [(hh z hz).eq, mul_inv_cancel_right]
    · show h * y * h⁻¹ = y
      rw [(hh y hy).eq, mul_inv_cancel_right]
  have hpq := (Hyperbolic.hasPowerQuotients_of_maximal_abelian S.free S.properlyDiscontinuous hr
    hrΓ e he hmax).conjugates
  -- every boundary group is conjugate to a chosen one
  have hconj : ∀ (a : A) (γ : Path (a : X) x), ∃ q : ConnectedComponents A × FundamentalGroup X x,
      peripheralSubgroupB A a γ = (e q.1).range.map (MulAut.conj q.2).toMonoidHom := by
    intro a γ
    have hj : rep (ConnectedComponents.mk a) ∈ pathComponent a := by
      rw [pathComponent_eq_connectedComponent,
        ← ConnectedComponents.coe_eq_coe', Function.surjInv_eq ConnectedComponents.surjective_coe]
    obtain ⟨δ⟩ : Joined (rep (ConnectedComponents.mk a)) a := Joined.symm hj
    refine ⟨(ConnectedComponents.mk a, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((γ₀ _).symm.trans ((δ.map continuous_subtype_val).trans γ)))), ?_⟩
    rw [hrange, ← FundamentalGroup.peripheralSubgroup_path_in A δ γ]
    exact FundamentalGroup.peripheralSubgroup_eq_map_conj A _ _ _
  have hcomm : ∀ q : ConnectedComponents A × FundamentalGroup X x,
      ∀ y ∈ (e q.1).range.map (MulAut.conj q.2).toMonoidHom,
      ∀ z ∈ (e q.1).range.map (MulAut.conj q.2).toMonoidHom, Commute y z := by
    rintro q _ ⟨_, ⟨u, rfl⟩, rfl⟩ _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ((Commute.all u v).map (e q.1)).map _
  choose σ hσ using fun i : Manifold3.BoundaryPath x => hconj i.1 i.2.symm
  refine Eq.mp (congrArg Group.HasPairPowerQuotients (funext fun i => ?_)) ((hpq.pair hcomm).comp σ)
  exact (hσ i).symm.trans (Manifold3.boundaryGroup_eq_peripheralSubgroupB i).symm

end NormalSurfaces.TorusUniqueness

end
