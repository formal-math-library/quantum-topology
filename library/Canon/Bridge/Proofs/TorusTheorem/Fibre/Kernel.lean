/-
A class of a toral piece that is not zero on the boundary, and its kernel.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Manifold3.Fibration.Proofs.FibreSurface
import Canon.Manifold3.ThurstonNorm.Proofs.BoundaryTorusClass
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.BoundaryCohomology
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel

/-!
# A class of a toral piece and its kernel

By half lives, half dies a toral piece has a homomorphism to the integers that is not trivial on
a boundary torus.  When a finitely generated kernel of such a homomorphism avoids a class that
lies in every boundary group, it is the group of a fibre surface with boundary, so it is free.

## Main results

* `TorusTheorem.exists_hom_ne_one_on_boundary`
* `TorusTheorem.fg_fundamentalGroup`
* `TorusTheorem.isFreeGroup_ker`
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace TorusTheorem

variable {X : Type} [TopologicalSpace X]

/-- The inclusion of the boundary. -/
abbrev boundaryVal (X : Type) [TopologicalSpace X] : C(Canon.manifoldBoundary 3 X, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A homeomorphism carries the boundary group at a point into that at its image. -/
theorem map_range_boundaryVal {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (y : Canon.manifoldBoundary 3 X) :
    ∃ hy : e y ∈ Canon.manifoldBoundary 3 Y, ∀ g ∈ (map (boundaryVal X) y).range,
      map (e : C(X, Y)) y g ∈ (map (boundaryVal Y) ⟨e y, hy⟩).range := by
  have hmem : ∀ z : Canon.manifoldBoundary 3 X, e z ∈ Canon.manifoldBoundary 3 Y := fun z => by
    rw [← Canon.image_manifoldBoundary e]
    exact ⟨z, z.2, rfl⟩
  refine ⟨hmem y, ?_⟩
  rintro _ ⟨b, rfl⟩
  let e' : C(Canon.manifoldBoundary 3 X, Canon.manifoldBoundary 3 Y) :=
    ⟨fun z => ⟨e z, hmem z⟩, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨map e' y b, ?_⟩
  induction b using Path.Homotopic.Quotient.ind with | mk l => ?_
  rfl

/-- A homeomorphism carries only boundary classes into the boundary group at the image. -/
theorem mem_range_boundaryVal_of_map {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (y : Canon.manifoldBoundary 3 X) (hy : e y ∈ Canon.manifoldBoundary 3 Y)
    {g : FundamentalGroup X (y : X)}
    (hg : map (e : C(X, Y)) y g ∈ (map (boundaryVal Y) ⟨e y, hy⟩).range) :
    g ∈ (map (boundaryVal X) y).range := by
  obtain ⟨hxs, hmap⟩ := map_range_boundaryVal e.symm ⟨e y, hy⟩
  induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨b', hb'⟩ := hmap _ hg
  induction b' using Path.Homotopic.Quotient.ind with | mk l' => ?_
  let l'' : Path y y :=
    l'.cast (Subtype.ext (e.symm_apply_apply _).symm) (Subtype.ext (e.symm_apply_apply _).symm)
  refine ⟨FundamentalGroup.fromPath (qmk l''), Path.Homotopic.Quotient.eq.2 ?_⟩
  have h : (l'.map (boundaryVal X).continuous).Homotopic
      ((l.map e.continuous).map e.symm.continuous) := Path.Homotopic.Quotient.eq.1 hb'
  obtain ⟨F⟩ := h
  exact ⟨⟨⟨F.toContinuousMap, fun t => F.apply_zero t,
    fun t => (F.apply_one t).trans (e.symm_apply_apply _)⟩, fun t u hu => F.eq_fst t hu⟩⟩

/-- The fundamental group of a toral piece is finitely generated. -/
theorem fg_fundamentalGroup (hX : IsToralPiece X) (x₀ : X) : Group.FG (FundamentalGroup X x₀) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := hX.isIrreducible.exists_halfSpaceModel hX.isOrientableManifold
  have := e.compactSpace
  have : ConnectedSpace M := e.surjective.connectedSpace e.continuous
  have := (hX.isOrientableManifold.of_homeomorph e).1.t2Space
  have : LocallyPathConnectedSpace M :=
    (hX.isOrientableManifold.of_homeomorph e).1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hM : SemilocallySimplyConnected M := fun x => by
    obtain ⟨N, hN, hl⟩ := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) x
    refine ⟨N, hN, fun a b γ γ' hγ hγ' => ?_⟩
    have h := hl a (γ.trans γ'.symm) (by
      rw [Path.trans_range, Path.symm_range]
      exact union_subset (range_subset_iff.2 hγ) (range_subset_iff.2 hγ'))
    have h' := Path.Homotopic.Quotient.eq.2 h
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl] at h'
    refine Path.Homotopic.Quotient.eq.1 ?_
    have h'' := congrArg (fun r => r.trans (qmk γ')) h'
    simpa using h''
  have := hM.fundamentalGroup_fg (e x₀)
  exact Group.fg_of_surjective
    (f := (MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph e x₀)).symm
      |>.toMonoidHom) (MulEquiv.surjective _)

/-- **A class that is not zero on the boundary.** Some homomorphism of the group of a toral piece
to the integers is not trivial on a boundary group. -/
theorem exists_hom_ne_one_on_boundary (hX : IsToralPiece X) :
    ∃ (x : Canon.manifoldBoundary 3 X) (φ : FundamentalGroup X (x : X) →* Multiplicative ℤ),
      ∃ g ∈ (map (boundaryVal X) x).range, φ g ≠ 1 := by
  have := hX.compactSpace
  have := hX.connectedSpace
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := hX.isIrreducible.exists_halfSpaceModel hX.isOrientableManifold
  have := e.compactSpace
  have hor := hX.isOrientableManifold.of_homeomorph e
  have : ConnectedSpace M := e.surjective.connectedSpace e.continuous
  have := hor.1.t2Space
  have : LocallyPathConnectedSpace M := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hb : ∀ z, e z ∈ Canon.manifoldBoundary 3 M ↔ z ∈ Canon.manifoldBoundary 3 X := fun z => by
    rw [← Canon.image_manifoldBoundary e, e.injective.mem_set_image]
  obtain ⟨b₀, hb₀⟩ := hX.boundary_nonempty
  obtain ⟨x', hx', φ, hφ⟩ := Canon.exists_firstCohomology_ne_zero_on_boundary hor
    ⟨_, (hb b₀).2 hb₀⟩ fun w hw => ⟨fun q => by
      obtain ⟨z, rfl⟩ := e.surjective w
      obtain ⟨τ⟩ := hX.nonempty_torus z ((hb z).1 hw)
      have him : e '' connectedComponentIn (Canon.manifoldBoundary 3 X) z =
          connectedComponentIn (Canon.manifoldBoundary 3 M) (e z) := by
        rw [← Canon.image_manifoldBoundary e, e.image_connectedComponentIn ((hb z).1 hw)]
      exact Manifold3.isEmpty_torus_homeomorph_sphere.false
        ((τ.symm.trans ((e.image _).trans (Homeomorph.setCongr him))).trans q)⟩
  obtain ⟨x, rfl⟩ := e.surjective x'
  have hx : x ∈ Canon.manifoldBoundary 3 X := (hb x).1 hx'
  set B := Canon.manifoldBoundary 3 M
  set K := connectedComponentIn B (e x)
  let j : C(K, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let k₀ : K := ⟨e x, mem_connectedComponentIn hx'⟩
  have := hor.1.secondCountable
  have : LocallyPathConnectedSpace B :=
    (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (n := 2)
      hor.1.manifoldInterior_boundary_eq_univ).locallyPathConnectedSpace
  have : PathConnectedSpace K := isPathConnected_iff_pathConnectedSpace.1 (by
    rw [show K = _ from connectedComponentIn_eq_image hx']
    exact (isOpen_connectedComponent.isConnected_iff_isPathConnected.1
      isConnected_connectedComponent).image continuous_subtype_val)
  let H := (Canon.Hurewicz.hurewiczIso (e x)).toLinearEquiv
  let f : Canon.AbelianizedFundamentalGroup M (e x) →+ ℤ := φ.comp H.toLinearMap.toAddMonoidHom
  let ψ : FundamentalGroup M (e x) →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicativeRight f).comp Abelianization.of
  -- a loop of the component on which the class is not zero
  have hex : ∃ b : FundamentalGroup K k₀, ψ (map j k₀ b) ≠ 1 := by
    by_contra hall
    push Not at hall
    refine hφ (AddMonoidHom.ext fun v => ?_)
    obtain ⟨c, rfl⟩ := (Canon.Hurewicz.hurewiczIso k₀).toLinearEquiv.surjective v
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
    obtain rfl : Canon.abelianizedClass γ = c := congrArg Additive.ofMul hγ
    refine (congrArg φ (Canon.Hurewicz.toHomology_naturality k₀ j _)).trans ?_
    exact congrArg Multiplicative.toAdd (hall γ)
  obtain ⟨b, hb⟩ := hex
  let ι : C(K, B) := ⟨fun z => ⟨z, connectedComponentIn_subset B (e x) z.2⟩, by fun_prop⟩
  refine ⟨⟨x, hx⟩, ψ.comp (map (e : C(X, M)) x), ?_⟩
  have hgb : map j k₀ b ∈ (map (boundaryVal M) ⟨e x, hx'⟩).range := by
    refine ⟨map ι k₀ b, ?_⟩
    induction b using Path.Homotopic.Quotient.ind with | mk l => ?_
    rfl
  obtain ⟨g, hg⟩ := (Canon.bijective_fundamentalGroup_map_homeomorph e x).2 (map j k₀ b)
  exact ⟨g, mem_range_boundaryVal_of_map e ⟨x, hx⟩ hx' (hg ▸ hgb),
    fun h => hb (by rwa [MonoidHom.comp_apply, hg] at h)⟩

/-- **The kernel is free.** If a finitely generated kernel of an epimorphism to the integers
avoids a class that lies in every boundary group of a toral piece, it is free. -/
theorem isFreeGroup_ker (hX : IsToralPiece X) (x₀ : X)
    {φ : FundamentalGroup X x₀ →* Multiplicative ℤ} (hφ : Surjective φ) (hfg : φ.ker.FG)
    {c : FundamentalGroup X x₀} (hc : φ c ≠ 1)
    (hmem : ∀ (y : Canon.manifoldBoundary 3 X) (γ : Path x₀ (y : X)),
      fundamentalGroupMulEquivOfPath γ c ∈ (map (boundaryVal X) y).range) :
    IsFreeGroup φ.ker := by
  have := hX.compactSpace
  have := hX.connectedSpace
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := hX.isIrreducible.exists_halfSpaceModel hX.isOrientableManifold
  have := e.compactSpace
  have hor := hX.isOrientableManifold.of_homeomorph e
  have : ConnectedSpace M := e.surjective.connectedSpace e.continuous
  have := hor.1.t2Space
  have : LocallyPathConnectedSpace M := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hirr : Manifold3.IsIrreducible M := (hX.isIrreducible.of_homeomorph e).toManifold3
  let E : FundamentalGroup X x₀ ≃* FundamentalGroup M (e x₀) :=
    MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph e x₀)
  let φ' : FundamentalGroup M (e x₀) →* Multiplicative ℤ := φ.comp E.symm.toMonoidHom
  have hker : φ.ker.map E.toMonoidHom = φ'.ker := by
    rw [Subgroup.map_equiv_eq_comap_symm']
    rfl
  let eK : φ.ker ≃* φ'.ker := (E.subgroupMap φ.ker).trans (MulEquiv.subgroupCongr hker)
  have : Group.FG φ.ker := (Group.fg_iff_subgroup_fg _).2 hfg
  have hfg' : φ'.ker.FG :=
    (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := eK.toMonoidHom) eK.surjective)
  obtain ⟨C, y, hy, q, hC, hCp, hinj, -, hstab, -, himg⟩ :=
    Manifold3.exists_fibre_surface hirr (φ := φ') (hφ.comp E.symm.surjective) hfg'
  -- the surface meets the boundary
  have hmeet : (C ∩ Canon.manifoldBoundary 3 M).Nonempty := by
    by_contra hne
    obtain ⟨b, hb⟩ := hX.boundary_nonempty
    obtain ⟨hb', hmap⟩ := map_range_boundaryVal e ⟨b, hb⟩
    have := hX.isOrientableManifold.1.locallyPathConnectedSpace
    have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    let γ : Path x₀ b := PathConnectedSpace.somePath _ _
    have h := hmap _ (hmem ⟨b, hb⟩ γ)
    rw [map_fundamentalGroupMulEquivOfPath] at h
    have hsub : Canon.manifoldBoundary 3 M ⊆ Cᶜ := fun z hz hzC => hne ⟨z, hzC, hz⟩
    have hEc : E c • Canon.Piece.of (hsub hb') (qmk (γ.map e.continuous)) =
        Canon.Piece.of (hsub hb') (qmk (γ.map e.continuous)) := by
      rw [Canon.Piece.smul_mk_eq_iff]
      obtain ⟨u, hu⟩ := h
      let i : C(Canon.manifoldBoundary 3 M, ↥Cᶜ) :=
        ⟨fun z => ⟨z, hsub z.2⟩, continuous_subtype_val.subtype_mk _⟩
      refine ⟨map i ⟨e b, hb'⟩ u, ?_⟩
      apply (fundamentalGroupMulEquivOfPath (γ.map e.continuous)).injective
      rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulEquiv.apply_symm_apply]
      refine Eq.trans ?_ hu
      induction u using Path.Homotopic.Quotient.ind with | mk l => ?_
      rfl
    have := hstab (Canon.Piece.of (hsub hb') (qmk (γ.map e.continuous))) ▸ MulAction.mem_stabilizer_iff.2 hEc
    rw [MonoidHom.mem_ker] at this
    exact hc (by simpa [φ'] using this)
  have hfree : IsFreeGroup (FundamentalGroup C ⟨y, hy⟩) := hC.isFreeGroup_fundamentalGroup
    (fun z hz => by rwa [hCp.isConnected.isPreconnected.connectedComponentIn hz]) _
  let ι : C(C, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : Injective ((fundamentalGroupMulEquivOfPath q).symm.toMonoidHom.comp (map ι ⟨y, hy⟩)) :=
    (fundamentalGroupMulEquivOfPath q).symm.injective.comp (hinj _)
  have : IsFreeGroup φ'.ker := IsFreeGroup.ofMulEquiv
    ((MonoidHom.ofInjective hι).trans (MulEquiv.subgroupCongr himg))
  exact IsFreeGroup.ofMulEquiv eK.symm

end TorusTheorem
