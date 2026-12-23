import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Existence.Separating
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Other.Proofs.Lemmas.Combinatorics.IntegerLine
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.ClosedComponents
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# A sphere that does not separate

A closed connected 3-manifold with infinite cyclic fundamental group has a two-sided sphere that
does not separate. The surface of the translation action on the line has π₁-injective components,
so they are spheres, and if all of them separated a label would be fixed.

## Main results

* `Canon.SpherePair.exists_nonseparating_sphere`
-/

noncomputable section

open Set Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.SpherePair

/-- If all loops fix no label, one of any finitely many simply connected two-sided pieces making up
the surface of a labelling does not separate. -/
theorem exists_isPreconnected_compl_of_labelling {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [PathConnectedSpace M] {x₀ : M}
    {ψ : FundamentalGroup M x₀ →* Multiplicative ℤ} (hψ : ψ ≠ 1) {S : Set M} (h2 : IsTwoSided S)
    {𝒞 : Finset (Set M)} (hcov : S = ⋃ C ∈ 𝒞, C)
    (hcl : ∀ C ∈ 𝒞, IsClosed C ∧ IsCompact C ∧ IsOpen (Subtype.val ⁻¹' C : Set S))
    (hsc : ∀ C ∈ 𝒞, SimplyConnectedSpace C) (L : Labelling (translate ψ) Sᶜ) :
    ∃ C ∈ 𝒞, IsPreconnected Cᶜ := by
  classical
  by_contra! hall
  have key : ∀ R ⊆ 𝒞, Nonempty (Labelling (translate ψ) (⋃ C ∈ R, C)ᶜ) →
      Nonempty (Labelling (translate ψ) (univ : Set M)) := by
    intro R
    induction R using Finset.induction_on with
    | empty => exact fun _ ⟨L⟩ => ⟨L.restrict (by simp)⟩
    | @insert C R hC ih =>
      intro hR ⟨L⟩
      obtain ⟨hC𝒞, hR𝒞⟩ := Finset.insert_subset_iff.1 hR
      obtain ⟨hCcl, hCc, hCo⟩ := hcl C hC𝒞
      have hCS : C ⊆ S := hcov ▸ fun x hx => mem_biUnion hC𝒞 hx
      obtain ⟨c, hc, hc0, hcS⟩ := h2.exists_collar hCS hCo
      have := isCompact_iff_compactSpace.1 hCc
      have := hsc C hC𝒞
      have hrange : (range fun y : C => c (y, 0)) = C := by
        rw [funext hc0]; exact Subtype.range_coe
      have hopen : IsOpen (⋃ D ∈ insert C R, D)ᶜ :=
        ((insert C R).finite_toSet.isClosed_biUnion fun D hD => (hcl D (hR hD)).1).isOpen_compl
      have hWc : ∀ (y : C) (t : ℝ), c (y, t) ∈ (⋃ D ∈ insert C R, D)ᶜ ↔ t ≠ 0 := by
        refine fun y t => ⟨fun hy ht => hy ?_, fun ht hy => ht ?_⟩
        · subst ht
          exact mem_biUnion (Finset.mem_insert_self C R) (hrange.le ⟨y, rfl⟩)
        · obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.1 hy
          obtain ⟨y', hy'⟩ := hrange.ge
            (hcS ⟨mem_range_self _, hcov.ge (mem_biUnion (hR hD) hyD)⟩)
          exact (congrArg Prod.snd (hc.injective hy')).symm
      obtain ⟨L'⟩ := nonempty_labelling_union_of_separating hc hopen hWc
        (by rw [hrange]; exact fun x hx hxC => hx (mem_biUnion (Finset.mem_insert_self C R) hxC))
        (by rw [hrange]; exact hall C hC𝒞) L
      refine ih hR𝒞 ⟨L'.restrict fun x hx => ?_⟩
      by_cases hxC : x ∈ C
      · exact .inr (hrange.ge hxC |>.elim fun y hy => ⟨(y, 0), hy⟩)
      · exact .inl fun h => by
          obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 h
          rcases Finset.mem_insert.1 hD with rfl | hD
          · exact hxC hxD
          · exact hx (mem_biUnion hD hxD)
  obtain ⟨Lu⟩ := key 𝒞 subset_rfl ⟨L.restrict (hcov ▸ subset_rfl)⟩
  obtain ⟨v, hv⟩ := Lu.exists_forall_act_eq
  exact hψ (MonoidHom.ext fun g => Multiplicative.toAdd.injective (by
    simpa [translate] using hv g))

/-- A group that injects into the integers is free. -/
theorem isFreeGroup_of_injective {G : Type*} [Group G] (f : G →* Multiplicative ℤ)
    (hf : Injective f) : IsFreeGroup G := by
  let e : FreeGroup Unit ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  let φ := e.symm.toMonoidHom.comp f
  have hφ : Injective φ := e.symm.injective.comp hf
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hφ).symm

/-- **A closed 3-manifold with infinite cyclic fundamental group has a sphere that does not
separate.** -/
theorem exists_nonseparating_sphere {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hbd : manifoldBoundary 3 M = ∅) {x₀ : M}
    (e : FundamentalGroup M x₀ ≃* Multiplicative ℤ) :
    ∃ C : Set M, IsSmoothTwoSidedSurface C ∧ IsTwoSided C ∧
      Nonempty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ IsPreconnected Cᶜ := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set ψ := e.toMonoidHom
  have hψ : ψ ≠ 1 := fun h => by
    have := DFunLike.congr_fun h (e.symm (Multiplicative.ofAdd 1))
    simp [ψ] at this
  let act : MulAction (FundamentalGroup M x₀) ℤ := MulAction.compHom ℤ ψ
  have hsmul : ∀ (g : FundamentalGroup M x₀) (n : ℤ), g • n = (ψ g).toAdd + n := fun _ _ => rfl
  have hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h => by
      rw [intLine_adj_iff] at h ⊢
      rw [hsmul, hsmul]
      omega
  have hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h hab hba => by
      rw [intLine_adj_iff] at h
      rw [hsmul] at hab hba
      omega
  obtain ⟨S, hS, -, -, ⟨-, hinj⟩, -⟩ := exists_reduced_surface_of_action isTree_intLine
    hadj hinv (W₀ := ∅)
    { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
      map_path := fun x _ hx => hx.elim }
    (Or.inl rfl) fun n => by
      by_contra! hall
      refine hψ (MonoidHom.ext fun g => Multiplicative.toAdd.injective ?_)
      have := hall g
      rw [hsmul] at this
      simpa using this
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨L⟩ := hS.complement
  have := hS.smooth.locallyConnectedSpace
  set 𝒞 := hS.smooth.finite_components.toFinset
  have hsphere : ∀ C ∈ 𝒞, Nonempty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsSmoothTwoSidedSurface C ∧ C ⊆ S ∧ IsOpen (Subtype.val ⁻¹' C : Set S) := by
    intro C hC
    obtain ⟨z, hz, rfl⟩ := (Finite.mem_toFinset _).1 hC
    have hsm := hS.smooth.component z
    have hm := hsm.isTopologicalManifoldWithBoundary
    have := hm.locallyPathConnectedSpace
    have : CompactSpace (connectedComponentIn S z) :=
      isCompact_iff_compactSpace.1 hsm.1.isCompact
    have : ConnectedSpace (connectedComponentIn S z) :=
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hz)
    have hb : manifoldBoundary 2 (connectedComponentIn S z) = ∅ :=
      image_eq_empty.1 (hsm.boundary_eq.trans (by rw [hbd, inter_empty]))
    let y : connectedComponentIn S z := ⟨z, mem_connectedComponentIn hz⟩
    let ι : C(connectedComponentIn S z, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let P := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (ι y) x₀)
    have := isFreeGroup_of_injective ((e.toMonoidHom.comp P.toMonoidHom).comp
      (FundamentalGroup.map ι y))
      ((e.injective.comp P.injective).comp (hinj.connectedComponentIn z y))
    refine ⟨nonempty_homeomorph_sphere_of_isFreeGroup hm hb y, hsm,
      connectedComponentIn_subset S z, ?_⟩
    rw [connectedComponentIn_eq_image hz, Subtype.val_injective.preimage_image]
    exact isOpen_connectedComponent
  have hcov : S = ⋃ C ∈ 𝒞, C :=
    Subset.antisymm (fun x hx => mem_biUnion ((Finite.mem_toFinset _).2 ⟨x, hx, rfl⟩)
      (mem_connectedComponentIn hx)) (iUnion₂_subset fun C hC => (hsphere C hC).2.2.1)
  obtain ⟨C, hC, hpre⟩ := exists_isPreconnected_compl_of_labelling (ψ := ψ) hψ
    hS.smooth.isTwoSided (𝒞 := 𝒞) hcov (fun C hC => ⟨(hsphere C hC).2.1.1,
      (hsphere C hC).2.1.1.isCompact, (hsphere C hC).2.2.2⟩)
    (fun C hC => by
      obtain ⟨φ⟩ := (hsphere C hC).1
      have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
      exact φ.toHomotopyEquiv.simplyConnectedSpace) L
  exact ⟨C, (hsphere C hC).2.1, (hsphere C hC).2.1.isTwoSided, (hsphere C hC).1, hpre⟩

end Canon.SpherePair

end
