/-
Surface groups of finite index in infinite orbifold groups.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.SurfaceSubgroup
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreCoverLemmas
import Canon.Lemmas.NormalSurfaces.SeifertClass.FlatSubgroup
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Surface groups in orbifold groups

An infinite orbifold group with exact cone orders has a normal subgroup of finite index without
torsion on which the orientation character is trivial.  For a cover of a compact manifold by the
plane times the circle such a subgroup acts freely, properly discontinuously and cocompactly on
the plane, so it is the group of a closed surface and has an orientable surface group of finite
index.

## Main results

* `NormalSurfaces.SeifertClass.exists_torsionFree_finiteIndex`: the torsion-free subgroup.
* `NormalSurfaces.SeifertClass.FibreCover.exists_finiteIndex_mulEquiv_orientableWord`: the
  surface group.
-/

open Set Function Topology
open Canon.SurfaceWord (orientableWord)
open scoped Manifold ContDiff

noncomputable section

namespace NormalSurfaces.SeifertClass

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ}

/-- **A torsion-free subgroup of finite index** that keeps the orientation. -/
theorem exists_torsionFree_finiteIndex [Infinite (OrbifoldGroup ε g α)] (htwo : ∀ i, 2 ≤ α i)
    (hcross : ε = false → g ≠ 0) (hsphere : ε = true → g = 0 → 3 ≤ r) :
    ∃ Γ : Subgroup (OrbifoldGroup ε g α), Γ.Normal ∧ Γ.FiniteIndex ∧
      (∀ q ∈ Γ, IsOfFinOrder q → q = 1) ∧ ∀ q ∈ Γ, orbifoldSign ε g α q = 1 := by
  obtain ⟨F, _, _, φ, hφ⟩ : ∃ (F : Type) (_ : Group F) (_ : Finite F)
      (φ : OrbifoldGroup ε g α →* F), ∀ i, orderOf (φ (PresentedGroup.of (cone i))) = α i := by
    by_cases hg : g = 0
    · cases ε
      · exact absurd hg (hcross rfl)
      obtain ⟨n, rfl⟩ : ∃ n, r = n + 3 := ⟨r - 3, by have := hsphere rfl hg; omega⟩
      subst hg
      obtain ⟨F, _, hF, x, hx, hprod⟩ := exists_finite_sphere α htwo
      obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := true) (g := 0) (α := α)
        (Sum.elim x fun p : Fin 0 × Bool => p.1.elim0)
        (fun i => by simp [cone, ← hx i, pow_orderOf_eq_one])
        (by simp only [cone, Sum.elim_inl]; rw [hprod]; simp [surfaceWord])
      exact ⟨F, inferInstance, hF, φ, fun i => by rw [hφ]; exact hx i⟩
    · obtain ⟨F, _, hF, x, a, b, hx, hsq, hcomm⟩ :=
        exists_finite_surface α fun i => by have := htwo i; omega
      obtain ⟨φ, hφ⟩ := exists_orbifold_hom_surface (ε := ε) (α := α) hg x a b
        (fun i => by rw [← hx i, pow_orderOf_eq_one]) (fun _ => hcomm) fun _ => hsq
      exact ⟨F, inferInstance, hF, φ, fun i => by rw [hφ]; exact hx i⟩
  have hord : ∀ i, orderOf (PresentedGroup.of (cone i) : OrbifoldGroup ε g α) = α i :=
    orderOf_orbifold_cone htwo hcross hsphere
  refine ⟨φ.ker ⊓ (orbifoldSign ε g α).ker, inferInstance, inferInstance,
    fun q hq hfin => ?_, fun q hq => hq.2⟩
  by_contra hne
  obtain ⟨i, y, k, rfl⟩ := (isConeTorsion_orbifoldGroup htwo hord).exists_conj q hfin hne
  have h1 : φ (PresentedGroup.of (cone i)) ^ k = 1 := by
    simpa [conj_eq_one_iff] using MonoidHom.mem_ker.1 hq.1
  rw [← orderOf_dvd_iff_zpow_eq_one, hφ, ← hord i, orderOf_dvd_iff_zpow_eq_one] at h1
  exact hne (by rw [h1, mul_one, mul_inv_cancel])

namespace FibreCover

universe u

variable {M : Type u} [TopologicalSpace M] {S : Manifold3.SeifertFibration M} {G : Type}
  [Group G]

/-- **Torsion-free subgroups of finite index hold orientable surface groups of finite index.** -/
theorem exists_finiteIndex_mulEquiv_orientableWord (C : FibreCover S G) [CompactSpace M] (Γ : Subgroup G)
    [Γ.FiniteIndex] (htf : ∀ q ∈ Γ, IsOfFinOrder q → q = 1) :
    ∃ H : Subgroup G, H ≤ Γ ∧ H.FiniteIndex ∧
      ∃ m, Nonempty (H ≃* PresentedGroup {orientableWord m}) := by
  classical
  let _act : MulAction Γ ℂ :=
    { smul := fun q z => C.planeMap q z
      one_smul := fun z => C.planeMap_one z
      mul_smul := fun q q' z => C.planeMap_mul q q' z }
  have hsmul : ∀ (q : Γ) (z : ℂ), q • z = C.planeMap q z := fun _ _ => rfl
  have : ContinuousConstSMul Γ ℂ := ⟨fun q => C.continuous_planeMap q⟩
  have : ProperlyDiscontinuousSMul Γ ℂ := ⟨fun hK hL =>
    ((C.finite_planeMap_image_inter hK hL).preimage Subtype.val_injective.injOn).subset
      fun q hq => hq⟩
  have : IsCancelSMul Γ ℂ := by
    refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun q z hz => ?_
    refine Subtype.ext (htf q q.2 (not_not.1 fun hinf => ?_))
    refine (infinite_range_of_injective
      (injective_zpow_iff_not_isOfFinOrder.2 hinf)).not_finite ?_
    refine (C.finite_planeMap_image_inter (isCompact_singleton (x := z))
      (isCompact_singleton (x := z))).subset ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨z, ⟨z, rfl, ?_⟩, rfl⟩
    have hs : q ∈ MulAction.stabilizer Γ z := hz
    simpa [hsmul] using zpow_mem hs k
  let B := Quotient (MulAction.orbitRel Γ ℂ)
  let π : ℂ → B := Quotient.mk (MulAction.orbitRel Γ ℂ)
  have hπ : IsQuotientCoveringMap π Γ := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have : T2Space B := t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have : CompactSpace B := by
    let := C.action
    have hP := C.isQuotientCoveringMap
    have hbig : (univ : Set M) ⊆
        ⋃ n : ℕ, C.proj '' (Metric.ball (0 : ℂ) n ×ˢ (univ : Set Circle)) := fun y _ => by
      obtain ⟨a, rfl⟩ := hP.surjective y
      obtain ⟨n, hn⟩ := exists_nat_gt (dist a.1 0)
      exact mem_iUnion.2 ⟨n, a, ⟨hn, trivial⟩, rfl⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
      (fun n => C.isCoveringMap.isLocalHomeomorph.isOpenMap _
        (Metric.isOpen_ball.prod isOpen_univ)) hbig
    obtain ⟨N, hN⟩ := t.exists_le
    have hK : IsCompact (⋃ c : G ⧸ Γ, C.planeMap c.out⁻¹ '' Metric.closedBall (0 : ℂ) N) :=
      isCompact_iUnion fun c => (isCompact_closedBall _ _).image (C.continuous_planeMap _)
    refine ⟨?_⟩
    convert hK.image hπ.continuous
    refine (eq_univ_of_forall fun y => ?_).symm
    obtain ⟨z, rfl⟩ := hπ.surjective y
    obtain ⟨n, hn, a, ha, hay⟩ := mem_iUnion₂.1 (ht (mem_univ (C.proj (z, 1))))
    obtain ⟨q, hq⟩ := C.exists_deck_eq hay
    set t₀ := (QuotientGroup.mk q : G ⧸ Γ).out
    have hγ : t₀⁻¹ * q ∈ Γ := QuotientGroup.leftRel_apply.1
      (Quotient.exact (QuotientGroup.out_eq' (QuotientGroup.mk q : G ⧸ Γ)))
    refine ⟨C.planeMap (t₀⁻¹ * q) z, mem_iUnion.2 ⟨QuotientGroup.mk q, a.1, ?_, ?_⟩,
      hπ.map_smul ⟨t₀⁻¹ * q, hγ⟩⟩
    · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (Nat.cast_le.2 (hN n hn)) ha.1)
    · rw [C.planeMap_mul, show C.planeMap q z = a.1 from congrArg Prod.fst hq]
  have : ConnectedSpace B := hπ.surjective.connectedSpace hπ.continuous
  let L : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  have hloc : IsLocalHomeomorph (π ∘ L) :=
    hπ.isCoveringMap.isLocalHomeomorph.comp L.isLocalHomeomorph
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) B :=
    hloc.chartedSpace (hπ.surjective.comp L.surjective)
  obtain ⟨cs, hcs⟩ := Canon.exists_chartedSpace_isManifold_of_surface (X := B)
    Canon.manifoldInterior_eq_univ_of_chartedSpace
  let := cs
  obtain ⟨H, hH, m, ⟨e⟩⟩ := Surface.exists_finiteIndex_mulEquiv_orientableWord (π (0 : ℂ))
  have : SimplyConnectedSpace ℂ := inferInstance
  let f : FundamentalGroup B (π (0 : ℂ)) ≃* Γ :=
    (hπ.fundamentalGroupEquiv ⟨(0 : ℂ), rfl⟩).trans (MulEquiv.inv' Γ).symm
  refine ⟨(H.map f.toMonoidHom).map Γ.subtype, Subgroup.map_subtype_le _, ⟨?_⟩, m,
    ⟨(((H.equivMapOfInjective _ f.injective).trans
      ((H.map f.toMonoidHom).equivMapOfInjective _ Γ.subtype_injective)).symm).trans e⟩⟩
  rw [Subgroup.index_map_subtype, MulEquiv.toMonoidHom_eq_coe, Subgroup.index_map_equiv]
  exact mul_ne_zero hH.index_ne_zero Subgroup.FiniteIndex.index_ne_zero

end FibreCover

end NormalSurfaces.SeifertClass
