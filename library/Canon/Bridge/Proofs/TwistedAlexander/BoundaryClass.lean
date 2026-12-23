/-
A dual surface of a class with non-zero polynomial meets every boundary torus.
-/
import Canon.Bridge.Proofs.TwistedAlexander.NormSurfaceSplitting
import Canon.Bridge.Proofs.TwistedAlexander.SymmetryTori
import Canon.Lemmas.Manifold3.BettiThree
import Canon.Lemmas.Alexander.McMullen.OrderRank
import Canon.Lemmas.Topology.CircleFibre
import Canon.Lemmas.TwistedAlexander.CyclicOrbits
import Canon.Lemmas.TwistedAlexander.RestrictScalars
import Canon.Manifold3.ThurstonNorm.Proofs.CyclicCoverRank

/-!
# The boundary of a manifold and of its dual surface

Let `φ` be an epimorphism of the group of a compact oriented 3-manifold bounded by tori onto the
integers, whose Alexander polynomial is not zero.  Then the kernel of `φ` has finite rational rank,
so `φ` does not vanish on any boundary torus
(`Manifold3.BoundaryTori.exists_map_ne_one_of_finiteDimensional`).  Hence a dual surface has
boundary exactly when the manifold has one, and the degree formula reads the third Betti number
from the surface.

## Main results

* `TwistedAlexanderB.exists_surjective_regularModule_ker`: the module of the untwisted polynomial
  maps onto the abelianised kernel.
* `TwistedAlexanderB.finiteDimensional_hom_ker_of_isModuleOrder`: a non-zero
  untwisted polynomial makes the rational rank of the kernel finite.
* `TwistedAlexanderB.surface_boundary_and_bettiNumber_three`: the bookkeeping of the boundary.
-/

noncomputable section

open Set Function Topology AlgebraicTopology
open scoped Manifold ContDiff LaurentPolynomial TensorProduct

namespace TwistedAlexanderB

/-- The first homology with Laurent coefficients twisted by an epimorphism onto the integers maps
onto the abelianised kernel. -/
theorem exists_surjective_regularModule_ker {π : Type} [Group π] (ψ : π →* Multiplicative ℤ)
    (hψ : Surjective ψ) :
    ∃ e : groupHomology (Rep.of (regularRep ℤ ψ (1 : π →* PUnit.{1}))) 1 →+
      Additive (Abelianization ↥ψ.ker), Surjective e := by
  classical
  let ρ := regularRep ℤ ψ (1 : π →* PUnit.{1})
  let E : (PUnit.{1} →₀ ℤ[T;T⁻¹]) ≃+ (ℤ →₀ ℤ) :=
    (Finsupp.uniqueLinearEquiv ℤ[T;T⁻¹] ℤ[T;T⁻¹] PUnit.unit.{1}).toAddEquiv.trans
      AddMonoidAlgebra.coeffAddEquiv
  let b : Module.Basis ℤ ℤ (PUnit.{1} →₀ ℤ[T;T⁻¹]) := Module.Basis.ofRepr E.toIntLinearEquiv
  have hbj : ∀ j, b j = Finsupp.single PUnit.unit (LaurentPolynomial.T j) := fun j => by
    refine E.injective ?_
    show E (E.symm (Finsupp.single j 1)) = _
    rw [E.apply_symm_apply]
    show _ = AddMonoidAlgebra.coeffAddEquiv
      ((Finsupp.single PUnit.unit (LaurentPolynomial.T j : ℤ[T;T⁻¹])) PUnit.unit)
    rw [Finsupp.single_eq_same]
    rfl
  let ρ' : Representation ℤ π (PUnit.{1} →₀ ℤ[T;T⁻¹]) :=
    { toFun := fun g => (ρ g).toAddMonoidHom.toIntLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  have hρ : ∀ g a, ρ' g a = ρ g a := fun _ _ => rfl
  obtain ⟨e⟩ := nonempty_groupHomology_addEquiv_restrictScalars ρ ρ' hρ 1
  obtain ⟨t, ht⟩ := hψ (Multiplicative.ofAdd 1)
  have hb : ∀ g j, ρ' g (b j) = b (j + (ψ g).toAdd) := fun g j => by
    rw [hρ, hbj, hbj]
    show regularRep ℤ ψ (1 : π →* PUnit.{1}) g _ = _
    rw [regularRep_single, ← LaurentPolynomial.T_add, add_comm]
  have h1 := orbitHomologyEquiv ψ 1 ℤ ρ' b hb t (by simp [ht]) (fun g => one_dvd _) 1
  have h2 := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ ↥ψ.ker (ZMod 1 →₀ ℤ))
  have h3 : Additive (Abelianization ↥ψ.ker) ⊗[ℤ] (ZMod 1 →₀ ℤ) ≃+
      Additive (Abelianization ↥ψ.ker) :=
    ((TensorProduct.congr (LinearEquiv.refl ℤ (Additive (Abelianization ↥ψ.ker)))
      (Finsupp.uniqueLinearEquiv ℤ ℤ (0 : ZMod 1))).trans
        (TensorProduct.rid ℤ _)).toAddEquiv
  exact ⟨((e.trans h1.toAddEquiv).trans (h2.trans h3)).toAddMonoidHom,
    ((e.trans h1.toAddEquiv).trans (h2.trans h3)).surjective⟩

/-- A class with non-zero untwisted polynomial has a kernel of finite rational rank. -/
theorem finiteDimensional_hom_ker_of_isModuleOrder {N : Type} [TopologicalSpace N]
    {x₀ : N} {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : Surjective φ)
    {Δ : LaurentPolynomial ℤ}
    (hΔ : IsModuleOrder φ ((Representation.leftRegular ℤ PUnit.{1}).comp
      (1 : FundamentalGroup N x₀ →* PUnit.{1})) 1 Δ) (hne : Δ ≠ 0) :
    FiniteDimensional ℚ (Alexander.Module φ hφ →+ ℚ) := by
  obtain ⟨hfd, -⟩ := Alexander.McMullen.finiteDimensional_and_breadth_le_of_isOrder _
    ((isModuleOrder_leftRegular_iff_isOrderB_regularRep φ _ Δ).1 hΔ) hne
  obtain ⟨e, he⟩ := exists_surjective_regularModule_ker φ hφ
  let L : (Alexander.Module φ hφ →+ ℚ) →ₗ[ℚ]
      (groupHomology (Rep.of (regularRep ℤ φ
        (1 : FundamentalGroup N x₀ →* PUnit.{1}))) 1 →+ ℚ) :=
    { toFun := fun f => f.comp e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective L fun f f' h => AddMonoidHom.ext fun x => by
    obtain ⟨z, rfl⟩ := he x
    exact DFunLike.congr_fun h z

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- **The boundary of the surface and of the manifold.**  A dual surface of type `(g, n)` of a
class with non-zero untwisted polynomial has boundary circles exactly when the manifold has
boundary tori, and then the third Betti number is zero; otherwise it is one. -/
theorem surface_boundary_and_bettiNumber_three (o : Manifold.Orientation (𝓡∂ 3) N) {k : ℕ}
    (τ : Manifold3.BoundaryTori N k) {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : Surjective φ)
    (hΔ : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ ≠ 0)
    {C : Set N} (hC : Canon.IsSmoothTwoSidedSurface C) (hdual : Manifold3.IsDualSurface φ C)
    {g n : ℕ} (htype : Surface.IsOfType C g n 0) :
    (n = 0 ↔ k = 0) ∧ 1 + (bettiNumber 3 N).toNat = if n = 0 then 2 else 1 := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have : PathConnectedSpace N :=
    (TopManifold.IsTopologicalManifold.of_chartedSpace :
      TopManifold.IsTopologicalManifold 3 N).pathConnectedSpace
  obtain ⟨E, rfl⟩ := hC.isTwoSided.exists_twoSidedCut hC.1.isCompact
  have hbdk : (𝓡∂ 3).boundary N = ∅ ↔ k = 0 := by
    rw [← τ.iUnion_range]
    refine ⟨fun h => ?_, fun h => by subst h; exact iUnion_of_empty _⟩
    by_contra hk
    exact (h ▸ mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero hk⟩, mem_range_self (1, 1)⟩ :
      τ.torus ⟨0, Nat.pos_of_ne_zero hk⟩ (1, 1) ∈ (∅ : Set N))
  -- a surface with boundary circles meets the boundary
  have hC' : n ≠ 0 → ((𝓡∂ 3).boundary N).Nonempty := fun hn => by
    obtain ⟨c, hc⟩ :=
      nonempty_iff_ne_empty.2 fun h => hn (htype.topManifold_boundary_eq_empty_iff.1 h)
    refine ⟨c, ?_⟩
    rw [← TopManifold.boundary_eq_modelBoundary, ← E.collar_zero c,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding E.isOpenEmbedding]
    refine (TopManifold.mem_boundary_prod_iff (k := 2) (m := 1)
      (htype.isTopologicalManifold.exists_halfSpace_chart c)
      ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
        (PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).symm).toOpenPartialHomeomorph, mem_univ _⟩).2 hc
  -- a closed surface leaves the class trivial on the boundary
  have hn : n = 0 → (𝓡∂ 3).boundary N = ∅ := by
    rintro rfl
    refine hbdk.2 (by_contra fun hk => ?_)
    let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    obtain ⟨f, p, U, -, -, -, hS, -, hf⟩ := hdual
    obtain ⟨Δ, hΔ', hne⟩ := hΔ PUnit 1 fun z => ⟨1, Subsingleton.elim _ _⟩
    have := finiteDimensional_hom_ker_of_isModuleOrder hφ hΔ' hne
    let T : C(Circle × Circle, N) := ⟨τ.torus i₀, (τ.isEmbedding i₀).continuous⟩
    let η : Path (T (1, 1)) x₀ := PathConnectedSpace.somePath _ _
    obtain ⟨δ, hδ⟩ := τ.exists_map_ne_one_of_finiteDimensional o φ hφ i₀ η
    refine hδ ?_
    rw [← hf]
    show Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀
      (FundamentalGroup.fundamentalGroupMulEquivOfPath η (FundamentalGroup.map T (1, 1) δ))) = 1
    have hw : ∀ z (γ : FundamentalGroup Circle z),
        Circle.windingNumber z γ = Circle.fundamentalGroupEquiv z γ :=
      Circle.ofAdd_round_monodromy_exp
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hw,
      Circle.fundamentalGroupEquiv_mulEquivOfPath, ← FundamentalGroup.map_comp_apply,
      Circle.map_eq_one_of_forall_ne _ p fun z hz => ?_, map_one]
    have hz' : τ.torus i₀ z ∈ E.surface := hS ▸ hz
    refine Manifold3.notMem_boundary_of_isOpenEmbedding htype E.isOpenEmbedding (⟨_, hz'⟩, 0) ?_
    rw [E.collar_zero, ← τ.iUnion_range]
    exact mem_iUnion.2 ⟨i₀, mem_range_self z⟩
  have hiff : n = 0 ↔ k = 0 := ⟨fun h => hbdk.1 (hn h), fun h => by
    by_contra hn'
    exact (hC' hn').ne_empty (hbdk.2 h)⟩
  refine ⟨hiff, ?_⟩
  split_ifs with h
  · rw [Manifold3.toNat_bettiNumber_three_of_boundary_eq_empty o (hn h)]
  · rw [Manifold3.toNat_bettiNumber_three_of_boundary_nonempty (hC' h)]

end TwistedAlexanderB

end
