/-
The exceptional manifolds of hyperbolisation have a boundary group of finite index.
-/
import Canon.Hyperbolic.FiniteVolume
import Canon.Lemmas.Surface.KleinGroup
import Canon.Lemmas.Topology.IBundleHomotopyEquiv
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Piece
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.KleinPieces

/-!
# The exceptional manifolds are virtually boundary

The groups of `T² × [0, 1]` and of the interval bundle over the Klein bottle have abelian
subgroups of finite index on two generators, so a boundary group `ℤ²` has finite index in them.
Hence hyperbolisation of Haken manifolds bounded by tori gives a structure of finite volume when
no boundary group has finite index.

## Main results

* `Manifold3.CyclicSurgery.isVirtuallyBoundary_of_closure_pair`
* `Manifold3.CyclicSurgery.carriesFiniteVolumeStructure_of_hyperbolisation`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary)

namespace Manifold3.CyclicSurgery

/-- A toral piece is virtually boundary if its group embeds into a group with an abelian subgroup
of finite index on two generators. -/
theorem isVirtuallyBoundary_of_closure_pair {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (y : Canon.manifoldBoundary 3 X) {G : Type*} [Group G]
    (η : FundamentalGroup X (y : X) ≃* G) {u v : G}
    (hA : (Subgroup.closure {u, v}).FiniteIndex)
    (hAc : IsMulCommutative (Subgroup.closure {u, v})) : IsVirtuallyBoundary X := by
  set H := (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) y).range
  obtain ⟨e⟩ := hX.nonempty_mulEquiv y
  have hH := Subgroup.finiteIndex_of_mulEquiv_int_prod hA hAc
    (((H.equivMapOfInjective η.toMonoidHom η.injective).symm.trans
      (MonoidHom.ofInjective (hX.isPi1Injective y)).symm).trans e)
  exact ⟨y, ⟨fun h => hH.index_ne_zero ((Subgroup.index_map_equiv H η).trans h)⟩⟩

/-- **Hyperbolisation when no boundary group has finite index.** -/
theorem carriesFiniteVolumeStructure_of_hyperbolisation {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M] (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (htori : HasToroidalBoundary M)
    (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (hv : ¬ IsVirtuallyBoundary M)
    (h : Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
      (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
        Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ) :
    Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ := by
  have hX := isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj
  obtain ⟨y₀, hy₀⟩ := hX.boundary_nonempty
  let y : Canon.manifoldBoundary 3 M := ⟨y₀, hy₀⟩
  rcases h with ⟨⟨e⟩⟩ | ⟨F, _, p, hF, hp⟩ | h
  · refine (hv ?_).elim
    have : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    obtain ⟨⟨⟨a, b⟩, t⟩, hab⟩ : ∃ z, z = e y₀ := ⟨_, rfl⟩
    let f := FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv y₀
    have φ : FundamentalGroup M y₀ ≃* Multiplicative ℤ × Multiplicative ℤ := by
      refine f.trans ?_
      rw [show e.toHomotopyEquiv.toFun y₀ = ((a, b), t) from hab.symm]
      exact (FundamentalGroup.fstMulEquiv (a, b) t).trans (FundamentalGroup.torusEquiv a b)
    have htop : Subgroup.closure {((Multiplicative.ofAdd (1 : ℤ), 1) :
        Multiplicative ℤ × Multiplicative ℤ), (1, Multiplicative.ofAdd (1 : ℤ))} = ⊤ := by
      refine (Subgroup.eq_top_iff' _).2 fun w => ?_
      obtain ⟨m, n⟩ := w
      rw [show (m, n) = (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ^ m.toAdd *
          ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) ^ n.toAdd by
        refine Prod.ext ?_ ?_ <;> simp [← ofAdd_zsmul]]
      exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
        (zpow_mem (Subgroup.subset_closure (by simp)) _)
    refine isVirtuallyBoundary_of_closure_pair hX y φ ?_ inferInstance
      (u := (Multiplicative.ofAdd (1 : ℤ), 1)) (v := (1, Multiplicative.ofAdd (1 : ℤ)))
    rw [htop]
    infer_instance
  · refine (hv ?_).elim
    have : CompactSpace F := hp.compactSpace_base
    have : T2Space F := hp.t2Space_base
    obtain ⟨E, -⟩ := hp.exists_homotopyEquiv
    obtain ⟨-, u, v, hA, hAc⟩ := hF.fg_and_exists_finiteIndex_closure_pair (E y₀)
    exact isVirtuallyBoundary_of_closure_pair hX y
      (FundamentalGroup.mulEquivOfHomotopyEquiv E y₀) hA hAc
  · exact h

end Manifold3.CyclicSurgery

end
