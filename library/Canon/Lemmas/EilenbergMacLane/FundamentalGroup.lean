/-
The cohomology of an aspherical space through its fundamental group.
-/
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.EilenbergMacLane.Comparison
import Canon.Topology.EilenbergMacLane

/-!
# The cohomology of a `K(G, 1)`

The tautological path transport of a path-connected space separates the homotopy classes of paths
and takes every value on the loops at the base point, so an Eilenberg–MacLane space of type
`K(G, 1)` has the cohomology of `G`, with its products.

## Main results

* `IsEilenbergMacLaneOneB.exists_cohomology_equiv`: the cohomology of a `K(G, 1)`.
-/

open CategoryTheory AlgebraicTopology groupCohomology

universe u

namespace IsEilenbergMacLaneOneB

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G]

/-- A group isomorphic to the fundamental group of a path-connected space receives a path
transport that separates the homotopy classes of paths and takes every value on the loops at the
base point. -/
theorem exists_pathTransport [PathConnectedSpace X] (x₀ : X)
    (e : FundamentalGroup X x₀ ≃* G) :
    ∃ τ : PathTransport X G,
      (∀ ⦃x y : X⦄ (γ γ' : Path x y), τ.toFun γ = τ.toFun γ' → γ.Homotopic γ') ∧
        ∀ g : G, ∃ γ : Path x₀ x₀, τ.toFun γ = g := by
  let φ : FundamentalGroup.Concat X x₀ ≃* G :=
    (MulEquiv.inv' (FundamentalGroup X x₀)).symm.trans e
  refine ⟨(UniversalCover.pathTransport x₀).map φ.toMonoidHom, fun x y γ γ' h => ?_, fun g => ?_⟩
  · have h' : (UniversalCover.pathTransport x₀).toFun γ =
        (UniversalCover.pathTransport x₀).toFun γ' := φ.injective h
    rw [UniversalCover.pathTransport_apply, UniversalCover.pathTransport_apply,
      MulOpposite.op_inj] at h'
    have h'' : (Path.Homotopic.Quotient.mk γ).trans (UniversalCover.anchor x₀ y).symm =
        (Path.Homotopic.Quotient.mk γ').trans (UniversalCover.anchor x₀ y).symm := by
      have hq : (UniversalCover.anchor x₀ x).trans ((Path.Homotopic.Quotient.mk γ).trans
          (UniversalCover.anchor x₀ y).symm) = (UniversalCover.anchor x₀ x).trans
            ((Path.Homotopic.Quotient.mk γ').trans (UniversalCover.anchor x₀ y).symm) := h'
      have := congrArg (fun q => (UniversalCover.anchor x₀ x).symm.trans q) hq
      simpa only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans] using this
    rw [Path.Homotopic.Quotient.trans_right_cancel_iff] at h''
    exact Path.Homotopic.Quotient.eq.mp h''
  · let a := UniversalCover.anchor x₀ x₀
    obtain ⟨γ, hγ⟩ : ∃ γ : Path x₀ x₀, Path.Homotopic.Quotient.mk γ =
        a.symm.trans ((FundamentalGroup.toPath (φ.symm g).unop).trans a) :=
      Quotient.exists_rep _
    refine ⟨γ, ?_⟩
    change φ ((UniversalCover.pathTransport x₀).toFun γ) = g
    rw [← MulEquiv.eq_symm_apply, UniversalCover.pathTransport_apply]
    refine (congrArg (fun q : Path.Homotopic.Quotient x₀ x₀ =>
      MulOpposite.op (FundamentalGroup.fromPath (a.trans (q.trans a.symm)))) hγ).trans ?_
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc a,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rfl

/-- **The cohomology of a `K(G, 1)`** is the cohomology of `G`, with its products and unit. -/
theorem exists_cohomology_equiv (h : IsEilenbergMacLaneOneB G X) (k : Type u) [CommRing k] :
    ∃ e : ∀ n : ℕ, singularCohomologyB k X k n ≃ₗ[k] groupCohomology (Rep.trivial k G k) n,
      (∀ (p q : ℕ) (x : singularCohomologyB k X k p) (y : singularCohomologyB k X k q),
        e (p + q) (cupProductB (LinearMap.mul k k) x y) =
          trivialCup p q (e p x) (e q y)) ∧
      ∀ (p : ℕ) (a : groupCohomology (Rep.trivial k G k) p),
        trivialCup p 0 a (e 0 GradedMonoid.GOne.one) = a := by
  obtain ⟨hpc, h⟩ := h
  obtain ⟨x₀⟩ := hpc.nonempty
  obtain ⟨τ, hinj, hsurj⟩ := exists_pathTransport x₀ (h x₀).1.some
  exact EilenbergMacLane.exists_cohomology_equiv τ hinj hsurj fun x n hn => (h x).2 n hn

/-- The cohomology of a `K(G, 1)` is that of each of its fundamental groups. -/
theorem nonempty_cohomology_equiv_fundamentalGroup (h : IsEilenbergMacLaneOneB G X) (k : Type u)
    [CommRing k]
    (x : X) (n : ℕ) :
    Nonempty (singularCohomologyB k X k n ≃ₗ[k]
      groupCohomology (Rep.trivial k (FundamentalGroup X x) k) n) := by
  have h' : IsEilenbergMacLaneOneB (FundamentalGroup X x) X := by
    have := h.1
    exact ⟨h.1, fun y => ⟨⟨FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath y x)⟩, (h.2 y).2⟩⟩
  obtain ⟨e, -⟩ := h'.exists_cohomology_equiv k
  exact ⟨e n⟩

end IsEilenbergMacLaneOneB
