/-
A boundary map which is not fibred, in the two cases of the cut of hyperbolisation.
-/
import Canon.Bridge.Proofs.Manifold3.TopSurface.Existence
import Canon.Lemmas.Manifold3.Hyperbolisation.ClassVanishingOnTorus
import Canon.Manifold3.Hyperbolisation.Proofs.FibredKernel
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps

/-!
# The map of the top cut in hyperbolisation

A manifold bounded by tori which has at least three of them, or no class with finitely generated
kernel, has a map to the circle without lift on the boundary such that no map which agrees with it
there is fibred.  In the first case its degree vanishes on one torus, where a fibred class cannot
vanish; in the second no class is fibred.

## Main results

* `Canon.exists_windingHom_eq`: every homomorphism to the integers is the degree of a map.
* `Manifold3.exists_circleMap_isNonFibredMap`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- **Every homomorphism of the fundamental group to the integers is the degree of a map to the
circle.** -/
theorem exists_windingHom_eq {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U) (x₀ : X)
    (φ : FundamentalGroup X x₀ →* Multiplicative ℤ) :
    ∃ f : C(X, Circle), windingHom f x₀ = φ := by
  obtain ⟨f, a, ha, hf⟩ := CircleMaps.exists_circleMap hloc x₀
    (Abelianization.lift φ).toAdditiveLeft
  refine ⟨f, MonoidHom.ext fun γ => ?_⟩
  induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨k, L, hL, hd⟩ := exists_lift_loop f l
  refine (windingHom_of_lift f l L hL hd).trans ?_
  have ht := circleTurns_abelianizedClass f x₀ a ha l
    ⟨fun s => L s - L 0 + a, by fun_prop⟩ (by simp) fun s => by
      show Circle.exp (L s - L 0 + a) = f (l s)
      rw [Circle.exp_add, Circle.exp_sub, hL, hL, ha, l.source, div_mul_cancel]
  rw [hf] at ht
  change 2 * Real.pi * ((φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd : ℝ) =
    L 1 - L 0 + a - a at ht
  rw [add_sub_cancel_right, hd] at ht
  exact Multiplicative.toAdd.injective
    (Int.cast_injective (mul_left_cancel₀ Real.two_pi_pos.ne' ht)).symm

end Canon

namespace Manifold3

open NormalSurfaces.Haken.Hierarchy (IsNonFibredMap isNonFibredMap_of_exists
  windingHom_ne_one_of_no_lift)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] in
/-- A boundary torus lies in the boundary. -/
theorem BoundaryTori.mem_manifoldBoundary {k : ℕ} (τ : BoundaryTori M k) (i : Fin k)
    (z : Circle × Circle) : τ.torus i z ∈ Canon.manifoldBoundary 3 M := by
  rw [Canon.manifoldBoundary_eq_boundary, ← τ.iUnion_range]
  exact mem_iUnion.2 ⟨i, z, rfl⟩

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] in
/-- A map whose degree is not zero on the loops of a torus has no lift on the boundary. -/
theorem BoundaryTori.not_exists_lift_of_ne_one {k : ℕ} (τ : BoundaryTori M k) (f : C(M, Circle))
    {x : M} {i : Fin k} (p : Path (τ.torus i (1, 1)) x)
    (δ : FundamentalGroup (Circle × Circle) (1, 1))
    (h : Canon.windingHom f x (FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.map ⟨τ.torus i, (τ.isEmbedding i).continuous⟩ (1, 1) δ)) ≠ 1) :
    ¬ ∃ L : M → ℝ, ContinuousOn L (Canon.manifoldBoundary 3 M) ∧
      ∀ y ∈ Canon.manifoldBoundary 3 M, Circle.exp (L y) = f y := by
  rintro ⟨L, hL, hLf⟩
  refine h ?_
  rw [← Canon.windingHom_conj_path f p, MulEquiv.symm_apply_apply]
  refine (Canon.windingHom_map f ⟨τ.torus i, (τ.isEmbedding i).continuous⟩ (1, 1) δ).symm.trans ?_
  exact DFunLike.congr_fun (Canon.windingHom_eq_one_of_lift _
    ⟨fun z => L (τ.torus i z), hL.comp_continuous (τ.isEmbedding i).continuous
      (τ.mem_manifoldBoundary i)⟩ (fun z => hLf _ (τ.mem_manifoldBoundary i z)) (1, 1)) δ

variable (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
  (htori : HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
  (hinj : IsPi1Injective (TopManifold.boundary 3 M))

include hor hirr htori hne hinj

/-- **The map of the top cut.**  With at least three boundary tori, or without a class with
finitely generated kernel, there is a map to the circle without lift on the boundary such that the
maps which agree with it there are not fibred. -/
theorem exists_circleMap_isNonFibredMap (x : M)
    (hcase : (∃ (k : ℕ) (_ : BoundaryTori M k), 3 ≤ k) ∨
      ∀ φ : FundamentalGroup M x →* Multiplicative ℤ, Surjective φ → ¬ φ.ker.FG) :
    ∃ f₀ : C(M, Circle),
      (¬ ∃ L : M → ℝ, ContinuousOn L (Canon.manifoldBoundary 3 M) ∧
        ∀ y ∈ Canon.manifoldBoundary 3 M, Circle.exp (L y) = f₀ y) ∧
      ∀ f : C(M, Circle), EqOn f f₀ (Canon.manifoldBoundary 3 M) → IsNonFibredMap f := by
  obtain ⟨o⟩ := hor
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ y : M, ∃ U : Set M, IsOpen U ∧ y ∈ U ∧ SimplyConnectedSpace U := fun y => by
    obtain ⟨U, -, hU, hyU, hs⟩ :=
      Canon.exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) y _ Filter.univ_mem
    exact ⟨U, hU, hyU, hs.simplyConnectedSpace⟩
  rcases hcase with ⟨k, τ, hk⟩ | hfg
  · let i₀ : Fin k := ⟨0, by omega⟩
    let T : C(Circle × Circle, M) := ⟨τ.torus i₀, (τ.isEmbedding i₀).continuous⟩
    obtain ⟨ψ, ⟨i, p, δ, hδ⟩, hψ₀⟩ := τ.exists_class_eq_one_on_torus o hk i₀
    obtain ⟨f₀, rfl⟩ := Canon.exists_windingHom_eq hloc _ ψ
    have hno := τ.not_exists_lift_of_ne_one f₀ p δ hδ
    refine ⟨f₀, hno, fun f hf => isNonFibredMap_of_exists (x := T (1, 1)) fun hker => ?_⟩
    have hnof : ¬ ∃ L : M → ℝ, ContinuousOn L (Canon.manifoldBoundary 3 M) ∧
        ∀ y ∈ Canon.manifoldBoundary 3 M, Circle.exp (L y) = f y :=
      fun ⟨L, hL, hLf⟩ => hno ⟨L, hL, fun y hy => (hLf y hy).trans (hf hy)⟩
    obtain ⟨χ, hχ, hkerχ⟩ := (Canon.windingHom f (T (1, 1))).exists_surjective_int
      (windingHom_ne_one_of_no_lift f hnof _)
    obtain ⟨ε, hε⟩ := exists_ne_one_on_torus_of_fg_ker ⟨o⟩ htori hχ (hkerχ ▸ hker) T
      (τ.isEmbedding i₀)
      (range_subset_iff.2 fun z => by
        rw [TopManifold.boundary_eq_modelBoundary, ← Canon.manifoldBoundary_eq_boundary]
        exact τ.mem_manifoldBoundary i₀ z)
      (fun y hy => τ.connectedComponentIn_subset i₀ hy) (1, 1) (Path.refl _)
    refine hε ?_
    have h1 : Canon.windingHom f (T (1, 1)) (FundamentalGroup.map T (1, 1) ε) = 1 := by
      rw [← Canon.windingHom_map, show f.comp T = f₀.comp T from
        ContinuousMap.ext fun z => hf (τ.mem_manifoldBoundary i₀ z), Canon.windingHom_map]
      exact DFunLike.congr_fun hψ₀ ε
    rw [← MonoidHom.mem_ker, hkerχ, MonoidHom.mem_ker, Canon.windingHom_conj_path, h1]
  · obtain ⟨k, τ, -⟩ := exists_boundaryTori htori
    have hk : k ≠ 0 := by
      rintro rfl
      obtain ⟨b, hb⟩ := hne
      rw [TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range] at hb
      obtain ⟨i, -⟩ := mem_iUnion.1 hb
      exact i.elim0
    obtain ⟨i, ψ, δ, hδ⟩ := τ.exists_class_ne_one_on_torus o hk
    obtain ⟨f₀, rfl⟩ := Canon.exists_windingHom_eq hloc _ ψ
    have hno := τ.not_exists_lift_of_ne_one f₀ (i := i) (Path.refl _) δ (by
      rwa [← Canon.windingHom_conj_path f₀ (Path.refl _), MulEquiv.symm_apply_apply])
    refine ⟨f₀, hno, fun f hf => isNonFibredMap_of_exists (x := x) fun hker => ?_⟩
    obtain ⟨χ, hχ, hkerχ⟩ := (Canon.windingHom f x).exists_surjective_int
      (windingHom_ne_one_of_no_lift f
        (fun ⟨L, hL, hLf⟩ => hno ⟨L, hL, fun y hy => (hLf y hy).trans (hf hy)⟩) x)
    exact hfg χ hχ (hkerχ ▸ hker)

end Manifold3

end
