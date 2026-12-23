/-
Lefschetz duality modulo two on compact manifolds with boundary.
-/
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPoint
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteFirstHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FundamentalChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.RationalDuality
import Mathlib.Algebra.Field.ZMod

/-!
# Lefschetz duality modulo two

A compact manifold with boundary has a relative fundamental chain modulo two, as a local
generator modulo two is unique, so its homology modulo the boundary is the dual of its homology in
the complementary degree and both are finite dimensional.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.exists_fundamentalChain_modTwo`
* `Canon.IsTopologicalManifoldWithBoundary.finite_and_finrank_pairHomology_modTwo`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {m k j : ℕ}

/-- The pair homology of the whole subset is that of the space. -/
theorem exists_linearEquiv_pairHomology_univ {R : Type} [CommRing R] (B : Set X) (k : ℕ) :
    Nonempty ((EdgeTwist.trivial (univ : Set X) R).PairHomology univ (Subtype.val ⁻¹' B) k ≃ₗ[R]
      (EdgeTwist.trivial X R).PairHomology univ B k) := by
  let f : C((univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal
  refine ⟨LinearEquiv.ofBijective
    (relMap (T' := twistedWithin R univ) (S' := twistedWithin R B)
      (d' := (EdgeTwist.trivial X R).boundary) (pushTwisted R f)
      (fun _ c hc => pushTwisted_mem_within f (mapsTo_univ _ _) hc)
      (fun _ c hc => pushTwisted_mem_within f (fun x hx => hx) hc)
      (fun _ c => (EdgeTwist.trivial X R).boundary_pushTwisted f c) k) ?_⟩
  refine relMap_bijective _ _ _ _
    (fun _ _ _ ↦ ?_) (fun _ z hz ↦ ?_) (fun _ y hy ↦ ?_) (fun _ c _ hc ↦ ?_) k
  · rw [twistedWithin_univ]; trivial
  · exact (EdgeTwist.trivial X R).boundary_mem_within hz
  · obtain ⟨c, hc⟩ := exists_pushTwisted_eq_of_range hf
      (twistedWithin_mono (fun x hx => by simp [f]) hy)
    exact ⟨c, by rw [twistedWithin_univ]; trivial, by simp [hc]⟩
  · intro σ hσ
    rintro _ ⟨t, rfl⟩
    classical
    have h : f.comp σ ∈ (pushTwisted R f _ c).support := by
      rw [show pushTwisted R f _ c = Finsupp.mapDomain _ c from rfl,
        Finsupp.mapDomain_support_of_injective fun _ _ h ↦
          ContinuousMap.ext fun t ↦ hf.injective (DFunLike.congr_fun h t)]
      exact Finset.mem_image_of_mem _ hσ
    exact hc h ⟨t, rfl⟩

/-- The homology of the whole subset is that of the space. -/
theorem exists_linearEquiv_homology_univ {R : Type} [CommRing R] (k : ℕ) :
    Nonempty ((EdgeTwist.trivial (univ : Set X) R).Homology univ k ≃ₗ[R]
      (EdgeTwist.trivial X R).Homology univ k) := by
  have h₁ : (fun l : ℕ => (⊥ : Submodule R (TwistedChains X R l))) =
      fun l => twistedWithin R (∅ : Set X) l := funext fun l => twistedWithin_empty.symm
  have h₂ : (fun l : ℕ => (⊥ : Submodule R (TwistedChains (univ : Set X) R l))) =
      fun l => twistedWithin R (∅ : Set (univ : Set X)) l :=
    funext fun l => twistedWithin_empty.symm
  unfold EdgeTwist.Homology
  rw [h₁, h₂]
  exact exists_linearEquiv_pairHomology_univ (∅ : Set X) k

namespace IsTopologicalManifoldWithBoundary

variable (hX : IsTopologicalManifoldWithBoundary (m + 2) X) [CompactSpace X]
include hX

/-- A compact manifold with boundary has a chain modulo two with boundary in its boundary that is
a local generator at every point. -/
theorem exists_fundamentalChain_modTwo :
    ∃ μ : TwistedChains X (ZMod 2) (m + 2),
      chainBoundary X (ZMod 2) (m + 1) μ ∈
        twistedWithin (ZMod 2) (manifoldBoundary (m + 2) X) (m + 1) ∧
      ∀ x, IsLocalGenerator (manifoldBoundary (m + 2) X) x μ := by
  have := hX.t2Space
  set B := manifoldBoundary (m + 2) X
  choose N hN g hg hgen using hX.exists_nhds_isLocalGenerator
  let G : X → TwistedChains X (ZMod 2) (m + 2) := fun x =>
    mapCoeffs (Int.castRingHom (ZMod 2)) (m + 2) (g x)
  have hG : ∀ x, ∀ y ∈ N x, IsLocalGenerator B y (G x) := fun x y hy =>
    hX.mapCoeffs_isLocalGenerator (hgen x y hy)
  have hγ : ∀ y, IsLocalGenerator B y (G y) := fun y => hG y y (mem_of_mem_nhds (hN y))
  have hloc : ∀ x ∈ (univ : Set X), ∃ V ∈ 𝓝 x, ∃ c, IsRelCycle B V c ∧
      ∀ y ∈ V, y ∈ (univ : Set X) → IsRelNull B {y} (c - G y) := fun x _ => by
    obtain ⟨U, hU, hxU, hUc⟩ := (hγ x).isRelCycle.exists_isOpen
    refine ⟨N x ∩ U, inter_mem (hN x) (hU.mem_nhds (singleton_subset_iff.1 hxU)), G x,
      hUc.mono inter_subset_right, fun y hy _ => ?_⟩
    obtain ⟨a, ha⟩ := (hG x y hy.1).exists_smul (G y) (hγ y).isRelCycle
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) a with rfl | rfl
    · refine absurd ((hγ y).eq_zero 1 ?_) one_ne_zero
      simpa using ha
    · have h := ha.smul (-1)
      rwa [one_smul, neg_one_smul, neg_sub] at h
  obtain ⟨μ, hμ, hμs⟩ := exists_isRelCycle_of_local isCompact_univ G hloc
    fun L hL _ => hX.isRelAcyclicAbove_compact hL le_rfl
  refine ⟨μ, isRelCycle_univ_iff.1 hμ, fun x => (hγ x).of_isRelNull_sub ?_⟩
  have h := (hμs x trivial).smul (-1)
  rwa [neg_one_smul, neg_sub] at h

/-- The homology modulo two of a compact manifold with boundary is finite dimensional. -/
theorem finite_homology_modTwo (k : ℕ) :
    Module.Finite (ZMod 2) ((EdgeTwist.trivial X (ZMod 2)).Homology univ k) := by
  have := hX.t2Space
  refine EdgeTwist.IsFiniteImage.finite_homology (EdgeTwist.exists_fg_cyclesIn_le
    (θ := EdgeTwist.trivial X (ZMod 2)) (i := id) continuous_id (fun l y V hV hy ↦ ?_) k)
  obtain ⟨V', hV'V, hV', hyV', hconv⟩ := hX.hasConvexNhds y V (hV.mem_nhds hy)
  exact ⟨V', hV', hyV', hV'V, (isFiniteImage_of_isConvexPiece hconv l).mono subset_rfl hV'V⟩

/-- Duality modulo two on the whole subset. -/
theorem exists_dualityEquiv_modTwo (h : k + j = m + 2) :
    Nonempty ((EdgeTwist.trivial (univ : Set X) (ZMod 2)).PairHomology univ
        (Subtype.val ⁻¹' manifoldBoundary (m + 2) X) j ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) ((EdgeTwist.trivial (univ : Set X) (ZMod 2)).Homology univ k)) := by
  have := hX.t2Space
  obtain ⟨μ, hμ, hgen⟩ := hX.exists_fundamentalChain_modTwo
  have hac := EdgeTwist.capTheory_isAcyclicOn_univ_of_isLocalGenerator
    (EdgeTwist.trivial (univ : Set X) (ZMod 2)) hX isOpen_univ hμ fun x _ => hgen x
  obtain ⟨e, -⟩ := EdgeTwist.exists_dualityEquiv (F := ZMod 2) (R := ZMod 2)
    (ε := (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) (EdgeTwist.trivial (univ : Set X) (ZMod 2))
    isOpen_univ
    (fun x hx => absurd trivial hx) hμ (fun a ha => ⟨1, by rwa [LinearMap.id_apply, mul_one]⟩)
    hac h
  have hi : (EdgeTwist.trivial (univ : Set X) (ZMod 2)).inv =
      EdgeTwist.trivial (univ : Set X) (ZMod 2) := EdgeTwist.trivial_inv
  rw [hi] at e
  exact ⟨e⟩

/-- **Lefschetz duality modulo two**: the homology modulo the boundary has finite dimension, that
of the homology in the complementary degree. -/
theorem finite_and_finrank_pairHomology_modTwo (h : k + j = m + 2) :
    Module.Finite (ZMod 2)
        ((EdgeTwist.trivial X (ZMod 2)).PairHomology univ (manifoldBoundary (m + 2) X) j) ∧
      Module.finrank (ZMod 2)
          ((EdgeTwist.trivial X (ZMod 2)).PairHomology univ (manifoldBoundary (m + 2) X) j) =
        Module.finrank (ZMod 2) ((EdgeTwist.trivial X (ZMod 2)).Homology univ k) := by
  obtain ⟨e⟩ := hX.exists_dualityEquiv_modTwo h
  obtain ⟨e₁⟩ := exists_linearEquiv_pairHomology_univ (R := ZMod 2)
    (manifoldBoundary (m + 2) X) j
  obtain ⟨e₂⟩ := exists_linearEquiv_homology_univ (X := X) (R := ZMod 2) k
  have := hX.finite_homology_modTwo k
  have := Module.Finite.equiv e₂.symm
  let E := e₁.symm.trans e
  refine ⟨Module.Finite.equiv E.symm, ?_⟩
  rw [E.finrank_eq, Subspace.dual_finrank_eq, e₂.finrank_eq]

end IsTopologicalManifoldWithBoundary

end Canon

end
