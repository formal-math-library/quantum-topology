/-
Largeness of the group of a closed hyperbolic 3-manifold makes it virtually Haken.
-/
import Canon.Bridge.Proofs.Manifold3.HakenSurface
import Canon.GroupTheory.LargeGroup
import Canon.Lemmas.Hyperbolic.IrreducibleQuotient
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.Smooth

/-!
# Virtual Haken from largeness

A large group has subgroups of finite index all of whose subgroups of finite index have infinite
abelianisation.  For the fundamental group of a closed hyperbolic 3-manifold one of these is that
of an orientable finite covering, which is irreducible, and hence Haken.

## Main results

* `Group.IsLarge.exists_finiteIndex_forall_exists_hom`: the subgroups of a large group with
  non-trivial maps to the integers.
* `Hyperbolic.CompleteStructure.exists_finite_covering_isHaken_of_isLarge`: virtual Haken from
  largeness.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Group.IsLarge

/-- A large group has a subgroup of finite index all of whose subgroups of finite index have a
non-trivial homomorphism to the integers. -/
theorem exists_finiteIndex_forall_exists_hom {G : Type*} [Group G] (h : Group.IsLarge G) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ K : Subgroup G, K ≤ H → K.FiniteIndex →
      ∃ ψ : K →* Multiplicative ℤ, ψ ≠ 1 := by
  obtain ⟨H, f, hH, hf⟩ := h
  refine ⟨H, hH, fun K hKH hK => ?_⟩
  let c : H →* Multiplicative ℤ :=
    (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)).comp f
  obtain ⟨a, ha⟩ := hf (FreeGroup.of 0)
  have hca : c a = Multiplicative.ofAdd (1 : ℤ) := by simp [c, ha]
  refine ⟨c.comp (Subgroup.inclusion hKH), fun h1 => ?_⟩
  obtain ⟨n, hn, -, hmem⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hK.index_ne_zero (a : G)
  have h2 : c (a ^ n) = 1 := by
    have h3 : Subgroup.inclusion hKH ⟨(a : G) ^ n, hmem⟩ = a ^ n := Subtype.ext (by simp)
    rw [← h3]
    exact DFunLike.congr_fun h1 ⟨(a : G) ^ n, hmem⟩
  rw [map_pow, hca] at h2
  have := congrArg Multiplicative.toAdd h2
  simp at this
  omega

end Group.IsLarge

namespace Hyperbolic.CompleteStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]

/-- **Virtual Haken from largeness.** A smooth closed hyperbolic 3-manifold with large fundamental
group has a finite covering by a Haken manifold, with a smoothly embedded closed orientable
π₁-injective surface of genus at least 1. -/
theorem exists_finite_covering_isHaken_of_isLarge (S : CompleteStructure M) (x : M)
    (hlarge : Group.IsLarge (FundamentalGroup M x)) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : M' → M),
      ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ y, (p ⁻¹' {y}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
        Manifold3.IsHaken M' ∧
        ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
          (_ : IsManifold (𝓡 2) ∞ F) (g : ℕ) (f : F → M'),
          Surface.IsOfType F g 0 0 ∧ 1 ≤ g ∧
            Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f ∧
            Manifold3.IsPi1Injective (Set.range f) := by
  obtain ⟨H, hH, hhom⟩ := hlarge.exists_finiteIndex_forall_exists_hom
  obtain ⟨M', _, _, _, p, S', x', K, hconn, hcomp, hbl, hp, hsurj, hfin, hloc, hor, hKH, hK,
    ⟨e⟩⟩ := S.exists_orientable_covering x H
  obtain ⟨ψ, hψ⟩ := hhom K hKH hK
  have := S'.t2Space_and_secondCountableTopology.1
  have hψ' : ψ.comp e.symm.toMonoidHom ≠ 1 := fun h => hψ (MonoidHom.ext fun k => by
    simpa using DFunLike.congr_fun h (e k))
  obtain ⟨hHaken, hF⟩ :=
    Manifold3.isHaken_and_exists_surface_of_hom hor S'.isIrreducible _ hψ'
  exact ⟨M', inferInstance, inferInstance, inferInstance, p, hconn, hp, hsurj, hfin, hloc,
    hHaken, hF⟩

end Hyperbolic.CompleteStructure

end
