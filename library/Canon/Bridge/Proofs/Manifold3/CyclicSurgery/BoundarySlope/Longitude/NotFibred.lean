/-
A non-separating surface that is no fibre leaves no class with finitely generated kernel.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Longitude
import Canon.Manifold3.ThurstonNorm.Proofs.BoundaryTorusClass
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# No class is fibred beside a surface that is no fibre

When any two elements of the group are dependent modulo commutators, all classes onto the integers
have one kernel.  If that is finitely generated, a connected collared surface that does not
separate carries it, so such a surface carries a normal subgroup with cyclic quotient.

In a manifold bounded by a torus such a class does not kill the torus: half of its first homology
survives.

## Main results

* `Manifold3.CyclicSurgery.ker_eq_ker_of_rank_le_one`
* `Manifold3.CyclicSurgery.not_fg_ker_of_not_fibre`
* `Manifold3.CyclicSurgery.exists_map_torus_ne_one`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

/-- When any two elements are dependent modulo commutators all classes onto the integers have one
kernel. -/
theorem ker_eq_ker_of_rank_le_one {G : Type*} [Group G]
    (hrank : ∀ a b : G, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ a ^ m * b ^ n ∈ commutator G)
    {φ ψ : G →* Multiplicative ℤ} (hφ : Surjective φ) (hψ : Surjective ψ) : φ.ker = ψ.ker := by
  suffices h : ∀ {φ ψ : G →* Multiplicative ℤ}, Surjective φ → φ.ker ≤ ψ.ker from
    le_antisymm (h hφ) (h hψ)
  intro φ ψ hφ a ha
  obtain ⟨b, hb⟩ := hφ (Multiplicative.ofAdd 1)
  obtain ⟨m, n, hmn, h⟩ := hrank a b
  have hf : ∀ f : G →* Multiplicative ℤ, m * (f a).toAdd + n * (f b).toAdd = 0 := fun f => by
    have := congrArg Multiplicative.toAdd
      (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker f h))
    simpa using this
  have h0 := hf φ
  rw [MonoidHom.mem_ker.1 ha, hb] at h0
  obtain rfl : n = 0 := by simpa using h0
  have h1 := hf ψ
  simp only [zero_mul, add_zero, mul_eq_zero] at h1
  exact MonoidHom.mem_ker.2
    (Multiplicative.toAdd.injective (h1.resolve_left (hmn.resolve_right (by simp))))

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **No class is fibred beside a surface that is no fibre.** If a connected collared surface does
not separate and carries no normal subgroup with cyclic quotient, and any two elements of the
group are dependent modulo commutators, no class onto the integers has finitely generated
kernel. -/
theorem not_fg_ker_of_not_fibre (E : Canon.TwoSidedCut M) (hE : IsPathConnected E.surface)
    (hcompl : IsPreconnected E.surfaceᶜ) (w : E.surface)
    (hrank : ∀ a b : FundamentalGroup M (w : M), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (w : M)))
    (hnf : ∀ N : Subgroup (FundamentalGroup M (w : M)), ∀ _ : N.Normal,
      IsCyclic (FundamentalGroup M (w : M) ⧸ N) →
      ¬ N ≤ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(E.surface, M)) w).range)
    {φ : FundamentalGroup M (w : M) →* Multiplicative ℤ} (hφ : Surjective φ) : ¬ φ.ker.FG := by
  intro hfg
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  obtain ⟨χ, hχ, hkills⟩ := E.exists_surjective_killsSetLoops hE.nonempty hcompl (w : M)
  rw [ker_eq_ker_of_rank_le_one hrank hφ hχ] at hfg
  have himg := E.pi1Image_eq_ker_of_fg (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3))
    hχ hfg hkills hE w (Path.refl (w : M))
  refine hnf χ.ker inferInstance (isCyclic_of_surjective
    (QuotientGroup.quotientKerEquivOfSurjective χ hχ).symm
    (QuotientGroup.quotientKerEquivOfSurjective χ hχ).symm.surjective) ?_
  rw [← himg]
  rintro _ ⟨γ, rfl⟩
  exact ⟨γ, (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm⟩

/-- **Half lives.** When the first Betti number is one, no class onto the integers kills the
torus. -/
theorem exists_map_torus_ne_one {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (T : BoundaryTori M 1)
    (hrank : ∀ a b : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
    {φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ) :
    ∃ δ, φ (FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1) δ) ≠ 1 := by
  obtain ⟨o⟩ := hM
  obtain ⟨i, ψ, δ, hδ⟩ := T.exists_class_ne_one_on_torus o one_ne_zero
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨χ, hχ, hker⟩ := ψ.exists_surjective_int fun h => hδ (by rw [h]; rfl)
  refine ⟨δ, fun h => hδ ?_⟩
  rw [← MonoidHom.mem_ker, ← hker, ker_eq_ker_of_rank_le_one hrank hχ hφ, MonoidHom.mem_ker]
  exact h

end Manifold3.CyclicSurgery

end
