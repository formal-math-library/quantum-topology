import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# The Weyl group of a finite root pairing acts faithfully on the roots

An element of the Weyl group that fixes all roots is the identity, so the Weyl group is finite.
-/

open Set Function

namespace ComplementaryLemmas

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- An element of the Weyl group moves a weight by a combination of roots. -/
theorem weylGroup_smul_sub_mem_rootSpan (g : P.weylGroup) (x : M) :
    (g : P.Aut) • x - x ∈ P.rootSpan R := by
  obtain ⟨g, hg⟩ := g
  revert x
  induction hg using RootPairing.weylGroup.induction with
  | mem i =>
    intro x
    rw [RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply, sub_sub_cancel_left]
    exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
  | one => exact fun x => by simp
  | mul g h _ _ h₁ h₂ =>
    intro x
    have := add_mem (h₁ (h • x)) (h₂ x)
    rwa [sub_add_sub_cancel, ← mul_smul] at this

/-- The automorphisms of a root pairing preserve the pairing of weights and coroots. -/
theorem coroot'_smul (g : P.Aut) (i : ι) (x : M) :
    P.coroot' (g.indexEquiv i) (g • x) = P.coroot' i x := by
  have h := LinearMap.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply P P
    (P.coroot (g.indexEquiv i)) g.toHom) x
  rw [RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply] at h
  exact h

variable [Fintype ι] [LinearOrder R] [IsStrictOrderedRing R]

/-- **The Weyl group acts faithfully on the roots.** -/
theorem weylGroupToPerm_injective : Injective P.weylGroupToPerm := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  have h (x : M) : (g : P.Aut) • x = x := by
    refine sub_eq_zero.1 (P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero
      (weylGroup_smul_sub_mem_rootSpan g x) ?_)
    rw [RootPairing.rootForm_apply_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := coroot'_smul (g : P.Aut) i x
    rw [show (g : P.Aut).indexEquiv i = i from Equiv.congr_fun hg i] at h
    rw [map_sub, h, sub_self, zero_mul]
  exact Subtype.ext (RootPairing.Equiv.weightHom_injective P (LinearEquiv.ext h))

instance finite_weylGroup : Finite P.weylGroup :=
  Finite.of_injective _ weylGroupToPerm_injective

end ComplementaryLemmas
