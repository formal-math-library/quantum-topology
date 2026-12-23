import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# A semisimple module whose endomorphisms are the scalars is simple

Let `R` be an algebra over a field `K`. A semisimple `R`-module whose endomorphisms form a space
of dimension one over `K` is simple (`Canon.isSimpleModule_of_finrank_end_eq_one`): the projection
onto a simple submodule along a complement is an endomorphism, so it is a scalar, and it fixes a
nonzero vector, so it is the identity.
-/

namespace Canon

open Module

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
variable {W : Type*} [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower K R W]

/-- A semisimple module over an algebra over a field `K` whose endomorphisms form a space of
dimension one over `K` is simple. -/
theorem isSimpleModule_of_finrank_end_eq_one [IsSemisimpleModule R W]
    (h : finrank K (W →ₗ[R] W) = 1) : IsSimpleModule R W := by
  have hnt : Nontrivial W := by
    by_contra hW
    rw [not_nontrivial_iff_subsingleton] at hW
    have hsub : Subsingleton (W →ₗ[R] W) :=
      ⟨fun f g => LinearMap.ext fun x => Subsingleton.elim _ _⟩
    rw [finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule R W
  obtain ⟨C, hC⟩ := exists_isCompl S
  have hid : (LinearMap.id : W →ₗ[R] W) ≠ 0 := fun h0 => by
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    exact hx (congrArg (fun f : W →ₗ[R] W => f x) h0)
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' (LinearMap.id : W →ₗ[R] W) hid).1 h
    (S.projection C hC)
  have hval : ∀ x : W, z • x = S.projection C hC x := fun x =>
    congrArg (fun f : W →ₗ[R] W => f x) hz
  have hSnt := IsSimpleModule.nontrivial R ↥S
  obtain ⟨s, hs⟩ := exists_ne (0 : ↥S)
  have h1 : z • (s : W) = s := by rw [hval, Submodule.projection_apply_left]
  have hz1 : z = 1 := by
    by_contra hne
    have h2 : (z - 1) • (s : W) = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hne (sub_eq_zero.1 h3)
    · exact hs (Subtype.ext h3)
  have htop : S = ⊤ := eq_top_iff.2 fun x _ => by
    have h2 := hval x
    rw [hz1, one_smul] at h2
    rw [h2]
    exact Submodule.projection_apply_mem hC x
  exact IsSimpleModule.congr ((LinearEquiv.ofEq S ⊤ htop).trans Submodule.topEquiv).symm

end Canon
