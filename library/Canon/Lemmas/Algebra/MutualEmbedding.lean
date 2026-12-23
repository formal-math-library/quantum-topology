/-
Finitely generated modules over a principal ideal domain that embed in each other.
-/
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.OrderOfVanishing.Basic

/-!
# Modules that embed in each other

Finitely generated modules over a principal ideal domain that embed in each other are isomorphic:
they have the same rank, and their torsion submodules have finite length.

## Main results

* `FurtherNotions.isArtinian_of_isTorsion`: finitely generated torsion modules are artinian.
* `FurtherNotions.nonempty_linearEquiv_of_embeddings`
-/

open Function Module Submodule

namespace FurtherNotions

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R M]

/-- A finitely generated torsion module over a principal ideal domain is artinian. -/
theorem isArtinian_of_isTorsion (hM : IsTorsion R M) : IsArtinian R M := by
  obtain ⟨I, _, p, hp, e, ⟨h⟩⟩ := equiv_directSum_of_isTorsion hM
  have (i : I) : IsArtinian R (R ⧸ R ∙ p i ^ e i) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.1 (isFiniteLength_quotient_span_singleton R
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (hp i).ne_zero)))).2
  classical
  exact isArtinian_of_linearEquiv (h.trans (DirectSum.linearEquivFunOnFintype R I _)).symm

/-- A finitely generated module over a principal ideal domain is the product of its torsion
submodule and a free module of the same rank. -/
theorem nonempty_linearEquiv_torsion_prod :
    Nonempty (M ≃ₗ[R] torsion R M × (Fin (finrank R M) → R)) := by
  obtain ⟨f, hf⟩ := projective_lifting_property _ LinearMap.id (torsion R M).mkQ_surjective
  have e := lequivProdOfRightSplitExact (torsion R M).injective_subtype
    (by rw [range_subtype, ker_mkQ]) hf
  have hr : finrank R (M ⧸ torsion R M) = finrank R M := finrank_quotient_eq_of_le_torsion le_rfl
  exact ⟨e.symm.trans ((LinearEquiv.refl R _).prodCongr (LinearEquiv.ofFinrankEq _ _
    (by rw [hr, finrank_fin_fun])))⟩

/-- **Modules that embed in each other are isomorphic**, if they are finitely generated over a
principal ideal domain. -/
theorem nonempty_linearEquiv_of_embeddings [Module.Finite R N] {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hf : Injective f) (hg : Injective g) : Nonempty (M ≃ₗ[R] N) := by
  have hft : ∀ x ∈ torsion R M, f x ∈ torsion R N := fun x ⟨a, ha⟩ =>
    ⟨a, (map_smul f (a : R) x).symm.trans ((congrArg f ha).trans (map_zero f))⟩
  have hgt : ∀ x ∈ torsion R N, g x ∈ torsion R M := fun x ⟨a, ha⟩ =>
    ⟨a, (map_smul g (a : R) x).symm.trans ((congrArg g ha).trans (map_zero g))⟩
  have hf' : Injective (f.restrict hft) := fun x y h => Subtype.ext (hf (congrArg Subtype.val h))
  have hg' : Injective (g.restrict hgt) := fun x y h => Subtype.ext (hg (congrArg Subtype.val h))
  have := isArtinian_of_isTorsion (torsion_isTorsion (R := R) (M := M))
  have hs : Surjective (g.restrict hgt) := Surjective.of_comp (g := f.restrict hft)
    (IsArtinian.surjective_of_injective_endomorphism (g.restrict hgt ∘ₗ f.restrict hft)
      (hg'.comp hf'))
  have hr : finrank R M = finrank R N := (LinearMap.finrank_le_finrank_of_injective hf).antisymm
    (LinearMap.finrank_le_finrank_of_injective hg)
  obtain ⟨e⟩ := nonempty_linearEquiv_torsion_prod (R := R) (M := M)
  obtain ⟨e'⟩ := nonempty_linearEquiv_torsion_prod (R := R) (M := N)
  rw [← hr] at e'
  exact ⟨e.trans (((LinearEquiv.ofBijective _ ⟨hg', hs⟩).symm.prodCongr
    (LinearEquiv.refl R _)).trans e'.symm)⟩

end FurtherNotions
