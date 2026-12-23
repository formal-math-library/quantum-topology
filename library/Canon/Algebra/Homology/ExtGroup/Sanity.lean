import Canon.Algebra.Homology.ExtGroup
import Canon.Aliases.CategoryG.Widening.ExampleExtOneZModTwoInt
import Canon.Lemmas.Homology.ExtResolution
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Tests for `CategoryTheory.ProjectiveResolution.extGroup`

* The cochain complex: its term of degree `n` is `Hom_R(P_n, N)` and its coboundary is
  precomposition with the differential of the resolution.
* The group does not depend on the projective resolution, and it is the value of Mathlib's
  functor `Ext`.
* Values: `Ext⁰_R(M, N) = Hom_R(M, N)`; `Ext^n_R(M, N) = 0` for `n ≥ 1` and projective `M`;
  `Ext⁰_ℤ(ℤ, ℤ) = ℤ`, `Ext¹_ℤ(ℤ, ℤ) = 0`, `Ext⁰_ℤ(ℤ/2, ℤ) = 0` and `Ext¹_ℤ(ℤ/2, ℤ) = ℤ/2`.
-/

namespace CategoryTheory.ProjectiveResolution.ExtGroupSanity

open Limits

universe v u

section General

variable {R : Type u} [Ring R]

/-- The term of degree `n` of the cochain complex `Hom_R(P_M, N)` is the group
`Hom_R(P_n, N)`. -/
theorem linearYonedaObj_X {M : ModuleCat.{v} R} (P : ProjectiveResolution M) (N : ModuleCat.{v} R)
    (n : ℕ) : (P.complex.linearYonedaObj ℤ N).X n = ModuleCat.of ℤ (P.complex.X n ⟶ N) :=
  rfl

/-- The coboundary of the cochain complex `Hom_R(P_M, N)` sends `φ : P_n ⟶ N` to its composite
with the differential `P_{n+1} ⟶ P_n`. -/
theorem linearYonedaObj_d_apply {M : ModuleCat.{v} R} (P : ProjectiveResolution M)
    (N : ModuleCat.{v} R) (n : ℕ) (φ : P.complex.X n ⟶ N) :
    (P.complex.linearYonedaObj ℤ N).d n (n + 1) φ = P.complex.d (n + 1) n ≫ φ :=
  rfl

/-- The group `Ext^n_R(M, N)` does not depend on the projective resolution of `M`. -/
theorem nonempty_extGroup_iso {M : ModuleCat.{v} R} (P Q : ProjectiveResolution M)
    (N : ModuleCat.{v} R) (n : ℕ) : Nonempty (P.extGroup N n ≅ Q.extGroup N n) :=
  nonempty_homology_linearYonedaObj_iso P Q N n

/-- The group `Ext^n_R(M, N)` is the value at `(M, N)` of Mathlib's functor `Ext`, the derived
functor of `Hom`. -/
theorem nonempty_ext_iso_extGroup {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (N : ModuleCat.{u} R) (n : ℕ) :
    Nonempty (((Ext ℤ (ModuleCat.{u} R) n).obj (Opposite.op M)).obj N ≅ P.extGroup N n) :=
  ⟨P.isoExt n N⟩

/-- `Ext⁰_R(M, N)` is the group `Hom_R(M, N)`. -/
theorem nonempty_extGroup_zero_iso {M : ModuleCat.{v} R} (P : ProjectiveResolution M)
    (N : ModuleCat.{v} R) : Nonempty (P.extGroup N 0 ≅ ModuleCat.of ℤ (M ⟶ N)) :=
  nonempty_homology_zero_linearYonedaObj_iso P N

/-- `Ext^n_R(M, N) = 0` for `n ≥ 1` when `M` is projective. -/
theorem isZero_extGroup_succ {M : ModuleCat.{v} R} [Projective M] (P : ProjectiveResolution M)
    (N : ModuleCat.{v} R) (n : ℕ) : IsZero (P.extGroup N (n + 1)) :=
  isZero_homology_succ_linearYonedaObj P N n

end General

section Examples

/-- The homomorphisms `ℤ → ℤ` form a group isomorphic to `ℤ`, by evaluation at `1`. -/
noncomputable def homIntAddEquiv : (ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) ≃+ ℤ where
  toFun φ := φ.hom (1 : ℤ)
  invFun c := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ c)
  left_inv φ := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp
  right_inv c := by simp
  map_add' φ ψ := rfl

/-- `Ext⁰_ℤ(ℤ, ℤ) = ℤ`. -/
theorem extGroup_zero_int_int (P : ProjectiveResolution (ModuleCat.of ℤ ℤ)) :
    Nonempty (P.extGroup (ModuleCat.of ℤ ℤ) 0 ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_extGroup_zero_iso P (ModuleCat.of ℤ ℤ)
  exact ⟨e.toLinearEquiv.toAddEquiv.trans homIntAddEquiv⟩

/-- `Ext¹_ℤ(ℤ, ℤ) = 0`. -/
theorem isZero_extGroup_one_int_int (P : ProjectiveResolution (ModuleCat.of ℤ ℤ)) :
    IsZero (P.extGroup (ModuleCat.of ℤ ℤ) 1) :=
  isZero_extGroup_succ P _ 0

/-- `Ext⁰_ℤ(ℤ/2, ℤ) = 0`: there is no homomorphism `ℤ/2 → ℤ` besides zero. -/
theorem isZero_extGroup_zero_zmod_two_int (P : ProjectiveResolution (ModuleCat.of ℤ (ZMod 2))) :
    IsZero (P.extGroup (ModuleCat.of ℤ ℤ) 0) := by
  obtain ⟨e⟩ := nonempty_extGroup_zero_iso P (ModuleCat.of ℤ ℤ)
  refine IsZero.of_iso ?_ e
  have hs : Subsingleton (ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ ℤ) := by
    refine ⟨fun φ ψ => ModuleCat.hom_ext (LinearMap.ext fun (x : ZMod 2) => ?_)⟩
    have key : ∀ χ : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ ℤ, χ.hom x = 0 := fun χ => by
      have h2 : (2 : ℤ) • χ.hom x = 0 := by
        rw [← map_smul, show (2 : ℤ) • x = 0 from by
          rw [zsmul_eq_mul]
          exact mul_eq_zero_of_left (by decide) x, map_zero]
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    rw [key φ, key ψ]
  exact @ModuleCat.isZero_of_subsingleton _ _ _ hs

/-- `Ext¹_ℤ(ℤ/2, ℤ) = ℤ/2`. -/
theorem extGroup_one_zmod_two_int (P : ProjectiveResolution (ModuleCat.of ℤ (ZMod 2))) :
    Nonempty (P.extGroup (ModuleCat.of ℤ ℤ) 1 ≃+ ZMod 2) := by
  obtain ⟨e⟩ := ExtOneZModTwoInt.ext_one_zmod_two_int
  exact ⟨((P.isoExt 1 (ModuleCat.of ℤ ℤ)).symm.toLinearEquiv.trans e).toAddEquiv⟩

end Examples

end CategoryTheory.ProjectiveResolution.ExtGroupSanity
