import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Schur's lemma for simple modules finite over the functions

Let a simple module over a ring of operators be finite over an algebra of finite type over an
algebraically closed field, whose constants are central. Its endomorphisms are the constants:
they act on a non-zero fibre at a closed point, where they have eigenvalues.

## Main results

* `ClassicalLanglands.exists_smul_eq_of_isSimpleModule`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

/-- **Schur's lemma.** The endomorphisms of a simple module which is finite over an algebra of
finite type over an algebraically closed field are the constants. -/
theorem exists_smul_eq_of_isSimpleModule {k R D P : Type*} [Field k] [IsAlgClosed k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] [Ring D] [AddCommGroup P] [Module R P] [Module D P]
    [Module.Finite R P] [IsSimpleModule D P] (coeff : R →+* D)
    (hsmul : ∀ (r : R) (p : P), coeff r • p = r • p)
    (hcomm : ∀ (c : k) (Q : D), Commute (coeff (algebraMap k R c)) Q) (ψ : P →ₗ[D] P) :
    ∃ c : k, ∀ p, ψ p = algebraMap k R c • p := by
  have := IsSimpleModule.nontrivial D P
  have hann : Module.annihilator R P ≠ ⊤ := fun h =>
    not_subsingleton P (Module.annihilator_eq_top_iff.1 h)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hann
  have hP : m • (⊤ : Submodule R P) ≠ ⊤ := fun h => by
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤
      Module.Finite.fg_top h.ge
    have hrm : r ∈ m := hle (Module.mem_annihilator.2 fun p => hr' p trivial)
    exact hm.ne_top (m.eq_top_iff_one.2 (by simpa using sub_mem hrm hr))
  have hψR (a : R) (p : P) : ψ (a • p) = a • ψ p := by rw [← hsmul, map_smul, hsmul]
  let ψR : P →ₗ[R] P := { ψ with map_smul' := hψR }
  let V := P ⧸ (m • (⊤ : Submodule R P))
  let π := (m • (⊤ : Submodule R P)).mkQ
  let ψV : V →ₗ[R] V := (m • (⊤ : Submodule R P)).mapQ _ ψR
    ((Submodule.smul_top_le_comap_smul_top m ψR))
  let : Module k P := Module.compHom P (algebraMap k R)
  have : IsScalarTower k R P := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite k (R ⧸ m) := by
    let := Ideal.Quotient.field m
    exact finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  have : Module.Finite k V := Module.Finite.trans (R ⧸ m) V
  have : Nontrivial V := Submodule.Quotient.nontrivial_iff.2 hP
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ψV.restrictScalars k)
  obtain ⟨v, hv, hv0⟩ := hc.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv
  let χ : P →ₗ[D] P :=
    { toFun := fun p => ψ p - algebraMap k R c • p
      map_add' := fun p q => by rw [map_add, smul_add]; abel
      map_smul' := fun Q p => by
        rw [map_smul, RingHom.id_apply, smul_sub, ← hsmul, ← hsmul, ← mul_smul, ← mul_smul,
          (hcomm c Q).eq] }
  refine ⟨c, fun p => sub_eq_zero.1 ?_⟩
  rcases χ.bijective_or_eq_zero with hbij | h0
  · exfalso
    let χV : V →ₗ[R] V := ψV - algebraMap k R c • LinearMap.id
    have hsurj : Function.Surjective (χV.restrictScalars k) := fun w => by
      obtain ⟨w', rfl⟩ := Submodule.mkQ_surjective _ w
      obtain ⟨p, rfl⟩ := hbij.2 w'
      exact ⟨π p, (map_sub π _ _).symm⟩
    refine hv0 (LinearMap.injective_iff_surjective.2 hsurj ?_)
    rw [map_zero]
    change ψV v - algebraMap k R c • v = 0
    rw [algebraMap_smul]
    exact sub_eq_zero.2 hv
  · exact LinearMap.congr_fun h0 p

end ClassicalLanglands
