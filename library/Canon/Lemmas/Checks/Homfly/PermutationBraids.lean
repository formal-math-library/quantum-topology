import Canon.Hecke.BraidHom
import Canon.Lemmas.Homfly.SkeinOfHecke
import Canon.Lemmas.StandardForms.JimboHecke.StandardBasis

/-!
# The positive permutation braids in the skein algebra

Aiston and Morton (page 4) describe the skein algebra on `n` strands by its basis: for every
permutation the positive braid in which two strands cross at most once, its positive permutation
braid.  Here this is proved for the algebra that the library presents by braids, over any nontrivial
commutative ring and with any unit `x` in the relation `x⁻¹ σ - x σ⁻¹ = z`.

## Main results

* `Checks.Homfly.ofHecke_bijective`: the map from the Hecke algebra is an isomorphism.
* `Checks.Homfly.exists_basis_permutationBraid`: the positive permutation braids are a basis.
-/

namespace Checks.Homfly

open _root_.Homfly SkeinAlgebra Braid.BraidGroup

variable {R : Type*} [CommRing R] (x : Rˣ) (z : R)

/-- The algebra map from the Hecke algebra with `T ^ 2 = x z T + x ^ 2` onto the skein algebra is an
isomorphism: the Artin generators of the Hecke algebra satisfy the skein relation. -/
theorem ofHecke_bijective (n : ℕ) : Function.Bijective (ofHecke x z n) := by
  let : Invertible ((x : R) ^ 2) :=
    ⟨((x⁻¹ : Rˣ) : R) ^ 2, by rw [← mul_pow, Units.inv_mul, one_pow],
      by rw [← mul_pow, Units.mul_inv, one_pow]⟩
  set a : R := (x : R) * z with ha
  set f : Braid.BraidGroup n →* HeckeAlgebraB R a ((x : R) ^ 2) n :=
    HeckeAlgebraB.braidHom a ((x : R) ^ 2) n with hf
  have hσ (i : Fin (n - 1)) : f (σ i) = HeckeAlgebraB.T a ((x : R) ^ 2) i := by
    simp only [hf, HeckeAlgebraB.braidHom, HeckeAlgebraB.braidUnitHom, MonoidHom.comp_apply, lift_σ]
    rfl
  have hσ' (i : Fin (n - 1)) : f (σ i)⁻¹ =
      ((x⁻¹ : Rˣ) : R) ^ 2 • (HeckeAlgebraB.T a ((x : R) ^ 2) i - a • 1) := by
    simp only [hf, HeckeAlgebraB.braidHom, HeckeAlgebraB.braidUnitHom, MonoidHom.comp_apply, lift_σ,
      map_inv]
    rfl
  have hrel : ∀ ⦃u v⦄, skeinRel R ((x⁻¹ : Rˣ) : R) z n u v →
      MonoidAlgebra.lift R _ _ f u = MonoidAlgebra.lift R _ _ f v := by
    rintro _ _ ⟨i, rfl, rfl⟩
    rw [map_sub, map_smul, map_smul, map_smul, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of,
      MonoidAlgebra.lift_of, map_one, hσ, hσ', Ring.inverse_unit, inv_inv]
    have h1 : (x : R) * ((x⁻¹ : Rˣ) : R) ^ 2 = ((x⁻¹ : Rˣ) : R) := by
      rw [pow_two, ← mul_assoc, Units.mul_inv, one_mul]
    rw [smul_smul, h1, smul_sub, smul_smul, ha, ← mul_assoc, Units.inv_mul, one_mul, sub_sub_cancel]
  let g : SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n →ₐ[R] HeckeAlgebraB R a ((x : R) ^ 2) n :=
    RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ _ f, hrel⟩
  have hg : (g.comp (ofHecke x z n)) = AlgHom.id R _ :=
    HeckeAlgebraB.algHom_ext _ _ fun i => by
      rw [AlgHom.comp_apply, ofHecke_T, AlgHom.id_apply, ← hσ]
      exact (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (MonoidAlgebra.lift_of f (σ i))
  exact ⟨Function.LeftInverse.injective fun y => DFunLike.congr_fun hg y, ofHecke_surjective x z n⟩

/-- **The basis of positive permutation braids.** Every permutation `p` of the end points of `n`
strands has a positive braid in which two strands cross at most once, which means that no shorter
positive word leads to `p`.  The classes of these braids, one for each permutation, are a basis of
the skein algebra. -/
theorem exists_basis_permutationBraid [Nontrivial R] (n : ℕ) :
    ∃ B : Module.Basis (Equiv.Perm (Fin n)) R (SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n),
      ∀ (p : Equiv.Perm (Fin n)) (w : List (Fin (n - 1))),
        toPerm n (w.map σ).prod = p →
        (∀ w' : List (Fin (n - 1)), toPerm n (w'.map σ).prod = p → w.length ≤ w'.length) →
        B p = ofBraid ((x⁻¹ : Rˣ) : R) z (w.map σ).prod := by
  obtain ⟨B, hB⟩ := StandardForms.JimboHecke.exists_permBasis ((x : R) * z) ((x : R) ^ 2) n
  refine ⟨B.map (AlgEquiv.ofBijective _ (ofHecke_bijective x z n)).toLinearEquiv,
    fun p w hp hw => ?_⟩
  rw [Module.Basis.map_apply, hB p w hp hw]
  change ofHecke x z n _ = _
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => ofHecke_T x z i)

end Checks.Homfly
