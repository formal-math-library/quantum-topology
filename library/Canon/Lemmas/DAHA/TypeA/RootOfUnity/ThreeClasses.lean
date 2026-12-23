/-
Bases of the space of the torus for two variables at a primitive cube root of unity.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Basis
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Eigenvectors
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Three classes

For two variables and `q = t` a primitive cube root of unity there are three admissible sets of
residues, so any three partitions index a basis of the space of the torus.

## Main results

* `DAHA.TypeA.exists_basis_three`: the basis.
-/

noncomputable section

namespace DAHA.TypeA

/-- For a primitive cube root of unity `r` and `N = 2` the space of the torus with `v = r` has a
basis indexed by any three elements. -/
theorem exists_basis_three {ι : Type*} (e : Fin 3 ↪ ι) :
    ∃ r : ℂˣ, IsPrimitiveRoot (r : ℂ) 3 ∧
      Nonempty (Module.Basis (Finset.univ.map e : Finset ι) ℂ (TorusSpace 1 r r)) := by
  set r : ℂˣ := Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)))
  have hr : IsPrimitiveRoot (r : ℂ) 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hq : IsPrimitiveRoot (r ^ 2) 3 :=
    (IsPrimitiveRoot.coe_units_iff.1 hr).pow_of_coprime 2 (by norm_num)
  have hne : ∀ i : Fin 2, algebraMap (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.X i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)
  choose! P hP using fun (p : Fin 2 → ZMod 3) (hp : IsAdmissiblePoint 1 p) =>
    exists_isPointEigenvector (n := 1)
      (independentParameters_variables (r := Units.mk0 _ (hne 0)) (v := Units.mk0 _ (hne 1)) rfl rfl)
      one_pos hq (pow_one (r ^ 2)).symm (by norm_num) hp
  obtain ⟨E, -⟩ := exists_torusEquiv (n := 1) one_pos (by norm_num) hq (pow_one (r ^ 2)).symm hP
  have hset : admissibleSets 1 3 1 = {{0, 1}, {0, 2}, {1, 2}} := by
    let D : DecidablePred fun p : Fin 2 → ZMod 3 => ∀ a b : Fin 2,
        a < b → 1 ≤ (p b - p a).val ∧ (p b - p a).val + 1 < 3 := fun _ => inferInstance
    have key : ((@Finset.filter _ (fun p : Fin 2 → ZMod 3 => ∀ a b : Fin 2,
        a < b → 1 ≤ (p b - p a).val ∧ (p b - p a).val + 1 < 3) D Finset.univ).image
          fun p => Finset.univ.image p) = {{0, 1}, {0, 2}, {1, 2}} := by decide
    rw [admissibleSets]
    convert key using 3
    rfl
  have hcard : Fintype.card {S // S ∈ admissibleSets 1 3 1} =
      Fintype.card (Finset.univ.map e : Finset ι) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map, hset]
    decide
  exact ⟨r, hr,
    ⟨((Pi.basisFun ℂ _).map E.symm).reindex (Fintype.equivOfCardEq hcard)⟩⟩

end DAHA.TypeA

end
