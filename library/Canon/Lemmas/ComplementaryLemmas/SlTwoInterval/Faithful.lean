import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Cosets
import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Dual

/-!
# The action of the nil affine Hecke algebra on polynomials is faithful

Every element of the nil affine Hecke algebra is a sum of products of a polynomial in the dots and
of the element of a permutation. Polynomials dual to the permutations show that its action on the
polynomials determines it.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke TwoKacMoody

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

variable (k : Type u) [CommRing k] (m : ℕ)

/-- The sums of products of polynomials in the dots and elements of permutations. -/
def polyPermSum : (Perm (Fin m) → MvPolynomial (Fin m) k) →ₗ[k] NilAffineHecke k m :=
  ∑ w, LinearMap.mulRight k (permT k m w) ∘ₗ (NilAffineHecke.Dots k m).val.toLinearMap ∘ₗ
    (NilAffineHecke.ev k m).toLinearMap ∘ₗ LinearMap.proj w

/-- The sum of a family of polynomials. -/
theorem polyPermSum_apply (P : Perm (Fin m) → MvPolynomial (Fin m) k) :
    polyPermSum k m P = ∑ w, NilAffineHecke.ev k m (P w) * permT k m w := by
  rw [polyPermSum, LinearMap.sum_apply]
  rfl

/-- The sum of a family with only one polynomial. -/
theorem polyPermSum_single [DecidableEq (Perm (Fin m))] (w : Perm (Fin m))
    (f : MvPolynomial (Fin m) k) :
    polyPermSum k m (Pi.single w f) = NilAffineHecke.ev k m f * permT k m w := by
  rw [polyPermSum_apply, Finset.sum_eq_single w]
  · rw [Pi.single_eq_same]
  · intro v _ hv
    rw [Pi.single_eq_of_ne hv, map_zero, ZeroMemClass.coe_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ w)).elim

/-- Every element of the nil affine Hecke algebra is such a sum. -/
theorem range_polyPermSum : LinearMap.range (polyPermSum k m) = ⊤ := by
  classical
  have key (x y : NilAffineHecke k m) (hy : y ∈ LinearMap.range (polyPermSum k m)) :
      x * y ∈ LinearMap.range (polyPermSum k m) := by
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    induction a using FreeAlgebra.induction generalizing y with
    | grade0 r =>
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hy
    | grade1 g =>
      obtain ⟨P, rfl⟩ := hy
      rw [polyPermSum_apply, Finset.mul_sum]
      refine Submodule.sum_mem _ fun w _ => ?_
      cases g with
      | idem ν =>
        have h : RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (Gen.idem ν)) = (1 : NilAffineHecke k m) :=
          NilAffineHecke.idem_eq_one k m
        rw [h, one_mul]
        exact ⟨_, polyPermSum_single k m w _⟩
      | dot a ν =>
        refine ⟨Pi.single w (X a * P w), ?_⟩
        rw [polyPermSum_single, NilAffineHecke.ev_mul, NilAffineHecke.ev_X, mul_assoc]
        rfl
      | cross i ν =>
        obtain ⟨q, h, -⟩ := NilAffineHecke.demazure k m i (P w)
        change NilAffineHecke.cross k m i * _ ∈ _
        rw [← mul_assoc, h, add_mul, mul_assoc]
        refine add_mem ?_ ⟨_, polyPermSum_single k m w q⟩
        obtain _ | n := m
        · exact i.elim0
        · have h' : NilAffineHecke.cross k (n + 1) i = permT k (n + 1) (Perm.coxeterGen n i) := by
            rw [permT_coxeterGen, NilAffineHecke.T, dif_pos i.2]
          rw [h', permT_mul]
          split_ifs
          · exact ⟨_, polyPermSum_single k (n + 1) _ _⟩
          · rw [mul_zero]
            exact zero_mem _
    | add a b ha hb => rw [map_add, add_mul]; exact add_mem (ha y hy) (hb y hy)
    | mul a b ha hb => rw [map_mul, mul_assoc]; exact ha _ (hb y hy)
  refine eq_top_iff.2 fun x _ => ?_
  have h := key x 1 ⟨Pi.single 1 1, by
    rw [polyPermSum_single, map_one, OneMemClass.coe_one, one_mul, permT_one]⟩
  rwa [mul_one] at h

/-- Polynomials dual to the permutations show that a sum that acts as zero has no terms. -/
theorem eq_zero_of_leftRep_polyPermSum_eq_zero {P : Perm (Fin m) → MvPolynomial (Fin m) k}
    (hP : leftRep k m (polyPermSum k m P) = 0) : P = 0 := by
  classical
  by_contra hne
  obtain ⟨w₀, hw₀⟩ := Function.ne_iff.1 hne
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun w => P w ≠ 0)
    (fun w => (reducedWord m w).length) ⟨w₀, by simpa using hw₀⟩
  obtain ⟨f, hf⟩ := exists_dual v
  have h := LinearMap.congr_fun hP (map (algebraMap ℤ k) f)
  rw [polyPermSum_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_single v] at h
  · rw [map_mul, Module.End.mul_apply, ← NilAffineHecke.poly_eq_ev, leftRep_poly, permT,
      leftRep_prod, extend_map, hf v le_rfl, if_pos rfl, map_one, mul_one] at h
    exact (Finset.mem_filter.1 hv).2 h
  · intro w _ hw
    by_cases hPw : P w = 0
    · rw [hPw, map_zero, ZeroMemClass.coe_zero, zero_mul, map_zero]
      rfl
    · rw [map_mul, Module.End.mul_apply, ← NilAffineHecke.poly_eq_ev, leftRep_poly, permT,
        leftRep_prod, extend_map, hf w (hmin w (by simpa using hPw)), if_neg hw, map_zero, mul_zero]
  · exact fun h => (h (Finset.mem_univ v)).elim

/-- The action of the nil affine Hecke algebra on polynomials is faithful. -/
theorem leftRep_injective : Function.Injective (leftRep k m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨P, rfl⟩ := (range_polyPermSum k m).ge (Submodule.mem_top (x := x))
  rw [eq_zero_of_leftRep_polyPermSum_eq_zero k m hx, map_zero]

/-- The elements of the permutations are linearly independent. -/
theorem linearIndependent_permT : LinearIndependent k (permT k m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc w
  have h : polyPermSum k m (fun w => C (c w)) = 0 := by
    rw [polyPermSum_apply, ← hc]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [NilAffineHecke.ev_C, Algebra.smul_def]
  have h' := congrFun (eq_zero_of_leftRep_polyPermSum_eq_zero k m (by rw [h, map_zero])) w
  exact C_injective _ _ (h'.trans C_0.symm)

end ComplementaryLemmas.SlTwoMultiplicity
