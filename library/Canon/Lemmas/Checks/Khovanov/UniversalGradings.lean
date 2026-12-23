/-
The gradings of Khovanov's universal rank two system are determined by the degrees of the
generators.
-/
import Canon.Khovanov.RankTwoGrading
import Canon.Lemmas.GradedModule.Internal

/-!
# The gradings of the universal rank two system

Khovanov grades the ring `R = ℤ[h, t]` and the algebra `A = R[X] / (X² - h X - t)` by giving the
degrees `2`, `4` and `2` of `h`, `t` and `X`.  There is only one grading of each ring with these
degrees, and it is the one of the library.

## Main results

* `Checks.UniversalGradings.eq_universalGrading`: the grading of `R`.
* `Checks.UniversalGradings.eq_universalAlgebraGrading`: the grading of `A`.
-/

open KhovanovB
open scoped QuadraticAlgebra

namespace Checks.UniversalGradings

/-- If the parts of a grading lie in those of another, the two are equal. -/
theorem eq_of_le {M : Type*} [AddCommGroup M] {P Q : ℤ → AddSubgroup M}
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) (h : ∀ n, P n ≤ Q n) (n : ℤ) :
    P n = Q n := by
  rw [GradedModule.isInternal_addSubgroup_iff] at hP hQ
  refine le_antisymm (h n) fun x hx => ?_
  have hx' : x ∈ P n ⊔ ⨆ (j) (_ : j ≠ n), P j := by
    rw [← iSup_split_single P n, hP.2]
    trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx'
  have hz' : z ∈ ⨆ (j) (_ : j ≠ n), Q j := iSup₂_mono (fun j _ => h j) hz
  have hz'' : z ∈ Q n := by simpa using sub_mem hx (h n hy)
  have h0 : z = 0 := by
    have := (hQ.1 n).le_bot ⟨hz'', hz'⟩
    exact this
  rwa [h0, add_zero]

/-- A ring homomorphism that respects the degrees of `h` and `t` respects all degrees. -/
theorem map_mem {B : Type*} [CommRing B] {ℬ : ℤ → AddSubgroup B} [SetLike.GradedMonoid ℬ]
    (f : MvPolynomial (Fin 2) ℤ →+* B) (hh : f universalH ∈ ℬ 2) (ht : f universalT ∈ ℬ 4) {n : ℤ}
    {p : MvPolynomial (Fin 2) ℤ} (hp : p ∈ universalGrading n) : f p ∈ ℬ n := by
  rw [p.as_sum, map_sum]
  refine sum_mem fun d hd => ?_
  have hn := hp (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hn
  have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded (d 0) hh)
    (SetLike.pow_mem_graded (d 1) ht)
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    map_mul, map_mul, map_pow, map_pow, eq_intCast MvPolynomial.C, map_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (?_ : _ ∈ ℬ n) _
  rw [← hn]
  simpa using h

/-- **The grading of `ℤ[h, t]`** with `h` in degree `2` and `t` in degree `4`. -/
theorem eq_universalGrading {𝒜 : ℤ → AddSubgroup (MvPolynomial (Fin 2) ℤ)}
    [SetLike.GradedMonoid 𝒜] (h𝒜 : DirectSum.IsInternal 𝒜) (hh : universalH ∈ 𝒜 2)
    (ht : universalT ∈ 𝒜 4) (n : ℤ) : 𝒜 n = (universalGrading n).toAddSubgroup := by
  refine (eq_of_le (P := fun n => (universalGrading n).toAddSubgroup)
    (DirectSum.Decomposition.isInternal universalGrading) h𝒜
      (fun n p hp => map_mem (RingHom.id _) hh ht hp) n).symm

/-- **The grading of `A`** with `h` in degree `2`, `t` in degree `4` and `X` in degree `2`. -/
theorem eq_universalAlgebraGrading
    (hA : DirectSum.IsInternal fun n => (universalAlgebraGrading n).toAddSubgroup)
    {ℬ : ℤ → AddSubgroup (QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH)}
    [SetLike.GradedMonoid ℬ] (hℬ : DirectSum.IsInternal ℬ) (hh : algebraMap _ _ universalH ∈ ℬ 2)
    (ht : algebraMap _ _ universalT ∈ ℬ 4) (hX : ω ∈ ℬ 2) (n : ℤ) :
    ℬ n = (universalAlgebraGrading n).toAddSubgroup := by
  refine (eq_of_le hA hℬ (fun n a ha => ?_) n).symm
  have h1 := map_mem (algebraMap _ _) hh ht ha.1
  have h2 := SetLike.mul_mem_graded (map_mem (algebraMap _ _) hh ht ha.2) hX
  rw [sub_add_cancel] at h2
  have h3 : a = algebraMap _ _ a.re + algebraMap _ _ a.im * ω := by ext <;> simp
  rw [h3]
  exact add_mem h1 h2

end Checks.UniversalGradings
