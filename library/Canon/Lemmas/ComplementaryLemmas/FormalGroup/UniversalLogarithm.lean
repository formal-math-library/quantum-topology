import Canon.RingTheory.FormalGroup.FormalAModule.Universal
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.FunctionalSeries
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LogarithmLaw

/-!
# The logarithm of the universal formal `A`-module

The series `f^#`, `f^S` and `f^{S#} = f^#(f^S(X))` of the universal formal `A`-module are congruent
to `X` modulo degree `2`, and `f^S` has its coefficients in `A[S]`.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) {q : ℕ} (hq : 2 ≤ q)
  (m : ℕ)

/-- The matrices `π⁻¹ S_{qⁱ}` of the functional equation of `f^#`. -/
def sharpType (i : ℕ+) : Matrix (Fin m) (Fin m) (MvPolynomial (SIdx m) K) :=
  (MvPolynomial.C (algebraMap A K π)⁻¹ : MvPolynomial (SIdx m) K) • .of fun r j ↦
    MvPolynomial.X (.inr (⟨q ^ (i : ℕ), hq.trans (le_self_pow (by omega) i.ne_zero)⟩, r, j))

variable (A) in
/-- The tuple `X + Σ_{k ≥ 2, k ≠ qⁱ} S_k X^{(k)}` over `A[S]`. -/
def sharpBase (q m : ℕ) (r : Fin m) : MvPowerSeries (Fin m) (MvPolynomial (SIdx m) A) := fun n ↦
  coeff n (X r) + ∑ j, if h : n = Finsupp.single j (n j) ∧ 2 ≤ n j ∧ q ^ Nat.log q (n j) ≠ n j then
    MvPolynomial.X (.inr (⟨n j, h.2.1⟩, r, j)) else 0

variable (A) in
/-- The coefficients of `sharpBase`. -/
theorem coeff_sharpBase (q : ℕ) {m : ℕ} (r : Fin m) (n : Fin m →₀ ℕ) :
    coeff n (sharpBase A q m r) = coeff n (X r) +
      ∑ j, if h : n = Finsupp.single j (n j) ∧ 2 ≤ n j ∧ q ^ Nat.log q (n j) ≠ n j then
        MvPolynomial.X (.inr (⟨n j, h.2.1⟩, r, j)) else 0 := rfl

/-- `f^#` is the tuple `f_g` for `g = sharpBase`. -/
theorem logSharp_eq : logSharp A K π hq m =
    functionalEquationSeries (MvPolynomial.expand q).toRingHom q hq (sharpType K π hq m)
      (sharpBase A q m) := rfl

/-- `f^#(X) ≡ X` modulo degree `2`. -/
theorem modEqDegree_two_logSharp (j : Fin m) : ModEqDegree 2 (logSharp A K π hq m j) (X j) := by
  classical
  intro n hn
  rcases eq_or_ne n 0 with rfl | h0
  · rw [coeff_zero_eq_constantCoeff_apply, logSharp_eq, constantCoeff_functionalEquationSeries,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
  have hle (l : Fin m) : n l ≤ n.degree := Finsupp.le_degree l n
  rw [logSharp_eq, coeff_functionalEquationSeries hq _ _ h0, Finset.sum_eq_zero, add_zero]
  · have : coeff n (sharpBase A q m j) = coeff n (X j) := by
      refine add_eq_left.2 (Finset.sum_eq_zero fun l _ ↦ dif_neg fun h ↦ ?_)
      have := hle l
      omega
    rw [this, coeff_X, coeff_X, apply_ite (algebraMap _ _), map_one, map_zero]
  · intro i hi
    refine absurd (Finsupp.ext fun l ↦ ?_) h0
    exact Nat.eq_zero_of_dvd_of_lt ((Finset.mem_filter.1 hi).2 l)
      (((hle l).trans_lt hn).trans_le (hq.trans (le_self_pow (by omega) i.succ_ne_zero)))

/-- `f^S(X) ≡ X` modulo degree `2`. -/
theorem modEqDegree_two_logS (j : Fin m) : ModEqDegree 2 (logS K m j) (X j) := by
  classical
  intro n hn
  rw [coeff_X]
  exact dif_neg fun h ↦ by omega

/-- `f^{S#}(X) ≡ X` modulo degree `2`. -/
theorem modEqDegree_two_logSSharp (j : Fin m) :
    ModEqDegree 2 (logSSharp A K π hq m j) (X j) := by
  have h := modEqDegree_subst (modEqDegree_two_logS K m)
    (constantCoeff_of_modEqDegree (modEqDegree_two_logS K m))
    (fun j ↦ constantCoeff_X j) (logSharp A K π hq m j)
  rw [subst_self, id] at h
  exact modEqDegree_trans h (modEqDegree_two_logSharp K π hq m j)

variable (A) in
/-- `f^S` has its coefficients in `A[S]`. -/
theorem exists_map_eq_logS : ∃ G : Fin m → MvPowerSeries (Fin m) (MvPolynomial (SIdx m) A),
    ∀ j, MvPowerSeries.map (algebraMap _ _) (G j) = logS K m j := by
  have h (j : Fin m) (n : Fin m →₀ ℕ) : coeff n (logS K m j) ∈
      (algebraMap (MvPolynomial (SIdx m) A) (MvPolynomial (SIdx m) K)).range := by
    change logS K m j n ∈ _
    rw [logS]
    split_ifs
    exacts [⟨MvPolynomial.X _, MvPolynomial.map_X _ _⟩, one_mem _, zero_mem _]
  exact ⟨fun j n ↦ (h j n).choose, fun j ↦ MvPowerSeries.ext fun n ↦ (h j n).choose_spec⟩

end ComplementaryLemmas.FunctionalEquation
