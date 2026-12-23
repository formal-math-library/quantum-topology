/-
The specialisation of rational functions in two variables at the value one of the second.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Basic
import Canon.Lemmas.DAHA.TypeA.StableSeries
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Specialisation at `v = 1`

A rational function in `r`, `v` that has a denominator not divisible by `v - 1` has a value at
`v = 1`.  Every finite family of rational functions that are not all zero has a multiple with
values at `v = 1` that are not all zero, and the Demazure–Lusztig operators and the shift send
Laurent polynomials with such coefficients to others, the values going over by the operators of
`v = 1`.

## Main definitions

* `DAHA.TypeA.HasValueAtOne`: the value at `v = 1`.
* `DAHA.TypeA.SpecializesAtOne`: the same for operators on Laurent polynomials.

## Main results

* `DAHA.TypeA.exists_scale_hasValueAtOne`: the multiple with values not all zero.
* `DAHA.TypeA.specializesAtOne_heckeUnit`, `DAHA.TypeA.specializesAtOne_shiftUnit`: the operators.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

/-- The substitution `v ↦ 1` in polynomials in `r`, `v`. -/
def substOne : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
  eval₂Hom C ![X 0, 1]

/-- A polynomial differs from its substitution by a multiple of `v - 1`. -/
theorem sub_one_dvd_sub_substOne (p : MvPolynomial (Fin 2) ℚ) :
    (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∣ p - substOne p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [substOne]
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul, show f * X i - substOne f * substOne (X i) =
      (f - substOne f) * X i + substOne f * (X i - substOne (X i)) by ring]
    refine dvd_add (Dvd.dvd.mul_right hf _) (Dvd.dvd.mul_left ?_ _)
    fin_cases i <;> simp [substOne]

variable {K : Type*} [Field K] [_root_.Algebra (MvPolynomial (Fin 2) ℚ) K]

/-- The rational function `x` has the value `y` at `v = 1`. -/
def HasValueAtOne (x y : K) : Prop :=
  ∃ p s : MvPolynomial (Fin 2) ℚ, substOne s ≠ 0 ∧
    x * algebraMap _ K s = algebraMap _ K p ∧
      y * algebraMap _ K (substOne s) = algebraMap _ K (substOne p)

/-- A polynomial has the substitution as its value. -/
theorem hasValueAtOne_algebraMap (p : MvPolynomial (Fin 2) ℚ) :
    HasValueAtOne (algebraMap _ K p) (algebraMap _ K (substOne p)) :=
  ⟨p, 1, by simp, by simp, by simp⟩

/-- The value of zero. -/
theorem hasValueAtOne_zero : HasValueAtOne (0 : K) 0 :=
  ⟨0, 1, by simp, by simp, by simp⟩

/-- The value of one. -/
theorem hasValueAtOne_one : HasValueAtOne (1 : K) 1 :=
  ⟨1, 1, by simp, by simp, by simp⟩

/-- Values add. -/
theorem HasValueAtOne.add {x y x' y' : K} (h : HasValueAtOne x y) (h' : HasValueAtOne x' y') :
    HasValueAtOne (x + x') (y + y') := by
  obtain ⟨p, s, hs, hx, hy⟩ := h
  obtain ⟨p', s', hs', hx', hy'⟩ := h'
  refine ⟨p * s' + p' * s, s * s', by rw [map_mul]; exact mul_ne_zero hs hs', ?_, ?_⟩ <;>
    simp only [map_add, map_mul]
  · linear_combination (algebraMap _ K s') * hx + (algebraMap _ K s) * hx'
  · linear_combination (algebraMap _ K (substOne s')) * hy + (algebraMap _ K (substOne s)) * hy'

/-- Values multiply. -/
theorem HasValueAtOne.mul {x y x' y' : K} (h : HasValueAtOne x y) (h' : HasValueAtOne x' y') :
    HasValueAtOne (x * x') (y * y') := by
  obtain ⟨p, s, hs, hx, hy⟩ := h
  obtain ⟨p', s', hs', hx', hy'⟩ := h'
  refine ⟨p * p', s * s', by rw [map_mul]; exact mul_ne_zero hs hs', ?_, ?_⟩ <;>
    simp only [map_mul]
  · rw [mul_mul_mul_comm, hx, hx']
  · rw [mul_mul_mul_comm, hy, hy']

/-- The value of a negative. -/
theorem HasValueAtOne.neg {x y : K} (h : HasValueAtOne x y) : HasValueAtOne (-x) (-y) := by
  obtain ⟨p, s, hs, hx, hy⟩ := h
  exact ⟨-p, s, hs, by rw [neg_mul, hx, map_neg], by rw [neg_mul, hy, map_neg, map_neg]⟩

variable [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]

/-- A rational function has at most one value. -/
theorem HasValueAtOne.unique {x y y' : K} (h : HasValueAtOne x y) (h' : HasValueAtOne x y') :
    y = y' := by
  obtain ⟨p, s, hs, hx, hy⟩ := h
  obtain ⟨p', s', hs', hx', hy'⟩ := h'
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
  have hps : p * s' = p' * s := hinj (by rw [map_mul, map_mul, ← hx, ← hx']; ring)
  have h1 : algebraMap _ K (substOne s) * algebraMap _ K (substOne s') ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ hinj).2 hs) ((map_ne_zero_iff _ hinj).2 hs')
  refine mul_right_cancel₀ h1 ?_
  have h2 := congrArg (fun f => algebraMap _ K (substOne f)) hps
  simp only [map_mul] at h2
  linear_combination (algebraMap _ K (substOne s')) * hy -
    (algebraMap _ K (substOne s)) * hy' + h2

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- The powers of a unit given by a polynomial in `r` are their own values. -/
theorem hasValueAtOne_zpow {u : Kˣ} (p : MvPolynomial (Fin 2) ℚ)
    (hu : (u : K) = algebraMap _ K p) (hp : substOne p = p) (m : ℤ) :
    HasValueAtOne ((u ^ m : Kˣ) : K) ((u ^ m : Kˣ) : K) := by
  have hp0 : p ≠ 0 := fun h => u.ne_zero (by rw [hu, h, map_zero])
  have h0 : ∀ i : ℕ, substOne (p ^ i) = p ^ i := fun i => by rw [map_pow, hp]
  rcases m with i | i
  · refine ⟨p ^ i, 1, by simp, ?_, ?_⟩ <;> simp [h0, hu]
  · refine ⟨1, p ^ (i + 1), by rw [h0]; exact pow_ne_zero _ hp0, ?_, ?_⟩ <;>
      simp [h0, hu, inv_mul_cancel₀ (pow_ne_zero (i + 1) ((hu ▸ u.ne_zero :
        algebraMap _ K p ≠ 0)))]

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- The variable `v` and its inverse have the value `1`. -/
theorem hasValueAtOne_variable {v : Kˣ}
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1)) :
    HasValueAtOne (v : K) 1 ∧ HasValueAtOne (↑v⁻¹ : K) 1 := by
  refine ⟨⟨X 1, 1, by simp, by simp [hv], by simp [substOne]⟩,
    ⟨1, X 1, by simp [substOne], ?_, by simp [substOne]⟩⟩
  rw [← hv, Units.inv_mul, map_one]

/-- **A finite family, not all zero, has a multiple with values at `v = 1` not all zero.** -/
theorem exists_scale_hasValueAtOne {ι : Type*} (s : Finset ι) (x : ι → K)
    (hx : ∃ i ∈ s, x i ≠ 0) :
    ∃ (c : K) (y : ι → K), (∀ i ∈ s, HasValueAtOne (c * x i) (y i)) ∧ ∃ i ∈ s, y i ≠ 0 := by
  classical
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) s x
  obtain ⟨i₀, hi₀, hx₀⟩ := hx
  have key : ∀ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 → ∀ c : K,
      (∀ i ∈ s, ∃ p : MvPolynomial (Fin 2) ℚ, c * x i = algebraMap _ K p) →
      c * x i₀ = algebraMap _ K P →
      ∃ (c : K) (y : ι → K), (∀ i ∈ s, HasValueAtOne (c * x i) (y i)) ∧ ∃ i ∈ s, y i ≠ 0 := by
    intro P
    induction P using (wellFounded_dvdNotUnit (α := MvPolynomial (Fin 2) ℚ)).induction with
    | _ P ih =>
      intro hP c hc hcP
      choose! p hp using hc
      by_cases h : ∀ i ∈ s, substOne (p i) = 0
      · have hd : ∀ i ∈ s, (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∣ p i := fun i hi => by
          simpa [h i hi] using sub_one_dvd_sub_substOne (p i)
        choose! p' hp' using hd
        have hP' : P = p i₀ := hinj (hcP.symm.trans (hp i₀ hi₀))
        have hu : ¬ IsUnit (X 1 - 1 : MvPolynomial (Fin 2) ℚ) := fun hu => by
          have := hu.map substOne
          simp [substOne] at this
        have hne : algebraMap _ K (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
          (map_ne_zero_iff _ hinj).2 fun h0 => by
            have := congrArg (eval fun _ => (0 : ℚ)) h0
            simp at this
        have hp0 : p' i₀ ≠ 0 := fun h0 => hP (by rw [hP', hp' i₀ hi₀, h0, mul_zero])
        have hdiv : ∀ i ∈ s, c / algebraMap _ K (X 1 - 1 : MvPolynomial (Fin 2) ℚ) * x i =
            algebraMap _ K (p' i) := fun i hi => by
          rw [div_mul_eq_mul_div, hp i hi, hp' i hi, map_mul, mul_div_cancel_left₀ _ hne]
        exact ih (p' i₀) ⟨hp0, _, hu, by rw [hP', hp' i₀ hi₀, mul_comm]⟩ hp0 _
          (fun i hi => ⟨p' i, hdiv i hi⟩) (hdiv i₀ hi₀)
      · push Not at h
        obtain ⟨i, hi, hne⟩ := h
        exact ⟨c, fun i => algebraMap _ K (substOne (p i)),
          fun i hi => hp i hi ▸ hasValueAtOne_algebraMap _, i, hi, (map_ne_zero_iff _ hinj).2 hne⟩
  have hb' : ∀ i ∈ s, ∃ p : MvPolynomial (Fin 2) ℚ,
      algebraMap _ K (b : MvPolynomial (Fin 2) ℚ) * x i =
      algebraMap _ K p := fun i hi => by
    obtain ⟨p, hp⟩ := hb i hi
    exact ⟨p, by rw [hp, Algebra.smul_def]⟩
  obtain ⟨P, hP⟩ := hb' i₀ hi₀
  refine key P (fun h0 => hx₀ ?_) _ hb' hP
  rw [h0, map_zero, mul_eq_zero] at hP
  exact hP.resolve_left ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero b.2))

/-! ### Laurent polynomials and operators -/

variable {n : ℕ} {q v : Kˣ}

/-- Coefficientwise values. -/
def LaurentValueAtOne (f g : Laurent K n) : Prop :=
  ∀ a, HasValueAtOne (f.coeff a) (g.coeff a)

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- Zero keeps its value. -/
theorem laurentValueAtOne_zero : LaurentValueAtOne (0 : Laurent K n) 0 :=
  fun _ => hasValueAtOne_zero

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- A monomial keeps its value. -/
theorem laurentValueAtOne_mon (a : Exponent n) :
    LaurentValueAtOne (mon a : Laurent K n) (mon a) := fun b => by
  classical
  simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  exacts [hasValueAtOne_one, hasValueAtOne_zero]

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- Values of sums. -/
theorem LaurentValueAtOne.add {f g f' g' : Laurent K n} (h : LaurentValueAtOne f g)
    (h' : LaurentValueAtOne f' g') : LaurentValueAtOne (f + f') (g + g') :=
  fun a => (h a).add (h' a)

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- Values of negatives. -/
theorem LaurentValueAtOne.neg {f g : Laurent K n} (h : LaurentValueAtOne f g) :
    LaurentValueAtOne (-f) (-g) :=
  fun a => (h a).neg

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- Values of multiples. -/
theorem LaurentValueAtOne.smul {c d : K} {f g : Laurent K n} (hc : HasValueAtOne c d)
    (h : LaurentValueAtOne f g) : LaurentValueAtOne (c • f) (d • g) :=
  fun a => hc.mul (h a)

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- Values of finite sums. -/
theorem LaurentValueAtOne.sum {ι : Type*} {s : Finset ι} {f g : ι → Laurent K n}
    (h : ∀ i ∈ s, LaurentValueAtOne (f i) (g i)) :
    LaurentValueAtOne (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => exact laurentValueAtOne_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The operator `L` specialises to `L'`. -/
def SpecializesAtOne (L L' : Laurent K n →ₗ[K] Laurent K n) : Prop :=
  ∀ f g, LaurentValueAtOne f g → LaurentValueAtOne (L f) (L' g)

omit [_root_.Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- A Laurent polynomial is the sum of its monomials over any set containing them. -/
theorem sum_coeff_smul_mon (F : Laurent K n) {s : Finset (Exponent n)}
    (hs : F.coeff.support ⊆ s) : ∑ a ∈ s, F.coeff a • mon a = F := by
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
  rw [Finsupp.sum_of_support_subset _ hs _ (fun a _ => by simp)]
  exact Finset.sum_congr rfl fun a _ => by simp [mon, AddMonoidAlgebra.smul_single]

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- It is enough to look at monomials. -/
theorem specializesAtOne_of_mon {L L' : Laurent K n →ₗ[K] Laurent K n}
    (h : ∀ a, LaurentValueAtOne (L (mon a)) (L' (mon a))) : SpecializesAtOne L L' := by
  classical
  intro f g hfg
  have := LaurentValueAtOne.sum (s := f.coeff.support ∪ g.coeff.support)
    fun a _ => (h a).smul (hfg a)
  simp only [← map_smul, ← map_sum] at this
  rwa [sum_coeff_smul_mon f Finset.subset_union_left,
    sum_coeff_smul_mon g Finset.subset_union_right] at this

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- Composites specialise to composites. -/
theorem SpecializesAtOne.mul {L L' M M' : Module.End K (Laurent K n)}
    (hL : SpecializesAtOne L L') (hM : SpecializesAtOne M M') :
    SpecializesAtOne (L * M) (L' * M') :=
  fun f g h => hL _ _ (hM f g h)

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- The product of Laurent polynomials specialises to the product. -/
theorem LaurentValueAtOne.mul {f g f' g' : Laurent K n} (h : LaurentValueAtOne f g)
    (h' : LaurentValueAtOne f' g') : LaurentValueAtOne (f * f') (g * g') := by
  have hmon : ∀ (a : Exponent n), LaurentValueAtOne (f * mon a) (g * mon a) := fun a => by
    refine specializesAtOne_of_mon (L := LinearMap.mulRight K (mon a))
      (L' := LinearMap.mulRight K (mon a)) (fun b => ?_) f g h
    simp only [LinearMap.mulRight_apply, mon_mul]
    exact laurentValueAtOne_mon _
  classical
  have := LaurentValueAtOne.sum (s := f'.coeff.support ∪ g'.coeff.support)
    fun a _ => (hmon a).smul (h' a)
  simp only [← mul_smul_comm, ← Finset.mul_sum] at this
  rwa [sum_coeff_smul_mon f' Finset.subset_union_left,
    sum_coeff_smul_mon g' Finset.subset_union_right] at this

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- `T` and `T⁻¹` at `v` specialise to those at `1`. -/
theorem specializesAtOne_heckeUnit (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
    (i : ℕ) :
    SpecializesAtOne (heckeUnit (n := n) v i).val (heckeUnit (n := n) 1 i).val ∧
      SpecializesAtOne ((heckeUnit (n := n) v i)⁻¹).val ((heckeUnit (n := n) 1 i)⁻¹).val := by
  by_cases hi : i < n
  swap
  · simp only [heckeUnit, dif_neg hi, inv_one, Units.val_one]
    exact ⟨fun f g h => h, fun f g h => h⟩
  obtain ⟨hv1, hv2⟩ := hasValueAtOne_variable hv
  have hc : HasValueAtOne ((v : K) - ↑v⁻¹) (((1 : Kˣ) : K) - ↑(1 : Kˣ)⁻¹) := by
    simpa [sub_eq_add_neg] using hv1.add hv2.neg
  have hgeom : ∀ (α a : Exponent n) (d : ℤ),
      LaurentValueAtOne (mon a * geomQuotient α d : Laurent K n) (mon a * geomQuotient α d) := by
    intro α a d
    rcases d with d | d
    · simp only [geomQuotient, Finset.mul_sum, mon_mul]
      exact LaurentValueAtOne.sum fun k _ => laurentValueAtOne_mon _
    · simp only [geomQuotient, mul_neg, Finset.mul_sum, mon_mul]
      exact (LaurentValueAtOne.sum fun k _ => laurentValueAtOne_mon _).neg
  have hT : SpecializesAtOne (demazureLusztig v (⟨i, hi⟩ : Fin n))
      (demazureLusztig (1 : Kˣ) (⟨i, hi⟩ : Fin n)) := specializesAtOne_of_mon fun a => by
    have hD : dividedDifference (⟨i, hi⟩ : Fin n) (mon a : Laurent K n) =
        mon a * geomQuotient (root ⟨i, hi⟩)
          (a (⟨i, hi⟩ : Fin n).succ - a (⟨i, hi⟩ : Fin n).castSucc) := by
      have h : (mon a : Laurent K n) = AddMonoidAlgebra.basis (Exponent n) K a := by
        simp [mon, AddMonoidAlgebra.basis_apply]
      conv_lhs => rw [dividedDifference, h, Module.Basis.constr_basis]
    simp only [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply, simpleSwap_mon, hD]
    exact ((laurentValueAtOne_mon _).smul (by simpa using hv1)).add ((hgeom _ _ _).smul hc)
  refine ⟨fun f g h => ?_, fun f g h => ?_⟩
  · rw [heckeUnit_apply v hi, heckeUnit_apply 1 hi]
    exact hT f g h
  · rw [heckeUnit_inv_apply v hi, heckeUnit_inv_apply 1 hi,
      sub_eq_add_neg (demazureLusztig v (⟨i, hi⟩ : Fin n) f),
      sub_eq_add_neg (demazureLusztig (1 : Kˣ) (⟨i, hi⟩ : Fin n) g)]
    exact (hT f g h).add ((h.smul hc).neg)

omit [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] in
/-- The shift specialises to itself. -/
theorem specializesAtOne_shiftUnit {e : Kˣ}
    (hq : ∀ m : ℤ, HasValueAtOne ((q ^ m : Kˣ) : K) (q ^ m : Kˣ))
    (he : ∀ m : ℤ, HasValueAtOne ((e ^ m : Kˣ) : K) (e ^ m : Kˣ)) :
    SpecializesAtOne (shiftUnit (n := n) q e).val (shiftUnit q e).val ∧
      SpecializesAtOne ((shiftUnit (n := n) q e)⁻¹).val ((shiftUnit q e)⁻¹).val := by
  have hs : ∀ a : Exponent n, HasValueAtOne (shiftScalar q e a : K) (shiftScalar q e a : K) ∧
      HasValueAtOne (↑(shiftScalar q e a)⁻¹ : K) (↑(shiftScalar q e a)⁻¹ : K) := fun a => by
    refine ⟨?_, ?_⟩
    · rw [shiftScalar, Units.val_mul]
      exact (he _).mul (hq _)
    · rw [shiftScalar, mul_inv_rev, ← zpow_neg, ← zpow_neg, Units.val_mul]
      exact (hq _).mul (he _)
  refine ⟨specializesAtOne_of_mon fun a => ?_, specializesAtOne_of_mon fun a => ?_⟩
  · rw [shiftUnit_apply, shift_mon]
    exact (laurentValueAtOne_mon _).smul (hs a).1
  · show LaurentValueAtOne ((scaledShift q e).symm (mon a)) ((scaledShift q e).symm (mon a))
    rw [show (scaledShift q e).symm (mon a : Laurent K n) =
      (↑(shiftScalar q e ((rotate n).symm a))⁻¹ : K) • mon ((rotate n).symm a) by
        simp [scaledShift_symm_single, shiftInvHom, mon, AddMonoidAlgebra.smul_single]]
    exact (laurentValueAtOne_mon _).smul (hs _).2

end DAHA.TypeA
