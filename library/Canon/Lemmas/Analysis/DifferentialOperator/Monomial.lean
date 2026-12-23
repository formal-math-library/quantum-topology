/-
Monomials in the coordinates, their partial derivatives, and Hadamard's lemma in coordinates.
-/
import Canon.Lemmas.Analysis.DifferentialOperator.PartialDeriv
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Monomials in the coordinates

`DifferentialOperator.coordMonomial γ x` is `∏ i, x i ^ γ i`.  Its partial derivatives of at least
its own degree are constant, the centred monomial of degree `k` times a smooth map vanishes at the
centre to order `k`, and a smooth map is its value at the centre plus the coordinates times smooth
maps.

## Main results

* `DifferentialOperator.multiPartial_coordMonomial_smul`: derivatives of at least the degree.
* `DifferentialOperator.partialList_coordMonomial_smul_self`: the order of vanishing.
* `DifferentialOperator.exists_coord_decomposition`: Hadamard's lemma.
* `DifferentialOperator.partialList_linear_pow_smul`: derivatives of the power of a linear form.
-/

open Set Filter EllipticTorus
open scoped ContDiff Topology Nat

noncomputable section

namespace DifferentialOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [DecidableEq ι] in
/-- The monomial `∏ i, x i ^ γ i`. -/
def coordMonomial (γ : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, x i ^ γ i

omit [DecidableEq ι] in
/-- The monomial of degree zero is one. -/
@[simp]
theorem coordMonomial_zero (x : ι → ℝ) : coordMonomial 0 x = 1 := by simp [coordMonomial]

omit [DecidableEq ι] in
/-- Monomials multiply by adding their exponents. -/
theorem coordMonomial_add (γ δ : ι → ℕ) (x : ι → ℝ) :
    coordMonomial (γ + δ) x = coordMonomial γ x * coordMonomial δ x := by
  simp [coordMonomial, pow_add, Finset.prod_mul_distrib]

/-- The monomial of a unit multi-index is the coordinate. -/
theorem coordMonomial_single (i : ι) (x : ι → ℝ) : coordMonomial (Pi.single i 1) x = x i := by
  rw [coordMonomial, Finset.prod_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

omit [DecidableEq ι] in
/-- A centred monomial vanishes at its centre unless its degree is zero. -/
theorem coordMonomial_zero_apply {γ : ι → ℕ} (h : γ ≠ 0) : coordMonomial γ (0 : ι → ℝ) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

omit [DecidableEq ι] in
/-- A centred monomial is smooth. -/
theorem contDiff_coordMonomial_sub (γ : ι → ℕ) (c : ι → ℝ) :
    ContDiff ℝ ∞ fun x => coordMonomial γ (x - c) :=
  contDiff_prod fun i _ => ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow _

/-- The partial derivative of a centred monomial. -/
theorem fderiv_coordMonomial_sub (γ : ι → ℕ) (c x : ι → ℝ) (i : ι) :
    fderiv ℝ (fun y => coordMonomial γ (y - c)) x (coordVector i) =
      (γ i : ℝ) * coordMonomial (γ - Pi.single i 1) (x - c) := by
  have h : ∀ j, HasFDerivAt (fun y : ι → ℝ => (y - c) j ^ γ j)
      ((γ j • (x - c) j ^ (γ j - 1)) • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) x :=
    fun j => ((hasFDerivAt_apply j x).sub_const (c j)).pow _
  rw [show (fun y => coordMonomial γ (y - c)) = fun y => ∏ j, (y - c) j ^ γ j from rfl,
    (HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => h j).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [coordVector, hj]) (by simp)]
  have hγ : coordMonomial (γ - Pi.single i 1) (x - c) =
      (x - c) i ^ (γ i - 1) * ∏ j ∈ Finset.univ.erase i, (x - c) j ^ γ j := by
    rw [coordMonomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  rw [hγ]
  simp [coordVector]
  ring

/-- The partial derivative of a centred monomial times a map. -/
theorem fderiv_coordMonomial_smul (γ : ι → ℕ) (c : ι → ℝ) {g : (ι → ℝ) → F} {x : ι → ℝ}
    (hg : DifferentiableAt ℝ g x) (i : ι) :
    fderiv ℝ (fun y => coordMonomial γ (y - c) • g y) x (coordVector i) =
      coordMonomial γ (x - c) • fderiv ℝ g x (coordVector i) +
        coordMonomial (γ - Pi.single i 1) (x - c) • ((γ i : ℝ) • g x) := by
  rw [fderiv_fun_smul ((contDiff_coordMonomial_sub γ c).differentiable (by simp) x) hg]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [fderiv_coordMonomial_sub, smul_smul, mul_comm (γ i : ℝ)]

/-- The product of the factorials of a multi-index. -/
def indexFactorial (γ : ι → ℕ) : ℕ := ∏ i, (γ i)!

omit [DecidableEq ι] in
/-- The product of the factorials of a multi-index is not zero. -/
theorem indexFactorial_ne_zero (γ : ι → ℕ) : indexFactorial γ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _

/-- The factorial of a multi-index, one unit higher. -/
theorem indexFactorial_add_single (γ : ι → ℕ) (i : ι) :
    indexFactorial (γ + Pi.single i 1) = (γ i + 1) * indexFactorial γ := by
  rw [indexFactorial, indexFactorial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (γ j)!) (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · simp [Nat.factorial_succ]
  · exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

/-- The degree of a multi-index, one unit higher. -/
theorem sum_add_single (γ : ι → ℕ) (i : ι) :
    ∑ j, (γ + Pi.single i 1 : ι → ℕ) j = ∑ j, γ j + 1 := by
  simp [Finset.sum_add_distrib]

omit [Fintype ι] in
/-- A multi-index with a positive entry is another one plus a unit. -/
theorem exists_eq_add_single {γ : ι → ℕ} {i : ι} (h : γ i ≠ 0) :
    ∃ δ, γ = δ + Pi.single i 1 ∧ γ - Pi.single i 1 = δ := by
  refine ⟨γ - Pi.single i 1, funext fun j => ?_, rfl⟩
  rcases eq_or_ne j i with rfl | hj
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
  · simp [hj]

/-- A derivative of at least the degree of a monomial is constant: it is the factorial for the
exponent itself and zero for every other multi-index. -/
theorem multiPartial_coordMonomial_smul (β : ι → ℕ) :
    ∀ (γ : ι → ℕ) (c : ι → ℝ) (v : F), ∑ i, γ i ≤ ∑ i, β i → ∀ x,
      multiPartial β (fun y => coordMonomial γ (y - c) • v) x =
        if β = γ then (indexFactorial γ : ℝ) • v else 0 := by
  induction β using multiIndex_induction with
  | zero =>
    intro γ c v h x
    have : γ = 0 := funext fun i => by
      simpa using (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
    subst this
    simp [indexFactorial]
  | add_single β i ih =>
    intro γ c v h x
    rw [sum_add_single] at h
    rw [multiPartial_add_single isOpen_univ β i (f := fun y => coordMonomial γ (y - c) • v)
      ((contDiff_coordMonomial_sub γ c).smul contDiff_const).contDiffOn (mem_univ x)]
    simp only [fderiv_coordMonomial_smul γ c (differentiableAt_const v), fderiv_fun_const,
      Pi.zero_apply, zero_apply, smul_zero, zero_add]
    rcases eq_or_ne (γ i) 0 with hi | hi
    · have hne : β + Pi.single i 1 ≠ γ := fun e => by simpa [hi] using congrFun e i
      rw [if_neg hne]
      simpa [hi] using congrFun
        (show multiPartial β (fun _ : ι → ℝ => (0 : F)) = fun _ => 0 from funext fun y => by
          simpa using multiPartial_const_smul isOpen_univ β (0 : ℝ)
            (f := fun _ : ι → ℝ => (0 : F)) contDiffOn_const (mem_univ y)) x
    · obtain ⟨δ, hδ, hδ'⟩ := exists_eq_add_single hi
      rw [hδ']
      rw [hδ, sum_add_single] at h
      rw [ih δ c _ (by omega) x]
      simp only [hδ, add_left_inj]
      split_ifs with e
      · rw [indexFactorial_add_single, smul_smul]
        simp [mul_comm]
      · rfl

/-- A centred monomial times a smooth map vanishes at the centre to the degree of the monomial. -/
theorem partialList_coordMonomial_smul_self (c : ι → ℝ) (L : List ι) :
    ∀ (γ : ι → ℕ) (g : (ι → ℝ) → F), ContDiff ℝ ∞ g → L.length < ∑ i, γ i →
      partialList L (fun y => coordMonomial γ (y - c) • g y) c = 0 := by
  induction L using List.reverseRec with
  | nil =>
    intro γ g _ h
    have : γ ≠ 0 := fun e => by simp [e] at h
    show coordMonomial γ (c - c) • g c = 0
    rw [sub_self, coordMonomial_zero_apply this, zero_smul]
  | append_singleton L i ih =>
    intro γ g hg h
    have hg' : ContDiff ℝ ∞ fun x => fderiv ℝ g x (coordVector i) :=
      (hg.fderiv_right (by simp)).clm_apply contDiff_const
    rw [partialList_concat]
    simp only [fderiv_coordMonomial_smul γ c (hg.differentiable (by simp) _)]
    simp only [List.length_append, List.length_singleton] at h
    refine (partialList_fun_add isOpen_univ L
      ((contDiff_coordMonomial_sub γ c).smul hg').contDiffOn
      ((contDiff_coordMonomial_sub _ c).smul (hg.const_smul (γ i : ℝ))).contDiffOn
      (mem_univ c)).trans ?_
    show partialList L (fun y => coordMonomial γ (y - c) • fderiv ℝ g y (coordVector i)) c +
      partialList L (fun y => coordMonomial (γ - Pi.single i 1) (y - c) • (γ i : ℝ) • g y) c = 0
    rw [ih γ _ hg' (by omega), zero_add]
    rcases eq_or_ne (γ i) 0 with hi | hi
    · simp only [hi, Nat.cast_zero, zero_smul, smul_zero]
      simpa using partialList_clm_comp isOpen_univ L (0 : F →L[ℝ] F)
        (f := fun _ : ι → ℝ => (0 : F)) contDiffOn_const (mem_univ c)
    · obtain ⟨δ, hδ, hδ'⟩ := exists_eq_add_single hi
      rw [hδ']
      rw [hδ, sum_add_single] at h
      exact ih δ _ (hg.const_smul _) (by omega)

/-- The same for the derivative of a multi-index. -/
theorem multiPartial_coordMonomial_smul_self (c : ι → ℝ) {α γ : ι → ℕ}
    (h : ∑ i, α i < ∑ i, γ i) {g : (ι → ℝ) → F} (hg : ContDiff ℝ ∞ g) :
    multiPartial α (fun y => coordMonomial γ (y - c) • g y) c = 0 :=
  partialList_coordMonomial_smul_self c _ γ g hg (by rwa [length_indexList, degree])

omit [DecidableEq ι] in
/-- Hadamard's lemma in coordinates: a smooth map is its value at a point plus the coordinates
times smooth maps. -/
theorem exists_coord_decomposition [CompleteSpace F] {g : (ι → ℝ) → F} (hg : ContDiff ℝ ∞ g)
    (c : ι → ℝ) : ∃ h : ι → (ι → ℝ) → F, (∀ i, ContDiff ℝ ∞ (h i)) ∧
      ∀ x, g x = g c + ∑ i, (x i - c i) • h i x := by
  classical
  have hf : ContDiff ℝ ∞ fun w => g (w + c) := hg.comp (contDiff_id.add contDiff_const)
  refine ⟨fun i x => Hadamard.meanFDeriv (fun w => g (w + c)) (x - c) (coordVector i), fun i =>
    ((Hadamard.contDiff_meanFDeriv hf).comp (contDiff_id.sub contDiff_const)).clm_apply
      contDiff_const, fun x => ?_⟩
  have h : Hadamard.meanFDeriv (fun w => g (w + c)) (x - c) (x - c) = g x - g c := by
    simpa using Hadamard.meanFDeriv_apply hf (x - c)
  have key : (∑ i, (x i - c i) • coordVector i : ι → ℝ) = x - c := by
    conv_rhs => rw [← Finset.univ_sum_single (x - c)]
    exact Finset.sum_congr rfl fun i _ => by rw [coordVector, ← Pi.single_smul']; simp
  have h' : ∑ i, (x i - c i) • Hadamard.meanFDeriv (fun w => g (w + c)) (x - c) (coordVector i) =
      g x - g c := by
    rw [← h]
    conv_rhs => arg 2; rw [← key]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  rw [h', add_sub_cancel]

/-- The derivatives of the power of a centred linear form. -/
theorem partialList_linear_pow_smul (ℓ : (ι → ℝ) →L[ℝ] ℝ) (c : ι → ℝ) (L : List ι) :
    ∀ (k : ℕ) (v : F) (x : ι → ℝ), partialList L (fun y => ℓ (y - c) ^ k • v) x =
      ((k.descFactorial L.length : ℝ) * (L.map fun i => ℓ (coordVector i)).prod *
        ℓ (x - c) ^ (k - L.length)) • v := by
  induction L using List.reverseRec with
  | nil => intro k v x; simp [partialList]
  | append_singleton L i ih =>
    intro k v x
    have hd : ∀ y, fderiv ℝ (fun z => ℓ (z - c) ^ k • v) y (coordVector i) =
        ℓ (y - c) ^ (k - 1) • (((k : ℝ) * ℓ (coordVector i)) • v) := fun y => by
      have h : HasFDerivAt (fun z => ℓ (z - c)) ℓ y :=
        ℓ.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const c)
      rw [((h.pow k).smul_const v).fderiv]
      simp [smul_smul]
      ring_nf
    rw [partialList_concat, funext hd, ih, smul_smul]
    simp only [List.length_append, List.length_singleton, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil]
    congr 1
    rcases k with _ | k
    · simp
    · simp only [Nat.succ_descFactorial_succ, Nat.add_sub_cancel, Nat.add_sub_add_right,
        Nat.cast_mul]
      push_cast
      ring

end DifferentialOperator
