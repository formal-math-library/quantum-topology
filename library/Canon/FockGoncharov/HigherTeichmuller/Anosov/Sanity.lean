/-
Tests for word lengths, singular values and Anosov representations.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov
import Canon.FockGoncharov.HigherTeichmuller.Hitchin.Sanity
import Canon.Lemmas.FurtherTheory.HitchinComponent
import Canon.Lemmas.FurtherTheory.HitchinSurface
import Canon.Lemmas.FockGoncharov.SingularValueDiagonal
import Canon.Lemmas.FurtherNotions.Anosov.BorelAnosov
import Canon.Lemmas.FurtherNotions.Anosov.HyperconvexCurve
import Canon.Lemmas.FurtherNotions.Anosov.HyperconvexPositive
import Canon.Lemmas.FurtherNotions.Anosov.TrivialLine
import Canon.Lemmas.FurtherNotions.FlowSpace.Equivalence
import Canon.Lemmas.FurtherNotions.FlowSpace.Nonempty
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for Borel-Anosov representations
-/

namespace FockGoncharov.AnosovSanity

open scoped MatrixGroups LinearAlgebra.Projectivization
open Matrix

universe u v

variable {Γ : Type*} [Group Γ]

theorem wordLength_le (S : Set Γ) {γ : Γ} (l : List Γ) (h : ∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S)
    (hp : l.prod = γ) : wordLength S γ ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, h, hp⟩

/-- The identity has length `0`. -/
theorem wordLength_one (S : Set Γ) : wordLength S (1 : Γ) = 0 :=
  Nat.le_zero.1 (wordLength_le S [] (by simp) rfl)

/-- A generator and its inverse have length at most `1`. -/
theorem wordLength_generator_inv (S : Set Γ) {γ : Γ} (h : γ ∈ S) :
    wordLength S γ ≤ 1 ∧ wordLength S γ⁻¹ ≤ 1 :=
  ⟨wordLength_le S [γ] (by simp [h]) (by simp), wordLength_le S [γ⁻¹] (by simp [h]) (by simp)⟩

/-- An element outside the generated subgroup has length `0`, the stated default. -/
theorem wordLength_of_not_mem (S : Set Γ) {γ : Γ} (h : γ ∉ Subgroup.closure S) :
    wordLength S γ = 0 := by
  rw [wordLength, Nat.sInf_eq_zero]
  refine Or.inr (Set.eq_empty_iff_forall_notMem.2 ?_)
  rintro k ⟨l, -, hl, rfl⟩
  refine h (list_prod_mem fun x hx => ?_)
  rcases hl x hx with hx | hx
  · exact Subgroup.subset_closure hx
  · simpa using inv_mem (Subgroup.subset_closure (k := S) hx)

/-- The generator of the integers. -/
def gen : Multiplicative ℤ := Multiplicative.ofAdd 1

/-- In the integers the word length in the generator is the absolute value. -/
theorem wordLength_int (n : Multiplicative ℤ) :
    wordLength {gen} n = n.toAdd.natAbs := by
  apply le_antisymm
  · rcases Int.natAbs_eq n.toAdd with h | h
    · refine (wordLength_le _ (List.replicate n.toAdd.natAbs gen) (by simp) ?_).trans_eq (by simp)
      rw [List.prod_replicate, gen, ← ofAdd_nsmul]
      apply Multiplicative.toAdd.injective
      simpa using h.symm
    · refine (wordLength_le _ (List.replicate n.toAdd.natAbs gen⁻¹) (by simp) ?_).trans_eq
        (by simp)
      rw [List.prod_replicate, gen, ← ofAdd_neg, ← ofAdd_nsmul]
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd]
      simp only [nsmul_eq_mul]
      omega
  · refine le_csInf ⟨_, List.replicate n.toAdd.natAbs (if n.toAdd < 0 then gen⁻¹ else gen), rfl,
      fun x hx => ?_, ?_⟩ ?_
    · rw [List.eq_of_mem_replicate hx]
      split_ifs <;> simp
    · rw [List.prod_replicate]
      apply Multiplicative.toAdd.injective
      split_ifs <;> simp [gen, abs_of_neg, *]
      omega
    · rintro k ⟨l, rfl, hl, rfl⟩
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.prod_cons, toAdd_mul, List.length_cons]
        have hx : x.toAdd = 1 ∨ x.toAdd = -1 := by
          rcases hl x (by simp) with hx | hx <;> simp only [Set.mem_singleton_iff] at hx
          · left; simp [hx, gen]
          · right; rw [← inv_inv x, hx]; simp [gen]
        have := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        omega

/-- The inverse of the generator of the integers has length one. -/
theorem wordLength_int_neg_one :
    wordLength {Multiplicative.ofAdd (1 : ℤ)} (Multiplicative.ofAdd (-1 : ℤ)) = 1 :=
  wordLength_int _

/-- The singular values of `diag (p, q)` are `|p|` and `|q|`, in decreasing order. -/
theorem singularValue_diagonal (p q : ℝ) :
    singularValue (Matrix.diagonal ![p, q]) 0 = max |p| |q| ∧
      singularValue (Matrix.diagonal ![p, q]) 1 = min |p| |q| := by
  set T := Matrix.toEuclideanLin (Matrix.diagonal ![p, q])
  have hcomp : LinearMap.adjoint T ∘ₗ T =
      Matrix.toEuclideanLin (Matrix.diagonal ![p ^ 2, q ^ 2]) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext v i
    fin_cases i <;>
      simp [T, Matrix.toLpLin_apply, sq, mul_assoc]
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hmem : ∀ i < 2, T.singularValues i = |p| ∨ T.singularValues i = |q| := by
    intro i hi
    obtain ⟨v, hv⟩ := (T.hasEigenvalue_adjoint_comp_self_sq_singularValues (n := i)
      (by rw [hn]; exact hi)).exists_hasEigenvector
    have hv' := hv.apply_eq_smul
    rw [hcomp] at hv'
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hz
      exact hv.2 (PiLp.ext fun j => by simpa using hz j)
    have e := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w j) hv'
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.smul_apply,
      smul_eq_mul] at e
    have e' : ![p ^ 2, q ^ 2] j = T.singularValues i ^ 2 :=
      mul_right_cancel₀ hj (by simpa using e)
    fin_cases j
    · exact Or.inl (by simpa [Real.sqrt_sq (T.singularValues_nonneg i), Real.sqrt_sq_eq_abs]
        using (congrArg Real.sqrt e').symm)
    · exact Or.inr (by simpa [Real.sqrt_sq (T.singularValues_nonneg i), Real.sqrt_sq_eq_abs]
        using (congrArg Real.sqrt e').symm)
  have hattain : ∀ j : Fin 2, ∃ i < 2, T.singularValues i = |![p, q] j| := by
    intro j
    have hev : Module.End.HasEigenvalue (LinearMap.adjoint T ∘ₗ T) (![p, q] j ^ 2) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := EuclideanSpace.single j (1 : ℝ)) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, hcomp]
        ext k
        fin_cases j <;> fin_cases k <;>
          simp [Matrix.toLpLin_apply]
      · intro hz
        simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w j) hz
    obtain ⟨i, hi⟩ := T.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq hn hev
    refine ⟨i, i.isLt, ?_⟩
    rw [T.singularValues_fin hn i, ← Real.sqrt_sq_eq_abs]
    exact congrArg Real.sqrt (by simpa using hi)
  have hanti : T.singularValues 1 ≤ T.singularValues 0 := T.singularValues_antitone zero_le_one
  obtain ⟨i, hi, hip⟩ := hattain 0
  obtain ⟨k, hk, hkq⟩ := hattain 1
  simp only [cons_val_zero, cons_val_one] at hip hkq
  show T.singularValues 0 = max |p| |q| ∧ T.singularValues 1 = min |p| |q|
  rcases le_total |p| |q| with hpq | hpq <;>
    simp only [max_eq_right, max_eq_left, min_eq_right, min_eq_left, hpq] <;>
    rcases hmem 0 (by norm_num) with h0 | h0 <;> rcases hmem 1 (by norm_num) with h1 | h1 <;>
    interval_cases i <;> interval_cases k <;> constructor <;> linarith

/-- The logarithm of the gap of a lift of a class of `diag (a, 1)`, is
`|log |a||`: it does not depend on the lift. -/
theorem log_gap_diagOne (b : ℝˣ) (A : GL (Fin 2) ℝ)
    (h : (A : RealPGL 2) = (HitchinSanity.diagOne b : RealPGL 2)) :
    Real.log (singularValue (A : Matrix (Fin 2) (Fin 2) ℝ) 0 /
      singularValue (A : Matrix (Fin 2) (Fin 2) ℝ) 1) = |Real.log (b : ℝ)| := by
  have h' := QuotientGroup.eq.1 h.symm
  rw [GeneralLinearGroup.center_eq_range_scalar] at h'
  obtain ⟨u, hu⟩ := h'
  have hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![(b : ℝ) * u, (u : ℝ)] := by
    rw [show A = HitchinSanity.diagOne b * GeneralLinearGroup.scalar (Fin 2) u by
      rw [hu, mul_inv_cancel_left]]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [HitchinSanity.diagOne, Matrix.mul_apply, Fin.sum_univ_two]
  have hbu : (b : ℝ) * u ≠ 0 := mul_ne_zero b.ne_zero u.ne_zero
  obtain ⟨h0, h1⟩ := singularValue_diagonal ((b : ℝ) * u) u
  have hu : |(u : ℝ)| ≠ 0 := abs_ne_zero.2 u.ne_zero
  rw [hA, h0, h1, abs_mul, ← Real.log_abs (b : ℝ)]
  rcases le_total |(b : ℝ)| 1 with hle | hle
  · have : |(b : ℝ)| * |(u : ℝ)| ≤ |(u : ℝ)| := mul_le_of_le_one_left (abs_nonneg _) hle
    rw [max_eq_right this, min_eq_left this, div_mul_cancel_right₀ hu, Real.log_inv,
      abs_of_nonpos (Real.log_nonpos (abs_nonneg _) hle)]
  · have : |(u : ℝ)| ≤ |(b : ℝ)| * |(u : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hle
    rw [max_eq_left this, min_eq_right this, mul_div_assoc, div_self hu, mul_one,
      abs_of_nonneg (Real.log_nonneg hle)]

/-- The element `1` generates the integers. -/
theorem closure_gen : Subgroup.closure ({gen} : Set (Multiplicative ℤ)) = ⊤ :=
  eq_top_iff.2 fun n _ => Subgroup.mem_closure_singleton.2
    ⟨n.toAdd, Multiplicative.toAdd.injective (by simp [gen])⟩

/-- A real example: the cyclic group of `diag (4, 1)` is Anosov. -/
theorem isBorelAnosov_cyclic :
    IsBorelAnosov {gen} (HitchinSanity.diagCyclic (Units.mk0 4 (by norm_num))) := by
  refine ⟨Set.finite_singleton _, closure_gen, Real.log 4, 0, Real.log_pos (by norm_num), le_rfl,
    fun n A hA i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  rw [HitchinSanity.diagCyclic_apply] at hA
  rw [log_gap_diagOne _ A hA, wordLength_int]
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Real.log_zpow, abs_mul, sub_zero]
  rw [abs_of_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)), Nat.cast_natAbs,
    Int.cast_abs, mul_comm]

/-- The trivial homomorphism of the integers is not Anosov. -/
theorem not_isBorelAnosov_one : ¬ IsBorelAnosov {gen} (1 : Multiplicative ℤ →* RealPGL 2) := by
  rintro ⟨-, -, c, C, hc, -, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (C / c)
  have h' := h (Multiplicative.ofAdd (N : ℤ)) (HitchinSanity.diagOne 1) (by
    rw [MonoidHom.one_apply, show HitchinSanity.diagOne 1 = 1 from
      map_one HitchinSanity.diagOneHom, QuotientGroup.mk_one]) 0 (by norm_num)
  rw [log_gap_diagOne 1 _ rfl, wordLength_int] at h'
  simp only [toAdd_ofAdd, Int.natAbs_natCast, Units.val_one, Real.log_one, abs_zero] at h'
  rw [div_lt_iff₀ hc] at hN
  linarith

/-- For a finite group every homomorphism is Anosov in any generators: the constant `C` absorbs
finitely many elements. -/
theorem isBorelAnosov_of_finite [Finite Γ] {m : ℕ} (S : Set Γ) (hS : Subgroup.closure S = ⊤)
    (ρ : Γ →* RealPGL m) : IsBorelAnosov S ρ := by
  obtain ⟨M, hM⟩ := (Set.finite_range (wordLength S)).bddAbove
  refine ⟨S.toFinite, hS, 1, M, one_pos, Nat.cast_nonneg M, fun γ A _ i hi => ?_⟩
  have hle : (wordLength S γ : ℝ) ≤ M := by exact_mod_cast hM ⟨γ, rfl⟩
  have hinj : Function.Injective
      (Matrix.toEuclideanLin (A : Matrix (Fin m) (Fin m) ℝ)) := fun x y h => by
    apply WithLp.ofLp_injective
    simpa [Matrix.toLpLin_apply] using
      Matrix.mulVec_injective_iff_isUnit.2 A.isUnit (congrArg WithLp.ofLp h)
  have hpos : 0 < singularValue (A : Matrix (Fin m) (Fin m) ℝ) (i + 1) :=
    (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos _).1 hinj _ (by simpa using hi)
  have hge := (Matrix.toEuclideanLin (A : Matrix (Fin m) (Fin m) ℝ)).singularValues_antitone
    (Nat.le_succ i)
  have : 0 ≤ Real.log (singularValue (A : Matrix (Fin m) (Fin m) ℝ) i /
      singularValue (A : Matrix (Fin m) (Fin m) ℝ) (i + 1)) :=
    Real.log_nonneg ((one_le_div hpos).2 hge)
  linarith

/-- For `m = 1` there are no gaps, and every homomorphism of a finitely generated group is
Anosov. -/
theorem isBorelAnosov_one_dim (S : Set Γ) (hf : S.Finite) (hS : Subgroup.closure S = ⊤)
    (ρ : Γ →* RealPGL 1) : IsBorelAnosov S ρ :=
  ⟨hf, hS, 1, 0, one_pos, le_rfl, fun _ _ _ i hi => absurd hi (by omega)⟩

/-- The whole group of the integers is no finite generating set: it would make every word short
and every representation Anosov. -/
theorem not_isBorelAnosov_univ {m : ℕ} (ρ : Multiplicative ℤ →* RealPGL m) :
    ¬ IsBorelAnosov (Set.univ : Set (Multiplicative ℤ)) ρ :=
  fun h => Set.infinite_univ h.1

/-- The empty set does not generate the integers, so no representation is Anosov for it. -/
theorem not_isBorelAnosov_empty {m : ℕ} (ρ : Multiplicative ℤ →* RealPGL m) :
    ¬ IsBorelAnosov (∅ : Set (Multiplicative ℤ)) ρ := fun h => by
  have h' := h.2.1
  rw [Subgroup.closure_empty] at h'
  exact bot_ne_top h'

/-- The matrix `diag (a, 1, 1, a⁻¹)`. -/
noncomputable def diagFour (a : ℝˣ) : GL (Fin 4) ℝ where
  val := Matrix.diagonal ![(a : ℝ), 1, 1, ((a⁻¹ : ℝˣ) : ℝ)]
  inv := Matrix.diagonal ![((a⁻¹ : ℝˣ) : ℝ), 1, 1, (a : ℝ)]
  val_inv := by
    rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The homomorphism of the multiplicative group with the values `diag (a, 1, 1, a⁻¹)`. -/
noncomputable def diagFourHom : ℝˣ →* GL (Fin 4) ℝ where
  toFun := diagFour
  map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagFour])
  map_mul' a b := Units.ext (by
    simp only [diagFour, Units.val_mul, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm])

/-- The cyclic group of `diag (4, 1, 1, 1/4)` in `PGL₄(ℝ)`. -/
noncomputable def diagFourCyclic : Multiplicative ℤ →* RealPGL 4 :=
  (QuotientGroup.mk' _).comp (diagFourHom.comp (zpowersHom ℝˣ (Units.mk0 4 (by norm_num))))

/-- Every gap has to grow: the outer gaps of `diag (4ⁿ, 1, 1, 4⁻ⁿ)` grow, the middle one is `0`,
and the cyclic group is not Anosov for the Borel subgroup. -/
theorem not_isBorelAnosov_diagFourCyclic : ¬ IsBorelAnosov {gen} diagFourCyclic := by
  rintro ⟨-, -, c, C, hc, -, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (C / c)
  set a : ℝˣ := Units.mk0 4 (by norm_num) ^ (N : ℤ)
  have h' := h (Multiplicative.ofAdd (N : ℤ)) (diagFour a) (by
    simp [diagFourCyclic, diagFourHom, a]) 1 (by norm_num)
  have ha : 1 ≤ |(a : ℝ)| := by
    rw [show (a : ℝ) = 4 ^ N by simp [a], abs_pow]
    exact one_le_pow₀ (by norm_num)
  have hinv : |(a : ℝ)|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hd : Antitone fun i => |(![(a : ℝ), 1, 1, ((a⁻¹ : ℝˣ) : ℝ)]) (Equiv.refl (Fin 4) i)| := by
    refine Fin.antitone_iff_succ_le.2 fun i => ?_
    fin_cases i <;> simp [Units.val_inv_eq_inv_val, abs_inv, ha, hinv]
  have e : ∀ i : Fin 4, singularValue (diagFour a : Matrix (Fin 4) (Fin 4) ℝ) i =
      |(![(a : ℝ), 1, 1, ((a⁻¹ : ℝˣ) : ℝ)]) i| := fun i =>
    singularValues_toEuclideanLin_diagonal _ (Equiv.refl (Fin 4)) hd i
  have e1 := e 1
  have e2 := e 2
  simp only [Fin.val_one, Fin.val_two] at e1 e2
  rw [e1, e2, wordLength_int] at h'
  simp only [toAdd_ofAdd, Int.natAbs_natCast] at h'
  simp at h'
  rw [div_lt_iff₀ hc] at hN
  linarith

/-- For a generating set a shortest word exists. -/
theorem exists_word {S : Set Γ} (hS : Subgroup.closure S = ⊤) (γ : Γ) :
    ∃ l : List Γ, l.length = wordLength S γ ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = γ :=
  Nat.sInf_mem (s := {k | ∃ l : List Γ, l.length = k ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = γ})
    (by
      obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure
        (show γ ∈ Submonoid.closure (S ∪ S⁻¹) by
          rw [← Subgroup.closure_toSubmonoid, hS]; exact Submonoid.mem_top γ)
      exact ⟨_, l, rfl, fun x hx => by simpa using hl x hx, hp⟩)

/-- An element and its inverse have the same length in a generating set. -/
theorem wordLength_inv_le {S : Set Γ} (hS : Subgroup.closure S = ⊤) (γ : Γ) :
    wordLength S γ⁻¹ ≤ wordLength S γ := by
  obtain ⟨l, hl, hmem, hp⟩ := exists_word hS γ
  refine (wordLength_le S (l.map (·⁻¹)).reverse (fun x hx => ?_) ?_).trans_eq (by simp [hl])
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
    simpa [or_comm] using hmem y hy
  · rw [← hp, List.prod_inv_reverse]

/-- The length is subadditive in a generating set. -/
theorem wordLength_mul_le {S : Set Γ} (hS : Subgroup.closure S = ⊤) (γ δ : Γ) :
    wordLength S (γ * δ) ≤ wordLength S γ + wordLength S δ := by
  obtain ⟨l, hl, hmem, hp⟩ := exists_word hS γ
  obtain ⟨l', hl', hmem', hp'⟩ := exists_word hS δ
  refine (wordLength_le S (l ++ l') (fun x hx => ?_) (by simp [hp, hp'])).trans_eq
    (by simp [hl, hl'])
  rcases List.mem_append.1 hx with hx | hx
  exacts [hmem x hx, hmem' x hx]

/-- Two finite generating sets give word lengths within a bounded factor. -/
theorem exists_wordLength_le_mul {S T : Set Γ} (hf : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hT : Subgroup.closure T = ⊤) :
    ∃ K : ℕ, ∀ γ, wordLength T γ ≤ K * wordLength S γ := by
  obtain ⟨K, hK⟩ := (hf.image (wordLength T)).bddAbove
  refine ⟨K, fun γ => ?_⟩
  obtain ⟨l, hl, hmem, rfl⟩ := exists_word hS γ
  rw [← hl]
  clear hl
  induction l with
  | nil => simp [wordLength_one]
  | cons x l ih =>
    have hx : wordLength T x ≤ K := by
      rcases hmem x (by simp) with hx | hx
      · exact hK ⟨x, hx, rfl⟩
      · simpa using (wordLength_inv_le hT x⁻¹).trans (hK ⟨_, hx, rfl⟩)
    rw [List.prod_cons, List.length_cons, Nat.mul_succ]
    have := (wordLength_mul_le hT x l.prod).trans
      (Nat.add_le_add hx (ih fun y hy => hmem y (List.mem_cons_of_mem _ hy)))
    omega

/-- The notion does not depend on the finite generating set. -/
theorem isBorelAnosov_iff_of_generators {m : ℕ} {S T : Set Γ} (hSf : S.Finite)
    (hS : Subgroup.closure S = ⊤) (hTf : T.Finite) (hT : Subgroup.closure T = ⊤)
    (ρ : Γ →* RealPGL m) : IsBorelAnosov S ρ ↔ IsBorelAnosov T ρ := by
  suffices ∀ U V : Set Γ, V.Finite → Subgroup.closure V = ⊤ → IsBorelAnosov U ρ →
      IsBorelAnosov V ρ from ⟨this S T hTf hT, this T S hSf hS⟩
  rintro U V hVf hV ⟨hUf, hU, c, C, hc, hC, h⟩
  obtain ⟨K, hK⟩ := exists_wordLength_le_mul hUf hU hV
  refine ⟨hVf, hV, c / (K + 1), C, by positivity, hC, fun γ A hA i hi => ?_⟩
  refine le_trans (sub_le_sub_right ?_ C) (h γ A hA i hi)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h' : (wordLength V γ : ℝ) ≤ (K : ℝ) * wordLength U γ := by exact_mod_cast hK γ
  nlinarith [(Nat.cast_nonneg (wordLength U γ) : (0 : ℝ) ≤ _)]

/-! ### The infinite dihedral group -/

/-- The matrix exchanging the two coordinates. -/
noncomputable def swapTwo : GL (Fin 2) ℝ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem diagOne_mul (a b : ℝˣ) :
    (HitchinSanity.diagOne (a * b) : GL (Fin 2) ℝ) =
      HitchinSanity.diagOne a * HitchinSanity.diagOne b :=
  HitchinSanity.diagOneHom.map_mul a b

theorem swapTwo_mul_swapTwo : swapTwo * swapTwo = 1 :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapTwo, Matrix.mul_apply, Fin.sum_univ_two])

/-- In `PGL₂` the swap inverts the classes of `diag (b, 1)`. -/
theorem mk_diagOne_mul_swapTwo (b : ℝˣ) :
    (HitchinSanity.diagOne b : RealPGL 2) * (swapTwo : RealPGL 2) =
      (swapTwo : RealPGL 2) * (HitchinSanity.diagOne b⁻¹ : RealPGL 2) := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨b⁻¹, eq_inv_mul_iff_mul_eq.2 (Units.ext ?_)⟩
  have hv : ((GeneralLinearGroup.scalar (Fin 2) b⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal fun _ => ((b⁻¹ : ℝˣ) : ℝ) := rfl
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [HitchinSanity.diagOne, swapTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- The number `4` as a unit. -/
noncomputable abbrev four : ℝˣ := Units.mk0 4 (by norm_num)

/-- The class of `diag (4ⁱ, 1)`. -/
noncomputable abbrev boost (i : ℤ) : RealPGL 2 :=
  (HitchinSanity.diagOne (four ^ i) : RealPGL 2)

theorem boost_mul (i j : ℤ) : boost i * boost j = boost (i + j) := by
  rw [boost, boost, boost, ← QuotientGroup.mk_mul, ← diagOne_mul, ← _root_.zpow_add]

theorem boost_mul_swap (i : ℤ) :
    boost i * (swapTwo : RealPGL 2) = (swapTwo : RealPGL 2) * boost (-i) := by
  rw [mk_diagOne_mul_swapTwo, boost, _root_.zpow_neg]

/-- The infinite dihedral group in `PGL₂(ℝ)`: rotations go to `diag (4ⁱ, 1)`, reflections to the
swap times these. -/
noncomputable def dihedralHom : DihedralGroup 0 →* RealPGL 2 where
  toFun
    | .r i => boost i
    | .sr i => (swapTwo : RealPGL 2) * boost i
  map_one' := by
    show boost (0 : ℤ) = 1
    simp [boost, show HitchinSanity.diagOne 1 = 1 from map_one HitchinSanity.diagOneHom]
  map_mul' := by
    have hs : (swapTwo : RealPGL 2) * (swapTwo : RealPGL 2) = 1 := by
      rw [← QuotientGroup.mk_mul, swapTwo_mul_swapTwo, QuotientGroup.mk_one]
    have hrs : ∀ i j : ℤ, (swapTwo : RealPGL 2) * boost (j - i) =
        boost i * ((swapTwo : RealPGL 2) * boost j) := fun i j => by
      rw [← mul_assoc (boost i), boost_mul_swap, mul_assoc, boost_mul, neg_add_eq_sub]
    have hsr : ∀ i j : ℤ, (swapTwo : RealPGL 2) * boost (i + j) =
        (swapTwo : RealPGL 2) * boost i * boost j := fun i j => by
      rw [mul_assoc, boost_mul]
    have hss : ∀ i j : ℤ, boost (j - i) =
        (swapTwo : RealPGL 2) * boost i * ((swapTwo : RealPGL 2) * boost j) := fun i j => by
      rw [mul_assoc, ← hrs i j, ← mul_assoc, hs, one_mul]
    rintro (i | i) (j | j)
    exacts [(boost_mul i j).symm, hrs i j, hsr i j, hss i j]

/-- The translation by one and a reflection. -/
def dihedralGens : Set (DihedralGroup 0) := {.r 1, .sr 0}

theorem wordLength_dihedral (i : ℤ) :
    wordLength dihedralGens (.r i) ≤ i.natAbs ∧
      wordLength dihedralGens (.sr i) ≤ i.natAbs + 1 := by
  have key : ∀ i : ℤ, ∃ l : List (DihedralGroup 0), l.length = i.natAbs ∧
      (∀ x ∈ l, x ∈ dihedralGens ∨ x⁻¹ ∈ dihedralGens) ∧ l.prod = .r i := by
    intro i
    rcases Int.natAbs_eq i with h | h
    · refine ⟨List.replicate i.natAbs (.r 1), by simp, fun x hx => Or.inl ?_, ?_⟩
      · rw [List.eq_of_mem_replicate hx]; exact Or.inl rfl
      · rw [List.prod_replicate, DihedralGroup.r_one_pow]
        exact congrArg DihedralGroup.r h.symm
    · refine ⟨List.replicate i.natAbs (.r 1)⁻¹, by simp, fun x hx => Or.inr ?_, ?_⟩
      · rw [List.eq_of_mem_replicate hx, inv_inv]; exact Or.inl rfl
      · rw [List.prod_replicate, inv_pow, DihedralGroup.r_one_pow, DihedralGroup.inv_r]
        exact congrArg DihedralGroup.r h.symm
  obtain ⟨l, hl, hmem, hp⟩ := key i
  refine ⟨(wordLength_le _ l hmem hp).trans_eq hl,
    (wordLength_le _ (DihedralGroup.sr 0 :: l) (fun x hx => ?_) ?_).trans_eq (by simp [hl])⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    exacts [Or.inl (Or.inr rfl), hmem x hx]
  · rw [List.prod_cons, hp]
    exact (DihedralGroup.sr_mul_r (0 : ZMod 0) i).trans (congrArg DihedralGroup.sr (zero_add i))

theorem closure_dihedralGens : Subgroup.closure dihedralGens = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have hr : DihedralGroup.r (1 : ZMod 0) ∈ Subgroup.closure dihedralGens :=
    Subgroup.subset_closure (Or.inl rfl)
  have hz : ∀ i : ℤ,
      DihedralGroup.r (Int.cast i : ZMod 0) ∈ Subgroup.closure dihedralGens := fun i => by
    rw [← DihedralGroup.r_one_zpow]
    exact zpow_mem hr i
  rcases g with i | i
  · exact hz i
  · have h := mul_mem (Subgroup.subset_closure (k := dihedralGens) (Or.inr rfl)) (hz i)
    rwa [DihedralGroup.sr_mul_r, zero_add] at h

/-- The singular values of `!![0, p; q, 0]` are `|p|` and `|q|`, in decreasing order. -/
theorem singularValue_antiDiagonal (p q : ℝ) :
    singularValue !![0, p; q, 0] 0 = max |p| |q| ∧
      singularValue !![0, p; q, 0] 1 = min |p| |q| := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hcomp : LinearMap.adjoint (Matrix.toEuclideanLin !![0, p; q, 0]) ∘ₗ
        Matrix.toEuclideanLin !![0, p; q, 0] =
      LinearMap.adjoint (Matrix.toEuclideanLin (Matrix.diagonal ![q, p])) ∘ₗ
        Matrix.toEuclideanLin (Matrix.diagonal ![q, p]) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext v i
    fin_cases i <;>
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have e : ∀ i : Fin 2, singularValue !![0, p; q, 0] i =
      singularValue (Matrix.diagonal ![q, p]) i := fun i => by
    rw [singularValue, singularValue, LinearMap.singularValues_fin _ hn,
      LinearMap.singularValues_fin _ hn]
    simp_rw [hcomp]
  obtain ⟨h0, h1⟩ := singularValue_diagonal q p
  exact ⟨(e 0).trans (h0.trans (max_comm _ _)), (e 1).trans (h1.trans (min_comm _ _))⟩

/-- The gap of a lift of the swap times the class of `diag (b, 1)` is `|log |b||`. -/
theorem log_gap_reflection (b : ℝˣ) (A : GL (Fin 2) ℝ)
    (h : (A : RealPGL 2) = (swapTwo : RealPGL 2) * (HitchinSanity.diagOne b : RealPGL 2)) :
    Real.log (singularValue (A : Matrix (Fin 2) (Fin 2) ℝ) 0 /
      singularValue (A : Matrix (Fin 2) (Fin 2) ℝ) 1) = |Real.log (b : ℝ)| := by
  have hD : ((swapTwo * A : GL (Fin 2) ℝ) : RealPGL 2) = (HitchinSanity.diagOne b : RealPGL 2) := by
    rw [QuotientGroup.mk_mul, h, ← mul_assoc, ← QuotientGroup.mk_mul, swapTwo_mul_swapTwo,
      QuotientGroup.mk_one, one_mul]
  rw [← log_gap_diagOne b _ hD]
  have h' := QuotientGroup.eq.1 hD.symm
  rw [GeneralLinearGroup.center_eq_range_scalar] at h'
  obtain ⟨u, hu⟩ := h'
  have hB : swapTwo * A = HitchinSanity.diagOne b * GeneralLinearGroup.scalar (Fin 2) u := by
    rw [hu, mul_inv_cancel_left]
  have hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = !![0, (u : ℝ); (b : ℝ) * u, 0] := by
    rw [show A = swapTwo * (swapTwo * A) by rw [← mul_assoc, swapTwo_mul_swapTwo, one_mul], hB]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [HitchinSanity.diagOne, swapTwo, Matrix.mul_apply, Fin.sum_univ_two]
  have hBv : ((swapTwo * A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![(b : ℝ) * u, (u : ℝ)] := by
    rw [hB]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [HitchinSanity.diagOne, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨a0, a1⟩ := singularValue_antiDiagonal (u : ℝ) ((b : ℝ) * u)
  obtain ⟨d0, d1⟩ := singularValue_diagonal ((b : ℝ) * u) u
  rw [hA, hBv, a0, a1, d0, d1, max_comm, min_comm]

/-- An example that is not diagonal: the infinite dihedral group acts as an Anosov group, the
reflections having growing singular value gaps although their eigenvalues all have one modulus. -/
theorem isBorelAnosov_dihedralHom : IsBorelAnosov dihedralGens dihedralHom := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨(Set.finite_singleton _).insert _, closure_dihedralGens, Real.log 4, Real.log 4, h4,
    h4.le, fun γ A hA i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  have hlog : ∀ n : ℤ, |Real.log (((four ^ n : ℝˣ) : ℝ))| = Real.log 4 * (n.natAbs : ℝ) := by
    intro n
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Real.log_zpow, abs_mul]
    rw [abs_of_pos h4, Nat.cast_natAbs, Int.cast_abs, mul_comm]
  rcases γ with n | n
  · rw [log_gap_diagOne _ A hA, hlog n]
    have : (wordLength dihedralGens (.r n) : ℝ) ≤ (Int.natAbs n : ℝ) := by
      exact_mod_cast (wordLength_dihedral n).1
    nlinarith
  · rw [log_gap_reflection _ A hA, hlog n]
    have : (wordLength dihedralGens (.sr n) : ℝ) ≤ (Int.natAbs n : ℝ) + 1 := by
      exact_mod_cast (wordLength_dihedral n).2
    nlinarith

/-- Each reflection has a lift with a scalar square, so its two eigenvalues have one modulus. -/
theorem sq_reflection_scalar (i : ℤ) :
    ∃ A : GL (Fin 2) ℝ, (A : RealPGL 2) = dihedralHom (.sr i) ∧
      (A : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) =
        ((four ^ i : ℝˣ) : ℝ) • 1 := by
  refine ⟨swapTwo * HitchinSanity.diagOne (four ^ i), QuotientGroup.mk_mul _ _ _, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [HitchinSanity.diagOne, swapTwo, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

/-- The infinite dihedral group has an Anosov representation in `PGL₂(ℝ)`, although the image of
each reflection squares to the identity. -/
theorem exists_isBorelAnosov_dihedral :
    ∃ ρ : DihedralGroup 0 →* RealPGL 2,
      IsBorelAnosov ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup 0)) ρ :=
  ⟨dihedralHom, isBorelAnosov_dihedralHom⟩

/-! ### Labourie's definition -/

open FurtherNotions.Anosov (geodesicFlow)

/-- The splitting that **Labourie's definition** asks for.  A hyperbolic structure `ρ₀` on a closed
surface identifies the unit tangent bundle with `ρ₀(Γ) \ PSL₂(ℝ)`, where the geodesic flow acts by
right translations, and `ρ` gives a flat bundle over it with fibre `ℝᵐ`.  This bundle is the sum of
`m` line bundles that the flow preserves, and for `i < j` the flow contracts the lengths in the
`i`-th line against those in the `j`-th exponentially.  The lines and the metric are written on the
cover `PSL₂(ℝ)`, where the flow acts as the identity on the fibres, and are equivariant under
`Γ`. -/
structure LabourieSplitting {m : ℕ} (ρ₀ : Γ →* PSL(2, ℝ)) (ρ : Γ →* RealPGL m) where
  /-- The projection to the `i`-th line along the others, over a unit vector. -/
  proj : Fin m → PSL(2, ℝ) → Matrix (Fin m) (Fin m) ℝ
  continuous_proj : ∀ i, Continuous (proj i)
  proj_mul_proj : ∀ u i j, proj i u * proj j u = if i = j then proj i u else 0
  sum_proj : ∀ u, ∑ i, proj i u = 1
  trace_proj : ∀ i u, (proj i u).trace = 1
  proj_mul_geodesicFlow : ∀ i u t, proj i (u * geodesicFlow t) = proj i u
  proj_holonomy_mul : ∀ i γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ →
    ∀ u, proj i (ρ₀ γ * u) = A.val * proj i u * A⁻¹.val
  /-- The Gram matrix of the metric over a unit vector. -/
  metric : PSL(2, ℝ) → Matrix (Fin m) (Fin m) ℝ
  continuous_metric : Continuous metric
  posDef_metric : ∀ u, (metric u).PosDef
  metric_holonomy_mul : ∀ γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → |A.val.det| = 1 →
    ∀ u, A.valᵀ * metric (ρ₀ γ * u) * A.val = metric u
  /-- The rate of the contraction. -/
  rate : ℝ
  rate_pos : 0 < rate
  exists_contraction : ∃ C, ∀ u t, 0 ≤ t → ∀ i j, i < j → ∀ v w : Fin m → ℝ,
    proj i u *ᵥ v = v → proj j u *ᵥ w = w →
      (v ⬝ᵥ metric (u * geodesicFlow t) *ᵥ v) * (w ⬝ᵥ metric u *ᵥ w) ≤ C * Real.exp (-rate * t) *
        ((v ⬝ᵥ metric u *ᵥ v) * (w ⬝ᵥ metric (u * geodesicFlow t) *ᵥ w))

/-- **Agreement with Labourie's definition.**  Let `ρ₀` be a hyperbolic structure on a closed
surface of genus at least two.  A homomorphism of the fundamental group to `PGL_m(ℝ)` is Anosov with
respect to the Borel subgroup exactly when its flat bundle over the unit tangent bundle has a
splitting into lines that the geodesic flow contracts against each other. -/
theorem isBorelAnosov_iff_nonempty_labourieSplitting {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    {gens : Set (FundamentalGroup S x₀)} (hf : gens.Finite) (hgens : Subgroup.closure gens = ⊤)
    {m : ℕ} (ρ : FundamentalGroup S x₀ →* RealPGL m) :
    IsBorelAnosov gens ρ ↔ Nonempty (LabourieSplitting ρ₀ ρ) := by
  have := FurtherTheory.isMulTorsionFree_of_surface hS hg x₀
  obtain ⟨K, hK, hcov⟩ := GarsideBaxter.Fuchsian.exists_isCompact_cover_of_surface hS
    (one_le_two.trans hg) x₀ ρ₀ h₀.1 h₀.2
  have hK' := hK.image (QuotientGroup.continuous_mk (N := Subgroup.center SL(2, ℝ)))
  have hcov' : ∀ u, ∃ γ, (ρ₀ γ)⁻¹ * u ∈ ((↑) : SL(2, ℝ) → PSL(2, ℝ)) '' K := fun u => by
    obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨γ, N, c, hc, hN, rfl⟩ := hcov M
    exact ⟨γ, c, hc, by rw [← hN, QuotientGroup.mk_mul, inv_mul_cancel_left]⟩
  constructor
  · intro h
    obtain ⟨P, Q, c, C, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      FurtherNotions.Anosov.exists_splitting h₀ hK' hcov' h
    exact ⟨⟨P, h1, h2, h3, h4, h5, h6, Q, h7, h8, h9, c, hc, C, h10⟩⟩
  · rintro ⟨D⟩
    obtain ⟨C, hC⟩ := D.exists_contraction
    exact FurtherNotions.Anosov.isBorelAnosov_of_splitting h₀ hK' hcov' hf hgens D.continuous_proj
      D.proj_mul_proj D.sum_proj D.trace_proj D.proj_mul_geodesicFlow D.proj_holonomy_mul
      D.continuous_metric D.posDef_metric D.metric_holonomy_mul D.rate_pos hC

/-- **Agreement with the definition for word-hyperbolic groups.**  Such a group has a flow space,
and over every flow space the homomorphisms that are Anosov with respect to the Borel subgroup are
those with an equivariant transverse boundary map to the full flags, whose lines the flow contracts
against each other. -/
theorem nonempty_flowSpace_and_isBorelAnosov_iff {Γ : Type u} [Group Γ]
    (hΓ : Group.IsWordHyperbolic Γ) {S : Set Γ} (hf : S.Finite) (hS : Subgroup.closure S = ⊤) :
    Nonempty (FurtherNotions.FlowSpace.{u, u} S) ∧
      ∀ (Φ : FurtherNotions.FlowSpace.{u, v} S) {m : ℕ} (ρ : Γ →* RealPGL m),
        IsBorelAnosov S ρ ↔ Φ.IsBorelAnosov ρ :=
  ⟨FurtherNotions.FlowSpace.nonempty hΓ hf hS,
    fun _ _ _ => (FurtherNotions.FlowSpace.isBorelAnosov_iff hΓ hf hS).symm⟩

/-! ### Hyperconvex curves -/

section Surface

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- **The source's class.**  Let `ρ₀` be a hyperbolic structure on a closed surface of genus at
least two.  The homomorphisms that are Anosov with respect to the Borel subgroup and have a
hyperconvex curve, a continuous equivariant map of the boundary at infinity to the real projective
space under which any `m` distinct points have independent images, are the Hitchin
representations. -/
theorem isHitchinRep_iff_exists_hyperconvex (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    {gens : Set (FundamentalGroup S x₀)} (hf : gens.Finite) (hgens : Subgroup.closure gens = ⊤)
    {m : ℕ} (hm : 2 ≤ m) (ρ : FundamentalGroup S x₀ →* RealPGL m) :
    IsHitchinRep ρ ↔ IsBorelAnosov gens ρ ∧
      ∃ ξ : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin m → ℝ), Continuous ξ ∧
        (∀ (γ : FundamentalGroup S x₀) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ),
          (M : PSL(2, ℝ)) = ρ₀ γ → (A : RealPGL m) = ρ γ → ∀ x, ξ (M • x) = A • ξ x) ∧
        ∀ x : Fin m → ℙ ℝ (Fin 2 → ℝ), Function.Injective x →
          Projectivization.Independent (ξ ∘ x) := by
  have := FurtherTheory.isMulTorsionFree_of_surface hS hg x₀
  have hc := FurtherTheory.isCocompactRep_of_surface hS (by omega) h₀
  refine ((FurtherTheory.hitchinComponent_eq_connectedComponent hS hg hm h₀).2 ρ).trans
    ⟨fun h => ⟨?_, ?_⟩, fun ⟨h, ξ, hξ, hequiv, hconv⟩ =>
      FurtherNotions.Anosov.isPositiveRep_of_hyperconvex h₀ hc h hξ hequiv hconv⟩
  · obtain ⟨C, hC, hcov⟩ := hc
    exact GarsideBaxter.Anosov.isBorelAnosov_of_isPositiveRep h₀ hC hcov hf hgens h
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact FurtherNotions.Anosov.exists_hyperconvex_of_isPositiveRep h₀ hc h

/-- The curve cannot be left out: some homomorphism to `PGL₃(ℝ)`, the sum of a Fuchsian
representation in `SL₂(ℝ)` and a trivial line, is Anosov with respect to the Borel subgroup and no
Hitchin representation. -/
theorem exists_isBorelAnosov_not_isHitchinRep (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S)
    {gens : Set (FundamentalGroup S x₀)} (hf : gens.Finite) (hgens : Subgroup.closure gens = ⊤) :
    ∃ ρ : FundamentalGroup S x₀ →* RealPGL 3, IsBorelAnosov gens ρ ∧ ¬ IsHitchinRep ρ := by
  obtain ⟨r, -, h⟩ := FurtherNotions.Anosov.exists_isBorelAnosov_not_isHitchinRep hS hg x₀ hf hgens
  exact ⟨_, h⟩

end Surface

end FockGoncharov.AnosovSanity
