/-
The pairing of a weighted algebra is invariant.
-/
import Canon.Lemmas.FieldTheory.BV.DiagonalIntegral
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Signs

/-!
# Invariance of the pairing of a weighted algebra

The pairing with a bracket of densities of weights `w₁`, `w₂` is symmetric in all three places when
the weights `w₁ + w₂ + w₃` add up to zero.

## Main definitions

* `BVTheory.WeightedAlgebra.pairedFields`: the fields with the counit of the product as pairing.

## Main results

* `BVTheory.WeightedAlgebra.isSymmetric_pairing`: the pairing is invariant.
-/

open MeasureTheory FurtherNotions.PolyDifferential FurtherNotions.ClassicalObservables
open FurtherTheory.BVExamples
open scoped Manifold ContDiff

noncomputable section

namespace BVTheory.WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra n)

/-- The counit of a product of three basis elements. -/
def tripleCounit (b c d : Fin A.size) : ℝ := ∑ a, A.mul b c a * ∑ e, A.mul a d e * A.counit e

theorem counit_mul_eq_zero {b c : Fin A.size} (h : A.degree b + A.degree c ≠ 3) :
    ∑ e, A.mul b c e * A.counit e = 0 := by
  refine Finset.sum_eq_zero fun e _ => by_contra fun h0 => h ?_
  rw [A.degree_mul b c e (left_ne_zero_of_mul h0), A.degree_counit e (right_ne_zero_of_mul h0)]

theorem counit_mul_swap (b c : Fin A.size) : ∑ e, A.mul c b e * A.counit e =
    (-1) ^ (A.degree b * A.degree c) * ∑ e, A.mul b c e * A.counit e := by
  simp only [A.mul_swap b c, Finset.mul_sum, _root_.mul_assoc]

theorem tripleCounit_swap_left (b c d : Fin A.size) :
    A.tripleCounit c b d = (-1) ^ (A.degree b * A.degree c) * A.tripleCounit b c d := by
  simp only [tripleCounit, A.mul_swap b c, Finset.mul_sum, _root_.mul_assoc]

theorem tripleCounit_eq (b c d : Fin A.size) :
    A.tripleCounit b c d = ∑ a, A.mul c d a * ∑ e, A.mul b a e * A.counit e := by
  simp only [tripleCounit, Finset.mul_sum, ← _root_.mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, A.mul_assoc]

theorem tripleCounit_swap_right (b c d : Fin A.size) :
    A.tripleCounit b d c = (-1) ^ (A.degree c * A.degree d) * A.tripleCounit b c d := by
  simp only [tripleCounit_eq, A.mul_swap c d, Finset.mul_sum, _root_.mul_assoc]

theorem tripleCounit_eq_zero_or (b c d : Fin A.size) :
    A.tripleCounit b c d = 0 ∨ A.weight b + A.weight c + A.weight d = 0 := by
  by_cases h : ∃ a e, A.mul b c a * (A.mul a d e * A.counit e) ≠ 0
  · obtain ⟨a, e, h⟩ := h
    have h1 := A.weight_mul b c a (left_ne_zero_of_mul h)
    have h2 := A.weight_mul a d e (left_ne_zero_of_mul (right_ne_zero_of_mul h))
    have h3 := A.weight_counit e (right_ne_zero_of_mul (right_ne_zero_of_mul h))
    right
    linarith
  · push Not at h
    left
    simp [tripleCounit, Finset.mul_sum, h]

/-- The fields with the counit of the product as pairing. -/
abbrev pairedFields : PairedBundle n (Rn n) where
  bundle := A.fields
  density := volume
  isSmoothPositiveDensity x := by
    refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
    simp [chartAt_self_eq]
  pairing _ := Matrix.of A.pairingConst
  coevaluation _ := Matrix.of fun a b => (-1) ^ (A.degree a - 1) * A.pairingConst b a
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp [fields]
  coevaluation_eq _ := by simp [fields]
  pairing_eq_zero _ a b h := by
    refine mul_eq_zero_of_right _ (A.counit_mul_eq_zero fun h' => h ?_)
    show A.degree a - 1 + (A.degree b - 1) = 1
    omega
  pairing_swap _ a b := by
    show A.parity b * _ = -((-1) ^ ((A.degree a - 1) * (A.degree b - 1)) * (A.parity a * _))
    rw [A.counit_mul_swap a b, ← _root_.mul_assoc, ← _root_.mul_assoc, ← neg_mul, parity, parity,
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← neg_one_mul ((-1 : ℝ) ^ _),
      ← zpow_one_add₀ (by norm_num)]
    refine congrArg (· * _) (neg_one_zpow_congr ?_)
    push_cast
    generalize (A.degree a : ZMod 2) = x
    generalize (A.degree b : ZMod 2) = y
    revert x y
    decide
  coevaluation_pairing _ a c := by
    have e : ∀ b, (-1 : ℝ) ^ (A.degree a - 1) * ((-1) ^ (A.degree a - 1) * A.pairingConst b a) *
        A.pairingConst b c = (∑ e, A.mul b a e * A.counit e) * ∑ e, A.mul b c e * A.counit e := by
      intro b
      have h1 : (-1 : ℝ) ^ (A.degree a - 1) * (-1) ^ (A.degree a - 1) = 1 := by
        rw [← zpow_add₀ (by norm_num), Even.neg_one_zpow ⟨_, rfl⟩]
      have h2 := A.parity_mul_parity b
      simp only [pairingConst]
      linear_combination (A.parity b * A.parity b * (∑ e, A.mul b a e * A.counit e) *
        ∑ e, A.mul b c e * A.counit e) * h1 + ((∑ e, A.mul b a e * A.counit e) *
        ∑ e, A.mul b c e * A.counit e) * h2
    exact ((Finset.sum_congr rfl fun b _ => e b).trans (A.counit_mul a c)).trans
      (Matrix.one_apply ..).symm

/-- The counit of a product of three basis elements, with the signs of the brackets. -/
def tripleForm (b c d : Fin A.size) : ℝ := A.parity c * A.tripleCounit b c d

theorem tripleForm_swap_left (b c d : Fin A.size) :
    A.tripleForm c b d = -(A.passSign b c * A.tripleForm b c d) := by
  rw [tripleForm, tripleForm, tripleCounit_swap_left, ← _root_.mul_assoc, ← _root_.mul_assoc,
    ← neg_mul, parity, parity, passSign, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
    ← neg_one_mul ((-1 : ℝ) ^ _), ← zpow_one_add₀ (by norm_num)]
  refine congrArg (· * _) (neg_one_zpow_congr ?_)
  push_cast
  generalize (A.degree b : ZMod 2) = x
  generalize (A.degree c : ZMod 2) = y
  revert x y
  decide

theorem tripleForm_swap_right (b c d : Fin A.size) :
    A.tripleForm b d c = -(A.passSign c d * A.tripleForm b c d) := by
  rw [tripleForm, tripleForm, tripleCounit_swap_right, ← _root_.mul_assoc, ← _root_.mul_assoc,
    ← neg_mul, parity, parity, passSign, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
    ← neg_one_mul ((-1 : ℝ) ^ _), ← zpow_one_add₀ (by norm_num)]
  refine congrArg (· * _) (neg_one_zpow_congr ?_)
  push_cast
  generalize (A.degree c : ZMod 2) = x
  generalize (A.degree d : ZMod 2) = y
  revert x y
  decide

theorem tripleForm_mul_weight (b c d : Fin A.size) :
    A.tripleForm b c d * (A.weight b + A.weight c + A.weight d) = 0 := by
  rcases A.tripleCounit_eq_zero_or b c d with h | h <;> simp [tripleForm, h]

theorem parity_eq {b c a : Fin A.size} (h : A.mul b c a ≠ 0) :
    A.parity a = A.parity b * A.parity c := by
  rw [parity, parity, parity, ← zpow_add₀ (by norm_num), A.degree_mul b c a h]

theorem sum_pairingConst_mul (b c d : Fin A.size) :
    ∑ a, A.pairingConst a d * (A.parity b * A.mul b c a) = A.tripleForm b c d := by
  rw [tripleForm, tripleCounit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : A.mul b c a = 0
  · simp [h]
  · rw [pairingConst, A.parity_eq h]
    linear_combination (A.parity c * A.mul b c a * ∑ e, A.mul a d e * A.counit e) *
      A.parity_mul_parity b

theorem sum_pairingConst_mul_linearConst (i : Fin n) (b c : Fin A.size) :
    ∑ a, A.pairingConst a c * A.linearConst i b a = -∑ g, A.gen i g * A.tripleForm g b c := by
  simp only [← sum_pairingConst_mul, linearConst, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : A.gen i g = 0
  · simp [h]
  · have : A.parity g = -1 := by rw [parity, A.degree_gen i g h]; norm_num
    rw [this]
    ring

theorem koszulSign_swap (b c d : Fin A.size) :
    koszulSign (E := A.fields) (Equiv.swap (0 : Fin 2) 1) ![b, c] = A.passSign b c ∧
      koszulSign (E := A.fields) (Equiv.swap (0 : Fin 3) 1) ![b, c, d] = A.passSign b c ∧
        koszulSign (E := A.fields) (Equiv.swap (1 : Fin 3) 2) ![b, c, d] = A.passSign c d := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [passSign, mul_comm] <;>
    simp [koszulSign, Fin.prod_univ_two, Fin.prod_univ_three, Equiv.swap_apply_def]

/-- The integral of the pairing with a bracket. -/
theorem integral_pairing {B C : Type*} [Fintype B] [Fintype C] (q : B → C → Fin A.size → ℝ)
    {X : B → C → Fin A.size → Rn n → ℝ} (hX : ∀ b c a, Integrable (X b c a)) :
    ∫ x, ∑ a, ∑ d, A.pairingConst a d * ∑ b, ∑ c, q b c a * X b c d x =
      ∑ b, ∑ c, ∑ d, (∑ a, A.pairingConst a d * q b c a) * ∫ x, X b c d x := by
  have rot : ∀ F : Fin A.size → B → C → ℝ, ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c :=
    fun F => Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm)
  have e : ∀ x, ∑ a, ∑ d, A.pairingConst a d * ∑ b, ∑ c, q b c a * X b c d x =
      ∑ b, ∑ c, ∑ d, (∑ a, A.pairingConst a d * q b c a) * X b c d x := fun x => by
    simp only [Finset.mul_sum, Finset.sum_mul, ← _root_.mul_assoc]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun d _ => rot _, rot]
  have hi := fun b c d => (hX b c d).const_mul (∑ a, A.pairingConst a d * q b c a)
  simp only [e, ← integral_const_mul]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
    integrable_finsetSum _ fun d _ => hi b c d]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hi b c d]
  exact Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun d _ => hi b c d

end BVTheory.WeightedAlgebra

namespace BVTheory.WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra (n + 1))

theorem pairingFunctional_one {s : Kernel A.fields 2} (hs : IsTestKernel s) :
    pairingFunctional (E := A.fields) volume A.pairedFields.pairing (A.bracket 1) s =
      ∑ i, ∑ b, ∑ c, -(∑ g, A.gen i g * A.tripleForm g b c) *
        ∫ x, slotDeriv (E := A.fields) 0 (EuclideanSpace.single i 1) s (fun _ => x) ![b, c] := by
  simp only [← sum_pairingConst_mul_linearConst]
  refine Eq.trans ?_ (A.integral_pairing A.linearConst fun i b c =>
    integrable_slotDeriv hs 0 (EuclideanSpace.single i 1) ![b, c])
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => congrArg _ ?_)
  rw [applyFirst_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  exact (slotDeriv_append (isSmoothKernel_iff_contDiff.1 hs.1) _ _ _ _ _ _).trans
    (congrArg₂ _ (funext fun j => by fin_cases j <;> rfl) (funext fun j => by fin_cases j <;> rfl))

theorem pairingFunctional_two {s : Kernel A.fields 3} (hs : IsTestKernel s) :
    pairingFunctional (E := A.fields) volume A.pairedFields.pairing (A.bracket 2) s =
      ∑ b, ∑ c, ∑ d, A.tripleForm b c d *
        (A.weight c * (∫ x, slotDeriv (E := A.fields) 0 (firstVector n) s (fun _ => x) ![b, c, d]) -
          A.weight b *
            ∫ x, slotDeriv (E := A.fields) 1 (firstVector n) s (fun _ => x) ![b, c, d]) := by
  have hi := fun i b c d => integrable_slotDeriv hs i (firstVector n) ![b, c, d]
  simp only [← integral_const_mul, ← sum_pairingConst_mul]
  simp only [← integral_sub ((hi 0 _ _ _).const_mul _) ((hi 1 _ _ _).const_mul _)]
  refine Eq.trans ?_ (A.integral_pairing (fun b c a => A.parity b * A.mul b c a) fun b c d =>
    ((hi 0 b c d).const_mul (A.weight c)).sub ((hi 1 b c d).const_mul (A.weight b)))
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun d _ => congrArg _ ?_)
  rw [applyFirst_eq]
  have e : ∀ (i : Fin 2) b c, slotDeriv (E := A.fields) i (firstVector n)
      (firstSlice ((fun _ => x) ∘ Fin.natAdd 1) (Fin.append ![a] ![d] ∘ Fin.natAdd 1) s)
        (fun _ => x) ![b, c] =
      slotDeriv (E := A.fields) (Fin.castAdd 1 i) (firstVector n) s (fun _ => x) ![b, c, d] :=
    fun i b c => (slotDeriv_append (isSmoothKernel_iff_contDiff.1 hs.1) _ _ _ _ _ _).trans
      (congrArg₂ _ (funext fun j => by fin_cases j <;> rfl)
        (funext fun j => by fin_cases j <;> rfl))
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    congrArg _ (congrArg₂ (· - ·) (congrArg _ (e 0 b c)) (congrArg _ (e 1 b c)))

/-- **The pairing is invariant** for the brackets. -/
theorem isSymmetric_pairing (k : ℕ) : IsSymmetric
    (pairingFunctional (E := A.fields) volume A.pairedFields.pairing (A.bracket k)) := by
  refine isSymmetric_of_swap fun i s hs => ?_
  have hr := isTestKernel_reindex (Equiv.swap i.castSucc i.succ) hs
  rcases k with _ | _ | _ | k
  · exact i.elim0
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [pairingFunctional_one A hr, pairingFunctional_one A hs]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_)
    have e : ∫ x, slotDeriv (E := A.fields) 0 (EuclideanSpace.single i 1)
        (reindex (Equiv.swap 0 1) s) (fun _ => x) ![c, b] = -(A.passSign c b *
          ∫ x, slotDeriv (E := A.fields) 0 (EuclideanSpace.single i 1) s (fun _ => x) ![b, c]) := by
      have h0 := sum_integral_slotDeriv hs 0 (EuclideanSpace.single i 1) ![b, c]
      rw [Fin.sum_univ_two] at h0
      rw [integral_slotDeriv_reindex hs, (A.koszulSign_swap c b b).1,
        show (![c, b] : Fin 2 → Fin A.size) ∘ Equiv.swap 0 1 = ![b, c] from
          funext fun j => by fin_cases j <;> rfl, Equiv.symm_swap, Equiv.swap_apply_left]
      linear_combination A.passSign c b * h0
    have h1 : ∑ g, A.gen i g * A.tripleForm g b c =
        -(A.passSign c b * ∑ g, A.gen i g * A.tripleForm g c b) := by
      simp only [A.tripleForm_swap_right _ c b, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
    refine (congrArg _ e).trans ?_
    rw [h1]
    ring
  · rw [pairingFunctional_two A hr, pairingFunctional_two A hs]
    fin_cases i
    · have e (i : Fin 3) (b c d : Fin A.size) : ∫ x, slotDeriv (E := A.fields) i (firstVector n)
          (reindex (Equiv.swap (0 : Fin 3) 1) s) (fun _ => x) ![c, b, d] = A.passSign c b *
            ∫ x, slotDeriv (E := A.fields) (Equiv.swap 0 1 i) (firstVector n) s (fun _ => x)
              ![b, c, d] := by
        rw [integral_slotDeriv_reindex hs, (A.koszulSign_swap c b d).2.1, Equiv.symm_swap,
          show (![c, b, d] : Fin 3 → Fin A.size) ∘ Equiv.swap 0 1 = ![b, c, d] from
            funext fun j => by fin_cases j <;> rfl]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => ?_)
      refine (congrArg _ (congrArg₂ (· - ·) (congrArg _ (e 0 b c d))
        (congrArg _ (e 1 b c d)))).trans ?_
      rw [A.tripleForm_swap_left c b d, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · have e (i : Fin 3) (b c d : Fin A.size) : ∫ x, slotDeriv (E := A.fields) i (firstVector n)
          (reindex (Equiv.swap (1 : Fin 3) 2) s) (fun _ => x) ![b, d, c] = A.passSign d c *
            ∫ x, slotDeriv (E := A.fields) (Equiv.swap 1 2 i) (firstVector n) s (fun _ => x)
              ![b, c, d] := by
        rw [integral_slotDeriv_reindex hs, (A.koszulSign_swap b d c).2.2, Equiv.symm_swap,
          show (![b, d, c] : Fin 3 → Fin A.size) ∘ Equiv.swap 1 2 = ![b, c, d] from
            funext fun j => by fin_cases j <;> rfl]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => ?_)
      refine (congrArg _ (congrArg₂ (· - ·) (congrArg _ (e 0 b c d))
        (congrArg _ (e 1 b c d)))).trans ?_
      have h0 := sum_integral_slotDeriv hs 0 (firstVector n) ![b, c, d]
      rw [Fin.sum_univ_three] at h0
      rw [A.tripleForm_swap_right b d c, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      linear_combination A.passSign d c * (∫ x, slotDeriv (E := A.fields) 0 (firstVector n) s
        (fun _ => x) ![b, c, d]) * A.tripleForm_mul_weight b d c -
          A.tripleForm b d c * A.passSign d c * A.weight b * h0
  · simp [pairingFunctional, applyFirst, bracket]

end BVTheory.WeightedAlgebra
