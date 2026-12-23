/-
The leading coefficient of the Chevalley–Eilenberg differential.
-/
import Canon.Lemmas.FieldTheory.BV.CEDifferential
import Canon.Lemmas.FieldTheory.BV.PermSum
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotMap
import Canon.Lemmas.FieldTheory.BV.SlotPermutation
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearTerms

/-!
# The leading coefficient of the Chevalley–Eilenberg differential

On the observables without coefficients below degree `k` the differential has none there either,
and in degree `k` it is the derivation of the linear bracket.

## Main results

* `BVTheory.LInfinityTheory.ceDifferential_eq_zero`: the filtration is kept.
* `BVTheory.LInfinityTheory.ceDifferential_leading`: the leading coefficient.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Finset Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- Summed over all permutations, a function of the place that goes first takes every value
equally often. -/
theorem sum_perm_symm_apply {k : ℕ} (p : Fin k) (g : Fin k → ℝ) :
    (k : ℝ) * ∑ ρ : Equiv.Perm (Fin k), g (ρ.symm p) = (k.factorial : ℝ) * ∑ j, g j := by
  have hind : ∀ q : Fin k, ∑ ρ : Equiv.Perm (Fin k), g (ρ.symm q) =
      ∑ ρ : Equiv.Perm (Fin k), g (ρ.symm p) := fun q => by
    rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap q p)) fun ρ => g (ρ.symm p)]
    exact Finset.sum_congr rfl fun ρ _ => congrArg g (by simp [Equiv.Perm.mul_def])
  calc (k : ℝ) * ∑ ρ : Equiv.Perm (Fin k), g (ρ.symm p)
      = ∑ q : Fin k, ∑ ρ : Equiv.Perm (Fin k), g (ρ.symm q) := by
        rw [Finset.sum_congr rfl fun q _ => hind q]
        simp
    _ = ∑ ρ : Equiv.Perm (Fin k), ∑ j, g j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ρ _ => Equiv.sum_comp ρ.symm g
    _ = _ := by simp [Fintype.card_perm]

/-- The shuffles of one place with others are given by the place that goes first. -/
theorem sum_shuffles_symm_apply {l : ℕ} (g : Fin (1 + l) → ℝ) :
    ∑ π ∈ shuffles 1 l, g (π.symm (Fin.castAdd l 0)) = ∑ j, g j := by
  rw [sum_shuffles_eq_inv_mul (fun π => g (π.symm (Fin.castAdd l 0))) fun σ τ ρ => congrArg g (by
    refine congrArg ρ.symm ?_
    rw [Equiv.symm_apply_eq, blockPerm_castAdd]
    exact congrArg _ (Subsingleton.elim _ _))]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (by omega : 1 + l ≠ 0) : ((1 + l : ℕ) : ℝ) ≠ 0) ?_
  rw [mul_left_comm, sum_perm_symm_apply, ← mul_assoc]
  refine (congrArg₂ (· * ·) ?_ rfl)
  rw [Nat.factorial_one, one_mul, Nat.add_comm 1 l, Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- An operator with one argument in the first place is its operator on fields there. -/
theorem applyFirst_eq_applyAt (B : MultiOp E 1) {l : ℕ} (s : Kernel E (1 + l)) :
    applyFirst B s = applyAt 1 B.toFieldOp (Fin.castAdd l 0) s := by
  have hlt : (Finset.univ.filter (· < Fin.castAdd l (0 : Fin 1)) : Finset (Fin (1 + l))) = ∅ :=
    Finset.filter_false_of_mem fun j _ => by simp [Fin.lt_def]
  have happ : ∀ {β : Type u} (a : Fin 1 → β) (z : Fin (1 + l) → β),
      Fin.append a (z ∘ Fin.natAdd 1) = update z (Fin.castAdd l 0) (a 0) := fun a z =>
    funext fun i =>
      Fin.addCases (fun j => by simp [Subsingleton.elim j 0])
        (fun j => by simp [Fin.ext_iff]) i
  funext y γ
  simp only [applyFirst, applyAt, MultiOp.toFieldOp, hlt, Finset.sum_empty, mul_zero, zpow_zero,
    one_mul]
  refine congrFun (congrFun (congrArg B (funext fun x => funext fun α => ?_)) _) _
  rw [happ]
  refine congrArg _ (funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i)
  · simp [Subsingleton.elim j 0]
  · simp [Fin.ext_iff]

/-- A polydifferential operator vanishes on the zero array. -/
theorem IsPolyDifferentialOperator.applyFirst_zero {k l : ℕ} {B : MultiOp E k}
    (hB : IsPolyDifferentialOperator B) : applyFirst B (0 : Kernel E (k + l)) = 0 := by
  simpa using hB.applyFirst_smul 0 (isSmoothKernel_zero (k := k + l) (E := E))

/-- The sum over shuffles of an operator with one argument of odd degree is the derivation of its
map of fields. -/
theorem sum_shuffles_applyFirst [T2Space M] [IsManifold (𝓡 n) ∞ M] {a : ℤ} {B : MultiOp E 1}
    (hA : IsOddFieldMap a B.toFieldOp) {l : ℕ} {F : Functional E (1 + l)}
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hFs : IsSymmetric F)
    {w : Kernel E (1 + l)} (hw : IsSmoothKernel w) :
    ∑ π ∈ shuffles 1 l, F (applyFirst B (reindex π (parity w))) =
      opDerivation B.toFieldOp F w := by
  let g : Fin (1 + l) → ℝ := fun i => F (applyAt 1 B.toFieldOp i (parity w))
  have hf : ∀ π : Equiv.Perm (Fin (1 + l)),
      F (applyFirst B (reindex π (parity w))) = g (π.symm (Fin.castAdd l 0)) := fun π => by
    rw [← parity_reindex, applyFirst_eq_applyAt, hA.applyAt_parity_reindex π _ hw]
    exact hFs.apply_reindex hF hFc π (hA.isProperFieldMap.isSmoothKernel_applyAt 1 _ hw.parity)
  simp only [hf]
  exact sum_shuffles_symm_apply g

namespace LInfinityTheory

variable [MeasurableSpace M] (T : LInfinityTheory n M) {U : Set M} {d : ℤ} {O : Jet T.bundle}
  {k : ℕ}

/-- The terms without arguments in the bracket vanish. -/
theorem apply_ceArray_zero (hO : IsClassicalObservable U d O) {l m : ℕ} (h : 0 + l = m)
    (π : Equiv.Perm (Fin (0 + l))) (w : Kernel T.bundle m) :
    O (1 + l) (T.ceArray h π w) = 0 := by
  have e : T.ceArray h π w = 0 := by
    rw [ceArray, T.bracket_zero]
    rfl
  rw [e, (hO.isDistribution _).map_zero]

/-- **The filtration by the degree is kept.** -/
theorem ceDifferential_eq_zero (hO : IsClassicalObservable U d O) (h : ∀ j < k, O j = 0) {m : ℕ}
    (hm : m < k) : T.ceDifferential O m = 0 := by
  funext w
  by_cases hw : IsSmoothKernel w
  · rw [T.ceDifferential_apply O hw]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
    obtain ⟨⟨a, b⟩, hp⟩ := p
    have hab : a + b = m := Finset.mem_antidiagonal.mp hp
    by_cases hb : 1 + b < k
    · rw [h _ hb]
      rfl
    · obtain rfl : a = 0 := by omega
      exact T.apply_ceArray_zero hO hab π w
  · exact onSmooth_of_not _ hw

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The sum over shuffles of a bracket of one argument is the derivation of its operator. -/
theorem sum_shuffles_ceArray (hO : IsClassicalObservable U d O) {l : ℕ}
    {w : Kernel T.bundle (1 + l)} (hw : IsSmoothKernel w) :
    ∑ π ∈ shuffles 1 l, O (1 + l) (T.ceArray rfl π w) =
      opDerivation (T.bracket 1).toFieldOp (O (1 + l)) w :=
  sum_shuffles_applyFirst (T.isEllipticComplex.isFieldOperator.isOddFieldMap odd_one)
    (hO.isDistribution _) (hO.hasCompactSupportIn _).isCompact_distSupport (hO.isSymmetric _) hw

/-- **The leading coefficient of the differential** is the derivation of the linear bracket. -/
theorem ceDifferential_leading (hO : IsClassicalObservable U d O) (h : ∀ j < k, O j = 0) :
    T.ceDifferential O k = opDerivationSmooth (T.bracket 1).toFieldOp (O k) := by
  funext w
  by_cases hw : IsSmoothKernel w
  · rw [T.ceDifferential_apply O hw, opDerivationSmooth_apply _ _ hw]
    obtain rfl | ⟨l, rfl⟩ : k = 0 ∨ ∃ l, k = 1 + l := by
      rcases k with _ | l
      exacts [Or.inl rfl, Or.inr ⟨l, Nat.add_comm l 1⟩]
    · refine (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_).trans
        (by simp [opDerivation])
      obtain ⟨⟨a, b⟩, hp⟩ := p
      have hab : a + b = 0 := Finset.mem_antidiagonal.mp hp
      obtain rfl : a = 0 := by omega
      exact T.apply_ceArray_zero hO hab π w
    · rw [Finset.sum_eq_single ⟨(1, l), Finset.mem_antidiagonal.2 rfl⟩
        (fun p _ hp => ?_) (fun hnot => absurd (Finset.mem_univ _) hnot)]
      · exact T.sum_shuffles_ceArray hO hw
      · obtain ⟨⟨a, b⟩, hab⟩ := p
        have hab' : a + b = 1 + l := Finset.mem_antidiagonal.mp hab
        refine Finset.sum_eq_zero fun π _ => ?_
        by_cases ha : a = 0
        · subst ha
          exact T.apply_ceArray_zero hO hab' π w
        · have ha1 : a ≠ 1 := fun ha1 => hp <| Subtype.ext <| Prod.ext ha1 (by
            show b = l
            omega)
          rw [h (1 + b) (by omega)]
          rfl
  · exact (onSmooth_of_not _ hw).trans (if_neg hw).symm

end LInfinityTheory

end BVTheory
