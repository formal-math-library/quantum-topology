/-
The twists of the B loops in the normalisation of the skein algebra.
-/
import Canon.Lemmas.DAHA.GenusTwo.BTwist

/-!
# The B twists on the negatives of the operators

The skeins of the six curves go to the negatives of the six operators. A turn about the curve of
`B k` carries the skein of an A curve crossing it to a q-commutator of the two skeins. On the
negatives of the operators this is the twist of `B k` followed by the automorphism that changes
the sign of the operators of these A curves: the conjugation by the parity of the `k`-th exponent.

## Main results

* `GenusTwoDAHA.exists_algEquiv_negOperator_twist`: both turns.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K] {u w : Kˣ}

/-- The multiplication by the parity of the `k`-th exponent. -/
private def parityEquiv (k : Fin 3) : ShiftSpace K ≃ₗ[K] ShiftSpace K where
  toFun f n := (-1) ^ n k * f n
  map_add' f g := funext fun n => mul_add _ _ _
  map_smul' r f := funext fun n => by simp
  invFun f n := (-1) ^ n k * f n
  left_inv f := funext fun n => by simp [← mul_assoc, ← mul_zpow]
  right_inv f := funext fun n => by simp [← mul_assoc, ← mul_zpow]

/-- The conjugation by the parity. -/
private def parityConj (k : Fin 3) :
    Module.End K (ShiftSpace K) ≃ₐ[K] Module.End K (ShiftSpace K) :=
  (parityEquiv k).conjAlgEquiv K

/-- The parity passes a term up to the parity of its shift. -/
private theorem parityConj_term (k : Fin 3) (c : RatFun K) (e : Fin 3 → ℤ) :
    parityConj k (liftMul u c * liftShift K e) =
      ((-1 : K) ^ e k) • (liftMul u c * liftShift K e) := by
  refine LinearMap.ext fun f => funext fun n => ?_
  show (-1) ^ n k * (qShift (u ^ 2) n c * ((-1) ^ (n + e) k * f (n + e))) = _
  rw [LinearMap.smul_apply, Pi.smul_apply, Algebra.smul_def, map_zpow₀, map_neg, map_one,
    Module.End.mul_apply, liftMul_apply, liftShift_apply, Pi.add_apply,
    zpow_add₀ (show (-1 : RatFun K) ≠ 0 by simp)]
  linear_combination (-1 : RatFun K) ^ e k * (qShift (u ^ 2) n c * f (n + e)) *
    (show (-1 : RatFun K) ^ n k * (-1) ^ n k = 1 by rw [← mul_zpow]; simp :
        (-1 : RatFun K) ^ n k * (-1) ^ n k = 1)

/-- The parity of the `k`-th exponent changes the sign of the two A operators that shift it. -/
private theorem parityConj_lifted (k : Fin 3) :
    (∀ i, parityConj k (liftedOperator u w (.B i)) = liftedOperator u w (.B i)) ∧
      parityConj k (liftedOperator u w (.A k)) = liftedOperator u w (.A k) ∧
      ∀ i, k ≠ i → parityConj k (liftedOperator u w (.A i)) = -liftedOperator u w (.A i) := by
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · have := parityConj_term (u := u) k (X i + (X i)⁻¹) 0
    rw [liftShift_zero, mul_one, Pi.zero_apply, zpow_zero, one_smul] at this
    exact this
  · simp only [liftedOperator, map_sum, parityConj_term]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp
  · simp only [liftedOperator, map_sum, parityConj_term, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have he : (Pi.single (i + 1) a + Pi.single (i + 2) b : Fin 3 → ℤ) k = 1 ∨
        (Pi.single (i + 1) a + Pi.single (i + 2) b : Fin 3 → ℤ) k = -1 := by
      obtain rfl | rfl : k = i + 1 ∨ k = i + 2 := by
        revert hi; fin_cases i <;> fin_cases k <;> simp
      · rw [(shiftExponent_other i a b).1]; simpa using ha
      · rw [(shiftExponent_other i a b).2]; simpa using hb
    rcases he with he | he <;> simp only [he, zpow_one, zpow_neg_one, inv_neg, inv_one] <;>
      exact LinearMap.ext fun f => neg_one_smul K (_ : ShiftSpace K)

variable [CharZero K]

/-- The change of sign of the operators of the A curves crossing the curve of `B k`. -/
private theorem exists_algEquiv_sign (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3) :
    ∃ σ : sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w,
      (∀ i, σ ⟨_, restrictedOperator_mem h (.B i)⟩ = ⟨_, restrictedOperator_mem h (.B i)⟩) ∧
      σ ⟨_, restrictedOperator_mem h (.A k)⟩ = ⟨_, restrictedOperator_mem h (.A k)⟩ ∧
      ∀ i, k ≠ i → σ ⟨_, restrictedOperator_mem h (.A i)⟩ =
        -⟨_, restrictedOperator_mem h (.A i)⟩ := by
  obtain ⟨hB, hA, hN⟩ := parityConj_lifted (u := u) (w := w) k
  have hmap : (liftedAlgebra u w).map
      ((parityConj k).toAlgHom : Module.End K (ShiftSpace K) →ₐ[K] _) = liftedAlgebra u w := by
    refine map_eq_of_adjoin (S := liftedAlgebra u w) _ rfl ?_ ?_ <;> rintro _ ⟨i | l, rfl⟩
    · rcases eq_or_ne k i with rfl | hi
      · rw [hA]; exact lifted_mem _
      · rw [hN i hi]; exact neg_mem (lifted_mem _)
    · rw [hB]; exact lifted_mem _
    · rcases eq_or_ne k i with rfl | hi
      · exact ⟨_, lifted_mem _, hA⟩
      · exact ⟨_, neg_mem (lifted_mem (.A i)), by
          change parityConj k (-liftedOperator u w (.A i)) = _
          rw [map_neg, hN i hi, neg_neg]⟩
    · exact ⟨_, lifted_mem _, hB l⟩
  let e := AlgEquiv.ofBijective (descend h) (descend_bijective h)
  have key : ∀ d, ((e.symm.trans (restrictAlgEquiv (parityConj k) hmap)).trans e) (descend h d) =
      descend h (restrictAlgEquiv (parityConj k) hmap d) := fun d => by
    have : e.symm (descend h d) = d := e.symm_apply_apply d
    simp [e, this]
  refine ⟨(e.symm.trans (restrictAlgEquiv (parityConj k) hmap)).trans e, fun i => ?_, ?_,
    fun i hi => ?_⟩
  all_goals simp only [← descend_lifted h, key, ← map_neg]
  · exact congrArg _ (Subtype.ext (hB i))
  · exact congrArg _ (Subtype.ext hA)
  · exact congrArg _ (Subtype.ext (hN i hi))

omit [CharZero K] in
/-- The twist and its inverse after the change of sign, on the negatives. -/
private theorem twist_neg {S : Type*} [Ring S] [Algebra K S] (r : K) (g σ : S ≃ₐ[K] S)
    {O : Loop → S} {k : Fin 3} (gB : ∀ i, g (O (.B i)) = O (.B i)) (gA : g (O (.A k)) = O (.A k))
    (gN : ∀ i, k ≠ i → g (O (.A i)) = qBracket r (O (.A i)) (O (.B k)))
    (serre : ∀ i, k ≠ i → qBracket r (O (.B k)) (qBracket r (O (.A i)) (O (.B k))) = O (.A i))
    (sB : ∀ i, σ (O (.B i)) = O (.B i)) (sA : σ (O (.A k)) = O (.A k))
    (sN : ∀ i, k ≠ i → σ (O (.A i)) = -O (.A i)) :
    (∃ τ : S ≃ₐ[K] S, (∀ i, τ (-O (.B i)) = -O (.B i)) ∧ τ (-O (.A k)) = -O (.A k) ∧
      ∀ i, k ≠ i → τ (-O (.A i)) = qBracket r (-O (.A i)) (-O (.B k))) ∧
    ∃ τ : S ≃ₐ[K] S, (∀ i, τ (-O (.B i)) = -O (.B i)) ∧ τ (-O (.A k)) = -O (.A k) ∧
      ∀ i, k ≠ i → τ (-O (.A i)) = qBracket r (-O (.B k)) (-O (.A i)) := by
  have hs : ∀ i, k ≠ i → g.symm (O (.A i)) = qBracket r (O (.B k)) (O (.A i)) := fun i hi => by
    rw [AlgEquiv.symm_apply_eq, map_qBracket, gB, gN i hi, serre i hi]
  have hq : ∀ x y : S, -qBracket r (-x) y = qBracket r x y ∧
      qBracket r (-x) (-y) = qBracket r x y ∧ -qBracket r x (-y) = qBracket r x y := fun x y => by
    simp only [qBracket, neg_mul, mul_neg, smul_neg, neg_neg, sub_neg_eq_add]
    refine ⟨?_, trivial, ?_⟩ <;> module
  refine ⟨⟨g.trans σ, fun i => ?_, ?_, fun i hi => ?_⟩,
    ⟨g.symm.trans σ, fun i => ?_, ?_, fun i hi => ?_⟩⟩
  all_goals rw [AlgEquiv.trans_apply, map_neg, map_neg]
  · rw [gB, sB]
  · rw [gA, sA]
  · rw [gN i hi, map_qBracket, sN i hi, sB, (hq _ _).1, (hq _ _).2.1]
  · rw [(AlgEquiv.symm_apply_eq _).2 (gB i).symm, sB]
  · rw [(AlgEquiv.symm_apply_eq _).2 gA.symm, sA]
  · rw [hs i hi, map_qBracket, sN i hi, sB, (hq _ _).2.2, (hq _ _).2.1]

omit [CharZero K] in
/-- The q-commutator of the spherical DAHA is that of the operators. -/
private theorem coe_qBracket (x y : sphericalDAHA u w) :
    (qBracket (u : K) x y).1 = qBracket (u : K) x.1 y.1 :=
  @map_qBracket K _ (sphericalDAHA u w) _ _ (u : K)
    (Module.End K (symmetricPolynomials K)) _ _ _ _ AlgHom.algHomClass (sphericalDAHA u w).val x y

/-- The operator of a loop in the spherical DAHA. -/
private def op (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (l : Loop) : sphericalDAHA u w :=
  ⟨_, restrictedOperator_mem h l⟩

/-- The inverse of the twist of a B loop on the operators. -/
private theorem serre_op (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) {i k : Fin 3} (hi : k ≠ i) :
    qBracket (u : K) (op h (.B k)) (qBracket (u : K) (op h (.A i)) (op h (.B k))) = op h (.A i) :=
  Subtype.ext ((coe_qBracket _ _).trans
    ((congrArg (qBracket (u : K) (restrictedOperator h (.B k))) (coe_qBracket _ _)).trans
      (serre_restricted_B h hi.symm)))

/-- **The turns about the B curves.** For either order of the q-commutator there is an
automorphism fixing the negatives of the B operators and of the operator of `A k` and carrying
those of the other A operators to their q-commutators with that of `B k`. -/
theorem exists_algEquiv_negOperator_twist (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (k : Fin 3) {t : Loop → sphericalDAHA u w}
    (ht : ∀ l, (t l : Module.End K (symmetricPolynomials K)) = -restrictedOperator h l) :
    (∃ τ : sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w, (∀ i, τ (t (.B i)) = t (.B i)) ∧
      τ (t (.A k)) = t (.A k) ∧
      ∀ i, k ≠ i → τ (t (.A i)) = qBracket (u : K) (t (.A i)) (t (.B k))) ∧
    ∃ τ : sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w, (∀ i, τ (t (.B i)) = t (.B i)) ∧
      τ (t (.A k)) = t (.A k) ∧
      ∀ i, k ≠ i → τ (t (.A i)) = qBracket (u : K) (t (.B k)) (t (.A i)) := by
  rw [show t = fun l => -op h l from funext fun l => Subtype.ext (ht l)]
  exact (exists_algEquiv_sign h k).elim fun σ hσ =>
    twist_neg (O := op h) (u : K) (twistB h k) σ (twistB_generator h k).1
      (twistB_generator h k).2.1 (twistB_generator h k).2.2 (fun _ hi => serre_op h hi)
      hσ.1 hσ.2.1 hσ.2.2

end GenusTwoDAHA
