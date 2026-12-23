/-
The category of quantum `sl₂` at a level, with its parity grading and its fermion.
-/
import Canon.Bridge.Proofs.SpinModular.Grading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Category

/-!
# The category of quantum `sl₂` at a level

The category `Sl2Level k` is modular at every level.  Its simple classes are the weights
`0, …, k`, they are self-dual, the parity of the weight is a grading, and the weight `k` squares
to the unit.  For `k ≡ 2` modulo `4` its twist is `-1`.

## Main definitions and results

* `Canon.Sl2Level.fusionVector_eq_ite`: the Clebsch–Gordan rule at a level.
* `Canon.Sl2Level.isModularCategory_level`
* `Canon.Sl2Level.classEquiv`: the simple classes are the weights.
* `Canon.Sl2Level.isDegree_parity`
* `Canon.Sl2Level.nonempty_simpleObj_top_tensor_iso`, `Canon.Sl2Level.twistScalar_simpleObj_top`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.Sl2Level

variable {k : ℕ}

/-- The weights that occur in the product of two weights at a level. -/
theorem fusionVector_eq_ite : ∀ {a : ℕ}, a ≤ k → ∀ {b c : ℕ}, b ≤ k → c ≤ k →
    fusionVector k a b c = if (a + b + c) % 2 = 0 ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧
      a + b + c ≤ 2 * k then 1 else 0
  | 0, _, b, c, hb, hc => by
    rw [fusionVector]
    split_ifs <;> omega
  | 1, ha, b, c, hb, hc => by
    rw [fusionVector, stepVector]
    split_ifs <;> omega
  | a + 2, ha, b, c, hb, hc => by
    rw [fusionVector, stepVector, if_pos hc, fusionVector_eq_ite (by omega) hb hc]
    rcases Nat.eq_zero_or_pos c with h0 | h0 <;> rcases Nat.lt_or_ge c k with h1 | h1
    · rw [if_pos h0, if_pos (by omega), fusionVector_eq_ite (by omega) hb (by omega)]
      split_ifs <;> omega
    · rw [if_pos h0, if_neg (by omega)]
      split_ifs <;> omega
    · rw [if_neg (by omega), if_pos (by omega), fusionVector_eq_ite (by omega) hb (by omega),
        fusionVector_eq_ite (by omega) hb (by omega)]
      split_ifs <;> omega
    · rw [if_neg (by omega), if_neg (by omega), fusionVector_eq_ite (by omega) hb (by omega)]
      split_ifs <;> omega

/-- The category of quantum `sl₂` at any level is modular. -/
theorem isModularCategory_level (k : ℕ) : IsModularCategory ℂ (Sl2Level k) := by
  refine isModularCategory fun a ha => ?_
  have h0 : 0 < (a : ℕ) := Nat.pos_of_ne_zero fun h => ha (Fin.ext h)
  have hk : (a : ℕ) ≤ k := Nat.lt_succ_iff.1 a.2
  rcases Nat.lt_or_ge (a : ℕ) k with hlt | hge
  · refine ⟨⟨1, by omega⟩, ⟨a + 1, by omega⟩, ?_, ?_⟩
    · rw [fusionVector_eq_ite hk (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
      exact one_ne_zero
    · rintro ⟨t, ht⟩
      push_cast at ht
      have e : (4 * ((k : ℤ) + 2)) ∣ 2 * (a : ℕ) := ⟨-t, by linarith⟩
      have := Int.le_of_dvd (by omega) e
      omega
  · refine ⟨⟨1, by omega⟩, ⟨k - 1, by omega⟩, ?_, ?_⟩
    · rw [fusionVector_eq_ite hk (by simp; omega) (by simp), if_pos (by simp; omega)]
      exact one_ne_zero
    · have hak : (a : ℕ) = k := by omega
      rintro ⟨t, ht⟩
      rw [hak, show (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 by omega] at ht
      push_cast at ht
      have e : (4 * ((k : ℤ) + 2)) ∣ 2 * (k : ℤ) + 4 := ⟨t, by linarith⟩
      have := Int.le_of_dvd (by omega) e
      omega

/-- The simple classes are the weights `0, …, k`. -/
def classEquiv (k : ℕ) : Fin (k + 1) ≃ SimpleClass (Sl2Level k) :=
  Equiv.ofBijective
    (fun a => @SimpleClass.mk _ _ _ (simpleObj k a) ((isSplittingFamily k).simple a)) <| by
    have h := isSplittingFamily k
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · by_contra hne
      have := h.simple a
      have := h.simple b
      obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 hab
      exact h.id_ne_zero a (by rw [← e.hom_inv_id, h.eq_zero a b hne e.hom, zero_comp])
    · obtain ⟨X, hX, rfl⟩ := c.mk_surjective
      obtain ⟨a, ⟨e⟩⟩ := h.exists_iso_of_simple X
      have := h.simple a
      exact ⟨a, SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩

instance finite_simpleClass (k : ℕ) : Finite (SimpleClass (Sl2Level k)) :=
  Finite.of_equiv _ (classEquiv k)

/-- The representative of a weight is its simple object. -/
theorem rep_classEquiv_iso (a : Fin (k + 1)) :
    Nonempty ((classEquiv k a).rep ≅ simpleObj k a) :=
  have := (isSplittingFamily k).simple a
  SimpleClass.rep_mk (simpleObj k a)

/-- The dimension of the class of a weight. -/
theorem qdim_rep_classEquiv (a : Fin (k + 1)) :
    qdim ℂ (classEquiv k a).rep = qNat (param k) (a + 1) := by
  rw [← qdim_simpleObj, qdim_congr (rep_classEquiv_iso a).some]

/-- The twist of the class of a weight. -/
theorem twistScalar_rep_classEquiv (a : Fin (k + 1)) :
    twistScalar ℂ (classEquiv k a).rep = twistValue k a := by
  rw [← twistScalar_simpleObj, twistScalar_congr (rep_classEquiv_iso a).some]

/-- The class of weight zero is that of the unit. -/
theorem classEquiv_zero (k : ℕ) : classEquiv k 0 = unitClass ℂ (Sl2Level k) := by
  have := (isSplittingFamily k).simple 0
  have := simple_unit ℂ (C := Sl2Level k)
  exact SimpleClass.mk_eq_mk_iff.2 (simpleObj_zero_iso_unit k)

/-- The multiplicities in the products of the classes. -/
theorem multiplicity_classEquiv (a b c : Fin (k + 1)) :
    (multiplicity ℂ ((classEquiv k a).rep ⊗ (classEquiv k b).rep) (classEquiv k c) : ℤ) =
      fusionVector k a b c := by
  rw [← multiplicity_simpleObj_tensor a b c,
    multiplicity_congr ℂ ((rep_classEquiv_iso a).some ⊗ᵢ (rep_classEquiv_iso b).some)]
  rfl

/-- Every weight is its own dual. -/
theorem dualClass_classEquiv (a : Fin (k + 1)) :
    GrothendieckRing.dualClass ℂ (classEquiv k a) = classEquiv k a := by
  have h := multiplicity_classEquiv a a (0 : Fin (k + 1))
  rw [classEquiv_zero, multiplicity_unitClass, Fin.val_zero,
    fusionVector_eq_ite (Nat.lt_succ_iff.1 a.2) (Nat.lt_succ_iff.1 a.2) (Nat.zero_le _),
    if_pos (show ((a : ℕ) + a + 0) % 2 = 0 ∧ (a : ℕ) ≤ a + 0 ∧ (a : ℕ) ≤ a + 0 ∧ 0 ≤ (a : ℕ) + a ∧
      (a : ℕ) + a + 0 ≤ 2 * k by omega)] at h
  by_contra hne
  rw [if_neg hne] at h
  exact one_ne_zero h.symm

/-- The simple objects are their own right duals. -/
theorem nonempty_rightDual_simpleObj_iso (a : Fin (k + 1)) :
    Nonempty ((simpleObj k a)ᘁ ≅ simpleObj k a) := by
  obtain ⟨e⟩ := (GrothendieckRing.dualClass_eq_iff ℂ _ _).1 (dualClass_classEquiv a)
  obtain ⟨r⟩ := rep_classEquiv_iso a
  exact ⟨rightDualMapIso r ≪≫ e ≪≫ r⟩

/-- The degree of a class: the sign of the parity of its weight. -/
def parity (k : ℕ) (s : SimpleClass (Sl2Level k)) : Additive ℤˣ :=
  Additive.ofMul ((-1) ^ ((classEquiv k).symm s : ℕ))

@[simp]
theorem parity_classEquiv (a : Fin (k + 1)) :
    parity k (classEquiv k a) = Additive.ofMul ((-1) ^ (a : ℕ)) := by
  rw [parity, Equiv.symm_apply_apply]

/-- The parity of the weight is a grading. -/
theorem isDegree_parity (k : ℕ) : SpinModular.IsDegree ℂ (parity k) := by
  intro s t u h
  obtain ⟨a, rfl⟩ := (classEquiv k).surjective s
  obtain ⟨b, rfl⟩ := (classEquiv k).surjective t
  obtain ⟨c, rfl⟩ := (classEquiv k).surjective u
  simp only [parity_classEquiv]
  rw [← Nat.cast_ne_zero (R := ℤ), multiplicity_classEquiv,
    fusionVector_eq_ite (Nat.lt_succ_iff.1 a.2) (Nat.lt_succ_iff.1 b.2) (Nat.lt_succ_iff.1 c.2)]
    at h
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
  rw [← ofMul_mul, ← pow_add]
  exact congrArg Additive.ofMul (pow_eq_pow_of_modEq (show (c : ℕ) ≡ (a : ℕ) + b [MOD 2] by
    unfold Nat.ModEq; omega) (by decide))

/-- The weight `k` squares to the unit. -/
theorem nonempty_simpleObj_top_tensor_iso (k : ℕ) :
    Nonempty (simpleObj k (Fin.last k) ⊗ simpleObj k (Fin.last k) ≅ 𝟙_ (Sl2Level k)) := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Sl2Level k)
  refine GrothendieckRing.nonempty_iso_of_classOf_eq (k := ℂ) ?_
  rw [GrothendieckRing.classOf_tensor, ← weightClass_eq, Fin.val_last,
    weightClass_mul k (Nat.le_succ k) le_rfl, ← GrothendieckRing.one_eq_classOf,
    ← weightClass_zero k, Finset.sum_eq_single (0 : Fin (k + 1))]
  · rw [Fin.val_zero, fusionVector_eq_ite le_rfl le_rfl (Nat.zero_le _), if_pos (by omega),
      one_smul]
  · intro c _ hc
    have hc0 : (c : ℕ) ≠ 0 := fun h => hc (Fin.ext h)
    rw [fusionVector_eq_ite le_rfl le_rfl (Nat.lt_succ_iff.1 c.2), if_neg (by omega), zero_smul]
  · simp

/-- For `k ≡ 2` modulo `4` the weight `k` has twist `-1`. -/
theorem twistScalar_simpleObj_top (hk : k % 4 = 2) :
    twistScalar ℂ (simpleObj k (Fin.last k)) = -1 := by
  rw [twistScalar_simpleObj, twistValue, Fin.val_last]
  obtain ⟨m, hm⟩ : ∃ m, k = 4 * m + 2 := ⟨k / 4, by omega⟩
  have h2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 1))
  rw [show (Real.pi : ℂ) * Complex.I * ((k : ℂ) * ((k : ℂ) + 2)) / (2 * ((k : ℂ) + 2)) =
      ((2 * m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) by
    field_simp
    rw [hm]
    push_cast
    ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Odd.neg_one_pow ⟨m, rfl⟩]

end Canon.Sl2Level

end
