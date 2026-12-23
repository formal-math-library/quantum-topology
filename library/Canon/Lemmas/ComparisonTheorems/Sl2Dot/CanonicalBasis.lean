/-
Lusztig's canonical basis of idempotented quantum `sl₂` is the known list.
-/
import Canon.Lemmas.ComparisonTheorems.Sl2Dot.Gram
import Canon.Lemmas.ComparisonTheorems.Sl2Dot.Spanning
import Canon.Lemmas.Crystal.GlobalBasis
import Canon.Lemmas.QuantumGroup.IdempotentedCanonicalFamily
import Canon.Lemmas.QuantumGroup.IdempotentedReorder

/-!
# The canonical basis of `U̇(sl₂)`

For the root datum of `sl₂` Lusztig's canonical basis of the idempotented quantum group, given by
his characterisation, is the list of the elements `E^(a) F^(b) 1_n` with `n ≤ b - a` and
`F^(b) E^(a) 1_n` with `n ≥ b - a`.  The listed elements belong to the basis, they generate the
integral form and they are almost orthonormal for Lusztig's form, and such a family is the whole
basis.

## Main results

* `ComparisonTheorems.Sl2Dot.mem_canonicalBasis_iff`: the characterisation of the basis written out for
  `sl₂`.
* `ComparisonTheorems.Sl2Dot.canonicalBasis_eq_range_listed`,
  `ComparisonTheorems.Sl2Dot.mem_canonicalBasis_iff_exists_divWord`: the basis of a weight space is the
  list.
* `ComparisonTheorems.Sl2Dot.image_toUdot_canonicalBasis`: the image of the basis in `U̇(sl₂)`.
-/

namespace ComparisonTheorems.Sl2Dot

open QuantumGroup QuantumGroup.UdotSl2 QuantumGroup.UdotOver

variable (C : CartanDatum (Fin 1))

/-- The simple coroot and the simple root of `sl₂` pair to the entry `2` of the Cartan matrix. -/
theorem coroot_root (i j : Fin 1) : coroot i (root j) = C.cartan i j := by
  rw [Subsingleton.elim j i, C.cartan_diag]
  rfl

/-- The class of `E^(a) F^(b)` in `U̇ 1_lam`. -/
noncomputable def classEF (lam : ℤ) (a b : ℕ) :
    From C root coroot (RatFunc ℚ) Udot.indeterminate lam :=
  mkFrom C root coroot (RatFunc ℚ) Udot.indeterminate lam
    (divWordFree C (RatFunc ℚ) Udot.indeterminate [(1, 0, a), (-1, 0, b)])

/-- The element `E^(a) F^(b) 1_lam` attached to two divided powers of the generator of `'f`. -/
theorem plusMinus_dividedPower (lam : ℤ) (a b : ℕ) :
    Udot.plusMinus C root coroot lam
        (dividedPowerB (Udot.indeterminate ^ C.d 0) (FreeAlgebra.ι (RatFunc ℚ) 0) a)
        (dividedPowerB (Udot.indeterminate ^ C.d 0) (FreeAlgebra.ι (RatFunc ℚ) 0) b) =
      classEF C lam a b := by
  rw [Udot.plusMinus, classEF, map_dividedPower, map_dividedPower, Udot.side, Udot.side,
    FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  simp [divWordFree]

/-- A monomial of the free algebra on one letter is a multiple of a divided power. -/
theorem word_eq_smul_dividedPower (w : List (Fin 1)) :
    LusztigFree.word w = (qFactorial (Udot.indeterminate ^ C.d 0) w.length : RatFunc ℚ) •
      dividedPowerB (Udot.indeterminate ^ C.d 0) (FreeAlgebra.ι (RatFunc ℚ) 0) w.length := by
  have hw : w = List.replicate w.length 0 :=
    List.eq_replicate_length.2 fun b _ => Subsingleton.elim b 0
  have h : LusztigFree.word w = FreeAlgebra.ι (RatFunc ℚ) (0 : Fin 1) ^ w.length :=
    (congrArg LusztigFree.word hw).trans (Udot.lusztigWord_replicate 0 w.length)
  rw [h, dividedPowerB, smul_smul, Ring.mul_inverse_cancel, one_smul]
  exact (qFactorial_X_pow_ne_zero (C.d_pos 0) w.length).isUnit

/-- The combinations of the elements `x⁺ y⁻ 1_lam`, with `x` and `y` monomials shorter than `a` and
`b`, are the combinations of the `E^(a') F^(b') 1_lam` with `a' < a` and `b' < b`. -/
theorem span_plusMinus_word (lam : ℤ) (a b : ℕ) :
    Submodule.span (RatFunc ℚ) {z | ∃ w w' : List (Fin 1), w.length < a ∧ w'.length < b ∧
        z = Udot.plusMinus C root coroot lam (LusztigFree.word w) (LusztigFree.word w')} =
      Submodule.span (RatFunc ℚ) {z | ∃ a' b' : ℕ, a' < a ∧ b' < b ∧ z = classEF C lam a' b'} := by
  have key : ∀ w w' : List (Fin 1),
      Udot.plusMinus C root coroot lam (LusztigFree.word w) (LusztigFree.word w') =
        ((qFactorial (Udot.indeterminate ^ C.d 0) w.length : RatFunc ℚ) *
          qFactorial (Udot.indeterminate ^ C.d 0) w'.length) •
            classEF C lam w.length w'.length := by
    intro w w'
    rw [word_eq_smul_dividedPower C w, word_eq_smul_dividedPower C w', Udot.plusMinus, map_smul,
      map_smul, smul_mul_smul_comm, mkFrom_smul, ← plusMinus_dividedPower, Udot.plusMinus]
  have hne : ∀ n : ℕ, (qFactorial (Udot.indeterminate ^ C.d 0) n : RatFunc ℚ) ≠ 0 :=
    qFactorial_X_pow_ne_zero (C.d_pos 0)
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨w, w', hw, hw', rfl⟩
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, hw, hw', rfl⟩)
  · rintro _ ⟨a', b', ha, hb, rfl⟩
    have h := key (List.replicate a' 0) (List.replicate b' 0)
    rw [List.length_replicate, List.length_replicate] at h
    rw [SetLike.mem_coe, ← inv_smul_smul₀ (mul_ne_zero (hne a') (hne b')) (classEF C lam a' b'),
      ← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, by simpa, by simpa, rfl⟩)

/-- The conditions of Lusztig's characterisation, written out for `sl₂`: `β` is fixed by the bar
involution, `(β, β)` has an expansion in `1 + q ℤ[[q]]`, and for some `a`, `b` the difference
`β - E^(a) F^(b) 1_lam` is a combination of the `E^(a') F^(b') 1_lam` with `a' < a` and `b' < b`. -/
def IsCanonical {lam mu : ℤ} (β : AUdot.Hom C root coroot lam mu) : Prop :=
  Udot.bar C root coroot lam mu β.1 = β.1 ∧
    IsOnePlusExpansion (Udot.form C root coroot lam mu β.1 β.1) ∧
      ∃ a b : ℕ, β.1.1 - classEF C lam a b ∈ Submodule.span (RatFunc ℚ)
        {z | ∃ a' b' : ℕ, a' < a ∧ b' < b ∧ z = classEF C lam a' b'}

/-- An element with these properties belongs to Lusztig's canonical basis. -/
theorem IsCanonical.mem_canonicalBasis {lam mu : ℤ} {β : AUdot.Hom C root coroot lam mu}
    (h : IsCanonical C β) : β ∈ AUdot.canonicalBasis C root coroot lam mu := by
  obtain ⟨hbar, hnorm, a, b, hlead⟩ := h
  have hmem : ∀ n : ℕ,
      dividedPowerB (Udot.indeterminate ^ C.d 0) (FreeAlgebra.ι (RatFunc ℚ) (0 : Fin 1)) n ∈
        Submodule.span (RatFunc ℚ)
          {a | ∃ w : List (Fin 1), w.length = n ∧ a = LusztigFree.word w} := fun n =>
    Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨List.replicate n 0, List.length_replicate, (Udot.lusztigWord_replicate 0 n).symm⟩)
  have hb : ∀ n : ℕ, LusztigAlgebraB.mk C
      (dividedPowerB (Udot.indeterminate ^ C.d 0) (FreeAlgebra.ι (RatFunc ℚ) (0 : Fin 1)) n) ∈
        LusztigAlgebraB.canonicalBasis C := fun n => by
    rw [map_dividedPower]
    exact LusztigAlgebraB.dividedPower_theta_mem_canonicalBasis C 0 n
  refine ⟨coroot_root C, hbar, hnorm, a, b, _, _, hmem a, hmem b, hb a, hb b, ?_⟩
  rw [span_plusMinus_word, plusMinus_dividedPower]
  exact hlead

/-- The bar involution fixes the products of divided powers. -/
theorem bar_divWord {lam mu : ℤ} (w : List (ℤˣ × Fin 1 × ℕ)) (hw : lam + Udot.wtDiv root w = mu) :
    Udot.bar C root coroot lam mu (AUdot.divWord C root coroot w lam mu hw).1 =
      (AUdot.divWord C root coroot w lam mu hw).1 :=
  Subtype.ext ((Udot.barFrom_mkFrom C root coroot lam _).trans
    (congrArg _ (Udot.bar_divWordFree C w)))

/-- The listed elements satisfy the conditions of Lusztig's characterisation. -/
theorem isCanonical_listed (lam mu : ℤ) (p : Exponents lam mu) :
    IsCanonical C (listed C lam mu p) := by
  unfold listed
  split_ifs with h
  · refine ⟨bar_divWord C _ _, ?_, p.1.1, p.1.2, ?_⟩
    · rw [Udot.form_eq_lusztigForm (coroot_root C)]
      exact Udot.TensorRep.isOnePlusExpansion_tensorForm_rep_divWordFree_EF_vac C coroot lam 0 _ _ h
    · rw [show (AUdot.divWord C root coroot _ lam mu p.wtDiv_EF).1.1 = classEF C lam p.1.1 p.1.2
        from rfl, sub_self]
      exact zero_mem _
  · refine ⟨bar_divWord C _ _, ?_, p.1.1, p.1.2, ?_⟩
    · rw [Udot.form_eq_lusztigForm (coroot_root C)]
      exact Udot.TensorRep.isOnePlusExpansion_tensorForm_rep_divWordFree_FE_vac C coroot lam 0 _ _
        (not_le.1 h).le
    · rw [← span_plusMinus_word, ← plusMinus_dividedPower]
      exact Udot.mkFrom_divWordFree_FE_sub_mem C root coroot lam 0 p.1.1 p.1.2

/-- The listed elements lie in Lusztig's canonical basis. -/
theorem listed_mem_canonicalBasis (lam mu : ℤ) (p : Exponents lam mu) :
    listed C lam mu p ∈ AUdot.canonicalBasis C root coroot lam mu :=
  (isCanonical_listed C lam mu p).mem_canonicalBasis

open Crystal (regularAtZero evalZero) in
/-- Lusztig's form on two different listed elements of one weight space is regular at `q = 0` and
vanishes there. -/
theorem form_listed_of_ne (lam mu : ℤ) {p p' : Exponents lam mu} (hp : p ≠ p') :
    Udot.form C root coroot lam mu (listed C lam mu p).1 (listed C lam mu p').1 ∈ regularAtZero ∧
      evalZero (Udot.form C root coroot lam mu (listed C lam mu p).1 (listed C lam mu p').1) =
        0 := by
  have hab : (p.1.1 : ℤ) - p.1.2 = p'.1.1 - p'.1.2 := by
    have h1 := p.2
    have h2 := p'.2
    omega
  have ha : p.1.1 ≠ p'.1.1 := fun e => hp (Subtype.ext (Prod.ext e (by omega)))
  by_cases h : lam ≤ (p.1.2 : ℤ) - p.1.1
  · rw [listed, listed, if_pos h, if_pos (by omega)]
    exact form_EF_EF C root coroot (coroot_root C) 0 ha lam mu p.wtDiv_EF p'.wtDiv_EF h
  · rw [listed, listed, if_neg h, if_neg (by omega)]
    exact form_FE_FE C root coroot (coroot_root C) 0 ha lam mu p.wtDiv_FE p'.wtDiv_FE
      (not_le.1 h).le

/-- For the root datum of `sl₂` Lusztig's canonical basis of the weight space `1_mu U̇ 1_lam` is the
set of the listed elements. -/
theorem canonicalBasis_eq_range_listed (hd : C.d 0 = 1) (lam mu : ℤ) :
    AUdot.canonicalBasis C root coroot lam mu = Set.range (listed C lam mu) := by
  classical
  refine Set.Subset.antisymm (fun β hβ => ?_)
    (Set.range_subset_iff.2 (listed_mem_canonicalBasis C lam mu))
  have hreg : ∀ p p' : Exponents lam mu,
      Udot.form C root coroot lam mu (listed C lam mu p).1 (listed C lam mu p').1 ∈
        Crystal.regularAtZero := by
    intro p p'
    by_cases hp : p = p'
    · subst hp
      exact (isCanonical_listed C lam mu p).2.1.mem_regularAtZero
    · exact (form_listed_of_ne C lam mu hp).1
  choose G hG using fun p p' => exists_ofPowerSeries_eq_of_mem_regularAtZero (hreg p p')
  have hcoeff : ∀ p p', PowerSeries.constantCoeff (G p p') = Crystal.evalZero
      (Udot.form C root coroot lam mu (listed C lam mu p).1 (listed C lam mu p').1) := by
    intro p p'
    have h1 := coeff_zero_of_mem_regularAtZero (hreg p p')
    have h2 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (G p p') 0
    rw [Nat.cast_zero, ← hG, h1] at h2
    rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  obtain ⟨p, hp⟩ := AUdot.exists_eq_of_mem_canonicalBasis C root coroot
    (listed_mem_canonicalBasis C lam mu) (span_range_listed C hd lam mu) hG
    (fun p p' h => (hcoeff p p').trans (form_listed_of_ne C lam mu h).2)
    (fun p => (hcoeff p p).trans (isCanonical_listed C lam mu p).2.1.evalZero_eq_one) hβ
  exact ⟨p, hp.symm⟩

/-- Lusztig's characterisation of the canonical basis for `sl₂`: an element `β` of
`1_mu (AU̇) 1_lam` belongs to it exactly when `β` is fixed by the bar involution, `(β, β)` has an
expansion in `1 + q ℤ[[q]]`, and for some `a`, `b` the difference `β - E^(a) F^(b) 1_lam` is a
combination of the `E^(a') F^(b') 1_lam` with `a' < a` and `b' < b`. -/
theorem mem_canonicalBasis_iff (hd : C.d 0 = 1) {lam mu : ℤ}
    (β : AUdot.Hom C root coroot lam mu) :
    β ∈ AUdot.canonicalBasis C root coroot lam mu ↔
      Udot.bar C root coroot lam mu β.1 = β.1 ∧
      IsOnePlusExpansion (Udot.form C root coroot lam mu β.1 β.1) ∧
      ∃ a b : ℕ, β.1.1 - classEF C lam a b ∈ Submodule.span (RatFunc ℚ)
        {z | ∃ a' b' : ℕ, a' < a ∧ b' < b ∧ z = classEF C lam a' b'} := by
  refine ⟨fun h => ?_, IsCanonical.mem_canonicalBasis C⟩
  rw [canonicalBasis_eq_range_listed C hd] at h
  obtain ⟨p, rfl⟩ := h
  exact isCanonical_listed C lam mu p

/-- For `n = b - a` the elements `E^(a) F^(b) 1_n` and `F^(b) E^(a) 1_n` are the same. -/
theorem divWord_EF_eq_FE (hd : C.d 0 = 1) (a b : ℕ) {lam mu : ℤ} (hn : lam = (b : ℤ) - a)
    (hw : lam + Udot.wtDiv root [((1 : ℤˣ), (0 : Fin 1), a), ((-1 : ℤˣ), (0 : Fin 1), b)] = mu)
    (hw' : lam + Udot.wtDiv root [((-1 : ℤˣ), (0 : Fin 1), b), ((1 : ℤˣ), (0 : Fin 1), a)] = mu) :
    AUdot.divWord C root coroot _ lam mu hw = AUdot.divWord C root coroot _ lam mu hw' := by
  have hq : ∀ i : ℕ, Sl2Dot.qNum Sl2Dot.q ((i : ℤ) + 1) ≠ 0 := fun i =>
    Sl2Dot.qNum_q_ne_zero (by omega)
  refine Subtype.ext (toUdot_injective C hd lam mu (Sl2Dot.Udot.incl_injective ?_))
  refine (incl_toUdot_divWord C hd _ lam mu hw).trans
    (Eq.trans ?_ (incl_toUdot_divWord C hd _ lam mu hw').symm)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, letter_one,
    letter_neg_one, hn, Sl2Dot.divPow_eq]
  exact Sl2Dot.rels.divPow_e_mul_divPow_f_mul_p_sub Sl2Dot.q_ne_zero Sl2Dot.q_sub_inv_ne_zero hq a b

/-- Lusztig's canonical basis of `1_mu U̇ 1_lam` consists exactly of the elements
`E^(a) F^(b) 1_lam` with `lam ≤ b - a` and `F^(b) E^(a) 1_lam` with `lam ≥ b - a`. -/
theorem mem_canonicalBasis_iff_exists_divWord (hd : C.d 0 = 1) {lam mu : ℤ}
    (β : AUdot.Hom C root coroot lam mu) :
    β ∈ AUdot.canonicalBasis C root coroot lam mu ↔
      (∃ (a b : ℕ) (hw : lam + Udot.wtDiv root [((1 : ℤˣ), (0 : Fin 1), a),
          ((-1 : ℤˣ), (0 : Fin 1), b)] = mu),
        lam ≤ (b : ℤ) - a ∧ β = AUdot.divWord C root coroot _ lam mu hw) ∨
      ∃ (a b : ℕ) (hw : lam + Udot.wtDiv root [((-1 : ℤˣ), (0 : Fin 1), b),
          ((1 : ℤˣ), (0 : Fin 1), a)] = mu),
        (b : ℤ) - a ≤ lam ∧ β = AUdot.divWord C root coroot _ lam mu hw := by
  rw [canonicalBasis_eq_range_listed C hd]
  constructor
  · rintro ⟨p, rfl⟩
    by_cases h : lam ≤ (p.1.2 : ℤ) - p.1.1
    · exact Or.inl ⟨_, _, p.wtDiv_EF, h, if_pos h⟩
    · exact Or.inr ⟨_, _, p.wtDiv_FE, (not_le.1 h).le, if_neg h⟩
  · rintro (⟨a, b, hw, h, rfl⟩ | ⟨a, b, hw, h, rfl⟩)
    · exact ⟨⟨(a, b), by rw [← hw, wtDiv_EF]⟩, if_pos h⟩
    · refine ⟨⟨(a, b), by rw [← hw, wtDiv_FE]⟩, ?_⟩
      by_cases h' : lam ≤ (b : ℤ) - a
      · exact (if_pos h').trans (divWord_EF_eq_FE C hd a b (le_antisymm h' h) _ _)
      · exact if_neg h'

/-- The isomorphism from the idempotented quantum group of the root datum of `sl₂` to `U̇(sl₂)` maps
Lusztig's canonical basis onto the list of the elements `E^(a) F^(b) 1_n` with `n ≤ b - a` and
`F^(b) E^(a) 1_n` with `n ≥ b - a`. -/
theorem image_toUdot_canonicalBasis (hd : C.d 0 = 1) :
    {x | ∃ lam mu : ℤ, ∃ β ∈ AUdot.canonicalBasis C root coroot lam mu,
        toUdot C hd lam mu β.1 = x} =
      (fun x : Sl2Dot.integralForm => (x : Sl2Dot.Udot)) '' Sl2Dot.canonicalBasis := by
  refine Sl2Dot.Udot.incl_injective.image_injective ?_
  rw [Sl2Dot.image_incl_canonicalBasis]
  ext y
  constructor
  · rintro ⟨_, ⟨lam, mu, β, hβ, rfl⟩, rfl⟩
    rw [canonicalBasis_eq_range_listed C hd] at hβ
    obtain ⟨p, rfl⟩ := hβ
    exact ⟨_, (incl_toUdot_listed C hd lam mu p).symm⟩
  · rintro ⟨⟨b, a, n⟩, rfl⟩
    exact ⟨_, ⟨n, _, _, listed_mem_canonicalBasis C n _ ⟨(a, b), rfl⟩, rfl⟩,
      incl_toUdot_listed C hd n _ _⟩

end ComparisonTheorems.Sl2Dot
