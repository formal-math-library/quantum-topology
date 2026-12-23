import Canon.Lemmas.ComplementaryLemmas.WeylCharacter.GLThree

/-!
# The q-analogue of a weight multiplicity of `GL₃`

Lusztig's q-analogue of the multiplicity of the weight zero in the adjoint representation of `GL₃`
is `1 + q`.
-/

open AddMonoidAlgebra (single)
open LaurentPolynomial RootPairing RootPairingExamples

noncomputable section

namespace ComplementaryLemmas.GLThree

theorem filter_isPos {d : DecidablePred gl3Base.IsPos} :
    @Finset.filter (Fin 6) gl3Base.IsPos d Finset.univ = positive := by
  ext i
  rw [Finset.mem_filter, gl3_isPos_iff]
  exact and_iff_right (Finset.mem_univ i)

theorem coroot'_apply (i : Fin 6) (x : ℤ × ℤ × ℤ) : gl3.coroot' i x =
    x.1 * (gl3Root i).1 + x.2.1 * (gl3Root i).2.1 + x.2.2 * (gl3Root i).2.2 := rfl

theorem sum_positive {A : Type*} [AddCommMonoid A] (f : Fin 6 → A) :
    ∑ i ∈ positive, f i = f 0 + f 1 + f 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

theorem prod_positive {A : Type*} [CommMonoid A] (f : Fin 6 → A) :
    ∏ i ∈ positive, f i = f 0 * f 1 * f 2 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    mul_assoc]

/-- The pairing of a weight of `GL₃` with the sum of the positive coroots. -/
theorem twoRhoCheckPairing_eq (a b c : ℤ) :
    gl3Base.twoRhoCheckPairing (a, b, c) = 2 * a - 2 * c := by
  rw [Base.twoRhoCheckPairing, filter_isPos, sum_positive, coroot'_apply, coroot'_apply,
    coroot'_apply]
  simp [gl3Root]
  ring

/-- The Hall–Littlewood alternant of `GL₃` at zero. -/
theorem hallLittlewoodAlternant_zero (t : ℤ[T;T⁻¹]) :
    gl3Base.hallLittlewoodAlternant t (0, 0, 0) = single (0, 0, 0) 1 *
      ((1 - single (-1, 1, 0) 1) * (1 - single (0, -1, 1) 1) * (1 - single (-1, 0, 1) 1)) := by
  have h₁ (i : Fin 6) : gl3.coroot' i (0, 0, 0) = 0 := map_zero (gl3.coroot' i)
  have h (k : Fin 6) : (∀ i, gl3Base.IsPos i → gl3.coroot' i (0, 0, 0) = 0 →
      gl3Base.IsPos (gl3.weylGroupToPerm (element k) i)) ↔ k = 0 := by
    simp only [h₁, forall_true_left, gl3_isPos_iff, toPerm_element]
    clear h₁
    revert k
    decide
  rw [Base.hallLittlewoodAlternant, finsum_eq, Finset.sum_eq_single 0
    (fun k _ hk => if_neg (mt (h k).1 hk)) fun h => absurd (Finset.mem_univ _) h,
    if_pos ((h 0).2 rfl), filter_isPos, prod_positive, ncard_inversionSet, weylDot_element,
    toPerm_element]
  simp only [h₁, if_true]
  change single (0, 0, 0) ((-1) ^ 0) * _ = _
  rw [pow_zero]
  rfl

/-- The coefficients of a monomial times three binomials. -/
theorem coeff_single_mul (v r₀ r₁ r₂ x : ℤ × ℤ × ℤ) (s t : ℤ[T;T⁻¹]) :
    AddMonoidAlgebra.coeff (single v s *
      ((1 - single r₀ t) * (1 - single r₁ t) * (1 - single r₂ t))) x =
      s * ((if v = x then 1 else 0) - t * ((if v + r₀ = x then 1 else 0) +
        (if v + r₁ = x then 1 else 0) + if v + r₂ = x then 1 else 0) +
        t ^ 2 * ((if v + r₀ + r₁ = x then 1 else 0) + (if v + r₀ + r₂ = x then 1 else 0) +
          if v + r₁ + r₂ = x then 1 else 0) - t ^ 3 * if v + r₀ + r₁ + r₂ = x then 1 else 0) := by
  have h : single v s * ((1 - single r₀ t) * (1 - single r₁ t) * (1 - single r₂ t)) =
      single v s - single (v + r₀) (s * t) - single (v + r₁) (s * t) - single (v + r₂) (s * t) +
        single (v + r₀ + r₁) (s * t * t) + single (v + r₀ + r₂) (s * t * t) +
          single (v + r₁ + r₂) (s * t * t) - single (v + r₀ + r₁ + r₂) (s * t * t * t) := by
    simp only [← AddMonoidAlgebra.single_mul_single]
    ring
  have h' (y : ℤ × ℤ × ℤ) (c : ℤ[T;T⁻¹]) :
      AddMonoidAlgebra.coeff (single y c) x = c * if y = x then 1 else 0 := by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, mul_boole]
  rw [h]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.coe_add,
    Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, h']
  ring

/-- The Hall–Littlewood alternant of `GL₃` at the highest root. -/
theorem hallLittlewoodAlternant_highest (t : ℤ[T;T⁻¹]) :
    gl3Base.hallLittlewoodAlternant t (1, 0, -1) =
      ∑ k, single (gl3Base.weylDot (element k) (1, 0, -1)) ((-1) ^ (![0, 1, 1, 2, 2, 3] k : ℕ)) *
        ((1 - single (-gl3Root (perm k 0)) t) * (1 - single (-gl3Root (perm k 1)) t) *
          (1 - single (-gl3Root (perm k 2)) t)) := by
  have h : ∀ i : Fin 6, gl3.coroot' i (1, 0, -1) ≠ 0 := by decide
  rw [Base.hallLittlewoodAlternant, finsum_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [if_pos fun i _ hi => absurd hi (h i), filter_isPos, prod_positive, ncard_inversionSet,
    toPerm_element, if_neg (h 0), if_neg (h 1), if_neg (h 2)]
  rfl

theorem coeff_highest (t : ℤ[T;T⁻¹]) :
    AddMonoidAlgebra.coeff (gl3Base.hallLittlewoodAlternant t (1, 0, -1)) (0, 0, 0) = -t - t ^ 2 ∧
      AddMonoidAlgebra.coeff (gl3Base.hallLittlewoodAlternant t (1, 0, -1)) (1, 0, -1) = 1 := by
  rw [hallLittlewoodAlternant_highest, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finset.sum_apply]
  simp only [coeff_single_mul, weylDot_element, Fin.sum_univ_six]
  constructor
  · simp (decide := true) only [if_true, if_false]
    simp
    ring
  · simp (decide := true) only [if_true, if_false]
    simp

theorem coeff_zero (t : ℤ[T;T⁻¹]) :
    AddMonoidAlgebra.coeff (gl3Base.hallLittlewoodAlternant t (0, 0, 0)) (0, 0, 0) = 1 ∧
      AddMonoidAlgebra.coeff (gl3Base.hallLittlewoodAlternant t (0, 0, 0)) (1, 0, -1) = 0 := by
  rw [hallLittlewoodAlternant_zero, coeff_single_mul, coeff_single_mul]
  constructor
  all_goals
    simp (decide := true) only [if_true, if_false]
    simp

/-- The sums of simple roots of `GL₃`. -/
theorem exists_eq_of_mem_closure {x : ℤ × ℤ × ℤ}
    (hx : x ∈ AddSubmonoid.closure (gl3.root '' gl3Base.support)) :
    ∃ m n : ℕ, x = ((m : ℤ), (n : ℤ) - m, -(n : ℤ)) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    have hi : i = 0 ∨ i = 1 := by simpa [gl3Base] using hi
    rcases hi with rfl | rfl
    · exact ⟨1, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
  | zero => exact ⟨0, 0, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, n, rfl⟩ := hx
    obtain ⟨m', n', rfl⟩ := hy
    refine ⟨m + m', n + n', ?_⟩
    ext <;> push_cast <;> simp <;> ring

/-- The dominant weights beneath the highest root of `GL₃` are the highest root and zero. -/
theorem eq_or_eq_of_dominant {μ : ℤ × ℤ × ℤ} (h : ∀ i ∈ gl3Base.support, 0 ≤ gl3.coroot' i μ)
    (h' : (1, 0, -1) - μ ∈ AddSubmonoid.closure (gl3.root '' gl3Base.support)) :
    μ = (1, 0, -1) ∨ μ = (0, 0, 0) := by
  obtain ⟨m, n, hmn⟩ := exists_eq_of_mem_closure h'
  have h₀ := h 0 (by simp [gl3Base])
  have h₁ := h 1 (by simp [gl3Base])
  obtain ⟨a, b, c⟩ := μ
  rw [coroot'_apply] at h₀ h₁
  simp [gl3Root] at h₀ h₁ hmn
  simp
  omega

/-- **The q-analogue of the multiplicity of the weight zero** in the adjoint representation of
`GL₃` is `1 + q`. -/
theorem apply_zero_of_isQAnalogExpansion {d : ℤ × ℤ × ℤ →₀ ℤ[T;T⁻¹]}
    (hd : gl3Base.IsQAnalogExpansion (1, 0, -1) d) : d (0, 0, 0) = 1 + T 2 := by
  have hsupp : d.support ⊆ {(1, 0, -1), (0, 0, 0)} := fun μ hμ => by
    have := eq_or_eq_of_dominant (hd.1 μ hμ).1 (hd.1 μ hμ).2
    simpa using this
  have h := hd.2
  rw [Finsupp.sum_of_support_subset d hsupp _ (fun μ _ => by rw [mul_zero, zero_smul]),
    Finset.sum_insert (by decide), Finset.sum_singleton, weylAlternant_eq] at h
  rw [show ((1, 0, -1) - (1, 0, -1) : ℤ × ℤ × ℤ) = (0, 0, 0) from rfl,
    show ((1, 0, -1) - (0, 0, 0) : ℤ × ℤ × ℤ) = (1, 0, -1) from rfl, twoRhoCheckPairing_eq,
    twoRhoCheckPairing_eq] at h
  have h₀ := congrArg (fun x => AddMonoidAlgebra.coeff x (0, 0, 0)) h
  have h₁ := congrArg (fun x => AddMonoidAlgebra.coeff x (1, 0, -1)) h
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.coe_add,
    Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
    coeff_highest, coeff_zero] at h₀ h₁
  simp (decide := true) only [if_true, if_false] at h₀ h₁
  have e₁ : d (1, 0, -1) = 1 := by simpa using h₁.symm
  have e₀ : T (-4) * d (0, 0, 0) = T (-2) + T (-4) := by
    rw [e₁, show -(2 * 0 - 2 * 0 : ℤ) = 0 by norm_num, show -(2 * 1 - 2 * -1 : ℤ) = -4 by norm_num,
      T_zero, smul_eq_mul, smul_eq_mul, T_pow, show ((2 : ℕ) : ℤ) * -2 = -4 by norm_num] at h₀
    linear_combination -h₀
  calc d (0, 0, 0) = T 4 * (T (-4) * d (0, 0, 0)) := by
        rw [← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
    _ = 1 + T 2 := by
        rw [e₀, mul_add, ← T_add, ← T_add, add_neg_cancel, T_zero, add_comm]
        norm_num

/-- The q-analogue of the multiplicity of the weight zero is not the multiplicity two. -/
theorem qAnalogWeightMultiplicity_ne_two :
    gl3Base.qAnalogWeightMultiplicity (1, 0, -1) 0 ≠ 2 := by
  rw [Base.qAnalogWeightMultiplicity]
  split_ifs with h
  · intro h'
    have h₂ : (1 : ℤ[T;T⁻¹]) + T 2 = 1 + T 0 :=
      (apply_zero_of_isQAnalogExpansion h.2.choose_spec).symm.trans
        (h'.trans (by rw [T_zero, one_add_one_eq_two]))
    have h₃ := congrArg (fun x => AddMonoidAlgebra.coeff x 0) (add_left_cancel h₂)
    simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h₃
    exact absurd h₃ (by decide)
  · intro h'
    have h₂ := congrArg (eval₂ (RingHom.id ℤ) 1) h'
    rw [map_zero, map_ofNat] at h₂
    exact absurd h₂ (by decide)

end ComplementaryLemmas.GLThree
