import Canon.Lemmas.Links3.Coxeter.Parabolic
import Canon.RepresentationTheory.Soergel.FreeMonodromic

/-!
# The right action on the antispherical module

Every element of a Coxeter group `W` is in exactly one way a product `u y` of an element `u` of the
standard parabolic subgroup `W_J` and a shortest representative `y` of a coset `W_J y`. Hence
`N_1 h_{s₁} ⋯ h_{s_r} = (−v)^{ℓ(u)} N_y` in the antispherical module for a reduced word
`(s₁, …, s_r)` of `u y`.

* `ComplementaryLemmas.Antispherical.foldl_operator`: this formula.
* `ComplementaryLemmas.Antispherical.operator_operator`: the quadratic relation of the operators `h_s`.
-/

noncomputable section

open CoxeterSystem LaurentPolynomial

namespace ComplementaryLemmas.Antispherical

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {J : Set B}

/-! ### Shortest representatives -/

/-- Lengths add in the product of an element of `W_J` and a shortest representative. -/
theorem length_mul {u y : W} (hu : u ∈ cs.parabolicSubgroup J) (hy : y ∈ cs.minRightCosetReps J) :
    cs.length (u * y) = cs.length u + cs.length y := by
  have h := Published3.Coxeter.length_mul_of_le cs (T := J) (w := y⁻¹) (u := u⁻¹)
    (fun v hv ↦ by
      have := hy v⁻¹ (inv_mem hv)
      rw [← cs.length_inv y, ← cs.length_inv (v⁻¹ * y)] at this
      simpa using this) (inv_mem hu)
  rw [← cs.length_inv (u * y), mul_inv_rev, h, cs.length_inv, cs.length_inv, add_comm]

/-- Every element is a product of an element of `W_J` and a shortest representative. -/
theorem exists_eq_mul (cs : CoxeterSystem M W) (J : Set B) (x : W) :
    ∃ u ∈ cs.parabolicSubgroup J, ∃ y : cs.minRightCosetReps J, u * y = x := by
  obtain ⟨v, hv, hmin⟩ := WellFounded.has_min (measure fun v ↦ cs.length (v * x)).wf
    (cs.parabolicSubgroup J : Set W) ⟨1, one_mem _⟩
  refine ⟨v⁻¹, inv_mem hv, ⟨v * x, fun u hu ↦ ?_⟩, inv_mul_cancel_left v x⟩
  rw [← mul_assoc]
  exact not_lt.1 (hmin _ (mul_mem hu hv))

/-- The two factors are unique. -/
theorem eq_of_mul_eq {u u' : W} {y y' : cs.minRightCosetReps J} (hu : u ∈ cs.parabolicSubgroup J)
    (hu' : u' ∈ cs.parabolicSubgroup J) (h : u * y = u' * y') : u = u' ∧ y = y' := by
  have h1 : (y' : W) = u'⁻¹ * u * y := by rw [mul_assoc, h, inv_mul_cancel_left]
  have h2 : (y : W) = u⁻¹ * u' * y' := by rw [mul_assoc, ← h, inv_mul_cancel_left]
  have h3 := length_mul (mul_mem (inv_mem hu') hu) y.2
  have h4 := length_mul (mul_mem (inv_mem hu) hu') y'.2
  rw [← h1] at h3
  rw [← h2] at h4
  have h5 : u'⁻¹ * u = 1 := cs.length_eq_zero_iff.1 (by omega)
  refine ⟨(inv_mul_eq_one.1 h5).symm, Subtype.ext ?_⟩
  rw [h1, h5, one_mul]

/-- Deodhar's lemma: if `y s` is not a shortest representative, then `y s = t y` for a `t ∈ J`. -/
theorem exists_simple_mul_eq {y : W} (hy : y ∈ cs.minRightCosetReps J) {i : B}
    (h : y * cs.simple i ∉ cs.minRightCosetReps J) :
    ∃ j ∈ J, cs.simple j * y = y * cs.simple i := by
  have hy' : ∀ t ∈ J, ¬cs.IsRightDescent y⁻¹ t := fun t ht hd ↦ by
    have := hy (cs.simple t) (Subgroup.subset_closure ⟨t, ht, rfl⟩)
    rw [CoxeterSystem.IsRightDescent, cs.length_inv, ← cs.length_inv] at hd
    simp only [mul_inv_rev, inv_inv, cs.inv_simple] at hd
    omega
  have : ∃ t ∈ J, cs.IsRightDescent (cs.simple i * y⁻¹) t := by
    by_contra! hno
    refine h fun u hu ↦ ?_
    have := Published3.Coxeter.length_le_length_mul cs hno (inv_mem hu)
    rw [← cs.length_inv, ← cs.length_inv (cs.simple i * y⁻¹ * u⁻¹)] at this
    simpa [mul_assoc, cs.inv_simple] using this
  obtain ⟨t, ht, hd⟩ := this
  refine ⟨t, ht, ?_⟩
  have := Published3.Coxeter.simple_mul_eq_mul_simple_of_isRightDescent cs hy' ht hd
  have := congrArg (·⁻¹) this
  simpa [cs.inv_simple] using this.symm

/-! ### The operators -/

/-- `N_y h_s = N_{ys}` if `ys` is a longer shortest representative. -/
theorem operator_of_length {i : B} {y y' : cs.minRightCosetReps J} (h : (y : W) * cs.simple i = y')
    (hl : cs.length (y : W) < cs.length (y' : W)) :
    cs.antisphericalOperator J i (Finsupp.single y 1) = Finsupp.single y' 1 := by
  have hm : (y : W) * cs.simple i ∈ cs.minRightCosetReps J := h ▸ y'.2
  have hd : ¬cs.IsRightDescent (y : W) i := by rw [IsRightDescent, h]; omega
  rw [antisphericalOperator, Finsupp.linearCombination_single, one_smul, dif_pos hm, if_neg hd]
  congr 1
  exact Subtype.ext h

/-- `N_y h_s = N_{ys} + (v⁻¹ − v) N_y` if `ys` is a shorter shortest representative. -/
theorem operator_of_length_lt {i : B} {y y' : cs.minRightCosetReps J}
    (h : (y : W) * cs.simple i = y') (hl : cs.length (y' : W) < cs.length (y : W)) :
    cs.antisphericalOperator J i (Finsupp.single y 1) =
      Finsupp.single y' 1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single y 1 := by
  have hm : (y : W) * cs.simple i ∈ cs.minRightCosetReps J := h ▸ y'.2
  have hd : cs.IsRightDescent (y : W) i := by rw [IsRightDescent, h]; omega
  rw [antisphericalOperator, Finsupp.linearCombination_single, one_smul, dif_pos hm, if_pos hd]
  congr 2
  exact Subtype.ext h

/-- `N_y h_s = −v N_y` if `ys` is not a shortest representative. -/
theorem operator_of_notMem {i : B} {y : cs.minRightCosetReps J}
    (h : (y : W) * cs.simple i ∉ cs.minRightCosetReps J) :
    cs.antisphericalOperator J i (Finsupp.single y 1) =
      (-T 1 : ℤ[T;T⁻¹]) • Finsupp.single y 1 := by
  rw [antisphericalOperator, Finsupp.linearCombination_single, one_smul, dif_neg h]

/-- `N_1 h_{s₁} ⋯ h_{s_r} = (−v)^{ℓ(u)} N_y` for a reduced word `(s₁, …, s_r)` of `u y`. -/
theorem foldl_operator {ω : List B} (hω : cs.IsReduced ω) {u : W}
    (hu : u ∈ cs.parabolicSubgroup J) {y : cs.minRightCosetReps J} (h : cs.wordProd ω = u * y) :
    ω.foldl (fun m i ↦ cs.antisphericalOperator J i m)
      (Finsupp.single (cs.antisphericalOne J) 1) =
      ((-T 1) ^ cs.length u : ℤ[T;T⁻¹]) • Finsupp.single y 1 := by
  induction ω using List.reverseRecOn generalizing u y with
  | nil =>
    obtain ⟨rfl, rfl⟩ := eq_of_mul_eq (y := cs.antisphericalOne J) (one_mem _) hu
      ((one_mul (1 : W)).trans (by rw [← h, wordProd_nil]))
    rw [cs.length_one, pow_zero, one_smul]
    rfl
  | append_singleton ω i ih =>
    have hω' : cs.IsReduced ω := by
      have h := hω.take ω.length
      rwa [List.take_left] at h
    have hlen : cs.length (cs.wordProd ω * cs.simple i) = cs.length (cs.wordProd ω) + 1 := by
      have h := hω.eq
      rw [wordProd_append, wordProd_singleton, List.length_append, List.length_singleton] at h
      rw [h, hω'.eq]
    obtain ⟨u', hu', y', h'⟩ := exists_eq_mul cs J (cs.wordProd ω)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hω' hu' h'.symm, map_smul]
    rw [wordProd_append, wordProd_singleton] at h
    by_cases hm : (y' : W) * cs.simple i ∈ cs.minRightCosetReps J
    · obtain ⟨rfl, rfl⟩ := eq_of_mul_eq (y := ⟨_, hm⟩) hu' hu
        (by rw [← h, ← h', mul_assoc])
      rw [← h', mul_assoc, length_mul hu' hm, length_mul hu' y'.2] at hlen
      rw [operator_of_length (y' := ⟨_, hm⟩) rfl (by simp only; omega)]
    · obtain ⟨j, hj, hji⟩ := exists_simple_mul_eq y'.2 hm
      have hjJ : cs.simple j ∈ cs.parabolicSubgroup J := Subgroup.subset_closure ⟨j, hj, rfl⟩
      obtain ⟨rfl, rfl⟩ := eq_of_mul_eq (mul_mem hu' hjJ) hu
        (by rw [← h, ← h', mul_assoc, hji, mul_assoc])
      rw [operator_of_notMem hm, smul_smul, ← pow_succ]
      rw [← h', mul_assoc, ← hji, ← mul_assoc, length_mul (mul_mem hu' hjJ) y'.2,
        length_mul hu' y'.2] at hlen
      congr 2
      omega

/-- The quadratic relation `m h_s h_s = m + (v⁻¹ − v) m h_s`. -/
theorem operator_operator (i : B) (m : cs.minRightCosetReps J →₀ ℤ[T;T⁻¹]) :
    cs.antisphericalOperator J i (cs.antisphericalOperator J i m) =
      m + (T (-1) - T 1 : ℤ[T;T⁻¹]) • cs.antisphericalOperator J i m := by
  induction m using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg]; module
  | single y a =>
    rw [← Finsupp.smul_single_one y a, map_smul, map_smul]
    by_cases hm : (y : W) * cs.simple i ∈ cs.minRightCosetReps J
    · have hy : ((⟨_, hm⟩ : cs.minRightCosetReps J) : W) * cs.simple i = y :=
        cs.simple_mul_simple_cancel_right i
      rcases cs.length_mul_simple (y : W) i with hl | hl
      · rw [operator_of_length (y' := ⟨_, hm⟩) rfl (by simp only; omega),
          operator_of_length_lt hy (by simp only; omega)]
        module
      · rw [operator_of_length_lt (y' := ⟨_, hm⟩) rfl (by simp only; omega), map_add, map_smul,
          operator_of_length hy (by simp only; omega),
          operator_of_length_lt (y' := ⟨_, hm⟩) rfl (by simp only; omega)]
        module
    · have hT : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; rfl
      rw [operator_of_notMem hm, map_smul, operator_of_notMem hm]
      linear_combination (norm := module) (a * hT) • Finsupp.single y (1 : ℤ[T;T⁻¹])

end ComplementaryLemmas.Antispherical
