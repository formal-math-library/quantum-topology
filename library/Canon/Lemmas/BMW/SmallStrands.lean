import Canon.Lemmas.BMW.GenericBasis

/-!
# The Birman–Murakami–Wenzl algebras on two and three strands

The basis of normal words of `Canon.Lemmas.BMW.GenericBasis`, read on few strands.

## Main results

* `BMWAlgebraB.linearIndependent_one_g_e`: on two strands the elements `1`, `g 0` and `e 0` are
  linearly independent, and `BMWAlgebraB.eq_zero_of_add_smul_g_add_smul_e` gives the coefficients
  of a vanishing combination.
* `BMWAlgebraB.eq_of_g_mul_smul_add_inv_sub_one`: on two strands an element
  `w (g 0 + (g 0)⁻¹) - 1` that left multiplication by `g 0` multiplies by a scalar `c` has
  `w z = 1` and `c = a⁻¹`.
* `BMWAlgebraB.e_ne_zero_two`, `BMWAlgebraB.not_isUnit_e_two`: over a ring that is not zero the
  element `e 0` on two strands is neither zero nor invertible.
* `BMWAlgebraB.g_zero_mul_g_one_ne`: over a ring that is not zero the two crossing generators on
  three strands do not commute.
-/

namespace BMWAlgebraB

variable {S : Type*} [CommRing S] (a z : Sˣ)

/-- On two strands the elements `1`, `g 0` and `e 0` are three of the normal words, so they are
linearly independent. -/
theorem linearIndependent_one_g_e :
    LinearIndependent S
      ![(1 : BMWAlgebraB S a z 2), (g (n := 2) a z 0 : BMWAlgebraB S a z 2), e a z 0] := by
  have h := (linearIndependent_normalWord a z 2).comp
    (![Sum.inl (1, ()), Sum.inl (0, ()), Sum.inr (0, ())] : Fin 3 → NormalIndex 1) (by decide)
  convert h using 1
  funext i
  fin_cases i
  · simp [normalWord]
  · simp [normalWord, descProd, gSeq]
  · simp [normalWord, eSeq]

/-- On two strands a combination `c₀ + c₁ g 0 + c₂ e 0` vanishes only if its three coefficients
vanish. -/
theorem eq_zero_of_add_smul_g_add_smul_e {c₀ c₁ c₂ : S}
    (h : c₀ • (1 : BMWAlgebraB S a z 2) + c₁ • (g (n := 2) a z 0 : BMWAlgebraB S a z 2) +
      c₂ • e a z 0 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h3 := Fintype.linearIndependent_iff.1 (linearIndependent_one_g_e a z) ![c₀, c₁, c₂]
    (by simpa [Fin.sum_univ_three] using h)
  exact ⟨h3 0, h3 1, h3 2⟩

/-- On two strands, let `x = w (g 0 + (g 0)⁻¹) - 1` for a scalar `w`. If `g 0 * x = c x` for a
scalar `c`, then `w z = 1`, so that `x = e 0`, and `c = a⁻¹`. -/
theorem eq_of_g_mul_smul_add_inv_sub_one {w c : S}
    (h : (g (n := 2) a z 0 : BMWAlgebraB S a z 2) *
        (w • ((g (n := 2) a z 0 : BMWAlgebraB S a z 2) +
          (((g (n := 2) a z 0)⁻¹ : (BMWAlgebraB S a z 2)ˣ) : BMWAlgebraB S a z 2)) - 1) =
      c • (w • ((g (n := 2) a z 0 : BMWAlgebraB S a z 2) +
          (((g (n := 2) a z 0)⁻¹ : (BMWAlgebraB S a z 2)ˣ) : BMWAlgebraB S a z 2)) - 1)) :
    w * (z : S) = 1 ∧ c = ((a⁻¹ : Sˣ) : S) := by
  rw [skein, mul_sub, mul_one, mul_smul_comm, mul_smul_comm, mul_add, mul_one, g_mul_e] at h
  have h0 := eq_zero_of_add_smul_g_add_smul_e a z (c₀ := c * (1 - w * (z : S)))
    (c₁ := w * (z : S) - 1) (c₂ := w * (z : S) * (((a⁻¹ : Sˣ) : S) - c)) (by
      rw [← sub_eq_zero.2 h]
      module)
  have hwz : w * (z : S) = 1 := sub_eq_zero.1 h0.2.1
  refine ⟨hwz, ?_⟩
  have h2 := h0.2.2
  rw [hwz, one_mul] at h2
  exact (sub_eq_zero.1 h2).symm

/-- Over a ring that is not zero the element `e 0` on two strands is not zero. -/
theorem e_ne_zero_two [Nontrivial S] : (e a z 0 : BMWAlgebraB S a z 2) ≠ 0 := fun h =>
  one_ne_zero (eq_zero_of_add_smul_g_add_smul_e a z (c₀ := 0) (c₁ := 0) (c₂ := 1)
    (by simp [h])).2.2

/-- Over a ring that is not zero the element `e 0` on two strands is not invertible: it
annihilates `g 0 - a⁻¹`, which is not zero. -/
theorem not_isUnit_e_two [Nontrivial S] : ¬ IsUnit (e a z 0 : BMWAlgebraB S a z 2) := by
  intro hu
  have h0 : e a z 0 * ((g (n := 2) a z 0 : BMWAlgebraB S a z 2) - ((a⁻¹ : Sˣ) : S) • 1) = 0 := by
    rw [mul_sub, e_mul_g, mul_smul_comm, mul_one, sub_self]
  have h1 := hu.mul_right_eq_zero.1 h0
  refine one_ne_zero (eq_zero_of_add_smul_g_add_smul_e a z (c₀ := -((a⁻¹ : Sˣ) : S)) (c₁ := 1)
    (c₂ := 0) ?_).2.1
  rw [← h1]
  simp only [neg_smul, one_smul, zero_smul]
  abel

/-- Over a ring that is not zero the two crossing generators on three strands do not commute:
the products `g 0 * g 1` and `g 1 * g 0` are two different normal words. -/
theorem g_zero_mul_g_one_ne [Nontrivial S] :
    (g (n := 3) a z 0 : BMWAlgebraB S a z 3) * g (n := 3) a z 1 ≠
      g (n := 3) a z 1 * g (n := 3) a z 0 := by
  intro h
  have h1 : normalWord (gSeq a z 3) (gInvSeq a z 3) (eSeq a z 3) 2
      (Sum.inl (1, Sum.inl (0, ()))) = g (n := 3) a z 0 * g (n := 3) a z 1 := by
    simp [normalWord, descProd, gSeq]
  have h2 : normalWord (gSeq a z 3) (gInvSeq a z 3) (eSeq a z 3) 2
      (Sum.inl (0, Sum.inl (1, ()))) = g (n := 3) a z 1 * g (n := 3) a z 0 := by
    simp [normalWord, descProd, gSeq]
  have h3 := (linearIndependent_normalWord a z 3).injective (h1.trans (h.trans h2.symm))
  exact absurd (congrArg Prod.fst (Sum.inl_injective h3)) (by decide)

end BMWAlgebraB
