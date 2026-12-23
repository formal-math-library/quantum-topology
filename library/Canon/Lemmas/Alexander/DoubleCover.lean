/-
The double cyclic covering and the value of a presentation matrix of the Alexander module at -1.
-/
import Canon.Lemmas.Alexander.FiniteCyclicCover
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The Alexander module and the double cyclic covering

Let `φ : G → ℤ` be a surjective homomorphism whose kernel is the commutator subgroup, `t : G` an
element with `φ t = 1`, and `P` a square matrix presenting the Alexander module `A` of `(G, φ)`.
The abelianisation of `φ⁻¹(2 ℤ)` modulo the class of `t ^ 2` is `A / (T ^ 2 - 1) A`
(`Alexander.Module.exists_addEquiv_quotient_comap_zpowers`).  Since `T - 1` acts surjectively on
`A`, this is `A / (T + 1) A`, the cokernel of the integer matrix `P(-1)`, which has `|det P(-1)|`
elements when the determinant is not zero
(`Alexander.Module.natCard_quotient_comap_zpowers_two`).

For the group of a knot, `φ⁻¹(2 ℤ)` is the group of the double cyclic covering of the complement
and `t` is a meridian: this computes the order of the first homology of the double branched
covering as the absolute value of the Alexander polynomial at `-1`.
-/

open LaurentPolynomial

namespace Alexander

/-- Modulo `T + 1`, the monomial `T ^ n` is `(-1) ^ n`. -/
theorem T_add_one_dvd_T_sub (n : ℤ) :
    (T 1 + 1 : ℤ[T;T⁻¹]) ∣ T n - C ((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ)) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h : (T (i + 1) : ℤ[T;T⁻¹]) - C ((((-1 : ℤˣ) ^ ((i : ℤ) + 1) : ℤˣ) : ℤ)) =
        T i * (T 1 + 1) - (T i - C ((((-1 : ℤˣ) ^ (i : ℤ) : ℤˣ) : ℤ))) := by
      rw [T_add, zpow_add_one]
      simp only [Units.val_neg, mul_neg, mul_one, map_neg]
      ring
    rw [h]
    exact dvd_sub (Dvd.intro_left _ rfl) ih
  | pred i ih =>
    have h : (T (-(i : ℤ) - 1) : ℤ[T;T⁻¹]) - C ((((-1 : ℤˣ) ^ (-(i : ℤ) - 1) : ℤˣ) : ℤ)) =
        T (-(i : ℤ) - 1) * (T 1 + 1) -
          (T (-(i : ℤ)) - C ((((-1 : ℤˣ) ^ (-(i : ℤ)) : ℤˣ) : ℤ))) := by
      have h1 : (T (-(i : ℤ)) : ℤ[T;T⁻¹]) = T (-(i : ℤ) - 1) * T 1 := by
        rw [← T_add]
        congr 1
        ring
      have h2 : ((-1 : ℤˣ) ^ (-(i : ℤ)) : ℤˣ) = (-1 : ℤˣ) ^ (-(i : ℤ) - 1) * (-1) := by
        rw [← zpow_add_one]
        congr 1
        ring
      rw [h1, h2]
      simp only [Units.val_neg, mul_neg, mul_one, map_neg]
      ring
    rw [h]
    exact dvd_sub (Dvd.intro_left _ rfl) ih

/-- A Laurent polynomial with integer coefficients is congruent to its value at `-1` modulo
`T + 1`. -/
theorem T_add_one_dvd_sub_C_eval₂ (f : ℤ[T;T⁻¹]) :
    (T 1 + 1 : ℤ[T;T⁻¹]) ∣ f - C (eval₂ (RingHom.id ℤ) (-1) f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have h : p + q - C (eval₂ (RingHom.id ℤ) (-1) (p + q)) =
        (p - C (eval₂ (RingHom.id ℤ) (-1) p)) + (q - C (eval₂ (RingHom.id ℤ) (-1) q)) := by
      rw [map_add, map_add]
      ring
    rw [h]
    exact dvd_add hp hq
  | C_mul_T n a =>
    have h : C a * T n - C (eval₂ (RingHom.id ℤ) (-1) (C a * T n)) =
        C a * (T n - C ((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ))) := by
      rw [eval₂_C_mul_T, RingHom.id_apply, map_mul]
      ring
    rw [h]
    exact Dvd.dvd.mul_left (T_add_one_dvd_T_sub n) _

/-- The quotient of `ℤⁿ` by the image of a square integer matrix with non-zero determinant is
finite, with the absolute value of the determinant as its number of elements. -/
theorem natCard_quotient_range_mulVecLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : M.det ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ LinearMap.range M.mulVecLin) = M.det.natAbs := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hM hv
  let e₀ : (Fin n → ℤ) ≃+ LinearMap.range M.mulVecLin :=
    (LinearEquiv.ofInjective M.mulVecLin hinj).toAddEquiv
  have h1 := Submodule.natAbs_det_equiv (LinearMap.range M.mulVecLin) e₀
  have h2 : (LinearMap.range M.mulVecLin).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (e₀ : (Fin n → ℤ) →+ LinearMap.range M.mulVecLin) =
        Matrix.toLin' M := by
    ext v i
    rfl
  rw [h2, LinearMap.det_toLin'] at h1
  exact h1.symm

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

/-- **The double cyclic covering and the determinant.**  Let the kernel of `φ` be the commutator
subgroup of `G`, let `t` be an element that `φ` sends to the generator, and let `P` be a square
presentation matrix of the Alexander module of `(G, φ)` whose determinant does not vanish at
`T = -1`.  Then the abelianisation of the subgroup `φ⁻¹(2 ℤ)`, modulo the class of `t ^ 2`, is
finite, and its number of elements is the absolute value of the determinant of `P` at
`T = -1`. -/
theorem Module.natCard_quotient_comap_zpowers_two (hker : φ.ker = commutator G) {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹])
    (e : Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]]
      (Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin)
    (hP : LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) P.det ≠ 0)
    {t : G} (ht : φ t = Multiplicative.ofAdd 1) :
    Finite (Additive (Abelianization
        ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ)) ⧸
      AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
        (⟨t ^ 2, pow_mem_comap_zpowers φ ht 2⟩ :
          ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ))))) ∧
    Nat.card (Additive (Abelianization
        ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ)) ⧸
      AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
        (⟨t ^ 2, pow_mem_comap_zpowers φ ht 2⟩ :
          ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ))))) =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) P.det).natAbs := by
  obtain ⟨f, -⟩ := Module.exists_addEquiv_quotient_comap_zpowers φ hφ ht 2
  -- the matrix at `T = -1`
  let ev : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1)
  let M : Matrix (Fin n) (Fin n) ℤ := P.map ev
  have hdet : M.det = ev P.det := (RingHom.map_det ev P).symm
  have hM0 : M.det ≠ 0 := by
    rw [hdet]
    exact hP
  have hevC : ∀ r : ℤ, ev (C r) = r := fun r => eval₂_C _ _ r
  -- evaluation of vectors, and the map to the quotient by the image of the matrix
  let evv : (Fin n → ℤ[T;T⁻¹]) →+ (Fin n → ℤ) := ev.toAddMonoidHom.compLeft (Fin n)
  have hevv : ∀ (a : ℤ[T;T⁻¹]) (v : Fin n → ℤ[T;T⁻¹]), evv (a • v) = ev a • evv v :=
    fun a v => funext fun i => map_mul ev a (v i)
  have hevP : ∀ v : Fin n → ℤ[T;T⁻¹], evv (P.mulVec v) = M.mulVec (evv v) :=
    fun v => funext fun i => RingHom.map_mulVec ev P v i
  let Ψ : (Fin n → ℤ[T;T⁻¹]) →+ (Fin n → ℤ) ⧸ LinearMap.range M.mulVecLin :=
    (LinearMap.range M.mulVecLin).mkQ.toAddMonoidHom.comp evv
  have hΨ : (LinearMap.range P.mulVecLin).toAddSubgroup ≤ Ψ.ker := by
    rintro _ ⟨v, rfl⟩
    rw [AddMonoidHom.mem_ker]
    show (LinearMap.range M.mulVecLin).mkQ (evv (P.mulVec v)) = 0
    rw [hevP, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨evv v, rfl⟩
  let Ψq : ((Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin) →+
      (Fin n → ℤ) ⧸ LinearMap.range M.mulVecLin :=
    QuotientAddGroup.lift (LinearMap.range P.mulVecLin).toAddSubgroup Ψ hΨ
  have hΨq : ∀ v : Fin n → ℤ[T;T⁻¹], Ψq (Submodule.Quotient.mk v) =
      (LinearMap.range M.mulVecLin).mkQ (evv v) := fun v => rfl
  have hΨsmul : ∀ (a : ℤ[T;T⁻¹]) (c : (Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin),
      Ψq (a • c) = ev a • Ψq c := by
    intro a c
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [← Submodule.Quotient.mk_smul, hΨq, hΨq, hevv, map_smul]
  let Φ : Alexander.Module φ hφ →+ (Fin n → ℤ) ⧸ LinearMap.range M.mulVecLin :=
    Ψq.comp (e : Alexander.Module φ hφ →+ _)
  have hΦ : ∀ x, Φ x = Ψq (e x) := fun x => rfl
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨e.symm (Submodule.Quotient.mk fun i => C (z i)), ?_⟩
    have h2 : evv (fun i => C (z i)) = z := funext fun i => hevC (z i)
    rw [hΦ, e.apply_symm_apply, hΨq, h2]
    rfl
  -- the kernel is `(T ^ 2 - 1) M`
  have hT2 : (T ((2 : ℕ) : ℤ) - 1 : ℤ[T;T⁻¹]) = (T 1 + 1) * (T 1 - 1) := by
    have h2 : (T ((2 : ℕ) : ℤ) : ℤ[T;T⁻¹]) = T 1 * T 1 := by
      rw [← T_add]
      rfl
    rw [h2]
    ring
  have hev2 : ev (T ((2 : ℕ) : ℤ) - 1) = 0 := by
    rw [hT2, map_mul, map_add, map_one]
    have h1 : ev (T 1) = -1 := by
      show LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (T 1) = -1
      rw [eval₂_T]
      simp
    rw [h1]
    simp
  have hkerΦ : (Ideal.span {(T ((2 : ℕ) : ℤ) - 1 : ℤ[T;T⁻¹])} • ⊤ :
      Submodule ℤ[T;T⁻¹] (Alexander.Module φ hφ)).toAddSubgroup = Φ.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Submodule.ideal_span_singleton_smul]
    constructor
    · intro hx
      obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
      rw [hΦ, map_smul, hΨsmul, hev2, zero_smul]
    · intro hx
      rw [hΦ] at hx
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e x)
      rw [← hv, hΨq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨z, hz⟩ := hx
      have hz' : M.mulVec z = evv v := hz
      -- subtract a vector of the image of `P` to land in the kernel of the evaluation
      have hu : ∀ i, ev ((v - P.mulVec fun j => C (z j)) i) = 0 := by
        intro i
        have h1 : evv (v - P.mulVec fun j => C (z j)) = 0 := by
          rw [map_sub, hevP, ← hz']
          have h2 : evv (fun j => C (z j)) = z := funext fun j => hevC (z j)
          rw [h2, sub_self]
        exact congrFun h1 i
      have hw : ∀ i, ∃ w : ℤ[T;T⁻¹], (v - P.mulVec fun j => C (z j)) i = (T 1 + 1) * w := by
        intro i
        obtain ⟨w, hw⟩ := T_add_one_dvd_sub_C_eval₂ ((v - P.mulVec fun j => C (z j)) i)
        have h1 : eval₂ (RingHom.id ℤ) (-1) ((v - P.mulVec fun j => C (z j)) i) = 0 := hu i
        rw [h1, map_zero, sub_zero] at hw
        exact ⟨w, hw⟩
      choose w hw using hw
      have hmk : (Submodule.Quotient.mk v : (Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin) =
          (T 1 + 1 : ℤ[T;T⁻¹]) • Submodule.Quotient.mk w := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        have h1 : v - (T 1 + 1 : ℤ[T;T⁻¹]) • w = P.mulVec fun j => C (z j) := by
          have h2 : (T 1 + 1 : ℤ[T;T⁻¹]) • w = v - P.mulVec fun j => C (z j) :=
            funext fun i => (hw i).symm
          rw [h2, sub_sub_cancel]
        rw [h1]
        exact ⟨_, rfl⟩
      have hx1 : x = (T 1 + 1 : ℤ[T;T⁻¹]) • e.symm (Submodule.Quotient.mk w) := by
        rw [← map_smul, ← hmk, hv, e.symm_apply_apply]
      obtain ⟨y, hy⟩ := Module.surjective_T_smul_sub φ hφ hker (e.symm (Submodule.Quotient.mk w))
      have hy' : (T 1 : ℤ[T;T⁻¹]) • y - y = e.symm (Submodule.Quotient.mk w) := hy
      rw [Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨y, Submodule.mem_top, ?_⟩
      rw [hx1, ← hy', hT2, mul_smul, sub_smul, one_smul]
  -- count
  have hcard : Nat.card (Additive (Abelianization
        ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ)) ⧸
      AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
        (⟨t ^ 2, pow_mem_comap_zpowers φ ht 2⟩ :
          ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ))))) =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) P.det).natAbs := by
    rw [← Nat.card_congr f.toEquiv]
    have h1 : Nat.card (Alexander.Module φ hφ ⧸
        (Ideal.span {(T ((2 : ℕ) : ℤ) - 1 : ℤ[T;T⁻¹])} • ⊤ :
          Submodule ℤ[T;T⁻¹] (Alexander.Module φ hφ))) =
        Nat.card (Alexander.Module φ hφ ⧸ Φ.ker) :=
      Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hkerΦ).toEquiv
    rw [h1, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv,
      natCard_quotient_range_mulVecLin M hM0, hdet]
  refine ⟨Nat.finite_of_card_ne_zero ?_, hcard⟩
  rw [hcard]
  exact Int.natAbs_ne_zero.2 hP

end Alexander
