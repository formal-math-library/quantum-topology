/-
Tests of the twist formulas.
-/
import Canon.DAHA.GenusTwo.Macdonald.Sanity
import Canon.DAHA.GenusTwo.Operators.Sanity
import Canon.DAHA.GenusTwo.Twist
import Canon.Lemmas.DAHA.GenusTwo.Generic
import Canon.Lemmas.DAHA.GenusTwo.HexagonTwist
import Canon.Lemmas.DAHA.GenusTwo.MacdonaldUnique
import Canon.Lemmas.DAHA.GenusTwo.TwistFamily
import Canon.Lemmas.DAHA.GenusTwo.TwistImage

/-!
# Tests for the twists of the genus two spherical DAHA
-/

noncomputable section

namespace GenusTwoDAHA

namespace TwistTests

open OperatorTests

variable {K : Type*} [Field K] {u w : Kˣ}

/-- A twist fixes the operators of its own loop and of the disjoint loops. -/
theorem twistImage_disjoint (i k : Fin 3) :
    twistImage u w (.A i) (.A k) = knotOperator u w (.A k) ∧
      twistImage u w (.B i) (.B k) = knotOperator u w (.B k) ∧
      twistImage u w (.A k) (.B k) = knotOperator u w (.B k) ∧
      twistImage u w (.B k) (.A k) = knotOperator u w (.A k) := by
  simp [twistImage]

/-- The twist of `A_1` sends `B_{12}` to an operator taking `1` to a multiple of `x₁₃ + x₁₃⁻¹`
by `q^{-1/4} t^{-1/2}`. -/
theorem twistImage_A_one (h : (u : K) ^ 4 ≠ 1) :
    twistImage u w (.A 0) (.B 1) 1 =
      algebraMap K (RatFun K) ((u : K)⁻¹ * ((w : K) ^ 2)⁻¹) * (X 1 + (X 1)⁻¹) := by
  have hd : (u : K) ^ 2 - ((u : K) ^ 2)⁻¹ ≠ 0 := by
    intro e
    apply h
    field_simp at e
    linear_combination e
  rw [twistImage, if_neg (by decide), qCommutator]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    knotOperator_B, knotOperator_A_one]
  rw [mul_one, knotOperator_A_eigen]
  simp only [Algebra.smul_def, ← mul_assoc, Units.val_inv_eq_inv_val, inv_pow]
  rw [mul_right_comm (algebraMap K (RatFun K) (u : K)) (X 1 + _), ← sub_mul, ← mul_assoc]
  congr 1
  simp only [← map_mul, ← map_sub]
  congr 1
  have := u.ne_zero
  have := w.ne_zero
  field_simp
  ring

/-- The twist of `B_{12}` sends `A_1` to an operator taking `1` to a multiple of `x₁₃ + x₁₃⁻¹`
by `q^{1/4} t^{1/2}`. -/
theorem twistImage_B_one (h : (u : K) ^ 4 ≠ 1) :
    twistImage u w (.B 1) (.A 0) 1 =
      algebraMap K (RatFun K) ((u : K) * (w : K) ^ 2) * (X 1 + (X 1)⁻¹) := by
  have hd : (u : K) ^ 2 - ((u : K) ^ 2)⁻¹ ≠ 0 := by
    intro e
    apply h
    field_simp at e
    linear_combination e
  rw [twistImage, if_neg (by decide), qCommutator]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    knotOperator_B, knotOperator_A_one]
  rw [mul_one, knotOperator_A_eigen]
  simp only [Algebra.smul_def, Units.val_inv_eq_inv_val, inv_pow]
  rw [mul_comm (X 1 + _) (algebraMap K (RatFun K) _), ← mul_assoc, ← mul_assoc, ← sub_mul,
    ← mul_assoc]
  congr 1
  simp only [← map_mul, ← map_sub]
  congr 1
  have := u.ne_zero
  have := w.ne_zero
  field_simp
  ring

/-- `b_{ij}` exists when `q` is no root of unity. -/
theorem exists_isBAutomorphism {U : K} (h : IsGeneric ((u : K) ^ 2) U) (k : Fin 3) :
    ∃ β, IsBAutomorphism u k β :=
  ⟨_, isBAutomorphism_gaugeAutomorphism h k⟩

/-- At `q^{1/4} = 2` the automorphism `b₂₃` takes the shift of `x₂₃` to one sending `1` to
`2 x₂₃`. -/
theorem exists_isBAutomorphism_value :
    ∃ β, IsBAutomorphism (Units.mk0 (2 : ℚ) two_ne_zero) 0 β ∧
      ∀ d : qDifferenceOperators ℚ (Units.mk0 (2 : ℚ) two_ne_zero ^ 2),
        (d : Module.End ℚ (RatFun ℚ)) =
          (qShift (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) (Pi.single 0 1)).toLinearMap →
        (β d : Module.End ℚ (RatFun ℚ)) 1 = algebraMap ℚ (RatFun ℚ) 2 * X 0 := by
  obtain ⟨β, hβ⟩ := exists_isBAutomorphism isGeneric_two_three 0
  exact ⟨β, hβ, fun d hd => by simp [hβ.2 0 d hd]⟩

/-- The values on the variables and on the three shifts determine `b_{ij}`. -/
theorem eq_of_isBAutomorphism {k : Fin 3}
    {β β' : qDifferenceOperators K (u ^ 2) ≃ₐ[K] qDifferenceOperators K (u ^ 2)}
    (h : IsBAutomorphism u k β) (h' : IsBAutomorphism u k β') : β = β' := by
  let sh : (Fin 3 → ℤ) → qDifferenceOperators K (u ^ 2) := fun e =>
    ⟨(qShift (u ^ 2) e).toLinearMap, Algebra.subset_adjoin (Or.inl ⟨e, rfl⟩)⟩
  have hadd : ∀ e f, sh (e + f) = sh e * sh f := fun e f => Subtype.ext (LinearMap.ext fun v => by
    simp [sh, ← qShift_trans])
  have h0 : sh 0 = 1 := Subtype.ext (LinearMap.ext fun v => by
    have : qShift (u ^ 2) (0 : Fin 3 → ℤ) = AlgEquiv.refl :=
      ratFun_algEquiv_ext fun i => by simp [qShift_X]
    simp [sh, this])
  let P : AddSubgroup (Fin 3 → ℤ) :=
    { carrier := {e | β (sh e) = β' (sh e)}
      zero_mem' := by simp [h0]
      add_mem' := fun {e f} he hf => by
        simp only [Set.mem_setOf_eq, hadd, map_mul] at he hf ⊢
        rw [he, hf]
      neg_mem' := fun {e} he => by
        simp only [Set.mem_setOf_eq] at he ⊢
        refine left_inv_eq_right_inv (a := β (sh e)) ?_ ?_
        · rw [← map_mul, ← hadd, neg_add_cancel, h0, map_one]
        · rw [he, ← map_mul, ← hadd, add_neg_cancel, h0, map_one] }
  have hall : ∀ e, e ∈ P := fun e => by
    rw [pi_eq_sum_univ' e]
    refine sum_mem fun i _ => zsmul_mem (show Pi.single i 1 ∈ P from Subtype.ext ?_) _
    rw [h.2 i _ rfl, h'.2 i _ rfl]
  refine AlgEquiv.ext fun d => ?_
  obtain ⟨d, hd⟩ := d
  induction hd using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨e, rfl⟩ | ⟨c, rfl⟩
    · exact hall e
    · exact (h.1 c _ rfl).trans (h'.1 c _ rfl).symm
  | algebraMap r => exact (β.commutes r).trans (β'.commutes r).symm
  | add f g hf hg ihf ihg =>
    exact (map_add β ⟨f, hf⟩ ⟨g, hg⟩).trans
      ((congrArg₂ (· + ·) ihf ihg).trans (map_add β' ⟨f, hf⟩ ⟨g, hg⟩).symm)
  | mul f g hf hg ihf ihg =>
    exact (map_mul β ⟨f, hf⟩ ⟨g, hg⟩).trans
      ((congrArg₂ (· * ·) ihf ihg).trans (map_mul β' ⟨f, hf⟩ ⟨g, hg⟩).symm)

/-- `b_{ij}` sends the power `δ^m` of its shift to `q^{m²/4} x^m δ^m`, the formula used in the
source's computation. -/
theorem isBAutomorphism_qShift {U : K} (hg : IsGeneric ((u : K) ^ 2) U) {k : Fin 3}
    {β : qDifferenceOperators K (u ^ 2) ≃ₐ[K] qDifferenceOperators K (u ^ 2)}
    (h : IsBAutomorphism u k β) (m : ℤ) (d : qDifferenceOperators K (u ^ 2))
    (hd : (d : Module.End K (RatFun K)) = (qShift (u ^ 2) (Pi.single k m)).toLinearMap) :
    (β d : Module.End K (RatFun K)) =
      Algebra.lmul K (RatFun K) (algebraMap K _ ((u : K) ^ (m * m)) * X k ^ m) *
        (qShift (u ^ 2) (Pi.single k m)).toLinearMap := by
  rw [eq_of_isBAutomorphism h (isBAutomorphism_gaugeAutomorphism hg k),
    (gaugeAutomorphism_values u hg k).2 _ d hd, Pi.single_eq_same]

/-- The identity is not `b_{ij}`. -/
theorem not_isBAutomorphism_refl (k : Fin 3) :
    ¬ IsBAutomorphism u k (AlgEquiv.refl) := by
  intro h
  have e := LinearMap.congr_fun (h.2 k ⟨_, qShift_single_mem (u ^ 2) k⟩ rfl) 1
  simp at e
  rw [X, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFun K), ← map_mul,
    ← map_one (algebraMap (MvPolynomial (Fin 3) K) (RatFun K))] at e
  simpa using congrArg (MvPolynomial.eval (0 : Fin 3 → K))
    (IsFractionRing.injective _ (RatFun K) e)

/-- `a₁` sends every endomorphism of the symmetric polynomials that takes `1` to
`x₁₃ + x₁₃⁻¹` to one taking `1` to the same times `q^{-1/4} t^{-1/2}`, whether or not the
endomorphism lies in the spherical DAHA. -/
theorem isAAutomorphism_apply_one
    {α : Module.End K (symmetricPolynomials K) ≃ₐ[K] Module.End K (symmetricPolynomials K)}
    {Ψ : (Fin 3 → ℤ) → symmetricPolynomials K}
    (h : IsAAutomorphism u w Ψ 0 α) {f : Module.End K (symmetricPolynomials K)}
    (hf : (f ⟨1, one_mem_symmetricPolynomials⟩ : RatFun K) = X 1 + (X 1)⁻¹) :
    (α f ⟨1, one_mem_symmetricPolynomials⟩ : RatFun K) =
      algebraMap K (RatFun K) ((u : K)⁻¹ * ((w : K) ^ 2)⁻¹) * (X 1 + (X 1)⁻¹) := by
  obtain ⟨hΨ, -, G, hG, hα⟩ := h
  set o : symmetricPolynomials K := ⟨1, one_mem_symmetricPolynomials⟩
  have h1 : Ψ 0 = o := Subtype.ext hΨ.2.1
  have hGo : G o = o := by
    have e := hG 0 MacdonaldTests.isAdmissible_zero
    simpa [h1] using e
  have p := hΨ.2.2.1 0 MacdonaldTests.isAdmissible_zero 1
  have hz : ∀ a b : ℤ, a < 0 ∨ b < 0 →
      ((Ψ (0 + Pi.single (1 + 1 : Fin 3) a + Pi.single (1 + 2) b) : symmetricPolynomials K) :
        RatFun K) = 0 := fun a b hab =>
    hΨ.1 _ fun ⟨h1, _, _⟩ => by
      have := h1 0; have := h1 2
      simp at *
      omega
  unfold pieriRightSide at p
  dsimp only at p
  rw [Finset.sum_insert (by simp), Finset.sum_singleton,
    Finset.sum_insert (by simp), Finset.sum_singleton, Finset.sum_insert (by simp),
    Finset.sum_singleton, hz 1 (-1) (by omega), hz (-1) 1 (by omega),
    hz (-1) (-1) (by omega), show ((Ψ 0 : symmetricPolynomials K) : RatFun K) = 1 from hΨ.2.1,
    mul_one] at p
  simp only [smul_zero, add_zero] at p
  set v := Ψ (0 + Pi.single (1 + 1 : Fin 3) 1 + Pi.single (1 + 2) 1)
  set c := pieriCoefficient u w 1 1 ((0 : Fin 3 → ℤ) (1 + 1)) ((0 : Fin 3 → ℤ) (1 + 2))
    ((0 : Fin 3 → ℤ) 1)
  have hfo : f o = c • v := Subtype.ext (hf.trans p)
  have hv : G v = ((u : K) * (w : K) ^ 2) • v := by
    have e := hG (0 + Pi.single (1 + 1 : Fin 3) 1 + Pi.single (1 + 2) 1)
      ⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp, 1, by simp⟩
    simpa [v] using e
  have hne : (u : K) * (w : K) ^ 2 ≠ 0 := mul_ne_zero u.ne_zero (pow_ne_zero _ w.ne_zero)
  rw [hα f]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hGo, hfo]
  rw [show G.symm (c • v) = ((u : K) * (w : K) ^ 2)⁻¹ • (c • v) from by
      rw [LinearEquiv.symm_apply_eq, map_smul, map_smul, hv, smul_comm c, smul_smul,
        inv_mul_cancel₀ hne, one_smul],
    Submodule.coe_smul, Submodule.coe_smul, ← p, Algebra.smul_def, mul_inv]

/-- For twist automorphisms `a₁` sends the operator of `B₁₃` to one taking `1` to `x₁₃ + x₁₃⁻¹`
times `q^{-1/4} t^{-1/2}`. -/
theorem isTwistFamily_apply_A {τ : Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)}
    (h : IsTwistFamily u w τ) {g : sphericalDAHA u w}
    (hg : IsRestriction (g : Module.End K (symmetricPolynomials K)) (knotOperator u w (.B 1))) :
    ((τ (.A 0) g : Module.End K (symmetricPolynomials K))
        ⟨1, one_mem_symmetricPolynomials⟩ : RatFun K) =
      algebraMap K (RatFun K) ((u : K)⁻¹ * ((w : K) ^ 2)⁻¹) * (X 1 + (X 1)⁻¹) := by
  obtain ⟨Ψ, hA⟩ := h.1
  obtain ⟨α, hα, hτ⟩ := hA 0
  rw [hτ g]
  exact isAAutomorphism_apply_one hα ((hg _).trans (mul_one _))

/-- The identity automorphisms are not twist automorphisms. -/
theorem not_isTwistFamily_one (hne : (u : K) * (w : K) ^ 2 ≠ 1) :
    ¬ IsTwistFamily u w fun _ => AlgEquiv.refl := by
  intro hτ
  have h1 := isTwistFamily_apply_A hτ (g := ⟨mulP 1, mulP_mem_sphericalDAHA u w 1⟩) fun _ => rfl
  replace h1 : (X 1 + (X 1)⁻¹) * 1 =
      algebraMap K (RatFun K) ((u : K)⁻¹ * ((w : K) ^ 2)⁻¹) * (X 1 + (X 1)⁻¹) := h1
  rw [mul_one] at h1
  have hp : (X 1 + (X 1)⁻¹ : RatFun K) ≠ 0 := fun e => by
    have hx := X_ne_zero (K := K) 1
    field_simp at e
    have h3 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ^ 2 + 1 = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFun K) (by simpa [X] using e)
    simpa using congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h3
  have h2 := (mul_eq_right₀ hp).1 h1.symm
  rw [← map_one (algebraMap K (RatFun K)), ← mul_inv] at h2
  exact hne (inv_eq_one.1 ((algebraMap K (RatFun K)).injective h2))

/-- The identity of all endomorphisms of the symmetric polynomials is not `a₁`. -/
theorem not_isAAutomorphism_refl (hne : (u : K) * (w : K) ^ 2 ≠ 1)
    (Ψ : (Fin 3 → ℤ) → symmetricPolynomials K) : ¬ IsAAutomorphism u w Ψ 0 AlgEquiv.refl := by
  intro hα
  have h1 := isAAutomorphism_apply_one hα (f := mulP 1) (mul_one (X 1 + (X 1)⁻¹))
  replace h1 : (X 1 + (X 1)⁻¹) * 1 =
      algebraMap K (RatFun K) ((u : K)⁻¹ * ((w : K) ^ 2)⁻¹) * (X 1 + (X 1)⁻¹) := h1
  rw [mul_one] at h1
  have hp : (X 1 + (X 1)⁻¹ : RatFun K) ≠ 0 := fun e => by
    have hx := X_ne_zero (K := K) 1
    field_simp at e
    have h3 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ^ 2 + 1 = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFun K) (by simpa [X] using e)
    simpa using congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h3
  have h2 := (mul_eq_right₀ hp).1 h1.symm
  rw [← map_one (algebraMap K (RatFun K)), ← mul_inv] at h2
  exact hne (inv_eq_one.1 ((algebraMap K (RatFun K)).injective h2))

variable [CharZero K]

/-- For generic parameters `a_k` is the conjugation by the Gaussian operator, so it is unique. -/
theorem eq_gaussianConj_of_isAAutomorphism (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) {k : Fin 3}
    {α : Module.End K (symmetricPolynomials K) ≃ₐ[K] Module.End K (symmetricPolynomials K)}
    {Ψ : (Fin 3 → ℤ) → symmetricPolynomials K} (h : IsAAutomorphism u w Ψ k α) :
    α = gaussianConj hg k := by
  obtain ⟨hΨ, hspan, G, hG, hα⟩ := h
  have hΨe : Ψ = macdonaldElement u w := funext fun j => Subtype.ext (congrFun
    (MacdonaldTests.eq_of_isMacdonaldFamily hg h₂ hΨ
      (isMacdonaldFamily_macdonaldElement hg h₂)) j)
  have hGe : G.toLinearMap = (gaussianOperator hg k).toLinearMap := by
    refine LinearMap.ext_on_range hspan fun j => ?_
    by_cases hj : IsAdmissible j
    · subst hΨe
      exact (hG j hj).trans (gaussianOperator_macdonaldElement hg hj k).symm
    · rw [show Ψ j = 0 from Subtype.ext (hΨ.1 j hj), map_zero, map_zero]
  refine AlgEquiv.ext fun f => ?_
  rw [hα f, LinearEquiv.toLinearMap_injective hGe]
  exact LinearMap.ext fun v => by simp [gaussianConj, LinearEquiv.conjAlgEquiv_apply]

/-- For generic parameters the twist automorphisms are unique. -/
theorem eq_loopTwist (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0)
    {τ : Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)} (h : IsTwistFamily u w τ) :
    τ = loopTwist hg := by
  obtain ⟨⟨Ψ, hA⟩, hB⟩ := h
  refine funext fun l => AlgEquiv.ext fun a => Subtype.ext ?_
  cases l with
  | A k =>
    obtain ⟨α, hα, hτ⟩ := hA k
    rw [hτ a, eq_gaussianConj_of_isAAutomorphism hg h₂ hα]
    rfl
  | B k =>
    obtain ⟨β, hβ, hcomp⟩ := hB k
    rw [eq_of_isBAutomorphism hβ (isBAutomorphism_gaugeAutomorphism hg k)] at hcomp
    obtain ⟨d, hd⟩ : ∃ d : qDifferenceOperators K (u ^ 2),
        IsRestriction (a : Module.End K (symmetricPolynomials K)) d := by
      obtain ⟨a, ha⟩ := a
      induction ha using Algebra.adjoin_induction with
      | mem f hf =>
        obtain ⟨l, hl⟩ := hf
        exact ⟨⟨_, knotOperator_mem_qDifferenceOperators u w l⟩, hl⟩
      | algebraMap r =>
        exact ⟨algebraMap K _ r, fun v => by simp [Algebra.algebraMap_eq_smul_one]⟩
      | add f g _ _ hf hg =>
        obtain ⟨d, hd⟩ := hf
        obtain ⟨e, he⟩ := hg
        exact ⟨d + e, fun v => by simp [hd v, he v]⟩
      | mul f g _ _ hf hg =>
        obtain ⟨d, hd⟩ := hf
        obtain ⟨e, he⟩ := hg
        exact ⟨d * e, fun v => by simp [hd (g v), he v]⟩
    exact (hcomp a d hd).eq (isRestriction_twistB hg k a d hd)

omit [CharZero K] in
/-- The three operators of the `A` loops are diagonal in one basis: a twist family has one
spanning family of Macdonald polynomials for which all three `a_k` are the adjoint actions. -/
theorem isTwistFamily_common_basis {τ : Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)}
    (h : IsTwistFamily u w τ) :
    ∃ (Ψ : (Fin 3 → ℤ) → symmetricPolynomials K)
      (G : Fin 3 → (symmetricPolynomials K ≃ₗ[K] symmetricPolynomials K)),
      (∀ k j, IsAdmissible j → ∃ c : K, G k (Ψ j) = c • Ψ j) ∧
      Submodule.span K (Set.range Ψ) = ⊤ ∧
      ∀ k a, (τ (.A k) a : Module.End K (symmetricPolynomials K)) =
        (G k).symm.toLinearMap ∘ₗ (a : Module.End K (symmetricPolynomials K)) ∘ₗ
          (G k).toLinearMap := by
  obtain ⟨⟨Ψ, hA⟩, -⟩ := h
  choose α hα hτ using hA
  choose G hG hGα using fun k => (hα k).2.2
  exact ⟨Ψ, G, fun k j hj => ⟨_, hG k j hj⟩, (hα 0).2.1, fun k a => (hτ k a).trans (hGα k _)⟩

omit [CharZero K] in
/-- Whatever the two units are, `a_k` does not depend on the Macdonald family it is built from. -/
theorem isAAutomorphism_unique {k : Fin 3} {Ψ Ψ' : (Fin 3 → ℤ) → symmetricPolynomials K}
    {α α' : Module.End K (symmetricPolynomials K) ≃ₐ[K] Module.End K (symmetricPolynomials K)}
    (h : IsAAutomorphism u w Ψ k α) (h' : IsAAutomorphism u w Ψ' k α') : α = α' :=
  h.unique h'

/-- For generic parameters twist automorphisms act on the generators by the formulas of the
source's two lemmas. -/
theorem isTwistFamily_apply (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0)
    {τ : Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)} (h : IsTwistFamily u w τ)
    (c l : Loop) (g : sphericalDAHA u w)
    (hl : IsRestriction (g : Module.End K (symmetricPolynomials K)) (knotOperator u w l)) :
    IsRestriction (τ c g : Module.End K (symmetricPolynomials K)) (twistImage u w c l) := by
  rw [eq_loopTwist hg h₂ h]
  exact isRestriction_loopTwist hg c l g hl

/-- The definition determines the automorphisms. -/
theorem eq_of_isTwistFamily (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0)
    {τ τ' : Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)}
    (h : IsTwistFamily u w τ) (h' : IsTwistFamily u w τ') : τ = τ' :=
  (eq_loopTwist hg h₂ h).trans (eq_loopTwist hg h₂ h').symm

/-- For generic parameters the twists exist and satisfy the relations of the source: the braid
relation, the two essential values of a pair of twists, the rotation `I` moving `A_1` to `B_{12}`
and `B_{12}` to `A_2`, and `I ^ 6 = 1`, `(a₁ b₁₂ a₂) ^ 4 = a₃ ^ 2`. -/
theorem exists_isTwistFamily (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) :
    ∃ (g : Loop → sphericalDAHA u w) (τ : Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)),
      (∀ l, IsRestriction (g l : Module.End K (symmetricPolynomials K)) (knotOperator u w l)) ∧
      IsTwistFamily u w τ ∧
      (∀ i k : Fin 3, i ≠ k →
        τ (.A i) * τ (.B k) * τ (.A i) = τ (.B k) * τ (.A i) * τ (.B k) ∧
        τ (.B k) (τ (.A i) (g (.B k))) = g (.A i) ∧
        τ (.A i) (τ (.B k) (g (.A i))) = g (.B k)) ∧
      ((τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2)) (g (.A 0)) = g (.B 2) ∧
        (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2)) (g (.B 2)) = g (.A 1)) ∧
      (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2)) ^ 6 = 1 ∧
      (τ (.A 0) * τ (.B 2) * τ (.A 1)) ^ 4 = τ (.A 2) ^ 2 := by
  have H := isHexagonTwist_loopTwist h
  refine ⟨loopGenerator h, loopTwist h, fun l => isRestriction_restrictedOperator h l,
    isTwistFamily_loopTwist h h₂, fun i k hik => ⟨?_, ?_, ?_⟩,
    ⟨H.rotation_apply 1, H.rotation_apply 2⟩, H.rotation_pow_six, H.chain_pow_four⟩
  · simpa only [hexLoop_hexIndex] using H.braid ((hexAdjacent_hexIndex i k).2.2.1.mpr hik.symm)
  · simpa only [hexLoop_hexIndex] using H.apply_apply ((hexAdjacent_hexIndex k i).2.2.2.mpr hik)
  · simpa only [hexLoop_hexIndex] using
      H.apply_apply ((hexAdjacent_hexIndex i k).2.2.1.mpr hik.symm)

/-- Twist automorphisms exist at `q = 16`, `t = 81`, and `a₁` sends the operator of `B₁₃` to one
taking `1` to `x₁₃ + x₁₃⁻¹` over `18`. -/
theorem exists_isTwistFamily_two_three :
    ∃ τ, IsTwistFamily (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) τ ∧
      ∀ g : sphericalDAHA (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero),
        IsRestriction (g : Module.End ℚ (symmetricPolynomials ℚ))
            (knotOperator (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) (.B 1)) →
          ∀ o : symmetricPolynomials ℚ, (o : RatFun ℚ) = 1 →
            ((τ (.A 0) g : Module.End ℚ (symmetricPolynomials ℚ)) o : RatFun ℚ) =
              algebraMap ℚ (RatFun ℚ) (1 / 18) * (X 1 + (X 1)⁻¹) := by
  have h2 : qtBracket (((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 2)
      (((Units.mk0 (3 : ℚ) three_ne_zero : ℚˣ) : ℚ) ^ 2) (-1) 2 ≠ 0 := by
    norm_num [qtBracket, zpow_neg]
  refine ⟨_, isTwistFamily_loopTwist isGeneric_two_three h2, fun g hg o ho => ?_⟩
  obtain rfl : o = ⟨1, one_mem_symmetricPolynomials⟩ := Subtype.ext ho
  rw [isTwistFamily_apply_A (isTwistFamily_loopTwist isGeneric_two_three h2) hg]
  norm_num

/-- At `q = 16`, `t = 81` the adjoint action `a₁` exists on all endomorphisms of the symmetric
polynomials, and sends one taking `1` to `x₁₃ + x₁₃⁻¹` to one taking `1` to the same over `18`. -/
theorem exists_isAAutomorphism_two_three :
    ∃ Ψ α, IsAAutomorphism (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) Ψ 0 α ∧
      ∀ (f : Module.End ℚ (symmetricPolynomials ℚ)) (o : symmetricPolynomials ℚ),
        (o : RatFun ℚ) = 1 → (f o : RatFun ℚ) = X 1 + (X 1)⁻¹ →
          (α f o : RatFun ℚ) = algebraMap ℚ (RatFun ℚ) (1 / 18) * (X 1 + (X 1)⁻¹) := by
  have h2 : qtBracket (((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 2)
      (((Units.mk0 (3 : ℚ) three_ne_zero : ℚˣ) : ℚ) ^ 2) (-1) 2 ≠ 0 := by
    norm_num [qtBracket, zpow_neg]
  refine ⟨_, _, isAAutomorphism_gaussianConj isGeneric_two_three h2 0, fun f o ho hf => ?_⟩
  obtain rfl : o = ⟨1, one_mem_symmetricPolynomials⟩ := Subtype.ext ho
  rw [isAAutomorphism_apply_one (isAAutomorphism_gaussianConj isGeneric_two_three h2 0) hf]
  norm_num

end TwistTests

end GenusTwoDAHA

end
