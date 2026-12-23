import Canon.Hecke.LevelBraidQuotient
import Canon.Skein.Hecke.Basic
import Canon.Lemmas.Hecke.SkeinBridge
import Canon.Lemmas.Hecke.LevelRoots
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Lemmas.Homfly.SkeinCharacter
import Canon.Lemmas.Homfly.BraidQuot
import Canon.Lemmas.Braid.ExponentSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Tests for the Hecke algebra at a root of unity

The relation of the source at a generator, also with the inverse roots written as exponentials,
and at a crossing inside a braid; the universal property; spanning by braids; the dimension
`n !`; the quadratic relation `g² = (q - 1) g + q` of the rescaled generators
`g_i = q^{(N+1)/2N} σ_i` for `q = e^{2πi/(K+N)}`, and the isomorphism with the Iwahori–Hecke
algebra of parameter `q`; the one-dimensional representations; the relation for `N = 2`, `K = 1`
in numbers; the case of at most one strand; the comparison with the library's older presentation
of the same algebra.
-/

namespace Hecke.LevelBraidQuotientSanity

open Braid.BraidGroup Complex

open scoped Real

/-- The relation of the source holds for the classes of each Artin generator and its inverse. -/
theorem skein (N K : ℕ) {n : ℕ} (i : Fin (n - 1)) :
    exp (2 * π * I / (2 * N * (K + N))) • LevelBraidQuotient.ofBraid N K (σ i) -
        (exp (2 * π * I / (2 * N * (K + N))))⁻¹ • LevelBraidQuotient.ofBraid N K (σ i)⁻¹ =
      (exp (2 * π * I / (2 * (K + N))) - (exp (2 * π * I / (2 * (K + N))))⁻¹) •
        (1 : LevelBraidQuotient N K n) :=
  Homfly.SkeinAlgebra.ofBraid_skein _ _ i

/-- The relation with the inverse roots written as the exponentials `q^{-1/2N} = e^{-2πi/(2N(K+N))}`
and `q^{-1/2} = e^{-2πi/(2(K+N))}`. -/
theorem skein_neg_exponent (N K : ℕ) {n : ℕ} (i : Fin (n - 1)) :
    exp (2 * π * I / (2 * N * (K + N))) • LevelBraidQuotient.ofBraid N K (σ i) -
        exp (-(2 * π * I / (2 * N * (K + N)))) • LevelBraidQuotient.ofBraid N K (σ i)⁻¹ =
      (exp (2 * π * I / (2 * (K + N))) - exp (-(2 * π * I / (2 * (K + N))))) •
        (1 : LevelBraidQuotient N K n) := by
  rw [exp_neg, exp_neg]
  exact skein N K i

/-- The relation holds at every crossing inside every braid: the braids `β σ_i γ`, `β σ_i⁻¹ γ`
and `β γ` are related as the generator, its inverse and the identity. -/
theorem skein_at_crossing (N K : ℕ) {n : ℕ} (β γ : Braid.BraidGroup n) (i : Fin (n - 1)) :
    exp (2 * π * I / (2 * N * (K + N))) • LevelBraidQuotient.ofBraid N K (β * σ i * γ) -
        (exp (2 * π * I / (2 * N * (K + N))))⁻¹ •
          LevelBraidQuotient.ofBraid N K (β * (σ i)⁻¹ * γ) =
      (exp (2 * π * I / (2 * (K + N))) - (exp (2 * π * I / (2 * (K + N))))⁻¹) •
        LevelBraidQuotient.ofBraid N K (β * γ) :=
  Homfly.braidClass_skein_mul _ _ (Homfly.skeinRel ℂ _ _ n) (Homfly.SkeinAlgebra.skeinRel_σ _ _)
    β γ i

/-- The classes of braids span the algebra. -/
theorem span_braids (N K n : ℕ) :
    Submodule.span ℂ (Set.range (LevelBraidQuotient.ofBraid N K :
      Braid.BraidGroup n → LevelBraidQuotient N K n)) = ⊤ :=
  Homfly.span_range_braidClass (Homfly.skeinRel ℂ _ _ n)

/-- The universal property of the quotient: a homomorphism from the braid group to the
multiplicative monoid of a complex algebra whose values on the Artin generators satisfy the
relation of the source extends in exactly one way to an algebra map. -/
theorem existsUnique_lift (N K : ℕ) {n : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]
    (f : Braid.BraidGroup n →* R)
    (hf : ∀ i : Fin (n - 1), exp (2 * π * I / (2 * N * (K + N))) • f (σ i) -
        (exp (2 * π * I / (2 * N * (K + N))))⁻¹ • f (σ i)⁻¹ =
      (exp (2 * π * I / (2 * (K + N))) - (exp (2 * π * I / (2 * (K + N))))⁻¹) • (1 : R)) :
    ∃! F : LevelBraidQuotient N K n →ₐ[ℂ] R, ∀ β, F (LevelBraidQuotient.ofBraid N K β) = f β :=
  ⟨Homfly.SkeinAlgebra.lift _ _ f hf, fun β => Homfly.SkeinAlgebra.lift_ofBraid _ _ f hf β,
    fun _ hG => Homfly.SkeinAlgebra.algHom_ext _ _ fun i =>
      (hG (σ i)).trans (Homfly.SkeinAlgebra.lift_ofBraid _ _ f hf (σ i)).symm⟩

/-- The relation in the universal property is needed: every algebra map out of the algebra
sends the classes of the generators to elements that satisfy it. -/
theorem skein_of_algHom (N K : ℕ) {n : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]
    (F : LevelBraidQuotient N K n →ₐ[ℂ] R) (i : Fin (n - 1)) :
    exp (2 * π * I / (2 * N * (K + N))) • F (LevelBraidQuotient.ofBraid N K (σ i)) -
        (exp (2 * π * I / (2 * N * (K + N))))⁻¹ • F (LevelBraidQuotient.ofBraid N K (σ i)⁻¹) =
      (exp (2 * π * I / (2 * (K + N))) - (exp (2 * π * I / (2 * (K + N))))⁻¹) • (1 : R) :=
  Homfly.SkeinAlgebra.algHom_skein _ _ F i

/-- The algebra on `n` strands has dimension `n !`, for all `N` and `K`. -/
theorem finrank_eq_factorial (N K n : ℕ) :
    Module.finrank ℂ (LevelBraidQuotient N K n) = n.factorial :=
  Homfly.SkeinAlgebra.finrank_eq_factorial _ _ (exp_ne_zero _) n

/-- For `N ≥ 1` the rescaled generator `g_i = q^{(N+1)/2N} σ_i`, with
`q^{(N+1)/2N} = (q^{1/2N})^{N+1}`, satisfies the quadratic relation `g_i² = (q - 1) g_i + q` of
the Iwahori–Hecke algebra, where `q = e^{2πi/(K+N)}`. -/
theorem hecke_generator_sq (N K : ℕ) (hN : N ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    exp (2 * π * I / (2 * N * (K + N))) ^ (N + 1) • LevelBraidQuotient.ofBraid N K (σ i) *
        exp (2 * π * I / (2 * N * (K + N))) ^ (N + 1) • LevelBraidQuotient.ofBraid N K (σ i) =
      (exp (2 * π * I / (K + N)) - 1) •
          exp (2 * π * I / (2 * N * (K + N))) ^ (N + 1) • LevelBraidQuotient.ofBraid N K (σ i) +
        exp (2 * π * I / (K + N)) • (1 : LevelBraidQuotient N K n) := by
  have ht : exp (2 * π * I / (2 * N * (K + N))) ≠ 0 := exp_ne_zero _
  have h : LevelBraidQuotient.ofBraid N K (σ i) * LevelBraidQuotient.ofBraid N K (σ i) =
      ((exp (2 * π * I / (2 * (K + N))) - (exp (2 * π * I / (2 * (K + N))))⁻¹) *
          (exp (2 * π * I / (2 * N * (K + N))))⁻¹) • LevelBraidQuotient.ofBraid N K (σ i) +
        ((exp (2 * π * I / (2 * N * (K + N))))⁻¹ * (exp (2 * π * I / (2 * N * (K + N))))⁻¹) •
          (1 : LevelBraidQuotient N K n) :=
    Homfly.SkeinAlgebra.ofBraid_σ_mul_self _ _ ht i
  rw [smul_mul_smul_comm, h, ← exp_levelRoot_pow_two_mul N K hN, ← exp_levelRoot_pow N K hN]
  match_scalars <;> field_simp <;> ring

/-- For `N ≥ 1` the algebra is the Iwahori–Hecke algebra of parameter `q = e^{2πi/(K+N)}`, whose
generators satisfy `T_i² = (q - 1) T_i + q`; the generator `T_i` is `q^{(N+1)/2N} σ_i`. -/
theorem exists_algEquiv_iwahoriHecke (N K : ℕ) (hN : N ≠ 0) (n : ℕ) :
    ∃ e : HeckeAlgebraB ℂ (exp (2 * π * I / (K + N)) - 1) (exp (2 * π * I / (K + N))) n ≃ₐ[ℂ]
        LevelBraidQuotient N K n,
      ∀ i : Fin (n - 1),
        e (HeckeAlgebraB.T (exp (2 * π * I / (K + N)) - 1) (exp (2 * π * I / (K + N))) i) =
          exp (2 * π * I / (2 * N * (K + N))) ^ (N + 1) •
            LevelBraidQuotient.ofBraid N K (σ i) := by
  have ht : exp (2 * π * I / (2 * N * (K + N))) ≠ 0 := exp_ne_zero _
  have ha : (exp (2 * π * I / (K + N)) - 1) * exp (2 * π * I / (2 * N * (K + N))) =
      exp (2 * π * I / (2 * N * (K + N))) ^ (N + 1) *
        (exp (2 * π * I / (2 * (K + N))) - (exp (2 * π * I / (2 * (K + N))))⁻¹) := by
    rw [← exp_levelRoot_pow_two_mul N K hN, ← exp_levelRoot_pow N K hN]
    field_simp
    ring
  have hb : exp (2 * π * I / (K + N)) *
      (exp (2 * π * I / (2 * N * (K + N))) * exp (2 * π * I / (2 * N * (K + N)))) =
        exp (2 * π * I / (2 * N * (K + N))) ^ (N + 1) *
          exp (2 * π * I / (2 * N * (K + N))) ^ (N + 1) := by
    rw [← exp_levelRoot_pow_two_mul N K hN]
    ring
  exact ⟨Homfly.SkeinAlgebra.heckeEquiv _ _ ht _ (pow_ne_zero _ ht) _ _ ha hb n,
    fun i => Homfly.SkeinAlgebra.heckeEquiv_T _ _ ht _ (pow_ne_zero _ ht) _ _ ha hb i⟩

/-- There is a one-dimensional representation in which every generator acts by
`q^{1/2} / q^{1/2N}`. -/
theorem exists_character (N K n : ℕ) :
    ∃ χ : LevelBraidQuotient N K n →ₐ[ℂ] ℂ, ∀ i : Fin (n - 1),
      χ (LevelBraidQuotient.ofBraid N K (σ i)) =
        exp (2 * π * I / (2 * (K + N))) * (exp (2 * π * I / (2 * N * (K + N))))⁻¹ := by
  have ht : exp (2 * π * I / (2 * N * (K + N))) ≠ 0 := exp_ne_zero _
  have hs : exp (2 * π * I / (2 * (K + N))) ≠ 0 := exp_ne_zero _
  exact Homfly.SkeinAlgebra.exists_character _ _ _ (mul_ne_zero hs (inv_ne_zero ht))
    (by field_simp) n

/-- There is a one-dimensional representation in which every generator acts by
`-1 / (q^{1/2} q^{1/2N})`. -/
theorem exists_character_neg (N K n : ℕ) :
    ∃ χ : LevelBraidQuotient N K n →ₐ[ℂ] ℂ, ∀ i : Fin (n - 1),
      χ (LevelBraidQuotient.ofBraid N K (σ i)) =
        -(exp (2 * π * I / (2 * (K + N))) * exp (2 * π * I / (2 * N * (K + N))))⁻¹ := by
  have ht : exp (2 * π * I / (2 * N * (K + N))) ≠ 0 := exp_ne_zero _
  have hs : exp (2 * π * I / (2 * (K + N))) ≠ 0 := exp_ne_zero _
  exact Homfly.SkeinAlgebra.exists_character _ _ _
    (neg_ne_zero.2 (inv_ne_zero (mul_ne_zero hs ht))) (by field_simp; ring) n

/-- A generator acts in a one-dimensional representation by `q^{1/2} / q^{1/2N}` or by
`-1 / (q^{1/2} q^{1/2N})`. -/
theorem character_value (N K : ℕ) {n : ℕ} (χ : LevelBraidQuotient N K n →ₐ[ℂ] ℂ)
    (i : Fin (n - 1)) :
    χ (LevelBraidQuotient.ofBraid N K (σ i)) =
        exp (2 * π * I / (2 * (K + N))) * (exp (2 * π * I / (2 * N * (K + N))))⁻¹ ∨
      χ (LevelBraidQuotient.ofBraid N K (σ i)) =
        -(exp (2 * π * I / (2 * (K + N))) * exp (2 * π * I / (2 * N * (K + N))))⁻¹ :=
  Homfly.SkeinAlgebra.character_eq_or _ _ (exp_ne_zero _) _ (exp_ne_zero _) rfl χ i

/-- The two Artin generators on three strands have different classes. -/
theorem generator_zero_ne_generator_one (N K : ℕ) :
    LevelBraidQuotient.ofBraid N K (σ (0 : Fin (3 - 1))) ≠
      (LevelBraidQuotient.ofBraid N K (σ (1 : Fin (3 - 1))) : LevelBraidQuotient N K 3) :=
  Homfly.SkeinAlgebra.ofBraid_σ_zero_ne_σ_one _ _ (exp_ne_zero _)

/-- On at most one strand the algebra is the field of complex numbers. -/
theorem bijective_algebraMap_of_le_one (N K : ℕ) {n : ℕ} (hn : n ≤ 1) :
    Function.Bijective (algebraMap ℂ (LevelBraidQuotient N K n)) := by
  have hsub : Subsingleton (Braid.BraidGroup n) := subsingleton_of_le_one hn
  obtain ⟨χ, hχ, -⟩ := existsUnique_lift N K (1 : Braid.BraidGroup n →* ℂ)
    fun i => absurd i.isLt (by omega)
  constructor
  · intro a b hab
    have := congrArg χ hab
    simpa using this
  · intro y
    have hy : y ∈ Submodule.span ℂ (Set.range (LevelBraidQuotient.ofBraid N K :
        Braid.BraidGroup n → LevelBraidQuotient N K n)) := by
      rw [span_braids]
      exact Submodule.mem_top
    have hrange : Set.range (LevelBraidQuotient.ofBraid N K :
        Braid.BraidGroup n → LevelBraidQuotient N K n) = {1} := by
      ext z
      constructor
      · rintro ⟨β, rfl⟩
        rw [Subsingleton.elim β 1, map_one]
        rfl
      · rintro rfl
        exact ⟨1, map_one _⟩
    rw [hrange, Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]⟩

/-- For `N = 2` and `K = 1`, where `q = e^{2πi/3}`, the roots are `q^{1/4} = (√3 + i) / 2` and
`q^{1/2} = (1 + √3 i) / 2`, and the relation reads
`(√3 + i) / 2 · σ_i - (√3 - i) / 2 · σ_i⁻¹ = √3 i`. -/
theorem skein_two_one {n : ℕ} (i : Fin (n - 1)) :
    (((√3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) • LevelBraidQuotient.ofBraid 2 1 (σ i) -
        (((√3 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * I) • LevelBraidQuotient.ofBraid 2 1 (σ i)⁻¹ =
      (((√3 : ℝ) : ℂ) * I) • (1 : LevelBraidQuotient 2 1 n) := by
  have h := skein_neg_exponent 2 1 i
  have e1 : (2 * π * I / (2 * ((2 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) + ((2 : ℕ) : ℂ))) : ℂ) =
      ((π / 6 : ℝ) : ℂ) * I := by
    push_cast
    ring
  have e2 : (2 * π * I / (2 * (((1 : ℕ) : ℂ) + ((2 : ℕ) : ℂ))) : ℂ) = ((π / 3 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e1, e2, ← neg_mul, ← neg_mul, ← ofReal_neg, ← ofReal_neg, exp_mul_I, exp_mul_I, exp_mul_I,
    exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  convert h using 2
  · push_cast
    ring_nf
  · push_cast
    ring

/-- For `N = 2` and `K = 1` no one-dimensional representation sends a generator to `1`. -/
theorem not_exists_character_one :
    ¬ ∃ χ : LevelBraidQuotient 2 1 2 →ₐ[ℂ] ℂ,
      χ (LevelBraidQuotient.ofBraid 2 1 (σ (0 : Fin (2 - 1)))) = 1 := by
  rintro ⟨χ, hχ⟩
  have hmul : χ (LevelBraidQuotient.ofBraid 2 1 (σ (0 : Fin (2 - 1)))⁻¹) *
      χ (LevelBraidQuotient.ofBraid 2 1 (σ (0 : Fin (2 - 1)))) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rw [hχ, mul_one] at hmul
  have h := congrArg χ (skein_two_one (n := 2) 0)
  rw [map_sub, map_smul, map_smul, map_smul, hχ, hmul, map_one] at h
  have him := congrArg Complex.im h
  simp only [smul_eq_mul, mul_one, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
    mul_zero, add_zero, zero_add] at him
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (√3 : ℝ) = 1 := by linarith
  rw [h1] at h3
  norm_num at h3

/-- For `N ≥ 1` the algebra is the library's algebra `HeckeAlgebra.SlNParam` at Andersen and
Ueno's parameter, presented with the braid group of the Coxeter matrix: its generators correspond
to the classes of the Artin generators. -/
theorem exists_algEquiv_slNParam (N K : ℕ) (hN : N ≠ 0) (n : ℕ) :
    ∃ e : HeckeAlgebra.SlNParam (HeckeAlgebra.andersenUenoParameter N K) N n ≃ₐ[ℂ]
        LevelBraidQuotient N K n,
      ∀ i : Fin (n - 1), e (HeckeAlgebra.generator (HeckeAlgebra.andersenUenoParameter N K) N n i) =
        LevelBraidQuotient.ofBraid N K (σ i) := by
  have key : ∀ z' : ℂ, exp (2 * π * I / (2 * N * (K + N))) ^ N -
        (exp (2 * π * I / (2 * N * (K + N))) ^ N)⁻¹ = z' →
      ∃ e : HeckeAlgebra.SlNParam (HeckeAlgebra.andersenUenoParameter N K) N n ≃ₐ[ℂ]
          Homfly.SkeinAlgebra ℂ (exp (2 * π * I / (2 * N * (K + N)))) z' n,
        ∀ i : Fin (n - 1),
          e (HeckeAlgebra.generator (HeckeAlgebra.andersenUenoParameter N K) N n i) =
            Homfly.SkeinAlgebra.ofBraid (exp (2 * π * I / (2 * N * (K + N)))) z' (σ i) := by
    rintro z' rfl
    exact HeckeAlgebra.exists_algEquiv_skeinAlgebra (HeckeAlgebra.andersenUenoParameter N K)⁻¹ _ n
      _ (mul_inv_cancel₀ (exp_ne_zero _))
  exact key _ (by rw [exp_levelRoot_pow N K hN])

end Hecke.LevelBraidQuotientSanity
