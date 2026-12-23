/-
The Hermitian supertrace pairing and symbols of families in Clifford dimension four.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Expansion
import Canon.Lemmas.Clifford.DimensionFour.HeatDensity
import Mathlib.Algebra.Star.Module

/-!
# The supertrace pairing of two parametrices

When the generators are skew for a star operation the pairing `τ (star x * y)` kills total degree
at most three, so the limit of the pairing of two parametrices only sees the symbols; it is four
times the supertrace of the fourth coefficient.  Symbols given centre by centre are the symbols
of the family with coefficients continuous in the centre.
-/

open Finset HeatParametrix AddMonoidAlgebra

noncomputable section

namespace CliffordFour

variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A] {ι : Type*} {γ : ι → A}

omit [Algebra ℝ A] [StarModule ℝ A] in
/-- The star of a word is the reversed word, with a sign. -/
theorem star_word (hs : ∀ a, star (γ a) = -γ a) (l : List ι) :
    star (word γ l) = (-1 : A) ^ l.length * word γ l.reverse := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    rw [show word γ (a :: l) = γ a * word γ l by simp [word], star_mul, ih, hs,
      show word γ (a :: l).reverse = word γ l.reverse * γ a by simp [word]]
    simp [pow_succ, mul_assoc]

omit [StarModule ℝ A] in
/-- The star of a coefficient is a coefficient. -/
theorem star_mem_coefficients (hs : ∀ a, star (γ a) = -γ a) {x : A} (hx : x ∈ coefficients γ) :
    star x ∈ coefficients γ :=
  mem_coefficients.2 fun a => by
    have h := congrArg star (mem_coefficients.1 hx a)
    rw [star_mul, star_mul, hs, mul_neg, neg_mul, neg_inj] at h
    exact h.symm

/-- The filtration is stable under the star. -/
theorem star_mem_filtration (hs : ∀ a, star (γ a) = -γ a) {k : ℕ} {y : A}
    (hy : y ∈ filtration γ k) : star y ∈ filtration γ k := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ hx hx' => simpa using add_mem hx hx'
  | smul r x _ hx => simpa [star_smul] using Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨l, c, hl, hc, rfl⟩ := hx
    rw [star_mul, star_word hs]
    have hm : star c * (-1 : A) ^ l.length ∈ coefficients γ :=
      mul_mem (star_mem_coefficients hs hc) (pow_mem (neg_mem (one_mem _)) _)
    rw [← mul_assoc, (commute_word hm l.reverse).eq]
    exact word_mul_mem_filtration (by simpa using hl) hm

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {γ : Fin 4 → A} {τ : A →ₗ[ℝ] M}
  (hγ : IsCliffordFamily γ) (hτ : IsSupertrace γ τ) (hs : ∀ a, star (γ a) = -γ a)
include hγ hτ hs

/-- The pairing kills total degree at most three. -/
theorem supertrace_star_mul_eq_zero {i j : ℕ} (hij : i + j ≤ 3) {x y : A}
    (hx : x ∈ filtration γ i) (hy : y ∈ filtration γ j) : τ (star x * y) = 0 :=
  hτ.eq_zero_of_mem hγ
    (filtration_mono γ hij (mul_mem_filtration (star_mem_filtration hs hx) hy))

omit hτ [StarModule ℝ A] in
/-- A two-form with skew coefficients is self-adjoint. -/
theorem star_twoForm {F : Fin 4 → Fin 4 → A} (hF : ∀ a b, F a b ∈ coefficients γ)
    (hFs : ∀ a b, star (F a b) = -F a b) : star (twoForm γ F) = twoForm γ F := by
  have h : ∀ a b, a ≠ b → star (γ a * γ b * F a b) = γ a * γ b * F a b := by
    intro a b hab
    rw [star_mul, star_mul, hFs, hs, hs, neg_mul_neg, neg_mul, ← mul_neg, ← hγ.anticomm hab]
    exact ((commute_of_mem (hF a b) a).mul_right (commute_of_mem (hF a b) b)).eq
  simp only [twoForm, star_add, h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide),
    h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide)]

omit hτ in
/-- The curvature two-forms are skew-adjoint. -/
theorem star_spinCurvature (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    star (spinCurvature γ R i j) = -spinCurvature γ R i j := by
  have h : ∀ a b, a ≠ b → ∀ r : ℝ, star (γ a * γ b * algebraMap ℝ A r)
      = -(γ a * γ b * algebraMap ℝ A r) := by
    intro a b hab r
    rw [star_mul, star_mul, ← algebraMap_star_comm, star_trivial, hs, hs, neg_mul_neg,
      hγ.anticomm hab, Algebra.commutes, neg_mul, neg_neg]
  simp only [spinCurvature, twoForm, star_smul, star_trivial, star_add, h 0 1 (by decide),
    h 0 2 (by decide), h 0 3 (by decide), h 1 2 (by decide), h 1 3 (by decide),
    h 2 3 (by decide), ← smul_neg, neg_add]

/-- **The value of the pairing on the symbols**: four times the density. -/
theorem pairing_symbols {F : Fin 4 → Fin 4 → A} (hF : ∀ a b, F a b ∈ coefficients γ)
    (hFs : ∀ a b, star (F a b) = -F a b) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {E X : A}
    (hE : E = twoForm γ F)
    (hX : X = (2⁻¹ : ℝ) • (E * E) - (2 / 3 : ℝ) • ∑ i, quadSymbol (spinCurvature γ R) i i) :
    τ (star 1 * X) + τ (star X * 1) + τ (star E * E)
      = (4 : ℝ) • ((2⁻¹ : ℝ) • τ (volume γ * wedge F F)
        + (48⁻¹ * curvatureWedge R) • τ (volume γ)) := by
  have hEs : star E = E := hE ▸ star_twoForm hγ hs hF hFs
  have hXs : star X = X := by
    simp only [hX, quadSymbol, star_sub, star_smul, star_trivial, star_mul, star_sum, star_neg,
      star_spinCurvature hγ hs, hEs, neg_mul_neg]
  rw [star_one, one_mul, mul_one, hXs, hEs, ← supertrace_symbols hγ hτ hF R, hX, hE, map_sub,
    map_sub, map_smul, map_smul, map_smul]
  module

omit hγ hτ hs

/-- The normalisation of the limit of the pairing: it is that of the heat kernel on the
diagonal. -/
theorem inv_sqrt_eight_pi_pow_mul_four :
    (Real.sqrt (8 * Real.pi))⁻¹ ^ 4 * 4 = (16 * Real.pi ^ 2)⁻¹ := by
  rw [inv_pow, show Real.sqrt (8 * Real.pi) ^ 4 = (Real.sqrt (8 * Real.pi) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

section Family

variable {X : Type*} [TopologicalSpace X] {A : Type*} [NormedRing A]
  [NormedAlgebra ℝ A] {d : ℕ}

/-- **Symbols centre by centre.**  A jet with coefficients continuous in the centre has the
symbols that its values at each centre have. -/
theorem hasSymbols_pointwise {G : ℕ → Submodule ℝ A} (hG : Monotone G)
    (hmul : ∀ {i j : ℕ} {x y : A}, x ∈ G i → y ∈ G j → x * y ∈ G (i + j)) (hone : (1 : A) ∈ G 0)
    {J : Jet C(X, A) d} {J' : X → Jet A d} {E : C(X, A)} {B Q : Fin d → Fin d → C(X, A)}
    (ha : ∀ x i j m α, (J.a i j m).coeff α x = ((J' x).a i j m).coeff α)
    (hb : ∀ x i m α, (J.b i m).coeff α x = ((J' x).b i m).coeff α)
    (hc : ∀ x m α, (J.c m).coeff α x = ((J' x).c m).coeff α)
    (h : ∀ x, (J' x).HasSymbols G (E x) (fun i j => B i j x) (fun i j => Q i j x)) :
    J.HasSymbols (fun k => pointwise (G k)) E B Q where
  mono _ _ hkl _ hf x := hG hkl (hf x)
  mul_mem hf hg x := hmul (hf x) (hg x)
  one_mem _ := hone
  a_mem i j m α x := ha x i j m α ▸ (h x).a_mem i j m α
  b_zero_mem i α x := hb x i 0 α ▸ (h x).b_zero_mem i α
  b_mem i m α x := hb x i m α ▸ (h x).b_mem i m α
  c_low_mem m hm α x := hc x m α ▸ (h x).c_low_mem m hm α
  c_mem m α x := hc x m α ▸ (h x).c_mem m α
  E_mem x := (h x).E_mem
  B_mem i j x := (h x).B_mem i j
  B_antisymm i j := ContinuousMap.ext fun x => (h x).B_antisymm i j
  c_zero α x := by
    have e := (h x).c_zero α
    simp only [coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_apply] at e ⊢
    rw [ContinuousMap.sub_apply, hc x 0 α]
    convert e using 2
    split <;> rfl
  b_one i α x := by
    have e := (h x).b_one i α
    simp only [coeff_sub, Finsupp.sub_apply, coeff_sum, Finsupp.finsetSum_apply, coeff_single,
      Finsupp.single_apply] at e ⊢
    rw [ContinuousMap.sub_apply, hb x i 1 α, ContinuousMap.sum_apply]
    convert e using 3 with j
    split <;> rfl
  c_two α x := by
    have e := (h x).c_two α
    simp only [coeff_sub, Finsupp.sub_apply, coeff_sum, Finsupp.finsetSum_apply, coeff_single,
      Finsupp.single_apply] at e ⊢
    rw [ContinuousMap.sub_apply, hc x 2 α]
    simp only [ContinuousMap.sum_apply]
    convert e using 3 with i
    refine sum_congr rfl fun j _ => ?_
    split <;> rfl

end Family

end CliffordFour
