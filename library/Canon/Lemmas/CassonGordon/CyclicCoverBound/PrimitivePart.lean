/-
The primitive part of an endomorphism of finite order of a rational vector space.
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The primitive part

For an endomorphism `T` of a rational vector space with `T ^ N = 1` the *primitive part* is the
kernel of `Φ_N(T)`, `Φ_N` the cyclotomic polynomial.  It is a direct summand, so taking it is
exact on equivariant maps, and for an invariant form it is orthogonal to the image of `Φ_N(T)`.

## Main results

* `CassonGordon.primitivePart`, `CassonGordon.exists_primitivePart_add`: the decomposition.
* `CassonGordon.primitivePart_inf_range`: exactness.
* `CassonGordon.apply_aeval_eq_zero`: orthogonality.
* `CassonGordon.finrank_primitivePart_eq_of_pairing`: a perfect invariant pairing.
-/

open Polynomial Module

noncomputable section

namespace CassonGordon

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] {N : ℕ}

/-- The primitive part of an endomorphism `T`: the kernel of the cyclotomic polynomial in `T`. -/
def primitivePart (N : ℕ) (T : Module.End ℚ V) : Submodule ℚ V :=
  LinearMap.ker (aeval T (cyclotomic N ℚ))

/-- The value of a polynomial times the variable. -/
theorem aeval_mul_X_apply (T : Module.End ℚ V) (a : ℚ[X]) (x : V) :
    aeval T (a * X) x = aeval T a (T x) := by
  rw [map_mul, aeval_X, Module.End.mul_apply]

/-- The value of the variable times a polynomial. -/
theorem aeval_X_mul_apply (T : Module.End ℚ V) (a : ℚ[X]) (x : V) :
    aeval T (a * X) x = T (aeval T a x) := by
  rw [mul_comm, map_mul, aeval_X, Module.End.mul_apply]

/-- Polynomials in one endomorphism commute. -/
theorem aeval_aeval_comm (T : Module.End ℚ V) (a b : ℚ[X]) (x : V) :
    aeval T a (aeval T b x) = aeval T b (aeval T a x) := by
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]

/-- An equivariant map commutes with the polynomials in the endomorphisms. -/
theorem apply_aeval_of_comm {T : Module.End ℚ V} {T' : Module.End ℚ W} (f : V →ₗ[ℚ] W)
    (hf : ∀ x, f (T x) = T' (f x)) (a : ℚ[X]) (x : V) : f (aeval T a x) = aeval T' a (f x) := by
  induction a using Polynomial.induction_on generalizing x with
  | C r => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq]
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, aeval_mul_X_apply, aeval_mul_X_apply, ih, hf]

/-- An equivariant map carries the primitive part into the primitive part. -/
theorem apply_mem_primitivePart {T : Module.End ℚ V} {T' : Module.End ℚ W} (f : V →ₗ[ℚ] W)
    (hf : ∀ x, f (T x) = T' (f x)) {x : V} (hx : x ∈ primitivePart N T) :
    f x ∈ primitivePart N T' := by
  rw [primitivePart, LinearMap.mem_ker] at hx ⊢
  rw [← apply_aeval_of_comm f hf, hx, map_zero]

/-- The cyclotomic polynomial is prime to the rest of `X ^ N - 1`. -/
theorem exists_cyclotomic_mul_eq (hN : 0 < N) :
    ∃ Ψ : ℚ[X], cyclotomic N ℚ * Ψ = X ^ N - 1 ∧ IsCoprime (cyclotomic N ℚ) Ψ := by
  obtain ⟨Ψ, hΨ⟩ := cyclotomic.dvd_X_pow_sub_one N ℚ
  refine ⟨Ψ, hΨ.symm, Polynomial.Separable.isCoprime ?_⟩
  rw [← hΨ, ← C_1]
  exact separable_X_pow_sub_C 1 (by exact_mod_cast hN.ne') one_ne_zero

/-- Every vector is the sum of a primitive vector and a value of the cyclotomic polynomial. -/
theorem exists_primitivePart_add (hN : 0 < N) {T : Module.End ℚ V} (hT : T ^ N = 1) :
    ∃ e b : ℚ[X], ∀ x, aeval T e x ∈ primitivePart N T ∧
      x = aeval T e x + aeval T (cyclotomic N ℚ) (aeval T b x) ∧
      (x ∈ primitivePart N T → aeval T e x = x) := by
  obtain ⟨Ψ, hΨ, b, c, hbc⟩ := exists_cyclotomic_mul_eq hN
  refine ⟨c * Ψ, b, fun x => ?_⟩
  have h0 : aeval T (X ^ N - 1 : ℚ[X]) = 0 := by simp [hT]
  have h1 : x = aeval T (c * Ψ) x + aeval T (cyclotomic N ℚ) (aeval T b x) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_comm (cyclotomic N ℚ) b, ← LinearMap.add_apply,
      ← map_add, add_comm, hbc, map_one, Module.End.one_apply]
  refine ⟨?_, h1, fun hx => ?_⟩
  · rw [primitivePart, LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul,
      mul_left_comm, hΨ, map_mul, h0, mul_zero, LinearMap.zero_apply]
  · rw [primitivePart, LinearMap.mem_ker] at hx
    rw [aeval_aeval_comm T (cyclotomic N ℚ) b, hx, map_zero, add_zero] at h1
    exact h1.symm

/-- **Exactness.**  The primitive vectors in the range of an equivariant map are the images of
the primitive vectors. -/
theorem primitivePart_inf_range (hN : 0 < N) {T : Module.End ℚ V} {T' : Module.End ℚ W}
    (hT : T ^ N = 1) (f : V →ₗ[ℚ] W) (hf : ∀ x, f (T x) = T' (f x)) :
    primitivePart N T' ⊓ LinearMap.range f = (primitivePart N T).map f := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.2 fun x hx =>
    ⟨apply_mem_primitivePart f hf hx, x, rfl⟩)
  rintro y ⟨hy, x, rfl⟩
  obtain ⟨e, b, h⟩ := exists_primitivePart_add hN hT
  obtain ⟨he, hsum, -⟩ := h x
  refine ⟨_, he, ?_⟩
  have h2 : aeval T' (cyclotomic N ℚ) (f (aeval T b x)) = f x - f (aeval T e x) := by
    rw [← apply_aeval_of_comm f hf, ← map_sub]
    congr 1
    exact eq_sub_of_add_eq' hsum.symm
  have h3 : f x - f (aeval T e x) ∈ primitivePart N T' :=
    Submodule.sub_mem _ hy (apply_mem_primitivePart f hf he)
  rw [← h2] at h3
  -- a primitive value of the cyclotomic polynomial is zero
  obtain ⟨Ψ, hΨ, c, d, hcd⟩ := exists_cyclotomic_mul_eq (N := N) hN
  have h4 : aeval T' Ψ (aeval T' (cyclotomic N ℚ) (f (aeval T b x))) = 0 := by
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, hΨ, ← apply_aeval_of_comm f hf]
    simp [hT]
  rw [primitivePart, LinearMap.mem_ker] at h3
  have h5 := congrArg (fun q : ℚ[X] => aeval T' q (aeval T' (cyclotomic N ℚ) (f (aeval T b x)))) hcd
  simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, h3, h4, map_zero,
    add_zero, map_one, Module.End.one_apply] at h5
  rw [← h5] at h2
  exact (sub_eq_zero.1 h2.symm).symm

/-- The cyclotomic polynomial vanishes on the primitive part at the inverse as well. -/
theorem aeval_pow_pred_eq_zero (hN : 0 < N) {T : Module.End ℚ V} {x : V}
    (hx : x ∈ primitivePart N T) : aeval (T ^ (N - 1)) (cyclotomic N ℚ) x = 0 := by
  obtain ⟨c, hc⟩ : cyclotomic N ℚ ∣ (cyclotomic N ℚ).comp (X ^ (N - 1)) := by
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ N :=
      ⟨_, Complex.isPrimitiveRoot_exp N hN.ne'⟩
    rw [cyclotomic_eq_minpoly_rat hζ hN]
    refine minpoly.dvd _ _ ?_
    rw [aeval_comp, map_pow, aeval_X, ← cyclotomic_eq_minpoly_rat hζ hN, aeval_def,
      eval₂_eq_eval_map, map_cyclotomic]
    refine (hζ.pow_of_coprime _ ?_).isRoot_cyclotomic hN
    rcases N with - | m
    · omega
    · simp
  have h : aeval (T ^ (N - 1)) (cyclotomic N ℚ) = aeval T c * aeval T (cyclotomic N ℚ) := by
    rw [← map_mul, mul_comm, ← hc, aeval_comp, map_pow, aeval_X]
  rw [h, Module.End.mul_apply, show aeval T (cyclotomic N ℚ) x = 0 from hx, map_zero]

/-- A polynomial in `T` on the second variable of an invariant pairing is the polynomial in the
inverse on the first. -/
theorem apply_aeval_right {N : ℕ} (hN : 0 < N) (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) {T : Module.End ℚ V}
    {T' : Module.End ℚ W} (hT : T ^ N = 1) (hB : ∀ x y, B (T x) (T' y) = B x y) (a : ℚ[X])
    (x : V) (y : W) : B x (aeval T' a y) = B (aeval (T ^ (N - 1)) a x) y := by
  have h1 : ∀ x y, B x (T' y) = B ((T ^ (N - 1)) x) y := fun x y => by
    rw [← hB ((T ^ (N - 1)) x) y, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hN, hT,
      Module.End.one_apply]
  induction a using Polynomial.induction_on generalizing x y with
  | C r => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq]
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, aeval_mul_X_apply, aeval_X_mul_apply, ih, h1]

/-- **Orthogonality.**  The primitive part is orthogonal to the values of the cyclotomic
polynomial under an invariant pairing. -/
theorem apply_aeval_eq_zero (hN : 0 < N) (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) {T : Module.End ℚ V}
    {T' : Module.End ℚ W} (hT : T ^ N = 1) (hB : ∀ x y, B (T x) (T' y) = B x y) {x : V}
    (hx : x ∈ primitivePart N T) (y : W) : B x (aeval T' (cyclotomic N ℚ) y) = 0 := by
  rw [apply_aeval_right hN B hT hB, aeval_pow_pred_eq_zero hN hx, map_zero, LinearMap.zero_apply]

/-- The primitive parts of spaces in perfect invariant duality have the same dimension. -/
theorem finrank_primitivePart_eq_of_pairing (hN : 0 < N) (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ)
    (hB₁ : Function.Injective B) (hB₂ : Function.Surjective B) {T : Module.End ℚ V}
    {T' : Module.End ℚ W} (hT : T ^ N = 1) (hT' : T' ^ N = 1)
    (hB : ∀ x y, B (T x) (T' y) = B x y) :
    finrank ℚ (primitivePart N T) = finrank ℚ (primitivePart N T') := by
  obtain ⟨e, b, h⟩ := exists_primitivePart_add (N := N) hN hT'
  have hmem : ∀ x : V, x ∈ primitivePart N T ↔ ∀ y, B x (aeval T' (cyclotomic N ℚ) y) = 0 := by
    refine fun x => ⟨fun hx => apply_aeval_eq_zero hN B hT hB hx, fun hx => ?_⟩
    obtain ⟨e', b', h'⟩ := exists_primitivePart_add (N := N) hN hT
    obtain ⟨he, hsum, -⟩ := h' x
    suffices aeval T (cyclotomic N ℚ) (aeval T b' x) = 0 by
      rw [hsum, this, add_zero]
      exact he
    refine (injective_iff_map_eq_zero B).1 hB₁ _ (LinearMap.ext fun y => ?_)
    obtain ⟨hey, hsy, -⟩ := h y
    have hflip : ∀ u v, B.flip (T' u) (T v) = B.flip u v := fun u v => hB v u
    rw [hsy, map_add, LinearMap.zero_apply,
      show B (aeval T (cyclotomic N ℚ) (aeval T b' x)) (aeval T' e y) = 0 from
        apply_aeval_eq_zero hN B.flip hT' hflip hey _, zero_add,
      eq_sub_of_add_eq' hsum.symm, map_sub, LinearMap.sub_apply, hx,
      apply_aeval_eq_zero hN B hT hB he, sub_zero]
  let L : primitivePart N T →ₗ[ℚ] Module.Dual ℚ (primitivePart N T') :=
    (primitivePart N T').subtype.dualMap ∘ₗ B.domRestrict (primitivePart N T)
  have hL : Function.Bijective L := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ h0
      refine Subtype.ext ((injective_iff_map_eq_zero B).1 hB₁ x (LinearMap.ext fun y => ?_))
      obtain ⟨hey, hsy, -⟩ := h y
      have h1 : B x (aeval T' e y) = 0 := LinearMap.congr_fun h0 ⟨_, hey⟩
      rw [hsy, map_add, h1, apply_aeval_eq_zero hN B hT hB hx, add_zero, LinearMap.zero_apply]
    · intro l
      obtain ⟨x, hx⟩ := hB₂ (l ∘ₗ (aeval T' e).codRestrict _ fun y => (h y).1)
      have hxP : x ∈ primitivePart N T := (hmem x).2 fun y => by
        rw [hx, LinearMap.comp_apply]
        convert map_zero l
        refine Subtype.ext ?_
        change aeval T' e (aeval T' (cyclotomic N ℚ) y) = 0
        rw [aeval_aeval_comm]
        exact (h y).1
      refine ⟨⟨x, hxP⟩, LinearMap.ext fun y => ?_⟩
      change B x y.1 = l y
      rw [hx, LinearMap.comp_apply]
      exact congrArg l (Subtype.ext ((h y.1).2.2 y.2))
  rw [(LinearEquiv.ofBijective L hL).finrank_eq]
  exact Subspace.dual_finrank_eq

end CassonGordon
