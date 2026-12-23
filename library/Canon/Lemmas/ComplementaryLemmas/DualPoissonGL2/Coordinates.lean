import Canon.RingTheory.Poisson.TensorProduct
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.Basic

/-!
# Functions of two invertible and two free variables

The functions on the pairs of an upper and a lower triangular matrix of size two with inverse
diagonals are the polynomials in the entries `b` and `c` off the diagonals and in the diagonal
entries `a` and `d` and their inverses.  Derivations and brackets on them are determined by these
four functions, whose derivatives are arbitrary.

## Main definitions

* `ComplementaryLemmas.BorelPair`: the coordinates.

## Main results

* `ComplementaryLemmas.BorelPair.exists_derivation`: derivatives are arbitrary.
* `ComplementaryLemmas.BorelPair.eq_zero`, `ComplementaryLemmas.BorelPair.bracket_eq_zero`: derivations and
  brackets are determined by the coordinates.
-/

noncomputable section

namespace ComplementaryLemmas

/-- Coordinates on a commutative algebra: two invertible ones and two free ones. -/
structure BorelPair (Q : Type) [CommRing Q] [Algebra ℚ Q] where
  /-- The first entry of the upper triangular matrix on the diagonal. -/
  a : Q
  /-- The inverse of `a`. -/
  a' : Q
  /-- The second entry of the upper triangular matrix on the diagonal. -/
  d : Q
  /-- The inverse of `d`. -/
  d' : Q
  /-- The entry of the upper triangular matrix off the diagonal. -/
  b : Q
  /-- The entry of the lower triangular matrix off the diagonal. -/
  c : Q
  a_mul : a * a' = 1
  d_mul : d * d' = 1
  hom_ext {N : Type} [CommRing N] [Algebra ℚ N] {φ ψ : Q →ₐ[ℚ] N} : φ a = ψ a → φ d = ψ d →
    φ b = ψ b → φ c = ψ c → φ = ψ
  exists_hom {N : Type} [CommRing N] [Algebra ℚ N] {α α' δ δ' : N} (β γ : N) : α * α' = 1 →
    δ * δ' = 1 → ∃ φ : Q →ₐ[ℚ] N, φ a = α ∧ φ d = δ ∧ φ b = β ∧ φ c = γ

namespace BorelPair

variable {Q N : Type} [CommRing Q] [Algebra ℚ Q] [CommRing N] [Algebra ℚ N] (X : BorelPair Q)

/-- A derivation along an algebra map is zero if it is so on the coordinates. -/
theorem eq_zero (φ : Q →ₐ[ℚ] N) {F : Q →ₗ[ℚ] N} (hF : ∀ x y, F (x * y) = φ x * F y + φ y * F x)
    (ha : F X.a = 0) (hd : F X.d = 0) (hb : F X.b = 0) (hc : F X.c = 0) : F = 0 := by
  have h1 : F 1 = 0 := by simpa using hF 1 1
  let ψ : Q →ₐ[ℚ] DualNumber N := AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom ℚ N N).toLinearMap ∘ₗ φ.toLinearMap +
      (TrivSqZeroExt.inrHom N N).restrictScalars ℚ ∘ₗ F)
    (by ext <;> simp [h1]) (fun x y => by ext <;> simp [hF, mul_comm])
  have hψ : ∀ x, ψ x = TrivSqZeroExt.inl (φ x) + TrivSqZeroExt.inr (F x) := fun x => rfl
  have h : ψ = (TrivSqZeroExt.inlAlgHom ℚ N N).comp φ := X.hom_ext (by simp [hψ, ha])
    (by simp [hψ, hd]) (by simp [hψ, hb]) (by simp [hψ, hc])
  refine LinearMap.ext fun x => ?_
  have h2 := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun h x)
  simpa [hψ] using h2

/-- Two brackets along an algebra map are equal if they are so on the coordinates. -/
theorem bracket_eq_zero (φ : Q →ₐ[ℚ] N) {B : Q →ₗ[ℚ] Q →ₗ[ℚ] N} (hB : ∀ x y, B y x = -B x y)
    (h : ∀ x y z, B x (y * z) = φ y * B x z + φ z * B x y) (had : B X.a X.d = 0)
    (hab : B X.a X.b = 0) (hac : B X.a X.c = 0) (hdb : B X.d X.b = 0) (hdc : B X.d X.c = 0)
    (hbc : B X.b X.c = 0) : B = 0 := by
  have : IsAddTorsionFree N := .of_module_rat N
  have hself : ∀ x, B x x = 0 := fun x => self_eq_neg.1 (hB x x)
  have key : ∀ x, B x X.a = 0 → B x X.d = 0 → B x X.b = 0 → B x X.c = 0 → ∀ y, B y x = 0 :=
    fun x h1 h2 h3 h4 y => by
      rw [hB, X.eq_zero φ (F := B x) (h x) h1 h2 h3 h4, LinearMap.zero_apply, neg_zero]
  refine LinearMap.ext fun x => X.eq_zero φ (h x) ?_ ?_ ?_ ?_
  · exact key _ (hself _) had hab hac x
  · exact key _ (by rw [hB, had, neg_zero]) (hself _) hdb hdc x
  · exact key _ (by rw [hB, hab, neg_zero]) (by rw [hB, hdb, neg_zero]) (hself _) hbc x
  · exact key _ (by rw [hB, hac, neg_zero]) (by rw [hB, hdc, neg_zero])
      (by rw [hB, hbc, neg_zero]) (hself _) x

/-- The derivatives of the coordinates are arbitrary. -/
theorem exists_derivation (α δ β γ : Q) : ∃ D : Derivation ℚ Q Q,
    D X.a = α ∧ D X.d = δ ∧ D X.b = β ∧ D X.c = γ := by
  have hunit : ∀ {x x' : Q} (y : Q), x * x' = 1 → (TrivSqZeroExt.inl x + TrivSqZeroExt.inr y :
      DualNumber Q) * (TrivSqZeroExt.inl x' + TrivSqZeroExt.inr (-(x' * x' * y))) = 1 :=
    fun {x x'} y h => by
      ext
      · simp [h]
      · simp
        linear_combination (-(x' * y)) * h
  obtain ⟨φ, ha, hd, hb, hc⟩ := X.exists_hom (TrivSqZeroExt.inl X.b + TrivSqZeroExt.inr β)
    (TrivSqZeroExt.inl X.c + TrivSqZeroExt.inr γ) (hunit α X.a_mul) (hunit δ X.d_mul)
  have h : (TrivSqZeroExt.fstHom ℚ Q Q).comp φ = AlgHom.id ℚ Q := X.hom_ext (by simp [ha])
    (by simp [hd]) (by simp [hb]) (by simp [hc])
  have h1 : ∀ x, (φ x).fst = x := fun x => AlgHom.congr_fun h x
  refine ⟨Derivation.mk' ((TrivSqZeroExt.sndHom Q Q).restrictScalars ℚ ∘ₗ φ.toLinearMap)
    fun x y => ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1, mul_comm]
  · simp [ha]
  · simp [hd]
  · simp [hb]
  · simp [hc]

end BorelPair

end ComplementaryLemmas

end
