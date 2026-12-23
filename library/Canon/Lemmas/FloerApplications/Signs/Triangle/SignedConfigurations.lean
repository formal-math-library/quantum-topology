/-
Signed broken configurations give the entries of the chain map equation.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fintype.BigOperators

/-!
# Signed configurations

Let the entries of three differentials and of a triangle count be signed numbers of finite sets of
points.  A disc broken off at one of the vertices of a triangle has the product of the two signs,
times the sign of reordering at the middle vertex and with the opposite sign at the last one.  If
these add up to zero over each class to which the configurations glue, the entries satisfy the
equation of a chain map (Ozsváth and Szabó, Theorem 8.12, with signs).

## Main results

* `FarFloer.Signs.configurationSign`: the sign of a configuration.
* `FarFloer.Signs.signedEntries_of_configurations`: the equation.
-/

open Finsupp (single)

namespace FarFloer.Signs

variable {R A B C : Type*} [CommRing R]
  {DA : A → A → Type*} {DB : B → B → Type*} {DC : C → C → Type*} {N : A → B → C → Type*}

/-- The sign of a configuration: the disc times the triangle at the first vertex, also times `κ`
at the middle one, and the opposite at the last. -/
def configurationSign (a : ∀ x x', DA x x' → R) (b : ∀ y y', DB y y' → R)
    (c : ∀ w w', DC w w' → R) (s : ∀ x y w, N x y w → R) (κ : A → R) (x : A) (y : B) (w : C) :
    ((Σ x', DA x x' × N x' y w) ⊕ (Σ y', DB y y' × N x y' w)) ⊕ (Σ w', N x y w' × DC w' w) → R
  | .inl (.inl t) => a x t.1 t.2.1 * s t.1 y w t.2.2
  | .inl (.inr t) => κ x * (b y t.1 t.2.1 * s x t.1 w t.2.2)
  | .inr t => -(s x y t.1 t.2.1 * c t.1 w t.2.2)

variable [Fintype A] [Fintype B] [Fintype C] [∀ x x', Finite (DA x x')] [∀ y y', Finite (DB y y')]
  [∀ w w', Finite (DC w w')] [∀ x y w, Finite (N x y w)]

/-- **The equation of the signed ends.**  Configurations whose signs add up to zero over each class
give the entries of a signed chain map. -/
theorem signedEntries_of_configurations {dA : (A →₀ R) →ₗ[R] (A →₀ R)}
    {dB : (B →₀ R) →ₗ[R] (B →₀ R)} {dC : (C →₀ R) →ₗ[R] (C →₀ R)} {n : A → B → C → R}
    {a : ∀ x x', DA x x' → R} {b : ∀ y y', DB y y' → R} {c : ∀ w w', DC w w' → R}
    {s : ∀ x y w, N x y w → R} (κ : A → R)
    (hA : ∀ x x', dA (single x 1) x' = ∑ᶠ t, a x x' t)
    (hB : ∀ y y', dB (single y 1) y' = ∑ᶠ t, b y y' t)
    (hC : ∀ w w', dC (single w 1) w' = ∑ᶠ t, c w w' t)
    (hn : ∀ x y w, n x y w = ∑ᶠ t, s x y w t) {K : Type*} {x : A} {y : B} {w : C}
    (glue : ((Σ x', DA x x' × N x' y w) ⊕ (Σ y', DB y y' × N x y' w)) ⊕
      (Σ w', N x y w' × DC w' w) → K)
    (h : ∀ k, ∑ᶠ t : {t // glue t = k}, configurationSign a b c s κ x y w t.1 = 0) :
    (∑ x', dA (single x 1) x' * n x' y w) + κ x * (∑ y', dB (single y 1) y' * n x y' w) -
      ∑ w', n x y w' * dC (single w' 1) w = 0 := by
  classical
  have _ := fun x x' => Fintype.ofFinite (DA x x')
  have _ := fun y y' => Fintype.ofFinite (DB y y')
  have _ := fun w w' => Fintype.ofFinite (DC w w')
  have _ := fun x y w => Fintype.ofFinite (N x y w)
  have total : ∑ t, configurationSign a b c s κ x y w t = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image glue) (g := glue)
      fun t ht => Finset.mem_image_of_mem _ ht]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← h k, finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype _ (fun t => by simp) _)
  rw [← total]
  simp only [hA, hB, hC, hn, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_prod_type, configurationSign, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))
    (congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))

end FarFloer.Signs
