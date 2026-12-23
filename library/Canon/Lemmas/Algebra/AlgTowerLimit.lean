import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# The union of a chain of algebras

A chain `A 0 → A 1 → …` of algebras along injective homomorphisms, with compatible functionals,
has a union: an algebra into which all of them embed compatibly, which is covered by their
images, and which carries a functional restricting to the given ones.

## Main results

* `AlgTower.exists_limit`: the union.
-/

universe u v

namespace AlgTower

variable {R : Type v} [CommSemiring R] {A : ℕ → Type u} [∀ k, Ring (A k)]
  [∀ k, Algebra R (A k)] (f : ∀ k, A k →ₐ[R] A (k + 1))

/-- The composite `A k → A m` of the maps of a chain, for `k ≤ m`. -/
def chainMap {k m : ℕ} (h : k ≤ m) : A k →ₐ[R] A m :=
  Nat.leRec (motive := fun m _ => A k →ₐ[R] A m) (AlgHom.id R (A k)) (fun j _ g => (f j).comp g) h

/-- The composite over no step is the identity. -/
theorem chainMap_self (k : ℕ) (x : A k) : chainMap f (le_refl k) x = x := by
  rw [chainMap, Nat.leRec_self]
  rfl

/-- The composite over one more step. -/
theorem chainMap_succ {k m : ℕ} (h : k ≤ m) (x : A k) :
    chainMap f (h.trans m.le_succ) x = f m (chainMap f h x) := by
  rw [chainMap, Nat.leRec_succ _ _ h]
  rfl

/-- The composites of a chain compose. -/
theorem chainMap_chainMap {k m n : ℕ} (h : k ≤ m) (h' : m ≤ n) (x : A k) :
    chainMap f h' (chainMap f h x) = chainMap f (h.trans h') x := by
  induction n, h' using Nat.le_induction with
  | base => rw [chainMap_self]
  | succ n h' ih => rw [chainMap_succ f h', chainMap_succ f (h.trans h'), ih]

/-- The composites of a chain form a directed system. -/
instance : DirectedSystem A (fun _ _ h => ⇑(chainMap f h)) where
  map_self _ x := chainMap_self f _ x
  map_map _ _ _ hij hjk x := chainMap_chainMap f hij hjk x

/-- **The union of a chain of algebras.** -/
theorem exists_limit (hf : ∀ k, Function.Injective (f k)) (t : ∀ k, A k →ₗ[R] R)
    (ht : ∀ k x, t (k + 1) (f k x) = t k x) :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra R B) (φ : ∀ k, A k →ₐ[R] B) (T : B →ₗ[R] R),
      (∀ k, Function.Injective (φ k)) ∧ (∀ k x, φ (k + 1) (f k x) = φ k x) ∧
        (∀ k x, T (φ k x) = t k x) ∧ ∀ b, ∃ k x, φ k x = b := by
  have hinj : ∀ i j (h : i ≤ j), Function.Injective (chainMap f h) := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact fun x y hxy => by rwa [chainMap_self, chainMap_self] at hxy
    | succ j h ih => exact fun x y hxy => ih (hf j (by rwa [← chainMap_succ, ← chainMap_succ]))
  have htc : ∀ (i j : ℕ) (hij : i ≤ j) (x : A i), t j (chainMap f hij x) = t i x := by
    intro i j hij x
    induction j, hij using Nat.le_induction with
    | base => rw [chainMap_self]
    | succ j hij ih => rw [chainMap_succ f hij, ht, ih]
  refine ⟨DirectLimit A (fun _ _ h => chainMap f h), inferInstance, inferInstance,
    fun k => DirectLimit.Algebra.of A (fun _ _ h => chainMap f h) k,
    DirectLimit.Module.lift R ℕ A (fun _ _ h => chainMap f h) t htc,
    fun k => DirectLimit.mk_injective _ hinj k, fun k x => ?_, fun _ _ => rfl, fun b => ?_⟩
  · have h := DirectLimit.Algebra.of_f (R := R) (G := A) (f := fun _ _ h => chainMap f h)
      (Nat.le_succ k) x
    rw [chainMap_succ f (le_refl k), chainMap_self] at h
    exact h
  · obtain ⟨⟨i, x⟩⟩ := b
    exact ⟨i, x, rfl⟩

end AlgTower
