import Canon.Lemmas.AlgebraicTopology.SteenrodSquares.Existence
import Canon.Lemmas.AlgebraicTopology.SteenrodSquares.UniversalClass

/-!
# The Steenrod squares are determined by their properties

## Main results

* `AlgebraicTopology.eq_steenrodSq`: naturality, the Cartan formula, the values on the classes of
  degree at most `i` and `Sq⁰ = id` determine the squares `Sqⁱ`.
-/

universe u

open Finset
open Set (mapsTo_empty)

namespace AlgebraicTopology

variable {Sq : ∀ (i : ℕ) {n m : ℕ}, n + i = m → ∀ (X : Type u) [TopologicalSpace X],
  relativeCohomology (ZMod 2) X (ZMod 2) ∅ n → relativeCohomology (ZMod 2) X (ZMod 2) ∅ m}

/-- **Uniqueness of the Steenrod squares.**  A family of operations
`Sqⁱ : Hⁿ(X; ℤ/2) → Hⁿ⁺ⁱ(X; ℤ/2)` of all spaces `X` that is natural, satisfies the Cartan formula,
is the cup square on the classes of degree `i`, zero on those of smaller degree and the identity for
`i = 0` is the family of the Steenrod squares. -/
theorem eq_steenrodSq
    (map : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (i : ℕ)
      {n m : ℕ} (h : n + i = m) (b : relativeCohomology (ZMod 2) Y (ZMod 2) ∅ n),
      relativeCohomology.map (ZMod 2) (ZMod 2) m f (mapsTo_empty f ∅) (Sq i h Y b) =
        Sq i h X (relativeCohomology.map (ZMod 2) (ZMod 2) n f (mapsTo_empty f ∅) b))
    (cup : ∀ {X : Type u} [TopologicalSpace X] (i : ℕ) {p q : ℕ}
      (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ p)
      (b : relativeCohomology (ZMod 2) X (ZMod 2) ∅ q),
      DirectSum.of (relativeCohomology (ZMod 2) X (ZMod 2) ∅) (p + q + i)
          (Sq i rfl X (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) a b)) =
        ∑ j ∈ antidiagonal i, DirectSum.of (relativeCohomology (ZMod 2) X (ZMod 2) ∅)
          (p + j.1 + (q + j.2))
          (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) (Sq j.1 rfl X a) (Sq j.2 rfl X b)))
    (self : ∀ {X : Type u} [TopologicalSpace X] {n : ℕ}
      (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n),
      Sq n rfl X a = relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) a a)
    (eq_zero_of_lt : ∀ {X : Type u} [TopologicalSpace X] {i n m : ℕ} (h : n + i = m), n < i →
      ∀ a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n, Sq i h X a = 0)
    (zero : ∀ {X : Type u} [TopologicalSpace X] {n : ℕ}
      (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n), Sq 0 rfl X a = a)
    (i : ℕ) {n m : ℕ} (h : n + i = m) (X : Type u) [TopologicalSpace X]
    (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n) : Sq i h X a = steenrodSq i ∅ h a := by
  have hs := isSteenrodSquares_steenrodSq.{u}
  have hle {i n m : ℕ} (hi : n ≤ i) (h : n + i = m) (X : Type u) [TopologicalSpace X]
      (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n) : Sq i h X a = steenrodSq i ∅ h a := by
    obtain rfl | hi := hi.eq_or_lt
    · subst h
      exact (self a).trans (hs.self a).symm
    · exact (eq_zero_of_lt h hi a).trans (hs.eq_zero_of_lt h hi a).symm
  have hof {N N' : ℕ} (hN : N = N') {X : Type u} [TopologicalSpace X]
      {x : relativeCohomology (ZMod 2) X (ZMod 2) ∅ N}
      {y : relativeCohomology (ZMod 2) X (ZMod 2) ∅ N'}
      (hxy : DirectSum.of (relativeCohomology (ZMod 2) X (ZMod 2) ∅) N x =
        DirectSum.of (relativeCohomology (ZMod 2) X (ZMod 2) ∅) N' y)
      (hy : ∀ i, Sq i rfl X y = steenrodSq i ∅ rfl y) (i : ℕ) {m : ℕ} (h : N + i = m) :
      Sq i h X x = steenrodSq i ∅ h x := by
    subst hN h
    rw [DirectSum.of_injective _ hxy]
    exact hy i
  induction n generalizing i m X with
  | zero =>
    obtain _ | i := i
    · subst h
      exact (zero a).trans (hs.zero a).symm
    · exact hle (Nat.zero_le _) h X a
  | succ n ih =>
    obtain hi | hi := le_or_gt i n
    · obtain rfl : m = n + i + 1 := by omega
      obtain ⟨K, P, g, κ, s, b, hκ, hg, hK⟩ := exists_universal_class.{u} n
      have hP := hof (Nat.add_comm n 1) hκ (fun i => by
        refine DirectSum.of_injective (β := relativeCohomology (ZMod 2) P (ZMod 2) ∅) _ ?_
        rw [cup, hs.cup]
        refine sum_congr rfl fun ⟨j, k⟩ _ => ?_
        have hj : Sq j rfl P s = steenrodSq j ∅ rfl s := by
          obtain _ | j := j
          · exact (zero s).trans (hs.zero s).symm
          · exact hle (Nat.succ_pos j) rfl P s
        rw [hj, ih]) i h
      have hκ' : Sq i h K κ = steenrodSq i ∅ h κ := hg (n + i) (by omega) (by
        rw [map, hP, hs.map])
      obtain ⟨Y, f, k, hf, hY⟩ := hK X a
      refine hY _ ?_
      rw [map, hf, ← map, hκ', hs.map, hs.map, hf]
    · exact hle hi h X a

end AlgebraicTopology
