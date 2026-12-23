/-
The 1-morphisms `E^(a) F^(b) 1_n`, `F^(b) E^(a) 1_n` and the indecomposables up to shift.
-/
import Canon.KacMoody.DividedPower.Letter
import Canon.KacMoody.IdempotentCompletion
import Canon.KacMoody.StandardDatum
import Mathlib.CategoryTheory.Simple

/-!
# The candidate indecomposables of the completed 2-category of quantum `sl₂`

Let `U̇` be the completion of the Khovanov–Lauda 2-category of `sl₂`: weights are integers, the
simple root is `2`, the simple coroot the identity, `Q = 0` and the bubbles of degree zero are `1`.

* `KacMoody.Sl2Completion.Hom k n m`: the category `U̇(n, m)`.
* `KacMoody.Sl2Completion.powEF`, `KacMoody.Sl2Completion.powFE`: the composites of the divided
  powers `E^(a) 1_{n - 2b}` after `F^(b) 1_n`, and `F^(b) 1_{n + 2a}` after `E^(a) 1_n`.
* `KacMoody.Sl2Completion.canonicalObject`: the one of them chosen for the triple `(a, b, n)`.
* `KacMoody.Sl2Completion.IndecomposableClass`: the indecomposable 1-morphisms up to shift.
-/

open CategoryTheory CategoryTheory.Bicategory

universe w

noncomputable section

namespace KacMoody.Sl2Completion

variable (k : Type w) [CommRing k]

/-- The Cartan datum of `sl₂`, with one vertex `i` and `i · i = 2`. -/
abbrev datum : QuantumGroup.CartanDatum (Fin 1) :=
  ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun _ => Nat.one_pos, fun _ _ => rfl⟩

/-- The 2-category of diagrams for `sl₂` over `k`. -/
abbrev Diagrams : Type :=
  KacMoody.U k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
    fun _ _ => 1

/-- The grading of the diagrams by degree. -/
abbrev degree : Grading (Diagrams k) :=
  U.grading k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
    (fun _ _ => 1) datum (fun _ _ => rfl) (fun _ => rfl)
    fun i j hij => absurd (Subsingleton.elim i j) hij

attribute [local instance] degree

/-- The weight `n` as an object of the 2-category of shifted 1-morphisms. -/
abbrev weight (n : ℤ) : Shifted (Diagrams k) :=
  Shifted.mk (U.obj k _ _ _ _ n)

/-- The category `U̇(n, m)` of 1-morphisms from the weight `n` to the weight `m`: the
completion of the shifted words by formal finite direct sums and images of idempotents, the
category `KacMoody.U.completedHom` of `sl₂`. -/
abbrev Hom (n m : ℤ) : Type _ :=
  Idempotents.Karoubi (Mat_ (weight k n ⟶ weight k m))

/-- The grading shift `X ↦ X{t}` of `U̇(n, m)`, from `KacMoody.U.idempotentCompletion`. -/
def shiftBy (n m t : ℤ) : Hom k n m ⥤ Hom k n m :=
  (U.idempotentCompletion k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
    (fun _ _ => 1) datum (fun _ _ => rfl) (fun _ => rfl)
    fun i j hij => absurd (Subsingleton.elim i j) hij).2.1
    (FormalSums.of (weight k n)) (FormalSums.of (weight k m)) t

/-- The weight reached from `n` by a single block of `a` strands of sign `ε`. -/
theorem add_wtDiv_block (ε : ℤˣ) (a : ℕ) (n : ℤ) :
    n + QuantumGroup.Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(ε, (0 : Fin 1), a)] =
      n + (ε : ℤ) * (2 * a) := by
  simp [QuantumGroup.Udot.wtDiv]; ring

/-- The divided power of sign `ε` and exponent `a` at the weight `n`, an object of
`U̇(n, n + ε 2a)`. -/
abbrev power (ε : ℤˣ) (a : ℕ) (n m : ℤ) (h : n + (ε : ℤ) * (2 * a) = m) : Hom k n m :=
  U.dividedPower k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
    (fun _ _ => 1) datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) [(ε, 0, a)] n m
    ((add_wtDiv_block ε a n).trans h)

/-- The horizontal composite `E^(a) F^(b) 1_n`, that is `E^(a) 1_{n - 2b}` after `F^(b) 1_n`. -/
def powEF (a b : ℕ) (n : ℤ) : Hom k n (n + 2 * a - 2 * b) :=
  karComp (power k (-1) b n (n - 2 * b) (by simp [sub_eq_add_neg]))
    (power k 1 a (n - 2 * b) (n + 2 * a - 2 * b) (by simp; ring))

/-- The horizontal composite `F^(b) E^(a) 1_n`, that is `F^(b) 1_{n + 2a}` after `E^(a) 1_n`. -/
def powFE (a b : ℕ) (n : ℤ) : Hom k n (n + 2 * a - 2 * b) :=
  karComp (power k 1 a n (n + 2 * a) (by simp))
    (power k (-1) b (n + 2 * a) (n + 2 * a - 2 * b) (by simp [sub_eq_add_neg]))

/-- The 1-morphism of `U̇` attached to the triple `(a, b, n)`: the composite `E^(a) F^(b) 1_n`
of divided powers when `n ≤ b - a`, and `F^(b) E^(a) 1_n` when `n > b - a`. It runs from the
weight `n` to `n + 2a - 2b`.

See more: lauda-categorification-quantum-sl2 p.78
See more: lauda-categorification-quantum-sl2 p.74
See more: lauda-categorification-quantum-sl2 p.81
See more: lauda-categorification-quantum-sl2 p.78
Convention: composites are in diagrammatic order, so the factor acting first is written first in the code; `U̇` is stated over any commutative ring `k`. -/
def canonicalObject (a b : ℕ) (n : ℤ) :
    U.completedHom k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ _ => 1) datum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) n (n + 2 * a - 2 * b) :=
  if n ≤ (b : ℤ) - a then powEF k a b n else powFE k a b n

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts

/-- Two indecomposable 1-morphisms with the same ends are related when the first is isomorphic
to a grading shift of the second. -/
def ShiftRelated {n m : ℤ} (P Q : {P : Hom k n m // Indecomposable P}) : Prop :=
  ∃ t : ℤ, Nonempty (P.1 ≅ (shiftBy k n m t).obj Q.1)

/-- The set of indecomposable 1-morphisms of `U̇` up to grading shift: for each source weight `n`
and target weight `m`, the indecomposable objects of `U̇(n, m)` modulo `X ≅ Y{t}` for some
integer `t`, and the disjoint union over the pairs `(n, m)`.

See more: lauda-categorification-quantum-sl2 p.78
See more: lauda-categorification-quantum-sl2 p.74
See more: lauda-categorification-quantum-sl2 p.81
See more: lauda-categorification-quantum-sl2 p.81
Convention: indecomposable means non-zero and no sum of two non-zero objects; `U̇` is stated over any commutative ring `k`. -/
def IndecomposableClass : Type _ :=
  Σ n m : ℤ, Quot (ShiftRelated k (n := n) (m := m))

end KacMoody.Sl2Completion

end
