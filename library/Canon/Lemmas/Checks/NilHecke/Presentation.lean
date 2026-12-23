/-
The nilHecke algebra by generators and relations, and a counterexample to our formal reading of them as printed.
-/
import Canon.RingTheory.NilHecke.Strands

/-!
# The nilHecke algebra by generators and relations

`NilHecke.StrandAlgebra k n` is the algebra that the generators `x_i`, `δ_j` and the relations of
Khovanov and Qi (p. 28) present, with one letter put right: they let `x_i` and `δ_j` commute for
`j ≠ i, i + 1`, where the pictures of p. 29 have `i ≠ j, j + 1`.  With the printed condition there
is only the zero algebra as soon as there are two strands.
-/

namespace Checks.NilHecke

open _root_.NilHecke

/-- The relations of p. 28 for elements `x_i` and `δ_j` of a ring, with `i ≠ j, j + 1` as the
condition under which `x_i` and `δ_j` commute. -/
structure AreNilHeckeGenerators {A : Type*} [Ring A] {n : ℕ} (x : Fin n → A)
    (δ : Fin (n - 1) → A) : Prop where
  sq : ∀ j, δ j ^ 2 = 0
  braid : ∀ i j : Fin (n - 1), (j : ℕ) = i + 1 → δ i * δ j * δ i = δ j * δ i * δ j
  far : ∀ i j : Fin (n - 1), 1 < |(i : ℤ) - j| → δ i * δ j = δ j * δ i
  dot_crossing_comm : ∀ (i : Fin n) (j : Fin (n - 1)), (i : ℕ) ≠ j → (i : ℕ) ≠ j + 1 →
    x i * δ j = δ j * x i
  dot_comm : ∀ i j, x i * x j = x j * x i
  left : ∀ j, x (leftStrand j) * δ j - δ j * x (rightStrand j) = 1
  right : ∀ j, δ j * x (leftStrand j) - x (rightStrand j) * δ j = 1

/-- The generators of the nilHecke algebra satisfy the relations of p. 28. -/
theorem areNilHeckeGenerators (k : Type*) [CommRing k] (n : ℕ) :
    AreNilHeckeGenerators (dot (n := n) k) (crossing k) where
  sq j := by
    simpa [crossing, pow_two] using
      RingQuot.mkAlgHom_rel k (StrandRel.crossing_sq (k := k) (n := n) j)
  braid i j h := by
    simpa [crossing] using
      RingQuot.mkAlgHom_rel k (StrandRel.crossing_braid (k := k) (n := n) i j h)
  far i j h := by
    rcases lt_or_ge (i : ℕ) j with hij | hij
    · simpa [crossing] using RingQuot.mkAlgHom_rel k
        (StrandRel.crossing_comm (k := k) (n := n) i j (by
          rw [abs_of_neg (by omega)] at h; omega))
    · simpa [crossing] using (RingQuot.mkAlgHom_rel k
        (StrandRel.crossing_comm (k := k) (n := n) j i (by
          rw [abs_of_nonneg (by omega)] at h; omega))).symm
  dot_crossing_comm i j hl hr := by
    simpa [dot, crossing] using (RingQuot.mkAlgHom_rel k
      (StrandRel.crossing_dot_comm (k := k) (n := n) j i (fun h => hl (by rw [h]; rfl))
        fun h => hr (by rw [h]; rfl))).symm
  dot_comm i j := by
    simpa [dot] using RingQuot.mkAlgHom_rel k (StrandRel.dot_comm (k := k) i j)
  left j := by
    rw [sub_eq_iff_eq_add']
    simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.dot_crossing (k := k) j)
  right j := by
    rw [sub_eq_iff_eq_add']
    simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_dot (k := k) j)

/-- The nilHecke algebra is presented by the generators and relations of p. 28: its homomorphisms
to an algebra are the families of elements that satisfy the relations. -/
theorem existsUnique_algHom_iff {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}
    (x : Fin n → A) (δ : Fin (n - 1) → A) :
    (∃! f : StrandAlgebra k n →ₐ[k] A, (∀ i, f (dot k i) = x i) ∧ ∀ j, f (crossing k j) = δ j) ↔
      AreNilHeckeGenerators x δ := by
  constructor
  · rintro ⟨f, ⟨hx, hδ⟩, -⟩
    have h := areNilHeckeGenerators k n
    constructor
    · intro j; simpa [hδ] using congrArg f (h.sq j)
    · intro i j hij; simpa [hδ] using congrArg f (h.braid i j hij)
    · intro i j hij; simpa [hδ] using congrArg f (h.far i j hij)
    · intro i j hl hr; simpa [hδ, hx] using congrArg f (h.dot_crossing_comm i j hl hr)
    · intro i j; simpa [hx] using congrArg f (h.dot_comm i j)
    · intro j; simpa [hδ, hx] using congrArg f (h.left j)
    · intro j; simpa [hδ, hx] using congrArg f (h.right j)
  · intro h
    refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Sum.elim x δ), fun a b hab => ?_⟩,
      ⟨fun i => by simp [dot], fun j => by simp [crossing]⟩, fun g hg => ?_⟩
    · cases hab with
      | dot_comm i i' => simpa using h.dot_comm i i'
      | crossing_sq j => simpa [pow_two] using h.sq j
      | crossing_comm j j' hj =>
        simpa using h.far j j' (by rw [abs_of_neg (by omega)]; omega)
      | crossing_braid j j' hj => simpa using h.braid j j' hj
      | crossing_dot_comm j i hl hr =>
        simpa using (h.dot_crossing_comm i j (fun e => hl (Fin.ext e))
          fun e => hr (Fin.ext e)).symm
      | crossing_dot j => simpa using sub_eq_iff_eq_add'.1 (h.right j)
      | dot_crossing j => simpa using sub_eq_iff_eq_add'.1 (h.left j)
    · refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun s => ?_))
      cases s with
      | inl i => simpa [dot] using hg.1 i
      | inr j => simpa [crossing] using hg.2 j

/-- With the printed condition `j ≠ i, i + 1` in place of `i ≠ j, j + 1` the relations of p. 28
have only the zero ring as a model on two strands or more, for `x_2` then commutes with `δ_1`. -/
theorem subsingleton_of_printed_relation {A : Type*} [Ring A] {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → A) (δ : Fin (n - 1) → A) (hsq : ∀ j, δ j ^ 2 = 0)
    (hcomm : ∀ (i : Fin n) (j : Fin (n - 1)), (j : ℕ) ≠ i → (j : ℕ) ≠ i + 1 →
      x i * δ j = δ j * x i)
    (hleft : ∀ j, x (leftStrand j) * δ j - δ j * x (rightStrand j) = 1)
    (hright : ∀ j, δ j * x (leftStrand j) - x (rightStrand j) * δ j = 1) : Subsingleton A := by
  let j : Fin (n - 1) := ⟨0, by omega⟩
  have hc : x (rightStrand j) * δ j = δ j * x (rightStrand j) :=
    hcomm _ j (by simp [rightStrand, j]) (by simp [rightStrand, j])
  have hx : δ j * x (leftStrand j) = x (leftStrand j) * δ j := by
    rw [sub_eq_iff_eq_add.1 (hleft j), sub_eq_iff_eq_add.1 (hright j), hc]
  have hs : δ j * δ j = 0 := by rw [← pow_two, hsq]
  have h0 : δ j = 0 := by
    have h := congrArg (δ j * ·) (hleft j)
    simpa [mul_sub, ← mul_assoc, hs, hx, mul_assoc _ (δ j) (δ j)] using h.symm
  refine subsingleton_of_zero_eq_one ?_
  simpa [h0] using hleft j

end Checks.NilHecke
