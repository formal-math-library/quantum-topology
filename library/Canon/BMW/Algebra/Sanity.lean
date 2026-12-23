import Canon.BMW.Algebra
import Canon.BMW.Tower
import Canon.Lemmas.BMW.Generation
import Canon.Lemmas.BMW.Models
import Canon.Lemmas.BMW.Spanning
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tests for the Birman–Murakami–Wenzl algebra

* On at most one strand the algebra is the ring of scalars.  On two strands it is commutative
  and has a character with `g ↦ a⁻¹` and `e ↦ δ = (a + a⁻¹) / z - 1`.
* The relations of the source hold for the generators, together with the relations of other
  presentations that follow from them: the commutation of the `e i`, the cubic relation for
  `g i`, the mirror images of the untwisting relations.
* The presentation has the expected universal property, and so has Birman and Wenzl's
  presentation of the same algebra by the crossings alone.
* Over a ring with a square root `I` of `-1` the generators `-I g i` and `-e i` satisfy the
  relations of the other form of the algebra, `g - g⁻¹ = z (e - 1)`, with `I a`, `I z` and `-δ`
  in place of `a`, `z` and `δ`: the two forms differ by a change of variables.
* For every number of strands the crossing generators alone generate the algebra, and it is
  spanned, as a module, by `1 · 3 · 5 ⋯ (2 n - 1)` elements.
* For `a = 2` and `z = 1` the algebra on three strands has a representation of dimension three
  in which the `e i` are not zero, so that it is not commutative and `e i` is neither zero nor
  invertible.
* On two strands the algebra is free of rank three, on `1`, `g 0`, `e 0`, over every commutative
  ring and for all invertible parameters; the proof uses its regular representation, written
  as matrices of size three.  So the relations of other conventions fail there:
  `g 0 * e 0 ≠ a e 0` unless `a = a⁻¹`, and the skein relation in the form that belongs to the
  Dubrovnik polynomial fails unless `2 = 0`.
-/

namespace BMWAlgebraB.AlgebraSanity

open BMWAlgebraB

/-! ### At most two strands -/

/-- On at most one strand there is no generator, and the algebra is the ring of scalars. -/
theorem algebraMap_bijective_of_le_one (R : Type*) [CommRing R] (a z : Rˣ) (n : ℕ) (hn : n ≤ 1) :
    Function.Bijective (algebraMap R (BMWAlgebraB R a z n)) := by
  have hempty : ∀ i : Fin (n - 1), False := fun i => by have := i.2; omega
  constructor
  · let χ : BMWAlgebraB R a z n →ₐ[R] R :=
      lift a z (fun i => (hempty i).elim) (fun i => (hempty i).elim)
        (fun i => (hempty i).elim) (fun i => (hempty i).elim) (fun i => (hempty i).elim)
        (fun i => (hempty i).elim) (fun i => (hempty i).elim) (fun i => (hempty i).elim)
        (fun i => (hempty i).elim) (fun i => (hempty i).elim) (fun i => (hempty i).elim)
    exact Function.LeftInverse.injective (g := χ) fun r => χ.commutes r
  · intro x
    refine BMWAlgebraB.induction a z (C := fun x => x ∈ Set.range (algebraMap R _))
      (fun r => ⟨r, rfl⟩) (fun i => (hempty i).elim) (fun i => (hempty i).elim)
      (fun i => (hempty i).elim) ?_ ?_ x
    · rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
      exact ⟨r + s, map_add _ _ _⟩
    · rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
      exact ⟨r * s, map_mul _ _ _⟩

/-- With no strand the algebra is the ring of scalars. -/
theorem algebraMap_bijective_zero (R : Type*) [CommRing R] (a z : Rˣ) :
    Function.Bijective (algebraMap R (BMWAlgebraB R a z 0)) :=
  algebraMap_bijective_of_le_one R a z 0 (by norm_num)

/-- On one strand the algebra is the ring of scalars. -/
theorem algebraMap_bijective_one (R : Type*) [CommRing R] (a z : Rˣ) :
    Function.Bijective (algebraMap R (BMWAlgebraB R a z 1)) :=
  algebraMap_bijective_of_le_one R a z 1 le_rfl

/-- The algebra on two strands is commutative. -/
theorem two_comm (R : Type*) [CommRing R] (a z : Rˣ) (x y : BMWAlgebraB R a z 2) :
    x * y = y * x := by
  have h0 : ∀ i : Fin (2 - 1), i = 0 := fun i => Subsingleton.elim (α := Fin 1) i 0
  have hge : Commute (g (n := 2) a z 0 : BMWAlgebraB R a z 2) (e a z 0) :=
    (g_mul_e a z 0).trans (e_mul_g a z 0).symm
  have hg'e : Commute (((g (n := 2) a z 0)⁻¹ : (BMWAlgebraB R a z 2)ˣ) : BMWAlgebraB R a z 2) (e a z 0) :=
    hge.units_inv_left
  have hgg' : Commute (g (n := 2) a z 0 : BMWAlgebraB R a z 2)
      (((g (n := 2) a z 0)⁻¹ : (BMWAlgebraB R a z 2)ˣ) : BMWAlgebraB R a z 2) :=
    (Commute.refl _).units_inv_right
  have key : ∀ u : BMWAlgebraB R a z 2, Commute u (g (n := 2) a z 0 : BMWAlgebraB R a z 2) →
      Commute u (((g (n := 2) a z 0)⁻¹ : (BMWAlgebraB R a z 2)ˣ) : BMWAlgebraB R a z 2) →
      Commute u (e a z 0) → ∀ y, Commute u y := by
    intro u h1 h2 h3 y
    refine BMWAlgebraB.induction a z (C := fun y => Commute u y)
      (fun r => (Algebra.commutes r u).symm) (fun i => by rw [h0 i]; exact h1)
      (fun i => by rw [h0 i]; exact h2) (fun i => by rw [h0 i]; exact h3)
      (fun _ _ hx hy => hx.add_right hy) (fun _ _ hx hy => hx.mul_right hy) y
  refine BMWAlgebraB.induction a z (C := fun x => ∀ y, Commute x y)
    (fun r y => Algebra.commutes r y)
    (fun i => by rw [h0 i]; exact key _ (Commute.refl _) hgg' hge)
    (fun i => by rw [h0 i]; exact key _ hgg'.symm (Commute.refl _) hg'e)
    (fun i => by rw [h0 i]; exact key _ hge.symm hg'e.symm (Commute.refl _))
    (fun _ _ hx hy y => (hx y).add_left (hy y)) (fun _ _ hx hy y => (hx y).mul_left (hy y)) x y

/-- The algebra on two strands has a character that sends the crossing to `a⁻¹` and the
cup–cap to the value `(a + a⁻¹) / z - 1` of a closed loop. -/
theorem exists_character_two (R : Type*) [CommRing R] (a z : Rˣ) :
    ∃ χ : BMWAlgebraB R a z 2 →ₐ[R] R, χ (g (n := 2) a z 0) = ((a⁻¹ : Rˣ) : R) ∧
      χ (e a z 0) = ((a : R) + (a⁻¹ : Rˣ)) * (z⁻¹ : Rˣ) - 1 := by
  have hno : ∀ i j : Fin (2 - 1), ¬ (j.val = i.val + 1 ∨ i.val = j.val + 1) := by
    intro i j
    have := i.2
    have := j.2
    omega
  refine ⟨lift a z (fun _ => a⁻¹) (fun _ => ((a : R) + (a⁻¹ : Rˣ)) * (z⁻¹ : Rˣ) - 1)
    (fun _ => ?_) (fun i j h => absurd (Or.inl h) (hno i j))
    (fun i j h => absurd h (by have := j.2; omega)) (fun i j h => absurd h (hno i j))
    (fun i j h => absurd h (hno i j)) (fun i j h => absurd h (hno i j))
    (fun _ => (smul_eq_mul _ _).symm) (fun _ => ?_) (fun i j h => absurd h (hno i j)),
    lift_g _ _ _ _ _ _ _ _ _ _ _ _ _ _, lift_e _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · rw [inv_inv, smul_eq_mul, add_sub_cancel, mul_comm ((a : R) + _), ← mul_assoc, Units.mul_inv,
      one_mul, add_comm]
  · rw [smul_eq_mul, mul_comm]

/-! ### The relations of the source -/

section relations

variable (R : Type*) [CommRing R] (a z : Rˣ) (n : ℕ)

/-- Crossing generators commute when their indices differ by at least two. -/
theorem far_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (g a z i : BMWAlgebraB R a z n) * g a z j = g a z j * g a z i :=
  g_comm a z i j h

/-- On four strands the first and the third crossing generators commute. -/
theorem far_comm_four :
    (g (n := 4) a z 0 : BMWAlgebraB R a z 4) * g (n := 4) a z 2 =
      g (n := 4) a z 2 * g (n := 4) a z 0 :=
  g_comm a z 0 2 (by decide)

/-- Neighbouring crossing generators satisfy the braid relation. -/
theorem braid_rel (i j : Fin (n - 1)) (h : j.val = i.val + 1) :
    (g a z i : BMWAlgebraB R a z n) * g a z j * g a z i = g a z j * g a z i * g a z j :=
  g_braid a z i j h

/-- The skein relation ties `e i` to `g i`. -/
theorem skein_rel (i : Fin (n - 1)) :
    (g a z i : BMWAlgebraB R a z n) + ((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) =
      (z : R) • (1 + e a z i) :=
  skein a z i

/-- The cup–cap generator is determined by the crossing generator. -/
theorem e_eq_of_g (i : Fin (n - 1)) :
    e a z i = ((z⁻¹ : Rˣ) : R) • ((g a z i : BMWAlgebraB R a z n) +
      ((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ)) - 1 :=
  e_eq a z i

/-- Relation (4) of the source. -/
theorem tangle_rel_four (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e a z i * e a z j * e a z i = e a z i :=
  e_e_e a z i j h

/-- Relation (5) of the source. -/
theorem tangle_rel_five (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (g a z j : BMWAlgebraB R a z n) * g a z i * e a z j = e a z i * e a z j ∧
      e a z i * (g a z j : BMWAlgebraB R a z n) * g a z i = e a z i * e a z j :=
  ⟨g_g_e a z j i h.symm, e_g_g a z i j h⟩

/-- Relation (6) of the source. -/
theorem tangle_rel_six (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (g a z j : BMWAlgebraB R a z n) * e a z i * g a z j =
      ((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) * e a z j * ((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) :=
  g_e_g a z i j h

/-- Relation (7) of the source. -/
theorem tangle_rel_seven (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (g a z j : BMWAlgebraB R a z n) * e a z i * e a z j =
      ((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) * e a z j :=
  g_e_e a z i j h

/-- Relation (8) of the source. -/
theorem tangle_rel_eight (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e a z j * e a z i * (g a z j : BMWAlgebraB R a z n) =
      e a z j * ((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) :=
  e_e_g a z i j h

/-- Relation (9) of the source: a curl on a cup–cap costs the factor `a⁻¹`. -/
theorem untwist_rel (i : Fin (n - 1)) :
    (g a z i : BMWAlgebraB R a z n) * e a z i = ((a⁻¹ : Rˣ) : R) • e a z i ∧
      e a z i * (g a z i : BMWAlgebraB R a z n) = ((a⁻¹ : Rˣ) : R) • e a z i :=
  ⟨g_mul_e a z i, e_mul_g a z i⟩

/-- Relation (10) of the source. -/
theorem untwist_rel_ten (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e a z i * (g a z j : BMWAlgebraB R a z n) * e a z i = (a : R) • e a z i :=
  e_g_e a z i j h

/-- Relation (11) of the source: a closed loop has the value `(a + a⁻¹) / z - 1`. -/
theorem loop_rel (i : Fin (n - 1)) :
    e a z i * e a z i = (((a : R) + (a⁻¹ : Rˣ)) * (z⁻¹ : Rˣ) - 1) • e a z i :=
  e_mul_e a z i

/-- Relation (12) of the source. -/
theorem square_rel (i : Fin (n - 1)) :
    (g a z i : BMWAlgebraB R a z n) * g a z i =
      (z : R) • ((g a z i : BMWAlgebraB R a z n) + ((a⁻¹ : Rˣ) : R) • e a z i) - 1 :=
  g_mul_g a z i

/-- The cup–cap generators with far indices commute, and commute with the crossing generators,
as in the presentation of Morton and Wassermann. -/
theorem e_far_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    e a z i * e a z j = e a z j * e a z i ∧
      (g a z i : BMWAlgebraB R a z n) * e a z j = e a z j * g a z i ∧
      e a z i * (g a z j : BMWAlgebraB R a z n) = g a z j * e a z i :=
  ⟨e_comm a z i j h, g_e_comm a z i j h, e_g_comm a z i j h⟩

/-- The inverse of a crossing generator untwists a cup–cap with the factor `a`. -/
theorem inv_untwist_rel (i : Fin (n - 1)) :
    (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) * e a z i = (a : R) • e a z i := by
  have h := congrArg (fun x => (a : R) • ((((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) :
    BMWAlgebraB R a z n) * x)) (g_mul_e a z i)
  simp only [Units.inv_mul_cancel_left, mul_smul_comm, smul_smul, Units.mul_inv, one_smul] at h
  exact h.symm

/-- A cup–cap generator absorbs the inverse of its crossing generator on the right with the
factor `a`. -/
theorem inv_untwist_rel_right (i : Fin (n - 1)) :
    e a z i * (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) = (a : R) • e a z i := by
  have h := congrArg (fun x => (a : R) • (x * (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) :
    BMWAlgebraB R a z n))) (e_mul_g a z i)
  simp only [Units.mul_inv_cancel_right, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul] at h
  exact h.symm

/-- The mirror image of relation (10): between two copies of a cup–cap generator, the inverse
of a neighbouring crossing generator gives the factor `a⁻¹`. -/
theorem inv_untwist_rel_ten (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e a z i * (((g a z j)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) * e a z i =
      ((a⁻¹ : Rˣ) : R) • e a z i := by
  have h1 : (((g a z j)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      (z : R) • (1 + e a z j) - (g a z j : BMWAlgebraB R a z n) := eq_sub_of_add_eq' (skein a z j)
  rw [h1, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, e_mul_e,
    e_e_e a z i j h, e_g_e a z i j h, delta, smul_add, smul_smul, ← add_smul, ← sub_smul]
  congr 1
  have hz : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := z.mul_inv
  grind

/-- Each crossing generator satisfies a cubic equation, with roots `a⁻¹` and the two roots of
`x² - z x + 1`. -/
theorem cubic_rel (i : Fin (n - 1)) :
    ((g a z i : BMWAlgebraB R a z n) - ((a⁻¹ : Rˣ) : R) • 1) *
      ((g a z i : BMWAlgebraB R a z n) * g a z i - (z : R) • (g a z i : BMWAlgebraB R a z n) + 1)
      = 0 := by
  have h1 : (g a z i : BMWAlgebraB R a z n) * g a z i - (z : R) • (g a z i : BMWAlgebraB R a z n)
      + 1 = ((z : R) * ((a⁻¹ : Rˣ) : R)) • e a z i := by
    rw [g_mul_g, smul_add, smul_smul]
    abel
  rw [h1, mul_smul_comm, sub_mul, g_mul_e, smul_mul_assoc, one_mul, sub_self, smul_zero]

/-- **The other form of the skein relation.**  Let `I` be a square root of `-1` in `R`.  The
rescaled generators `G i = -I g i`, with inverse `I (g i)⁻¹`, and `E i = -e i` satisfy the
relations of the algebra in the form that has a difference in the skein relation (up to the
sign of `z`, the form that belongs to the Dubrovnik polynomial), with `I a`, `I z` and `-δ` in
place of `a`, `z` and `δ`:
`G i - (G i)⁻¹ = I z (E i - 1)`, `G i * E i = (I a)⁻¹ E i` and `E i * E i = -δ E i`, where
`(I a)⁻¹ - I a = I z (-δ - 1)`.  The relation for neighbours is
`dubrovnik_untwist_rescaled`. -/
theorem dubrovnik_relations_of_sq_eq_neg_one (I : R) (hI : I * I = -1) (i : Fin (n - 1)) :
    (-I) • (g a z i : BMWAlgebraB R a z n) *
        I • (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) = 1 ∧
      (-I) • (g a z i : BMWAlgebraB R a z n) -
          I • (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
        (I * (z : R)) • (-e a z i - 1) ∧
      (-I) • (g a z i : BMWAlgebraB R a z n) * -e a z i =
        (-I * ((a⁻¹ : Rˣ) : R)) • -e a z i ∧
      -e a z i * -e a z i = (-delta a z) • (-e a z i : BMWAlgebraB R a z n) ∧
      -I * ((a⁻¹ : Rˣ) : R) * (I * (a : R)) = 1 ∧
      -I * ((a⁻¹ : Rˣ) : R) - I * (a : R) = I * (z : R) * (-delta a z - 1) := by
  have hz : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := Units.mul_inv z
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm, Units.mul_inv, neg_mul, hI, neg_neg, one_smul]
  · have h := skein a z i
    rw [show (-I) • (g a z i : BMWAlgebraB R a z n) -
        I • (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
        (-I) • ((g a z i : BMWAlgebraB R a z n) +
          (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)) by
      rw [smul_add, neg_smul, neg_smul, sub_eq_add_neg], h, smul_smul]
    rw [show (-e a z i - 1 : BMWAlgebraB R a z n) = -(1 + e a z i) by abel, smul_neg, neg_mul,
      neg_smul]
  · rw [smul_mul_assoc, mul_neg, g_mul_e, smul_neg, smul_neg, smul_smul, neg_mul, neg_smul,
      neg_neg]
  · rw [neg_mul_neg, e_mul_e, neg_smul, smul_neg, neg_neg]
  · linear_combination (-(a : R) * ((a⁻¹ : Rˣ) : R)) * hI + ha
  · rw [delta]
    linear_combination (I * ((a : R) + ((a⁻¹ : Rˣ) : R))) * hz

/-- The rescaled generators `G j = -I g j` and `E i = -e i` satisfy the untwisting relation for
neighbours in the other form of the algebra: `E i * G j * E i = I a E i`. -/
theorem dubrovnik_untwist_rescaled (I : R) (i j : Fin (n - 1))
    (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    -e a z i * (-I) • (g a z j : BMWAlgebraB R a z n) * -e a z i = (I * (a : R)) • -e a z i := by
  rw [mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul, mul_neg, neg_neg, e_g_e a z i j hij,
    smul_smul, smul_neg, neg_mul, neg_smul]

end relations

/-! ### The universal property -/

/-- The universal property of the presentation: units `G i` and elements `E i` of an algebra
that satisfy the skein relation, the braid relations, the tangle relations (4) and (5) and the
untwisting relations (9) and (10) are the images of the generators under exactly one algebra
map. -/
theorem existsUnique_algHom (R : Type*) [CommRing R] (a z : Rˣ) (n : ℕ) (A : Type*) [Ring A]
    [Algebra R A] (G : Fin (n - 1) → Aˣ) (E : Fin (n - 1) → A)
    (hskein : ∀ i, (G i : A) + ((G i)⁻¹ : Aˣ) = (z : R) • (1 + E i))
    (hbraid : ∀ i j : Fin (n - 1), j.val = i.val + 1 →
      (G i : A) * G j * G i = G j * G i * G j)
    (hgg : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (G i : A) * G j = G j * G i)
    (heee : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      E i * E j * E i = E i)
    (hgge : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      (G i : A) * G j * E i = E j * E i)
    (hegg : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      E i * (G j : A) * G i = E i * E j)
    (hgE : ∀ i, (G i : A) * E i = ((a⁻¹ : Rˣ) : R) • E i)
    (hEg : ∀ i, E i * (G i : A) = ((a⁻¹ : Rˣ) : R) • E i)
    (hege : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      E i * (G j : A) * E i = (a : R) • E i) :
    ∃! φ : BMWAlgebraB R a z n →ₐ[R] A,
      (∀ i : Fin (n - 1), φ (g a z i) = G i) ∧ ∀ i : Fin (n - 1), φ (e a z i) = E i :=
  ⟨lift a z G E hskein hbraid hgg heee hgge hegg hgE hEg hege,
    ⟨lift_g a z G E hskein hbraid hgg heee hgge hegg hgE hEg hege,
      lift_e a z G E hskein hbraid hgg heee hgge hegg hgE hEg hege⟩,
    fun φ hφ => algHom_ext a z
      (fun i => by rw [hφ.1 i, lift_g]) (fun i => by rw [hφ.2 i, lift_e])⟩

/-- **The presentation by the crossings alone**, as Birman and Wenzl give it.  Let `G i` be
units of an algebra and put `E i = z⁻¹ (G i + (G i)⁻¹) - 1`, so that
`G i + (G i)⁻¹ = z (1 + E i)`.  If the `G i` satisfy the braid relations and
`G i * E i = a⁻¹ E i`, `E i * G j * E i = a E i` and `E i * (G j)⁻¹ * E i = a⁻¹ E i` for
neighbours `i` and `j`, then they are the images of the crossing generators under exactly one
algebra map: the generators `e i` and the other relations of the definition are not needed. -/
theorem existsUnique_algHom_crossings (R : Type*) [CommRing R] (a z : Rˣ) (n : ℕ) (A : Type*)
    [Ring A] [Algebra R A] (G : Fin (n - 1) → Aˣ)
    (hbraid : ∀ i j : Fin (n - 1), j.val = i.val + 1 →
      (G i : A) * G j * G i = G j * G i * G j)
    (hgg : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (G i : A) * G j = G j * G i)
    (hgE : ∀ i, (G i : A) * (((z⁻¹ : Rˣ) : R) • ((G i : A) + ((G i)⁻¹ : Aˣ)) - 1) =
      ((a⁻¹ : Rˣ) : R) • (((z⁻¹ : Rˣ) : R) • ((G i : A) + ((G i)⁻¹ : Aˣ)) - 1))
    (hege : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      (((z⁻¹ : Rˣ) : R) • ((G i : A) + ((G i)⁻¹ : Aˣ)) - 1) * (G j : A) *
          (((z⁻¹ : Rˣ) : R) • ((G i : A) + ((G i)⁻¹ : Aˣ)) - 1) =
        (a : R) • (((z⁻¹ : Rˣ) : R) • ((G i : A) + ((G i)⁻¹ : Aˣ)) - 1))
    (hege' : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      (((z⁻¹ : Rˣ) : R) • ((G i : A) + ((G i)⁻¹ : Aˣ)) - 1) * (((G j)⁻¹ : Aˣ) : A) *
          (((z⁻¹ : Rˣ) : R) • ((G i : A) + ((G i)⁻¹ : Aˣ)) - 1) =
        ((a⁻¹ : Rˣ) : R) • (((z⁻¹ : Rˣ) : R) • ((G i : A) + ((G i)⁻¹ : Aˣ)) - 1)) :
    ∃! φ : BMWAlgebraB R a z n →ₐ[R] A, ∀ i : Fin (n - 1), φ (g a z i) = G i :=
  _root_.BMWAlgebraB.existsUnique_algHom_of_crossings a z G hbraid hgE hege hege' hgg

/-! ### Generation and size, for every number of strands -/

section strands

variable (R : Type*) [CommRing R] (a z : Rˣ) (n : ℕ)

/-- The crossing generators alone generate the algebra, so that every element is a polynomial
in them: the inverse of `g i` and the cup–cap generator `e i` are polynomials in `g i`. -/
theorem adjoin_range_g :
    Algebra.adjoin R (Set.range fun i : Fin (n - 1) => (g a z i : BMWAlgebraB R a z n)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun x => ?_
  induction x using induction_g a z with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | g i => exact Algebra.subset_adjoin ⟨i, rfl⟩
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y hx hy => exact Subalgebra.mul_mem _ hx hy

/-- Over every commutative ring the algebra on `n` strands is spanned, as a module, by a family
of `1 · 3 · 5 ⋯ (2 n - 1)` elements, the number of ways to join `2 n` points in pairs. -/
theorem exists_span_range_eq_top :
    ∃ s : Fin (Nat.doubleFactorial (2 * n - 1)) → BMWAlgebraB R a z n,
      Submodule.span R (Set.range s) = ⊤ :=
  exists_spanning a z n

end strands

/-! ### Three strands with `a = 2` and `z = 1` -/

section three

variable (a z : ℚˣ) (ha : (a : ℚ) = 2) (hz : (z : ℚ) = 1)

include ha hz

/-- For `a = 2` and `z = 1` the algebra on three strands has a representation of dimension
three, given by explicit matrices, in which the cup–cap generators have rank one. -/
theorem exists_rep_three :
    ∃ ρ : BMWAlgebraB ℚ a z 3 →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ,
      (∀ i : Fin 2, ρ (g (n := 3) a z i) = Models.threeG i) ∧
        ∀ i : Fin 2, ρ (e (n := 3) a z i) = Models.threeE i := by
  have hne : ∀ i j : Fin 2, (j.val = i.val + 1 ∨ i.val = j.val + 1) → i ≠ j := by
    rintro i j h rfl
    omega
  have ha' : ((a⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by
    rw [Units.val_inv_eq_inv_val, ha, one_div]
  refine ⟨lift a z
    (fun i => ⟨Models.threeG i, Models.threeGInv i, Models.threeG_mul_inv i,
      Models.threeGInv_mul i⟩) Models.threeE
    (fun i => ?_) (fun i j _ => Models.three_braid i j)
    (fun i j h => absurd h (by have := j.2; omega))
    (fun i j h => Models.three_e_e_e i j (hne i j h))
    (fun i j h => Models.three_g_g_e i j (hne i j h))
    (fun i j h => Models.three_e_g_g i j (hne i j h))
    (fun i => ?_) (fun i => ?_) (fun i j h => ?_),
    lift_g (n := 3) _ _ _ _ _ _ _ _ _ _ _ _ _, lift_e (n := 3) _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · rw [hz, one_smul]
    exact Models.three_skein i
  · rw [ha']
    exact Models.three_g_mul_e i
  · rw [ha']
    exact Models.three_e_mul_g i
  · rw [ha]
    exact Models.three_e_g_e i j (hne i j h)

/-- The two crossing generators on three strands do not commute. -/
theorem g_zero_mul_g_one_ne :
    (g (n := 3) a z 0 : BMWAlgebraB ℚ a z 3) * g (n := 3) a z 1 ≠
      g (n := 3) a z 1 * g (n := 3) a z 0 := by
  obtain ⟨ρ, hg, -⟩ := exists_rep_three a z ha hz
  intro h
  have := congrArg ρ h
  rw [map_mul, map_mul, hg 0, hg 1] at this
  exact Models.threeG_not_comm this

/-- A crossing generator does not commute with the neighbouring cup–cap generator. -/
theorem g_zero_mul_e_one_ne :
    (g (n := 3) a z 0 : BMWAlgebraB ℚ a z 3) * e (n := 3) a z 1 ≠
      e (n := 3) a z 1 * g (n := 3) a z 0 := by
  obtain ⟨ρ, hg, he⟩ := exists_rep_three a z ha hz
  intro h
  have := congrArg ρ h
  rw [map_mul, map_mul, hg 0, he 1] at this
  exact Models.threeG_threeE_not_comm this

/-- The cup–cap generators are not zero. -/
theorem e_ne_zero (i : Fin 2) : (e a z i : BMWAlgebraB ℚ a z 3) ≠ 0 := by
  obtain ⟨ρ, -, he⟩ := exists_rep_three a z ha hz
  intro h
  have := congrArg ρ h
  rw [he i, map_zero] at this
  exact Models.threeE_ne_zero i this

/-- The cup–cap generators are not invertible. -/
theorem not_isUnit_e (i : Fin 2) : ¬ IsUnit (e a z i : BMWAlgebraB ℚ a z 3) := by
  intro hu
  have h1 : (e a z i : BMWAlgebraB ℚ a z 3) *
      (e a z i - (((a : ℚ) + (a⁻¹ : ℚˣ)) * (z⁻¹ : ℚˣ) - 1) • 1) = 0 := by
    rw [mul_sub, mul_smul_comm, mul_one, e_mul_e, delta, sub_self]
  have h2 := hu.mul_right_eq_zero.1 h1
  have h3 : (e a z i : BMWAlgebraB ℚ a z 3) * e a z i = e a z i * e a z i := rfl
  obtain ⟨ρ, -, he⟩ := exists_rep_three a z ha hz
  have h4 := congrArg ρ (sub_eq_zero.1 h2)
  rw [he i, map_smul, map_one] at h4
  fin_cases i
  · have := congrFun (congrFun h4 1) 1
    simp [Models.threeE, ha, hz] at this
    norm_num at this
  · have := congrFun (congrFun h4 0) 0
    simp [Models.threeE, ha, hz] at this
    norm_num at this

end three

/-! ### Two strands: a free module of rank three -/

section two

variable {R : Type*} [CommRing R] (a z : Rˣ)

/-- The matrix of left multiplication by `g 0` on the family `1`, `g 0`, `e 0` of the algebra on
two strands. -/
def regG : Matrix (Fin 3) (Fin 3) R :=
  !![0, -1, 0; 1, (z : R), 0; 0, (z : R) * ((a⁻¹ : Rˣ) : R), ((a⁻¹ : Rˣ) : R)]

/-- The matrix of left multiplication by the inverse of `g 0` on the same family. -/
def regGInv : Matrix (Fin 3) (Fin 3) R :=
  !![(z : R), 1, 0; -1, 0, 0; (z : R), 0, (a : R)]

/-- The matrix of left multiplication by `e 0` on the same family. -/
def regE : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 0; 0, 0, 0; 1, ((a⁻¹ : Rˣ) : R), delta a z]

/-- The matrix `regGInv` is a right inverse of the matrix `regG`. -/
theorem regG_mul_regGInv : regG a z * regGInv a z = 1 := by
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [regG, regGInv, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals grind

/-- The matrix `regGInv` is a left inverse of the matrix `regG`. -/
theorem regGInv_mul_regG : regGInv a z * regG a z = 1 := by
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [regG, regGInv, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals grind

/-- The regular representation of the algebra on two strands, written on the family `1`, `g 0`,
`e 0`: the algebra map that sends `g 0` to `regG` and `e 0` to `regE`. -/
noncomputable def reg : BMWAlgebraB R a z 2 →ₐ[R] Matrix (Fin 3) (Fin 3) R :=
  lift a z (fun _ => ⟨regG a z, regGInv a z, regG_mul_regGInv a z, regGInv_mul_regG a z⟩)
    (fun _ => regE a z)
    (fun _ => by
      have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
      have hz : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := z.mul_inv
      show regG a z + regGInv a z = (z : R) • (1 + regE a z)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [regG, regGInv, regE, delta]
      all_goals grind)
    (fun i j h => absurd h (by have := i.isLt; have := j.isLt; omega))
    (fun i j h => absurd h (by have := i.isLt; have := j.isLt; omega))
    (fun i j h => absurd h (by have := i.isLt; have := j.isLt; omega))
    (fun i j h => absurd h (by have := i.isLt; have := j.isLt; omega))
    (fun i j h => absurd h (by have := i.isLt; have := j.isLt; omega))
    (fun _ => by
      show regG a z * regE a z = ((a⁻¹ : Rˣ) : R) • regE a z
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [regG, regE, Matrix.mul_apply, Fin.sum_univ_three])
    (fun _ => by
      have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
      have hz : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := z.mul_inv
      show regE a z * regG a z = ((a⁻¹ : Rˣ) : R) • regE a z
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [regG, regE, delta, Matrix.mul_apply, Fin.sum_univ_three]
      all_goals grind)
    (fun i j h => absurd h (by have := i.isLt; have := j.isLt; omega))

/-- The regular representation sends `g 0` to the matrix `regG`. -/
theorem reg_g : reg a z (g (n := 2) a z 0 : BMWAlgebraB R a z 2) = regG a z := lift_g ..

/-- The regular representation sends `e 0` to the matrix `regE`. -/
theorem reg_e : reg a z (e a z 0) = regE a z := lift_e ..

/-- On two strands the elements `1`, `g 0` and `e 0` are linearly independent, over every
commutative ring and for all invertible parameters. -/
theorem linearIndependent_two :
    LinearIndependent R
      ![(1 : BMWAlgebraB R a z 2), (g (n := 2) a z 0 : BMWAlgebraB R a z 2), e a z 0] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h := congrArg (reg a z) hc
  simp only [Fin.sum_univ_three, Matrix.cons_val, map_add, map_smul, map_one, reg_g,
    reg_e] at h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 0
  have h2 := congrFun (congrFun h 2) 0
  simp [regG, regE] at h0 h1 h2
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- On two strands the elements `1`, `g 0` and `e 0` span the algebra. -/
theorem span_two :
    Submodule.span R (Set.range
      ![(1 : BMWAlgebraB R a z 2), (g (n := 2) a z 0 : BMWAlgebraB R a z 2), e a z 0]) = ⊤ := by
  set S : Submodule R (BMWAlgebraB R a z 2) := Submodule.span R (Set.range
      ![(1 : BMWAlgebraB R a z 2), (g (n := 2) a z 0 : BMWAlgebraB R a z 2), e a z 0]) with hS
  have h1 : (1 : BMWAlgebraB R a z 2) ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hg : (g (n := 2) a z 0 : BMWAlgebraB R a z 2) ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have he : e (n := 2) a z 0 ∈ S := Submodule.subset_span ⟨2, rfl⟩
  have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        fin_cases i <;> fin_cases j
        · simpa using h1
        · simpa using hg
        · simpa using he
        · simpa using hg
        · simp only [Fin.mk_one, Matrix.cons_val]
          rw [g_mul_g]
          exact S.sub_mem (S.smul_mem _ (S.add_mem hg (S.smul_mem _ he))) h1
        · simp only [Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
          rw [g_mul_e]
          exact S.smul_mem _ he
        · simpa using he
        · simp only [Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
          rw [e_mul_g]
          exact S.smul_mem _ he
        · simp only [Fin.reduceFinMk, Matrix.cons_val]
          rw [e_mul_e]
          exact S.smul_mem _ he
      | zero => simp
      | add y y' _ _ hy hy' => rw [mul_add]; exact S.add_mem hy hy'
      | smul r y _ hy => rw [mul_smul_comm]; exact S.smul_mem r hy
    | zero => simp
    | add x x' _ _ hx hx' => rw [add_mul]; exact S.add_mem hx hx'
    | smul r x _ hx => rw [smul_mul_assoc]; exact S.smul_mem r hx
  have h0 : ∀ i : Fin (2 - 1), i = 0 := fun i => Fin.ext (by have := i.isLt; simp)
  rw [eq_top_iff]
  rintro x -
  induction x using BMWAlgebraB.induction with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r h1
  | g i => rw [h0 i]; exact hg
  | g_inv i =>
    rw [h0 i, eq_sub_of_add_eq' (skein a z 0)]
    exact S.sub_mem (S.smul_mem _ (S.add_mem h1 he)) hg
  | e i => rw [h0 i]; exact he
  | add x y hx hy => exact S.add_mem hx hy
  | mul x y hx hy => exact hmul x hx y hy

/-- On two strands the algebra is free of rank three. -/
theorem finrank_two [Nontrivial R] : Module.finrank R (BMWAlgebraB R a z 2) = 3 := by
  have h := Module.finrank_eq_card_basis
    (Module.Basis.mk (linearIndependent_two a z) (span_two a z).ge)
  simpa using h

/-- The untwisting relation with the factor `a` in place of `a⁻¹` fails on two strands, unless
`a = a⁻¹`. -/
theorem g_mul_e_ne (h : (a : R) ≠ ((a⁻¹ : Rˣ) : R)) :
    (g (n := 2) a z 0 : BMWAlgebraB R a z 2) * e a z 0 ≠ (a : R) • e a z 0 := by
  intro hc
  rw [g_mul_e] at hc
  have h3 := Fintype.linearIndependent_iff.1 (linearIndependent_two a z)
    ![0, 0, ((a⁻¹ : Rˣ) : R) - (a : R)]
    (by simp [Fin.sum_univ_three, sub_smul, hc]) 2
  simp only [Matrix.cons_val] at h3
  exact h (sub_eq_zero.1 h3).symm

/-- The skein relation in the form that belongs to the Dubrovnik polynomial,
`g - g⁻¹ = z (1 - e)`, fails on two strands when `2 ≠ 0`. -/
theorem dubrovnik_skein_ne (h : (2 : R) ≠ 0) :
    (g (n := 2) a z 0 : BMWAlgebraB R a z 2) -
        (((g (n := 2) a z 0)⁻¹ : (BMWAlgebraB R a z 2)ˣ) : BMWAlgebraB R a z 2) ≠
      (z : R) • (1 - e a z 0) := by
  intro hc
  rw [eq_sub_of_add_eq' (skein a z 0)] at hc
  have h3 := Fintype.linearIndependent_iff.1 (linearIndependent_two a z)
    ![-(2 * (z : R)), 2, 0]
    (by
      simp only [Fin.sum_univ_three, Matrix.cons_val, zero_smul, add_zero]
      have hc' := sub_eq_zero.2 hc
      rw [← hc']
      simp only [smul_add, smul_sub, neg_smul, mul_smul, two_smul]
      abel) 1
  simp only [Matrix.cons_val] at h3
  exact h h3

end two

end BMWAlgebraB.AlgebraSanity
