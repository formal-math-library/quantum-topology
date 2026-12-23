import Canon.BMW.Algebra
import Mathlib.Data.Fin.VecNotation

/-!
# Basic lemmas on the Birman–Murakami–Wenzl algebra

The defining relations for the generators `BMWAlgebraB.g` and `BMWAlgebraB.e`, the commutation
relations that follow for the `e i`, the extensionality principle for algebra maps out of
`BMWAlgebraB R a z n`, induction on its elements, and the universal property of the presentation,
`BMWAlgebraB.lift`.

In the relations between two generators the hypothesis on the indices is spelled out with
successors: `i.val + 2 ≤ j.val` for far indices, and `j.val = i.val + 1 ∨ i.val = j.val + 1` for
neighbours.
-/

namespace BMWAlgebraB

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ}

/-- Two natural numbers are at distance one exactly when one is the successor of the other. -/
theorem dist_eq_one_iff {i j : ℕ} : Nat.dist i j = 1 ↔ j = i + 1 ∨ i = j + 1 := by
  unfold Nat.dist
  omega

/-- Two natural numbers are at distance at least two exactly when one exceeds the other by at
least two. -/
theorem two_le_dist_iff {i j : ℕ} : 2 ≤ Nat.dist i j ↔ i + 2 ≤ j ∨ j + 2 ≤ i := by
  unfold Nat.dist
  omega

/-- Crossing generators whose indices differ by at least two commute. -/
theorem g_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (g a z i : BMWAlgebraB R a z n) * (g a z j : BMWAlgebraB R a z n) =
      (g a z j : BMWAlgebraB R a z n) * (g a z i : BMWAlgebraB R a z n) := by
  have h' : Rel R a z n (freeG R n i * freeG R n j) (freeG R n j * freeG R n i) :=
    Or.inr (Or.inr (Or.inl ⟨i, j, two_le_dist_iff.2 (Or.inl h), rfl, rfl⟩))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul] at this
  exact this

/-- The braid relation between neighbouring crossing generators. -/
theorem g_braid (i j : Fin (n - 1)) (h : j.val = i.val + 1) :
    (g a z i : BMWAlgebraB R a z n) * (g a z j : BMWAlgebraB R a z n) *
        (g a z i : BMWAlgebraB R a z n) =
      (g a z j : BMWAlgebraB R a z n) * (g a z i : BMWAlgebraB R a z n) *
        (g a z j : BMWAlgebraB R a z n) := by
  have h' : Rel R a z n (freeG R n i * freeG R n j * freeG R n i)
      (freeG R n j * freeG R n i * freeG R n j) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, dist_eq_one_iff.2 (Or.inl h), rfl, rfl⟩)))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul] at this
  exact this

/-- Kauffman's skein relation `g i + (g i)⁻¹ = z (1 + e i)`. -/
theorem skein (i : Fin (n - 1)) :
    (g a z i : BMWAlgebraB R a z n) +
        (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      (z : R) • (1 + e a z i) := by
  have h' : Rel R a z n (freeG R n i + freeGInv R n i) ((z : R) • (1 + freeE R n i)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_add, map_smul, map_one] at this
  exact this

/-- The tangle relation `e i * e j * e i = e i` for neighbours `i`, `j`. -/
theorem e_e_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e a z i * e a z j * e a z i = e a z i := by
  have h' : Rel R a z n (freeE R n i * freeE R n j * freeE R n i) (freeE R n i) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, dist_eq_one_iff.2 h, rfl, rfl⟩)))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul] at this
  exact this

/-- The tangle relation `g i * g j * e i = e j * e i` for neighbours `i`, `j`. -/
theorem g_g_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (g a z i : BMWAlgebraB R a z n) * (g a z j : BMWAlgebraB R a z n) * e a z i =
      e a z j * e a z i := by
  have h' : Rel R a z n (freeG R n i * freeG R n j * freeE R n i) (freeE R n j * freeE R n i) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨j, i, dist_eq_one_iff.2 h.symm, rfl, rfl⟩))))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul] at this
  exact this

/-- The tangle relation `e i * g j * g i = e i * e j` for neighbours `i`, `j`. -/
theorem e_g_g (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e a z i * (g a z j : BMWAlgebraB R a z n) * (g a z i : BMWAlgebraB R a z n) =
      e a z i * e a z j := by
  have h' : Rel R a z n (freeE R n i * freeG R n j * freeG R n i) (freeE R n i * freeE R n j) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, dist_eq_one_iff.2 h, rfl, rfl⟩)))))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul] at this
  exact this

/-- The relation `g j * e i * g j = (g i)⁻¹ * e j * (g i)⁻¹` for neighbours `i`, `j`. -/
theorem g_e_g (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (g a z j : BMWAlgebraB R a z n) * e a z i * (g a z j : BMWAlgebraB R a z n) =
      (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) * e a z j *
        (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) := by
  have h' : Rel R a z n (freeG R n j * freeE R n i * freeG R n j)
      (freeGInv R n i * freeE R n j * freeGInv R n i) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, dist_eq_one_iff.2 h, rfl, rfl⟩))))))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul] at this
  exact this

/-- The relation `g j * e i * e j = (g i)⁻¹ * e j` for neighbours `i`, `j`. -/
theorem g_e_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (g a z j : BMWAlgebraB R a z n) * e a z i * e a z j =
      (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) * e a z j := by
  have h' : Rel R a z n (freeG R n j * freeE R n i * freeE R n j)
      (freeGInv R n i * freeE R n j) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, dist_eq_one_iff.2 h, rfl, rfl⟩)))))))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul] at this
  exact this

/-- The relation `e j * e i * g j = e j * (g i)⁻¹` for neighbours `i`, `j`. -/
theorem e_e_g (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e a z j * e a z i * (g a z j : BMWAlgebraB R a z n) =
      e a z j * (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) := by
  have h' : Rel R a z n (freeE R n j * freeE R n i * freeG R n j)
      (freeE R n j * freeGInv R n i) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, dist_eq_one_iff.2 h, rfl, rfl⟩))))))))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul] at this
  exact this

/-- The untwisting relation `g i * e i = a⁻¹ e i`. -/
theorem g_mul_e (i : Fin (n - 1)) :
    (g a z i : BMWAlgebraB R a z n) * e a z i = ((a⁻¹ : Rˣ) : R) • e a z i := by
  have h' : Rel R a z n (freeG R n i * freeE R n i) (((a⁻¹ : Rˣ) : R) • freeE R n i) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, rfl, rfl⟩)))))))))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul, map_smul] at this
  exact this

/-- The untwisting relation `e i * g i = a⁻¹ e i`. -/
theorem e_mul_g (i : Fin (n - 1)) :
    e a z i * (g a z i : BMWAlgebraB R a z n) = ((a⁻¹ : Rˣ) : R) • e a z i := by
  have h' : Rel R a z n (freeE R n i * freeG R n i) (((a⁻¹ : Rˣ) : R) • freeE R n i) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨i, rfl, rfl⟩))))))))))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul, map_smul] at this
  exact this

/-- The untwisting relation `e i * g j * e i = a e i` for neighbours `i`, `j`. -/
theorem e_g_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e a z i * (g a z j : BMWAlgebraB R a z n) * e a z i = (a : R) • e a z i := by
  have h' : Rel R a z n (freeE R n i * freeG R n j * freeE R n i) ((a : R) • freeE R n i) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨i, j, dist_eq_one_iff.2 h, rfl, rfl⟩)))))))))))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul, map_smul] at this
  exact this

/-- The square of a cup–cap generator: `e i * e i = δ e i`. -/
theorem e_mul_e (i : Fin (n - 1)) :
    e a z i * e a z i = delta a z • e a z i := by
  have h' : Rel R a z n (freeE R n i * freeE R n i) (delta a z • freeE R n i) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))))))))))))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul, map_smul] at this
  exact this

/-- The square of a crossing generator: `g i * g i = z (g i + a⁻¹ e i) - 1`. -/
theorem g_mul_g (i : Fin (n - 1)) :
    (g a z i : BMWAlgebraB R a z n) * (g a z i : BMWAlgebraB R a z n) =
      (z : R) • ((g a z i : BMWAlgebraB R a z n) + ((a⁻¹ : Rˣ) : R) • e a z i) - 1 := by
  have h' : Rel R a z n (freeG R n i * freeG R n i)
      ((z : R) • (freeG R n i + ((a⁻¹ : Rˣ) : R) • freeE R n i) - 1) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl⟩))))))))))))))
  have := RingQuot.mkAlgHom_rel R h'
  simp only [map_mul, map_smul, map_sub, map_add, map_one] at this
  exact this

/-- The cup–cap generator in terms of the crossing generator:
`e i = z⁻¹ (g i + (g i)⁻¹) - 1`. -/
theorem e_eq (i : Fin (n - 1)) :
    e a z i = ((z⁻¹ : Rˣ) : R) • ((g a z i : BMWAlgebraB R a z n) +
      (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)) - 1 := by
  rw [skein, smul_smul, Units.inv_mul, one_smul, add_sub_cancel_left]

/-- A crossing generator commutes with a cup–cap generator of index larger by at least two. -/
theorem g_e_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (g a z i : BMWAlgebraB R a z n) * e a z j = e a z j * (g a z i : BMWAlgebraB R a z n) := by
  have hc : Commute (g a z i : BMWAlgebraB R a z n) (g a z j : BMWAlgebraB R a z n) :=
    g_comm a z i j h
  have hc' : Commute (g a z i : BMWAlgebraB R a z n)
      (((g a z j)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) := hc.units_inv_right
  rw [e_eq a z j]
  exact (((hc.add_right hc').smul_right _).sub_right (Commute.one_right _)).eq

/-- A cup–cap generator commutes with a crossing generator of index larger by at least two. -/
theorem e_g_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    e a z i * (g a z j : BMWAlgebraB R a z n) = (g a z j : BMWAlgebraB R a z n) * e a z i := by
  have hc : Commute (g a z i : BMWAlgebraB R a z n) (g a z j : BMWAlgebraB R a z n) :=
    g_comm a z i j h
  have hc' : Commute (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)
      (g a z j : BMWAlgebraB R a z n) := hc.units_inv_left
  rw [e_eq a z i]
  exact (((hc.add_left hc').smul_left _).sub_left (Commute.one_left _)).eq

/-- Cup–cap generators whose indices differ by at least two commute. -/
theorem e_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    e a z i * e a z j = e a z j * e a z i := by
  have hc : Commute (g a z i : BMWAlgebraB R a z n) (e a z j) := g_e_comm a z i j h
  have hc' : Commute (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)
      (e a z j) := hc.units_inv_left
  rw [e_eq a z i]
  exact (((hc.add_left hc').smul_left _).sub_left (Commute.one_left _)).eq

/-- Two algebra maps out of the Birman–Murakami–Wenzl algebra agree as soon as they agree on the
generators `g i` and `e i`. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A] {f f' : BMWAlgebraB R a z n →ₐ[R] A}
    (hg : ∀ i : Fin (n - 1), f (g a z i) = f' (g a z i)) (he : ∀ i, f (e a z i) = f' (e a z i)) :
    f = f' := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨k, i⟩
  fin_cases k
  · exact hg i
  · have h1 : f (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) *
        f (g a z i : BMWAlgebraB R a z n) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have h2 : f' (g a z i : BMWAlgebraB R a z n) *
        f' (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hg i] at h1
    exact left_inv_eq_right_inv h1 h2
  · exact he i

/-- Induction on the elements of the Birman–Murakami–Wenzl algebra: a property that holds for
the scalars, for the generators `g i`, their inverses and the `e i`, and is stable under sums
and products, holds for every element. -/
theorem induction {C : BMWAlgebraB R a z n → Prop}
    (algebraMap : ∀ r : R, C (algebraMap R (BMWAlgebraB R a z n) r))
    (g : ∀ i : Fin (n - 1), C (g a z i))
    (g_inv : ∀ i : Fin (n - 1),
      C (((BMWAlgebraB.g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n))
    (e : ∀ i, C (e a z i))
    (add : ∀ x y, C x → C y → C (x + y)) (mul : ∀ x y, C x → C y → C (x * y))
    (x : BMWAlgebraB R a z n) : C x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R a z n) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact algebraMap r
  | grade1 p =>
    obtain ⟨k, i⟩ := p
    fin_cases k
    · exact g i
    · exact g_inv i
    · exact e i
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | mul x y hx hy => rw [map_mul]; exact mul _ _ hx hy

/-- An algebra map out of the free algebra on the letters respects the defining relations as
soon as the images `G i` of the letters `freeG i` (with inverses the images of the letters
`freeGInv i`) and the images `E i` of the letters `freeE i` satisfy the skein relation, the braid
relations, the three tangle relations and the three untwisting relations. -/
theorem map_eq_of_rel {A : Type*} [Ring A] [Algebra R A]
    (φ : FreeAlgebra R (Fin 3 × Fin (n - 1)) →ₐ[R] A) (G : Fin (n - 1) → Aˣ)
    (E : Fin (n - 1) → A) (hG : ∀ i, φ (freeG R n i) = G i)
    (hG' : ∀ i, φ (freeGInv R n i) = ((G i)⁻¹ : Aˣ)) (hE : ∀ i, φ (freeE R n i) = E i)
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
      E i * (G j : A) * E i = (a : R) • E i)
    {x y : FreeAlgebra R (Fin 3 × Fin (n - 1))} (h : Rel R a z n x y) : φ x = φ y := by
  have key : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      (G i : A) * G j * E i * E j = E j := fun i j h => by
    rw [hgge i j h, heee j i h.symm]
  have key' : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      E j * E i * G j * G i = E j := fun i j h => by
    rw [mul_assoc (E j), mul_assoc (E j), hegg i j h, ← mul_assoc, heee j i h.symm]
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ |
    ⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ |
    ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
    ⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · rw [map_mul, map_one, hG, hG', Units.mul_inv]
  · rw [map_mul, map_one, hG, hG', Units.inv_mul]
  · simp only [map_mul, hG]
    rcases two_le_dist_iff.1 h with h | h
    · exact hgg i j h
    · exact (hgg j i h).symm
  · simp only [map_mul, hG]
    rcases dist_eq_one_iff.1 h with h | h
    · exact hbraid i j h
    · exact (hbraid j i h).symm
  · simp only [map_add, map_smul, map_one, hG, hG', hE]
    exact hskein i
  · simp only [map_mul, hE]
    exact heee i j (dist_eq_one_iff.1 h)
  · simp only [map_mul, hG, hE]
    exact hgge j i (dist_eq_one_iff.1 h).symm
  · simp only [map_mul, hG, hE]
    exact hegg i j (dist_eq_one_iff.1 h)
  · have h := dist_eq_one_iff.1 h
    have h1 : (G i : A) * ((G j : A) * E i * G j) * G i = E j := by
      rw [← key' i j h, ← hgge i j h]
      simp only [mul_assoc]
    simp only [map_mul, hG, hG', hE]
    rw [← h1]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one]
  · have h := dist_eq_one_iff.1 h
    simp only [map_mul, hG, hG', hE]
    conv_rhs => rw [← key i j h]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  · have h := dist_eq_one_iff.1 h
    simp only [map_mul, hG, hG', hE]
    conv_rhs => rw [← key' i j h]
    simp only [mul_assoc, Units.mul_inv, mul_one]
  · simp only [map_mul, map_smul, hG, hE]
    exact hgE i
  · simp only [map_mul, map_smul, hG, hE]
    exact hEg i
  · simp only [map_mul, map_smul, hG, hE]
    exact hege i j (dist_eq_one_iff.1 h)
  · simp only [map_mul, map_smul, hE]
    have h1 : E i * (((G i)⁻¹ : Aˣ) : A) = (a : R) • E i := by
      have h := congrArg (fun x => (a : R) • (x * (((G i)⁻¹ : Aˣ) : A))) (hEg i)
      simp only [Units.mul_inv_cancel_right, smul_mul_assoc, smul_smul, Units.mul_inv,
        one_smul] at h
      exact h.symm
    have h2 : E i * ((G i : A) + ((G i)⁻¹ : Aˣ)) = E i * ((z : R) • (1 + E i)) := by
      rw [hskein i]
    rw [mul_add, hEg i, h1, mul_smul_comm, mul_add, mul_one, smul_add] at h2
    have h3 : (z : R) • (E i * E i) =
        ((a⁻¹ : Rˣ) : R) • E i + (a : R) • E i - (z : R) • E i := by
      rw [h2]
      abel
    have h4 := congrArg (fun x => ((z⁻¹ : Rˣ) : R) • x) h3
    simp only [smul_smul, Units.inv_mul, one_smul, smul_sub, smul_add] at h4
    rw [h4, delta, sub_smul, add_mul, add_smul, one_smul, mul_comm ((a : R)),
      mul_comm (((a⁻¹ : Rˣ) : R))]
    abel
  · simp only [map_mul, map_smul, map_sub, map_add, map_one, hG, hE]
    have h2 : (G i : A) * ((G i : A) + ((G i)⁻¹ : Aˣ)) = G i * ((z : R) • (1 + E i)) := by
      rw [hskein i]
    rw [mul_add, Units.mul_inv, mul_smul_comm, mul_add, mul_one, hgE i] at h2
    rw [← h2]
    abel

/-- The universal property of the presentation: units `G i` and elements `E i` of an `R`-algebra
determine an algebra map out of the Birman–Murakami–Wenzl algebra, which sends `g i` to `G i`
and `e i` to `E i`, as soon as they satisfy the skein relation, the braid relations, the three
tangle relations and the three untwisting relations; the other defining relations follow from
these.  The braid relation is asked for `j = i + 1` and the commutation for `i + 2 ≤ j` only. -/
def lift {A : Type*} [Ring A] [Algebra R A] (G : Fin (n - 1) → Aˣ) (E : Fin (n - 1) → A)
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
    BMWAlgebraB R a z n →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R fun p : Fin 3 × Fin (n - 1) =>
        ![(G p.2 : A), (((G p.2)⁻¹ : Aˣ) : A), E p.2] p.1, fun _ _ h =>
      map_eq_of_rel a z _ G E (fun _ => FreeAlgebra.lift_ι_apply _ _)
        (fun _ => FreeAlgebra.lift_ι_apply _ _) (fun _ => FreeAlgebra.lift_ι_apply _ _)
        hskein hbraid hgg heee hgge hegg hgE hEg hege h⟩

section lift

variable {A : Type*} [Ring A] [Algebra R A] (G : Fin (n - 1) → Aˣ) (E : Fin (n - 1) → A)

/-- The map given by the universal property sends `g i` where it was told to. -/
theorem lift_g (hskein) (hbraid) (hgg) (heee) (hgge) (hegg) (hgE) (hEg) (hege)
    (i : Fin (n - 1)) :
    lift a z G E hskein hbraid hgg heee hgge hegg hgE hEg hege (g a z i) = G i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The map given by the universal property sends the inverse of `g i` to the inverse of the
unit it was given. -/
theorem lift_g_inv (hskein) (hbraid) (hgg) (heee) (hgge) (hegg) (hgE) (hEg) (hege)
    (i : Fin (n - 1)) :
    lift a z G E hskein hbraid hgg heee hgge hegg hgE hEg hege
      (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) = ((G i)⁻¹ : Aˣ) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The map given by the universal property sends `e i` where it was told to. -/
theorem lift_e (hskein) (hbraid) (hgg) (heee) (hgge) (hegg) (hgE) (hEg) (hege)
    (i : Fin (n - 1)) :
    lift a z G E hskein hbraid hgg heee hgge hegg hgE hEg hege (e a z i) = E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

end lift

end BMWAlgebraB
