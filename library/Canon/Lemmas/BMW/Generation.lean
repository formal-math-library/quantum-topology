import Canon.BMW.Tower
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Generation of the Birman–Murakami–Wenzl algebra by its crossings

This file collects consequences of the fact that the cup–cap generator `e i` and the inverse of
the crossing generator `g i` are polynomials in `g i`.

* The crossing generators alone generate `BMWAlgebraB R a z n` as an algebra
  (`BMWAlgebraB.induction_g`), and a submodule of a representation that is stable under the
  crossing generators is stable under the whole algebra.
* `BMWAlgebraB.character`: for a unit `κ` with `z = κ + κ⁻¹`, the character that sends every
  crossing generator to `κ` and every cup–cap generator to `0`; an element on which `g i` acts
  by `κ` is killed by `e i` (`BMWAlgebraB.e_mul_eq_zero`).
* `BMWAlgebraB.shift`: the map `BMW_n → BMW_{n+1}` that adds a strand on the left, sending the
  generators with index `i` to those with index `i + 1`.
* `BMWAlgebraB.liftCrossings`: Birman and Wenzl present their algebra by invertible generators
  `G i` alone: these satisfy the braid relations and, with `E i` defined by
  `G i + (G i)⁻¹ = z (1 + E i)`, the relations `G i * E i = a⁻¹ E i` and
  `E i * (G j)^{±1} * E i = a^{±1} E i` for neighbours `i`, `j`. Such a family in an algebra
  satisfies all the hypotheses of `BMWAlgebraB.lift`, so it defines an algebra map out of
  `BMWAlgebraB R a z n`.
-/

namespace BMWAlgebraB

section generation

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ}

/-- The inverse of a crossing generator is a polynomial in it:
`g⁻¹ = a g² - (a z + 1) g + (a + z)`. -/
theorem g_inv_eq_polynomial (i : Fin (n - 1)) :
    (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      (a : R) • ((g a z i : BMWAlgebraB R a z n) * (g a z i : BMWAlgebraB R a z n)) -
        ((a : R) * (z : R) + 1) • (g a z i : BMWAlgebraB R a z n) +
        ((a : R) + (z : R)) • (1 : BMWAlgebraB R a z n) := by
  have h1 : (z : R) • e a z i = (g a z i : BMWAlgebraB R a z n) +
      (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) -
        (z : R) • (1 : BMWAlgebraB R a z n) := by
    rw [skein a z i, smul_add]
    abel
  have h2 : (a : R) • (((a⁻¹ : Rˣ) : R) • e a z i) = e a z i := by
    rw [smul_smul, Units.mul_inv, one_smul]
  rw [g_mul_g, smul_sub, smul_comm (a : R) (z : R), smul_add, h2, smul_add, h1]
  module

/-- Crossing generators whose indices differ by at least two commute (symmetric form). -/
theorem g_comm' (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    (g a z i : BMWAlgebraB R a z n) * (g a z j : BMWAlgebraB R a z n) =
      (g a z j : BMWAlgebraB R a z n) * (g a z i : BMWAlgebraB R a z n) := by
  rcases h with h | h
  · exact g_comm a z i j h
  · exact (g_comm a z j i h).symm

/-- A cup–cap generator commutes with a crossing generator whose index differs by at least
two (symmetric form). -/
theorem e_g_comm' (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    e a z i * (g a z j : BMWAlgebraB R a z n) = (g a z j : BMWAlgebraB R a z n) * e a z i := by
  rcases h with h | h
  · exact e_g_comm a z i j h
  · exact (g_e_comm a z j i h).symm

/-- For neighbours `i`, `j`: `e i * g j = e i * e j * (g i)⁻¹`. -/
theorem e_mul_g_neighbour (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e a z i * (g a z j : BMWAlgebraB R a z n) =
      e a z i * e a z j * (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) := by
  rw [← e_g_g a z i j h, mul_assoc, Units.mul_inv, mul_one]

/-- Induction on the elements of the Birman–Murakami–Wenzl algebra, using the crossing
generators only: a property that holds for the scalars and for the generators `g i`, and is
stable under sums and products, holds for every element. -/
theorem induction_g {C : BMWAlgebraB R a z n → Prop}
    (algebraMap : ∀ r : R, C (algebraMap R (BMWAlgebraB R a z n) r))
    (g : ∀ i : Fin (n - 1), C (g a z i))
    (add : ∀ x y, C x → C y → C (x + y)) (mul : ∀ x y, C x → C y → C (x * y))
    (x : BMWAlgebraB R a z n) : C x := by
  have smul : ∀ (r : R) (x : BMWAlgebraB R a z n), C x → C (r • x) := by
    intro r x hx
    rw [Algebra.smul_def]
    exact mul _ _ (algebraMap r) hx
  have one : C 1 := by
    simpa using algebraMap 1
  have neg : ∀ x : BMWAlgebraB R a z n, C x → C (-x) := by
    intro x hx
    rw [← neg_one_smul R x]
    exact smul _ _ hx
  have ginv : ∀ i : Fin (n - 1),
      C (((BMWAlgebraB.g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) := by
    intro i
    rw [g_inv_eq_polynomial, sub_eq_add_neg]
    exact add _ _ (add _ _ (smul _ _ (mul _ _ (g i) (g i))) (neg _ (smul _ _ (g i))))
      (smul _ _ one)
  refine induction a z algebraMap g ginv (fun i => ?_) add mul x
  rw [e_eq, sub_eq_add_neg]
  exact add _ _ (smul _ _ (add _ _ (g i) (ginv i))) (neg _ one)

/-- A submodule of a representation of the Birman–Murakami–Wenzl algebra that is stable under
the crossing generators is stable under the whole algebra. -/
theorem apply_mem_of_forall_g {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : BMWAlgebraB R a z n →ₐ[R] Module.End R M) (V : Submodule R M)
    (hV : ∀ i : Fin (n - 1), ∀ x ∈ V, ρ (g a z i) x ∈ V) (b : BMWAlgebraB R a z n) :
    ∀ x ∈ V, ρ b x ∈ V := by
  induction b using induction_g a z with
  | algebraMap r =>
    intro x hx
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact V.smul_mem r hx
  | g i => exact hV i
  | add b c hb hc =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact V.add_mem (hb x hx) (hc x hx)
  | mul b c hb hc =>
    intro x hx
    rw [map_mul, Module.End.mul_apply]
    exact hb _ (hc x hx)

/-- A submodule of the Birman–Murakami–Wenzl algebra that is stable under left multiplication
by the crossing generators is a left ideal. -/
theorem mul_mem_of_forall_g (V : Submodule R (BMWAlgebraB R a z n))
    (hV : ∀ i : Fin (n - 1), ∀ x ∈ V, (g a z i : BMWAlgebraB R a z n) * x ∈ V)
    (b : BMWAlgebraB R a z n) : ∀ x ∈ V, b * x ∈ V :=
  apply_mem_of_forall_g a z (Algebra.lmul R (BMWAlgebraB R a z n)) V hV b

end generation

section characterShift

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ}

section character

variable (κ : Rˣ) (hκ : (z : R) = (κ : R) + ((κ⁻¹ : Rˣ) : R))

/-- The character of the Birman–Murakami–Wenzl algebra that sends every crossing generator to
`κ` and every cup–cap generator to `0`; it exists when `z = κ + κ⁻¹`. -/
def character (n : ℕ) : BMWAlgebraB R a z n →ₐ[R] R :=
  lift a z (fun _ => κ) (fun _ => 0)
    (fun _ => by simp [hκ]) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ => by simp)
    (fun _ => by simp) (fun _ _ _ => by simp)

@[simp]
theorem character_g (i : Fin (n - 1)) :
    character a z κ hκ n (g a z i : BMWAlgebraB R a z n) = κ :=
  lift_g a z _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem character_g_inv (i : Fin (n - 1)) :
    character a z κ hκ n (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      ((κ⁻¹ : Rˣ) : R) :=
  lift_g_inv a z _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem character_e (i : Fin (n - 1)) : character a z κ hκ n (e a z i) = 0 :=
  lift_e a z _ _ _ _ _ _ _ _ _ _ _ i

/-- If the crossing generator `g i` multiplies `x` by `κ`, its inverse multiplies `x` by
`κ⁻¹`. -/
theorem g_inv_mul_of_g_mul {i : Fin (n - 1)} {x : BMWAlgebraB R a z n}
    (h : (g a z i : BMWAlgebraB R a z n) * x = (κ : R) • x) :
    (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) * x = ((κ⁻¹ : Rˣ) : R) • x := by
  have h2 := congrArg (fun y => ((κ⁻¹ : Rˣ) : R) •
    ((((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) * y)) h
  simp only [← mul_assoc, Units.inv_mul, one_mul, mul_smul_comm, smul_smul, one_smul] at h2
  exact h2.symm

include hκ in
/-- If the crossing generator `g i` multiplies `x` by `κ`, where `z = κ + κ⁻¹`, then the
cup–cap generator `e i` kills `x`. -/
theorem e_mul_eq_zero {i : Fin (n - 1)} {x : BMWAlgebraB R a z n}
    (h : (g a z i : BMWAlgebraB R a z n) * x = (κ : R) • x) : e a z i * x = 0 := by
  rw [e_eq, sub_mul, smul_mul_assoc, add_mul, h, g_inv_mul_of_g_mul a z κ h, one_mul, ← add_smul,
    ← hκ, smul_smul, Units.inv_mul, one_smul, sub_self]

end character

/-- The index of a generator after adding a strand on the left. -/
def shiftIdx (i : Fin (n - 1)) : Fin (n + 1 - 1) :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

@[simp]
theorem shiftIdx_val (i : Fin (n - 1)) : (shiftIdx i).val = i.val + 1 := rfl

/-- The map from the Birman–Murakami–Wenzl algebra on `n` strands to the one on `n + 1` strands
that adds a strand on the left: it sends `g i` to `g (i + 1)` and `e i` to `e (i + 1)`. -/
def shift (n : ℕ) : BMWAlgebraB R a z n →ₐ[R] BMWAlgebraB R a z (n + 1) :=
  lift a z (fun i => g a z (shiftIdx i)) (fun i => e a z (shiftIdx i))
    (fun _ => skein a z _)
    (fun _ _ hij => g_braid a z _ _ (by simp [hij]))
    (fun _ _ hij => g_comm a z _ _ (by simpa using hij))
    (fun _ _ hij => e_e_e a z _ _ (by simpa using hij))
    (fun _ _ hij => g_g_e a z _ _ (by simpa using hij))
    (fun _ _ hij => e_g_g a z _ _ (by simpa using hij))
    (fun _ => g_mul_e a z _) (fun _ => e_mul_g a z _)
    (fun _ _ hij => e_g_e a z _ _ (by simpa using hij))

@[simp]
theorem shift_g (i : Fin (n - 1)) :
    shift a z n (g a z i : BMWAlgebraB R a z n) = (g a z (shiftIdx i) : BMWAlgebraB R a z (n + 1)) :=
  lift_g a z _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem shift_e (i : Fin (n - 1)) :
    shift a z n (e a z i) = e a z (shiftIdx i) :=
  lift_e a z _ _ _ _ _ _ _ _ _ _ _ i

/-- The trivial character is compatible with the shift map. -/
theorem character_shift (κ : Rˣ) (hκ : (z : R) = (κ : R) + ((κ⁻¹ : Rˣ) : R)) (n : ℕ)
    (x : BMWAlgebraB R a z n) :
    character a z κ hκ (n + 1) (shift a z n x) = character a z κ hκ n x := by
  have h : (character a z κ hκ (n + 1)).comp (shift a z n) = character a z κ hκ n := by
    apply algHom_ext a z
    · intro i; simp
    · intro i; simp
  exact congrArg (fun f => f x) h

end characterShift

section crossings

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- The element `z⁻¹ (G + G⁻¹) - 1` attached to a unit `G` of an algebra: the cup–cap element
`E` determined by the skein relation `G + G⁻¹ = z (1 + E)`. -/
def cupCap (G : Aˣ) : A :=
  ((z⁻¹ : Rˣ) : R) • ((G : A) + ((G⁻¹ : Aˣ) : A)) - 1

/-- The skein relation for `cupCap`. -/
theorem skein_cupCap (G : Aˣ) : (G : A) + ((G⁻¹ : Aˣ) : A) = (z : R) • (1 + cupCap z G) := by
  rw [cupCap, add_sub_cancel, smul_smul, Units.mul_inv, one_smul]

/-- Left multiplication by `cupCap z G`, expanded. -/
theorem cupCap_mul (G : Aˣ) (x : A) :
    cupCap z G * x = ((z⁻¹ : Rˣ) : R) • ((G : A) * x + ((G⁻¹ : Aˣ) : A) * x) - x := by
  rw [cupCap, sub_mul, smul_mul_assoc, add_mul, one_mul]

/-- A product with `cupCap z G` in the middle, expanded. -/
theorem mul_cupCap_mul (G : Aˣ) (x y : A) :
    x * cupCap z G * y =
      ((z⁻¹ : Rˣ) : R) • (x * (G : A) * y + x * ((G⁻¹ : Aˣ) : A) * y) - x * y := by
  rw [cupCap, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one]

/-- The element `cupCap z G` commutes with `G`. -/
theorem cupCap_mul_self (G : Aˣ) : cupCap z G * (G : A) = (G : A) * cupCap z G := by
  simp only [cupCap, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
    Units.inv_mul, Units.mul_inv, one_mul, mul_one]

/-- If `G * G' * G = G' * G * G'`, then conjugation by `G * G'` takes `cupCap z G` to
`cupCap z G'`. -/
theorem mul_mul_cupCap {G G' : Aˣ} (h : (G : A) * G' * G = G' * G * G') :
    (G : A) * G' * cupCap z G = cupCap z G' * ((G : A) * G') := by
  have h' : (G : A) * G' * ((G⁻¹ : Aˣ) : A) = ((G'⁻¹ : Aˣ) : A) * ((G : A) * G') := by
    have h1 : ((G'⁻¹ : Aˣ) : A) * ((G : A) * G' * G) * ((G⁻¹ : Aˣ) : A) =
        ((G'⁻¹ : Aˣ) : A) * ((G' : A) * G * G') * ((G⁻¹ : Aˣ) : A) := by rw [h]
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left] at h1
    simp only [mul_assoc]
    exact h1.symm
  simp only [cupCap, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
    one_mul, h']
  rw [← mul_assoc (G' : A), ← h]

/-- If `G * G' * G = G' * G * G'`, then `cupCap z G'` times `G * G'` is `G * G'` times
`cupCap z G`, read from the other side. -/
theorem cupCap_mul_mul {G G' : Aˣ} (h : (G : A) * G' * G = G' * G * G') :
    cupCap z G * ((G' : A) * G) = (G' : A) * G * cupCap z G' := by
  have h' : ((G⁻¹ : Aˣ) : A) * ((G' : A) * G) = (G' : A) * G * ((G'⁻¹ : Aˣ) : A) := by
    have h1 : ((G⁻¹ : Aˣ) : A) * ((G : A) * G' * G) * ((G'⁻¹ : Aˣ) : A) =
        ((G⁻¹ : Aˣ) : A) * ((G' : A) * G * G') * ((G'⁻¹ : Aˣ) : A) := by rw [h]
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left] at h1
    simp only [mul_assoc]
    exact h1.symm
  simp only [cupCap, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
    one_mul, h']
  rw [← mul_assoc (G : A), h]

section family

variable (G : Fin (n - 1) → Aˣ)
  (hbraid : ∀ i j : Fin (n - 1), j.val = i.val + 1 → (G i : A) * G j * G i = G j * G i * G j)
  (hgE : ∀ i, (G i : A) * cupCap z (G i) = ((a⁻¹ : Rˣ) : R) • cupCap z (G i))
  (hege : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
    cupCap z (G i) * (G j : A) * cupCap z (G i) = (a : R) • cupCap z (G i))
  (hege' : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
    cupCap z (G i) * (((G j)⁻¹ : Aˣ) : A) * cupCap z (G i) =
      ((a⁻¹ : Rˣ) : R) • cupCap z (G i))

include hbraid in
/-- The braid relation for neighbours in either order. -/
theorem braid_of_neighbour (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (G i : A) * G j * G i = G j * G i * G j := by
  rcases h with h | h
  · exact hbraid i j h
  · exact (hbraid j i h).symm

include hgE in
/-- The inverse of `G i` acts on `cupCap z (G i)` by `a`. -/
theorem inv_mul_cupCap (i : Fin (n - 1)) :
    (((G i)⁻¹ : Aˣ) : A) * cupCap z (G i) = (a : R) • cupCap z (G i) := by
  have h := congrArg (fun x => (a : R) • ((((G i)⁻¹ : Aˣ) : A) * x)) (hgE i)
  simp only [Units.inv_mul_cancel_left, mul_smul_comm, smul_smul, Units.mul_inv, one_smul] at h
  exact h.symm

include hgE in
/-- The square of `cupCap z (G i)`. -/
theorem cupCap_mul_cupCap (i : Fin (n - 1)) :
    cupCap z (G i) * cupCap z (G i) = delta a z • cupCap z (G i) := by
  have h1 := hgE i
  have h2 := inv_mul_cupCap a z G hgE i
  rw [cupCap_mul, h1, h2, delta]
  module

include hgE hege hege' in
/-- The first tangle relation. -/
theorem cupCap_cupCap_cupCap (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    cupCap z (G i) * cupCap z (G j) * cupCap z (G i) = cupCap z (G i) := by
  have h1 := hege i j h
  have h2 := hege' i j h
  have h3 := cupCap_mul_cupCap a z G hgE i
  rw [mul_cupCap_mul, h1, h2, h3, delta]
  module

include hbraid hgE hege hege' in
/-- The second tangle relation. -/
theorem mul_mul_cupCap_eq (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (G i : A) * G j * cupCap z (G i) = cupCap z (G j) * cupCap z (G i) := by
  have hb := braid_of_neighbour G hbraid i j h
  have key : (G i : A) * G j * cupCap z (G i) * cupCap z (G j) = cupCap z (G j) := by
    rw [mul_mul_cupCap z hb, mul_assoc, mul_assoc, hgE j, mul_smul_comm, mul_smul_comm,
      ← mul_assoc, hege j i h.symm, smul_smul, Units.inv_mul, one_smul]
  calc (G i : A) * G j * cupCap z (G i)
      = (G i : A) * G j * (cupCap z (G i) * cupCap z (G j) * cupCap z (G i)) := by
        rw [cupCap_cupCap_cupCap a z G hgE hege hege' i j h]
    _ = (G i : A) * G j * cupCap z (G i) * cupCap z (G j) * cupCap z (G i) := by
        simp only [mul_assoc]
    _ = cupCap z (G j) * cupCap z (G i) := by rw [key]

include hbraid hgE hege hege' in
/-- The third tangle relation. -/
theorem cupCap_mul_mul_eq (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    cupCap z (G i) * (G j : A) * G i = cupCap z (G i) * cupCap z (G j) := by
  have hb := braid_of_neighbour G hbraid i j h
  have key : cupCap z (G j) * cupCap z (G i) * (G j : A) * G i = cupCap z (G j) := by
    rw [mul_assoc (cupCap z (G j)), mul_assoc (cupCap z (G j)),
      mul_assoc (cupCap z (G i)), cupCap_mul_mul z hb, ← mul_assoc, ← mul_assoc,
      cupCap_mul_self, hgE j, smul_mul_assoc, smul_mul_assoc, hege j i h.symm, smul_smul,
      Units.inv_mul, one_smul]
  calc cupCap z (G i) * (G j : A) * G i
      = cupCap z (G i) * cupCap z (G j) * cupCap z (G i) * (G j : A) * G i := by
        rw [cupCap_cupCap_cupCap a z G hgE hege hege' i j h]
    _ = cupCap z (G i) * (cupCap z (G j) * cupCap z (G i) * (G j : A) * G i) := by
        simp only [mul_assoc]
    _ = cupCap z (G i) * cupCap z (G j) := by rw [key]

/-- Birman and Wenzl's presentation: units `G i` of an algebra that satisfy the braid relations
and, with `E i = z⁻¹ (G i + (G i)⁻¹) - 1`, the relations `G i * E i = a⁻¹ E i` and
`E i * (G j)^{±1} * E i = a^{±1} E i` for neighbours `i`, `j`, determine an algebra map out of
the Birman–Murakami–Wenzl algebra, which sends `g i` to `G i`. -/
def liftCrossings
    (hgg : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (G i : A) * G j = G j * G i) :
    BMWAlgebraB R a z n →ₐ[R] A :=
  lift a z G (fun i => cupCap z (G i)) (fun i => skein_cupCap z (G i)) hbraid hgg
    (cupCap_cupCap_cupCap a z G hgE hege hege') (mul_mul_cupCap_eq a z G hbraid hgE hege hege')
    (cupCap_mul_mul_eq a z G hbraid hgE hege hege') hgE
    (fun i => (cupCap_mul_self z (G i)).trans (hgE i)) hege

/-- The map given by Birman and Wenzl's presentation sends `g i` to `G i`. -/
theorem liftCrossings_g (hgg) (i : Fin (n - 1)) :
    liftCrossings a z G hbraid hgE hege hege' hgg (g a z i) = G i :=
  lift_g ..

/-- The map given by Birman and Wenzl's presentation sends `e i` to the cup–cap element of
`G i`. -/
theorem liftCrossings_e (hgg) (i : Fin (n - 1)) :
    liftCrossings a z G hbraid hgE hege hege' hgg (e a z i) = cupCap z (G i) :=
  lift_e ..

end family

/-- Two algebra maps out of the Birman–Murakami–Wenzl algebra that agree on the crossing
generators are equal. -/
theorem algHom_ext_g {f f' : BMWAlgebraB R a z n →ₐ[R] A}
    (hg : ∀ i : Fin (n - 1), f (g a z i) = f' (g a z i)) : f = f' := by
  have hinv : ∀ i : Fin (n - 1),
      f (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
        f' (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) := by
    intro i
    have h1 : f (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) *
        f (g a z i : BMWAlgebraB R a z n) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have h2 : f' (g a z i : BMWAlgebraB R a z n) *
        f' (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hg i] at h1
    exact left_inv_eq_right_inv h1 h2
  refine algHom_ext a z hg fun i => ?_
  rw [e_eq, map_sub, map_sub, map_smul, map_smul, map_add, map_add, hg, hinv, map_one, map_one]

/-- The universal property of Birman and Wenzl's presentation: a family of units `G i` that
satisfies their relations is the image of the crossing generators under exactly one algebra
map. -/
theorem existsUnique_algHom_of_crossings (G : Fin (n - 1) → Aˣ)
    (hbraid : ∀ i j : Fin (n - 1), j.val = i.val + 1 → (G i : A) * G j * G i = G j * G i * G j)
    (hgE : ∀ i, (G i : A) * cupCap z (G i) = ((a⁻¹ : Rˣ) : R) • cupCap z (G i))
    (hege : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      cupCap z (G i) * (G j : A) * cupCap z (G i) = (a : R) • cupCap z (G i))
    (hege' : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      cupCap z (G i) * (((G j)⁻¹ : Aˣ) : A) * cupCap z (G i) =
        ((a⁻¹ : Rˣ) : R) • cupCap z (G i))
    (hgg : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (G i : A) * G j = G j * G i) :
    ∃! f : BMWAlgebraB R a z n →ₐ[R] A, ∀ i, f (g a z i) = G i :=
  ⟨liftCrossings a z G hbraid hgE hege hege' hgg,
    liftCrossings_g a z G hbraid hgE hege hege' hgg,
    fun _ hf => algHom_ext_g a z fun i =>
      (hf i).trans (liftCrossings_g a z G hbraid hgE hege hege' hgg i).symm⟩

end crossings

end BMWAlgebraB
