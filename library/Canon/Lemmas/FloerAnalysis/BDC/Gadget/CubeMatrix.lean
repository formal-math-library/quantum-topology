/-
The complex of a code with several strips as a complex over a cube.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Abstract
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Several
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The cube of a code with strips

Let finitely many strips of a binary code lie on different circles.  The position of a generator
records at each strip whether its point is on the first arc.  In the basis changed at all strips
the differential does not lower positions, so the complex of the code is a complex over the cube
of positions, with the same homology.  An entry of it changes the basis only at the strips where
the source is on the first arc, on the left, and at those where the target is not, on the right.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Theorem 6.3; here
one nice code carries the whole cube.

## Main definitions

* `FloerAnalysis.Gadget.rowMap`: the linear map of a matrix from the rows to the columns.
* `FloerAnalysis.Gadget.cubePos`: the position of a generator.
* `FloerAnalysis.Gadget.cubeMatrix`: the differential in the changed basis.
* `FloerAnalysis.Gadget.cubeHomologyEquiv`: it has the homology of the code.

## Main results

* `FloerAnalysis.Gadget.cubePos_le_of_ne_zero`: it does not lower positions.
* `FloerAnalysis.Gadget.cubeMatrix_apply`: its entries by the positions of the two generators.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode)
open CubeComplex (part)

section rowMap

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The linear map that sends a generator to its row. -/
noncomputable def rowMap (A : Matrix X X (ZMod 2)) :
    (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2) :=
  Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne A.transpose

/-- An entry of the linear map of a matrix. -/
theorem rowMap_single_apply (A : Matrix X X (ZMod 2)) (x y : X) :
    rowMap A (Finsupp.single x 1) y = A x y := by
  have h := congrFun (congrFun (LinearMap.toMatrix_toLin (Finsupp.basisSingleOne (ι := X)
    (R := ZMod 2)) Finsupp.basisSingleOne A.transpose) y) x
  simpa [LinearMap.toMatrix_apply, rowMap] using h

/-- The composite of two maps is the map of the product. -/
theorem rowMap_comp (A B : Matrix X X (ZMod 2)) :
    rowMap B ∘ₗ rowMap A = rowMap (A * B) := by
  simp only [rowMap, Matrix.transpose_mul]
  exact (Matrix.toLin_mul _ _ _ _ _).symm

/-- The identity matrix gives the identity. -/
theorem rowMap_one : rowMap (1 : Matrix X X (ZMod 2)) = LinearMap.id := by
  simp [rowMap]

/-- On functions the map is the product with the transposed matrix. -/
theorem linearEquivFunOnFinite_rowMap (A : Matrix X X (ZMod 2)) (v : X →₀ ZMod 2) :
    Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) X (rowMap A v) =
      A.transpose.mulVecLin (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) X v) := by
  refine funext fun y => ?_
  change rowMap A v y = ∑ x, A x y * v x
  rw [Counts.apply_eq_sum_support, sum_subset (subset_univ _) fun x _ hx => by
    rw [Finsupp.notMem_support_iff.1 hx, zero_mul]]
  simp only [rowMap_single_apply, mul_comm]

end rowMap

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {ι : Type*} {o : ι → Fin m × ZMod 4}
  {L k N : ι → ℕ} (h : ∀ i, IsStrip hc (o i) P (L i) (k i) (N i))
  (hdist : Injective fun i => circ ((o i).1, false))

open scoped Classical in
/-- The position of a generator: at each strip, whether its point is on the first arc. -/
noncomputable def cubePos (x : Gen circ) : ι → Bool :=
  fun j => decide (InFirstArc (h j) x)

/-- The position at a strip is the first arc when the point is on it. -/
theorem cubePos_eq_true_iff {x : Gen circ} {j : ι} :
    cubePos h x j = true ↔ InFirstArc (h j) x := by
  simp [cubePos]

/-- Strips at which the point of a generator is off the first arc change nothing on the left. -/
theorem changeBasisAll_mul_apply (A : Matrix (Gen circ) (Gen circ) (ZMod 2)) {s : Finset ι}
    {x : Gen circ} (hx : ∀ j ∈ s, ¬ InFirstArc (h j) x) (y : Gen circ) :
    (changeBasisAll h hdist s * A) x y = A x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [changeBasisAll]
  | insert j s hj ih =>
    have hxj := hx j (mem_insert_self j s)
    rw [changeBasisAll_insert h hdist hj, Matrix.mul_assoc, changeBasis, Matrix.add_mul,
      Matrix.one_mul, Matrix.add_apply, crossMatrix_mul_apply, dif_neg, add_zero,
      ih fun i hi => hx i (mem_insert_of_mem hi)]
    intro hs
    refine hxj ?_
    have := (h j).lt_left
    have := (h j).one_le
    simp only [InFirstArc, IsSource] at hs ⊢
    omega

/-- Strips at which the point of a generator is on the first arc change nothing on the right. -/
theorem mul_changeBasisAll_apply (A : Matrix (Gen circ) (Gen circ) (ZMod 2)) {s : Finset ι}
    {y : Gen circ} (hy : ∀ j ∈ s, InFirstArc (h j) y) (x : Gen circ) :
    (A * changeBasisAll h hdist s) x y = A x y := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simp [changeBasisAll]
  | insert j s hj ih =>
    have hyj := hy j (mem_insert_self j s)
    rw [changeBasisAll_insert h hdist hj, ← Matrix.mul_assoc,
      ih _ fun i hi => hy i (mem_insert_of_mem hi), changeBasis, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_apply, mul_crossMatrix_apply, dif_neg, add_zero]
    simp only [InFirstArc, IsTarget] at hyj ⊢
    omega

variable [Fintype ι]

/-- The differential of the code in the basis changed at all strips. -/
noncomputable def cubeMatrix : Matrix (Gen circ) (Gen circ) (ZMod 2) :=
  changeBasisAll h hdist univ * countMatrix hc P * changeBasisAll h hdist univ

/-- **An entry of the cube**: the basis is changed only at the strips where the source is on the
first arc, on the left, and at those where the target is not, on the right. -/
theorem cubeMatrix_apply (x y : Gen circ) :
    cubeMatrix h hdist x y =
      (changeBasisAll h hdist (univ.filter fun j => cubePos h x j = true) * countMatrix hc P *
        changeBasisAll h hdist (univ.filter fun j => cubePos h y j = false)) x y := by
  classical
  have key : ∀ s t : Finset ι, Disjoint s t →
      changeBasisAll h hdist (s ∪ t) = changeBasisAll h hdist s * changeBasisAll h hdist t :=
    fun s t hst => noncommProd_union_of_disjoint hst _ _
  have e₁ : univ.filter (fun j => cubePos h x j = false) ∪
      univ.filter (fun j => cubePos h x j = true) = univ := by
    ext j
    cases hj : cubePos h x j <;> simp [hj]
  have e₂ : univ.filter (fun j => cubePos h y j = false) ∪
      univ.filter (fun j => cubePos h y j = true) = univ := by
    ext j
    cases hj : cubePos h y j <;> simp [hj]
  have d₁ : Disjoint (univ.filter fun j => cubePos h x j = false)
      (univ.filter fun j => cubePos h x j = true) :=
    disjoint_filter.2 fun j _ hj => by simp [hj]
  have d₂ : Disjoint (univ.filter fun j => cubePos h y j = false)
      (univ.filter fun j => cubePos h y j = true) :=
    disjoint_filter.2 fun j _ hj => by simp [hj]
  have E₁ := (congrArg (changeBasisAll h hdist) e₁).symm.trans (key _ _ d₁)
  have E₂ := (congrArg (changeBasisAll h hdist) e₂).symm.trans (key _ _ d₂)
  unfold cubeMatrix
  nth_rw 1 [E₁]
  rw [E₂, ← Matrix.mul_assoc, mul_changeBasisAll_apply h hdist,
    Matrix.mul_assoc, Matrix.mul_assoc, changeBasisAll_mul_apply h hdist, Matrix.mul_assoc]
  · intro j hj
    simpa [cubePos] using hj
  · intro j hj
    simpa [cubePos] using hj

/-- **The differential in the changed basis does not lower positions.** -/
theorem cubePos_le_of_ne_zero (hB : IsBinary hc P) (x y : Gen circ)
    (hxy : cubeMatrix h hdist x y ≠ 0) : cubePos h x ≤ cubePos h y := by
  intro j
  rw [Bool.le_iff_imp, cubePos_eq_true_iff, cubePos_eq_true_iff]
  intro hx
  by_contra hy
  exact hxy (conjAll_apply_eq_zero h hdist hB (mem_univ j) hx hy)

/-- The changed differential squares to zero with the differential of the code. -/
theorem cubeMatrix_mul_self (hsq : countMatrix hc P * countMatrix hc P = 0) :
    cubeMatrix h hdist * cubeMatrix h hdist = 0 := by
  calc _ = changeBasisAll h hdist univ * (countMatrix hc P *
        (changeBasisAll h hdist univ * changeBasisAll h hdist univ) * countMatrix hc P) *
          changeBasisAll h hdist univ := by simp only [cubeMatrix, Matrix.mul_assoc]
    _ = 0 := by rw [changeBasisAll_mul_self, Matrix.mul_one, hsq]; simp

/-- **The complex over the cube has the homology of the code.** -/
noncomputable def cubeHomologyEquiv :
    differentialHomology (rowMap (countMatrix hc P)) ≃ₗ[ZMod 2]
      differentialHomology (rowMap (cubeMatrix h hdist)) :=
  have he : rowMap (changeBasisAll h hdist univ) ∘ₗ rowMap (changeBasisAll h hdist univ) =
      LinearMap.id := by
    rw [rowMap_comp, changeBasisAll_mul_self, rowMap_one]
  homologyEquivOfEquiv (LinearEquiv.ofLinearMap (rowMap (changeBasisAll h hdist univ))
      (rowMap (changeBasisAll h hdist univ)) he he) <| by
    show rowMap _ ∘ₗ rowMap _ = rowMap _ ∘ₗ rowMap _
    rw [rowMap_comp, rowMap_comp, cubeMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      changeBasisAll_mul_self, Matrix.one_mul]

end FloerAnalysis.Gadget
