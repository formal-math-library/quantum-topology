/-
Matrices of maps between modules of grid states split at a lattice point.
-/
import Canon.Lemmas.Dowlin.BlockOpsHom
import Canon.Lemmas.Dowlin.WeightedMatrix
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrices at a lattice point

The modules of a block algebra of a grid in coordinates: one copy of all states, two copies, and
two copies of the states through the point.  The matrix of a map, rows indexed by the source, turns
composition into the product in the order of application, and a semilinear square of maps into a
product with diagonal matrices.

## Main declarations

* `Grid.coordMatrix`, `Grid.coordMatrix_comp`, `Grid.coordMatrix_semiconj`.
* `Grid.stateCoords`, `Grid.coneCoords`, `Grid.smoothingCoords`.
* `Grid.coordMatrix_boundary`: the weighted matrix in block form.
-/

open Finset Matrix

namespace Grid

section Coord

variable {P : Type*} [CommRing P] {ι ι' ι'' : Type*} [DecidableEq ι] {M M' M'' : Type*} [AddCommGroup M] [Module P M] [AddCommGroup M']
  [Module P M'] [AddCommGroup M''] [Module P M'']

/-- The matrix of a map in coordinates, rows indexed by the source. -/
noncomputable def coordMatrix (e : (ι → P) ≃ₗ[P] M) (e' : (ι' → P) ≃ₗ[P] M') (f : M →ₗ[P] M') :
    Matrix ι ι' P :=
  Matrix.of fun x y => e'.symm (f (e (Pi.single x 1))) y

variable (e : (ι → P) ≃ₗ[P] M) (e' : (ι' → P) ≃ₗ[P] M')

/-- The action of the matrix of a map. -/
theorem vecMul_coordMatrix [Fintype ι] (f : M →ₗ[P] M') (v : ι → P) :
    v ᵥ* coordMatrix e e' f = e'.symm (f (e v)) := by
  conv_rhs => rw [pi_eq_sum_univ' v]
  funext y
  simp [coordMatrix, Matrix.vecMul, dotProduct]

/-- A matrix with the action of a map is its matrix. -/
theorem eq_coordMatrix [Fintype ι] {f : M →ₗ[P] M'} {A : Matrix ι ι' P}
    (h : ∀ v, e' (v ᵥ* A) = f (e v)) : A = coordMatrix e e' f := by
  refine Matrix.ext_of_single_vecMul fun x => ?_
  rw [vecMul_coordMatrix, ← h, e'.symm_apply_apply]

/-- Composition is the product in the order of application. -/
theorem coordMatrix_comp [Fintype ι] [Fintype ι'] [DecidableEq ι'] (e'' : (ι'' → P) ≃ₗ[P] M'') (f : M →ₗ[P] M') (f' : M' →ₗ[P] M'') :
    coordMatrix e e'' (f' ∘ₗ f) = coordMatrix e e' f * coordMatrix e' e'' f' := by
  refine Matrix.ext_of_single_vecMul fun x => ?_
  rw [← vecMul_vecMul, vecMul_coordMatrix, vecMul_coordMatrix, vecMul_coordMatrix]
  simp

/-- The identity has the identity matrix. -/
theorem coordMatrix_id [Fintype ι] : coordMatrix e e LinearMap.id = 1 :=
  (eq_coordMatrix e e fun v => by simp).symm

/-- The matrix is linear in the map. -/
theorem coordMatrix_sub (f g : M →ₗ[P] M') :
    coordMatrix e e' (f - g) = coordMatrix e e' f - coordMatrix e e' g := by
  ext x y
  simp [coordMatrix]

/-- The matrix is additive in the map. -/
theorem coordMatrix_add (f g : M →ₗ[P] M') :
    coordMatrix e e' (f + g) = coordMatrix e e' f + coordMatrix e e' g := by
  ext x y
  simp [coordMatrix]

/-- The matrix is homogeneous in the map. -/
theorem coordMatrix_smul (a : P) (f : M →ₗ[P] M') :
    coordMatrix e e' (a • f) = a • coordMatrix e e' f := by
  ext x y
  simp [coordMatrix]

/-- **A semilinear square** of maps is a square of matrices with diagonals. -/
theorem coordMatrix_semiconj [Fintype ι] [Fintype ι'] [DecidableEq ι'] {P' : Type*} [CommRing P'] {N N' : Type*} [AddCommGroup N]
    [Module P' N] [AddCommGroup N'] [Module P' N'] (σ : P →+* P') {eN : (ι → P') ≃ₗ[P'] N}
    {eN' : (ι' → P') ≃ₗ[P'] N'} {T : M →ₛₗ[σ] N} {T' : M' →ₛₗ[σ] N'} {g : ι → P'} {g' : ι' → P'}
    (hT : ∀ v, T (e v) = eN fun x => σ (v x) * g x)
    (hT' : ∀ v, T' (e' v) = eN' fun y => σ (v y) * g' y) {f : M →ₗ[P] M'} {f' : N →ₗ[P'] N'}
    (h : ∀ v, T' (f v) = f' (T v)) :
    diagonal g * coordMatrix eN eN' f' = (coordMatrix e e' f).map σ * diagonal g' := by
  refine Matrix.ext fun x y => ?_
  rw [diagonal_mul, mul_diagonal, Matrix.map_apply]
  have hx := h (e (Pi.single x 1))
  rw [hT, show f (e (Pi.single x 1)) = e' (e'.symm (f (e (Pi.single x 1)))) from
    (e'.apply_symm_apply _).symm, hT'] at hx
  have hv : (fun i => σ ((Pi.single x (1 : P) : ι → P) i) * g i) =
      g x • (Pi.single x (1 : P') : ι → P') := by
    funext i
    rcases eq_or_ne i x with rfl | hi
    · simp
    · simp [hi]
  rw [hv, map_smul, map_smul] at hx
  have hy := congrFun (congrArg eN'.symm hx) y
  rw [LinearEquiv.symm_apply_apply, map_smul] at hy
  simpa [coordMatrix] using hy.symm

end Coord

section States

variable {n : ℕ} {A B : Type*} [CommRing A] [CommRing B] (c : Fin n × Fin n)

/-- All states in coordinates, split at `c`. -/
noncomputable def stateCoords :
    (Equiv.Perm (Fin n) → A) ≃ₗ[A] (ThroughState c →₀ A) × (OffState c →₀ A) :=
  (Finsupp.linearEquivFunOnFinite A A _).symm.trans (splitEquiv c)

/-- Two copies of all states in coordinates. -/
noncomputable def coneCoords : (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n) → A) ≃ₗ[A]
    ((ThroughState c →₀ A) × (OffState c →₀ A)) × (ThroughState c →₀ A) × (OffState c →₀ A) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ A A).trans
    ((stateCoords c).prodCongr (stateCoords c))

/-- Two copies of the states through `c` in coordinates. -/
noncomputable def smoothingCoords :
    (ThroughState c ⊕ ThroughState c → A) ≃ₗ[A] (ThroughState c →₀ A) × (ThroughState c →₀ A) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ A A).trans
    ((Finsupp.linearEquivFunOnFinite A A _).symm.prodCongr
      (Finsupp.linearEquivFunOnFinite A A _).symm)

variable (φ : A →+* B) (g : Equiv.Perm (Fin n) → B) (S : SignAssignment n) {w : Fin n × Fin n → A}
  {w' : Fin n × Fin n → B} {hn : 2 ≤ n}

/-- A rescaling in the coordinates of the states. -/
theorem gaugeMap_stateCoords (v : Equiv.Perm (Fin n) → A) :
    (gaugeMap φ g (fun x => x c.1 = c.2) (stateCoords c v).1,
      gaugeMap φ g (fun x => ¬ x c.1 = c.2) (stateCoords c v).2) =
        stateCoords c fun x => φ (v x) * g x := by
  refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
    simp [stateCoords, splitEquiv_apply]

/-- A rescaling in the coordinates of two copies of the states. -/
theorem gaugeMap_coneCoords (v : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n) → A) :
    ((gaugeMap φ g (fun x => x c.1 = c.2) (coneCoords c v).1.1,
        gaugeMap φ g (fun x => ¬ x c.1 = c.2) (coneCoords c v).1.2),
      gaugeMap φ g (fun x => x c.1 = c.2) (coneCoords c v).2.1,
      gaugeMap φ g (fun x => ¬ x c.1 = c.2) (coneCoords c v).2.2) =
        coneCoords c fun x => φ (v x) * Sum.elim g g x :=
  Prod.ext (gaugeMap_stateCoords c φ g fun x => v (Sum.inl x))
    (gaugeMap_stateCoords c φ g fun x => v (Sum.inr x))

/-- A rescaling in the coordinates of two copies of the states through `c`. -/
theorem gaugeMap_smoothingCoords (v : ThroughState c ⊕ ThroughState c → A) :
    (gaugeMap φ g (fun x => x c.1 = c.2) (smoothingCoords c v).1,
      gaugeMap φ g (fun x => x c.1 = c.2) (smoothingCoords c v).2) =
        smoothingCoords c fun x => φ (v x) * Sum.elim (fun y => g y.1) (fun y => g y.1) x := by
  refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
    simp [smoothingCoords, LinearEquiv.sumArrowLequivProdArrow]

/-- A weighted matrix acts as the weighted boundary. -/
theorem vecMul_weightedMatrix (S : SignAssignment n) (w : Fin n × Fin n → A)
    (v : Equiv.Perm (Fin n) → A) :
    v ᵥ* weightedMatrix S w = weightedBoundary S w (Finsupp.equivFunOnFinite.symm v) := by
  conv_rhs => rw [← Finsupp.univ_sum_single (Finsupp.equivFunOnFinite.symm v)]
  funext y
  rw [map_sum, Finsupp.finsetSum_apply, Matrix.vecMul, dotProduct]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finsupp.smul_single_one x, map_smul, Finsupp.smul_apply]
  rfl

/-- The block algebra depends on the weights outside the block only. -/
theorem blockAlgebra_congr (hn : 2 ≤ n) {v : Fin n × Fin n → A}
    (h : offBlock v c = offBlock w c) : blockAlgebra c S v hn = blockAlgebra c S w hn := by
  have h₁ : blockOp S v c = blockOp S w c := by
    funext m
    simp only [blockOp, h]
  have h₂ : rowProd c v = rowProd c w := by
    funext i
    simp only [rowProd, h]
  have h₃ : colProd c v = colProd c w := by
    funext i
    simp only [colProd, h]
  have h₄ : awayConst c v = awayConst c w := by simp only [awayConst, h₂, h₃]
  unfold blockAlgebra
  simp only [h₁, h₂, h₃, h₄]

/-- **The weighted matrix in block form.** -/
theorem coordMatrix_boundary (hn : 2 ≤ n) {v : Fin n × Fin n → A}
    (h : offBlock v c = offBlock w c) :
    weightedMatrix S v = coordMatrix (stateCoords c) (stateCoords c)
      ((blockAlgebra c S w hn).boundary (v c) (v (predCircle c.1, predCircle c.2))
        (v (predCircle c.1, c.2)) (v (c.1, predCircle c.2))) :=
  eq_coordMatrix _ _ fun u => by
    rw [← blockAlgebra_congr c S hn h, vecMul_weightedMatrix]
    simp only [stateCoords, LinearEquiv.trans_apply]
    rw [← splitEquiv_weightedBoundary c S v hn]
    congr 1
    exact Finsupp.ext fun x => rfl

end States

end Grid
