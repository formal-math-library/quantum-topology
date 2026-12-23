/-
Coefficients of matrices with entries in an algebra.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.NaturalFamilies

/-!
# Coefficients of matrices with entries in an algebra

The coefficient `coef X v φ` of a matrix `X` with entries in an algebra is its entry `φ (X v)`.

* `ChainFactorization.coef_leftFactor_mul_rightFactor`: coefficients on a tensor product.
* `ChainFactorization.eq_of_coef`: the coefficients determine the matrix.
* `ChainFactorization.commute_coef_of_inverse`: what commutes with the coefficients of a matrix
  commutes with those of its inverse.
* `ChainFactorization.EndIntertwines.of_inverse`: inverses of intertwined matrices are intertwined.
-/

open TensorProduct

noncomputable section

namespace ChainFactorization

variable {k : Type*} [CommRing k] {V W A B : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The coefficient `φ (X v)`. -/
abbrev coef (X : Module.End k V ⊗[k] A) (v : V) (φ : Module.Dual k V) : A :=
  entriesOf X (φ ∘ₗ LinearMap.applyₗ (R := k) v)

theorem coef_tmul (e : Module.End k V) (a : A) (v : V) (φ : Module.Dual k V) :
    coef (e ⊗ₜ[k] a) v φ = φ (e v) • a := by
  simp [entriesOf_tmul]

theorem coef_one (v : V) (φ : Module.Dual k V) :
    coef (1 : Module.End k V ⊗[k] A) v φ = algebraMap k A (φ v) := by
  simp [Algebra.TensorProduct.one_def, entriesOf_tmul, Algebra.algebraMap_eq_smul_one]

/-- The coefficient as a bilinear map of the vector and the functional. -/
def coefLin (X : Module.End k V ⊗[k] A) : V →ₗ[k] Module.Dual k V →ₗ[k] A :=
  LinearMap.mk₂ k (coef X)
    (fun v w φ => by simp [coef, LinearMap.comp_add])
    (fun c v φ => by simp [coef, LinearMap.comp_smul])
    (fun v φ ψ => by simp [coef, LinearMap.add_comp])
    (fun c v φ => by simp [coef, LinearMap.smul_comp])

theorem entriesOf_map (F : A →ₐ[k] B) {E : Type*} [Ring E] [Algebra k E] (t : E ⊗[k] A)
    (ξ : Module.Dual k E) :
    entriesOf (Algebra.TensorProduct.map (AlgHom.id k E) F t) ξ = F (entriesOf t ξ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [entriesOf_tmul]
  | add s t hs ht => simp [hs, ht]

theorem map_leftFactor (F : A →ₐ[k] B) (t : Module.End k V ⊗[k] A) :
    Algebra.TensorProduct.map (AlgHom.id k _) F (leftFactor W t) =
      leftFactor W (Algebra.TensorProduct.map (AlgHom.id k _) F t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [leftFactor]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem map_rightFactor (F : A →ₐ[k] B) (t : Module.End k W ⊗[k] A) :
    Algebra.TensorProduct.map (AlgHom.id k _) F (rightFactor V t) =
      rightFactor V (Algebra.TensorProduct.map (AlgHom.id k _) F t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [rightFactor]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem map_factors (F : A →ₐ[k] B) (X : Module.End k V ⊗[k] A) (Y : Module.End k W ⊗[k] A) :
    Algebra.TensorProduct.map (AlgHom.id k _) F (1 * leftFactor W X * 1 * rightFactor V Y) =
        leftFactor W (Algebra.TensorProduct.map (AlgHom.id k _) F X) *
          rightFactor V (Algebra.TensorProduct.map (AlgHom.id k _) F Y) ∧
      Algebra.TensorProduct.map (AlgHom.id k _) F (rightFactor V Y * 1 * leftFactor W X * 1) =
        rightFactor V (Algebra.TensorProduct.map (AlgHom.id k _) F Y) *
          leftFactor W (Algebra.TensorProduct.map (AlgHom.id k _) F X) := by
  simp only [one_mul, mul_one, map_mul, map_leftFactor, map_rightFactor, and_self]

theorem factor_mul_factor_eq_one {X Y : Module.End k V ⊗[k] A} {X' Y' : Module.End k W ⊗[k] A}
    (h : Y * X = 1) (h' : Y' * X' = 1) :
    leftFactor W Y * rightFactor V Y' * (rightFactor V X' * leftFactor W X) = 1 := by
  rw [mul_assoc, ← mul_assoc (rightFactor V Y'), ← map_mul, h', map_one, one_mul, ← map_mul, h,
    map_one]

theorem coef_leftFactor_mul_rightFactor (X : Module.End k V ⊗[k] A) (Y : Module.End k W ⊗[k] A)
    (v : V) (w : W) (φ : Module.Dual k V) (ψ : Module.Dual k W) :
    coef (leftFactor W X * rightFactor V Y) (v ⊗ₜ[k] w)
      (TensorProduct.dualDistrib k V W (φ ⊗ₜ[k] ψ)) = coef X v φ * coef Y w ψ := by
  induction X using TensorProduct.induction_on with
  | zero => simp [coef]
  | tmul e a =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [coef]
    | tmul f b =>
      rw [show leftFactor W (e ⊗ₜ[k] a) * rightFactor V (f ⊗ₜ[k] b) =
        TensorProduct.map e f ⊗ₜ[k] (a * b) from by
          simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul]
          exact congrArg (· ⊗ₜ[k] _) (TensorProduct.ext' fun _ _ => rfl)]
      simp [entriesOf_tmul, smul_smul, mul_comm]
    | add s t hs ht => simp only [coef, map_add, LinearMap.add_apply, mul_add, hs, ht] at *
  | add s t hs ht => simp only [coef, map_add, LinearMap.add_apply, add_mul, hs, ht] at *

theorem coef_rightFactor_mul_leftFactor (X : Module.End k V ⊗[k] A) (Y : Module.End k W ⊗[k] A)
    (v : V) (w : W) (φ : Module.Dual k V) (ψ : Module.Dual k W) :
    coef (rightFactor V Y * leftFactor W X) (v ⊗ₜ[k] w)
      (TensorProduct.dualDistrib k V W (φ ⊗ₜ[k] ψ)) = coef Y w ψ * coef X v φ := by
  induction X using TensorProduct.induction_on with
  | zero => simp [coef]
  | tmul e a =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [coef]
    | tmul f b =>
      rw [show rightFactor V (f ⊗ₜ[k] b) * leftFactor W (e ⊗ₜ[k] a) =
        TensorProduct.map e f ⊗ₜ[k] (b * a) from by
          simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul]
          exact congrArg (· ⊗ₜ[k] _) (TensorProduct.ext' fun _ _ => rfl)]
      simp [entriesOf_tmul, smul_smul]
    | add s t hs ht => simp only [coef, map_add, LinearMap.add_apply, add_mul, hs, ht] at *
  | add s t hs ht => simp only [coef, map_add, LinearMap.add_apply, mul_add, hs, ht] at *

theorem entriesOf_scalar_mul (x : A) (X : Module.End k V ⊗[k] A)
    (ξ : Module.Dual k (Module.End k V)) :
    entriesOf ((1 : Module.End k V) ⊗ₜ[k] x * X) ξ = x * entriesOf X ξ ∧
      entriesOf (X * (1 : Module.End k V) ⊗ₜ[k] x) ξ = entriesOf X ξ * x := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [entriesOf_tmul]
  | add s t hs ht => simp [mul_add, add_mul, hs, ht]

theorem coef_scalar_mul (x : A) (X : Module.End k V ⊗[k] A) (v : V) (φ : Module.Dual k V) :
    coef ((1 : Module.End k V) ⊗ₜ[k] x * X) v φ = x * coef X v φ ∧
      coef (X * (1 : Module.End k V) ⊗ₜ[k] x) v φ = coef X v φ * x :=
  entriesOf_scalar_mul x X _

/-- The coefficients on a basis determine a matrix. -/
theorem eq_of_coef {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    {X Y : Module.End k V ⊗[k] A}
    (h : ∀ i j, coef X (b j) (b.coord i) = coef Y (b j) (b.coord i)) : X = Y := by
  classical
  have e : ∀ X : Module.End k V ⊗[k] A,
      X = ∑ i, ∑ j, (LinearMap.smulRight (b.coord j) (b i)) ⊗ₜ[k] coef X (b j) (b.coord i) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [coef]
    | tmul f a =>
      simp_rw [coef_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        ← TensorProduct.sum_tmul]
      congr 1
      refine b.ext fun m => ?_
      simp [LinearMap.sum_apply, Finsupp.single_apply, b.sum_repr]
    | add s t hs ht =>
      simp only [coef, map_add, LinearMap.add_apply, TensorProduct.tmul_add,
        Finset.sum_add_distrib] at *
      rw [← hs, ← ht]
  rw [e X, e Y]
  simp only [h]

section Field

variable {K : Type*} [Field K] {V W A : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [Ring A] [Algebra K A]

/-- Matrices on the two factors commute when their coefficients do. -/
theorem leftFactor_comm_rightFactor {X : Module.End K V ⊗[K] A} {Y : Module.End K W ⊗[K] A}
    (h : ∀ v φ w ψ, coef X v φ * coef Y w ψ = coef Y w ψ * coef X v φ) :
    leftFactor W X * rightFactor V Y = rightFactor V Y * leftFactor W X := by
  refine eq_of_coef ((Module.finBasis K V).tensorProduct (Module.finBasis K W)) ?_
  rintro ⟨i, i'⟩ ⟨j, j'⟩
  have hc : ((Module.finBasis K V).tensorProduct (Module.finBasis K W)).coord (i, i') =
      TensorProduct.dualDistrib K V W
        ((Module.finBasis K V).coord i ⊗ₜ[K] (Module.finBasis K W).coord i') :=
    TensorProduct.ext' fun v w => by simp [mul_comm]
  rw [Module.Basis.tensorProduct_apply, hc, coef_leftFactor_mul_rightFactor,
    coef_rightFactor_mul_leftFactor, h]

/-- What commutes with the coefficients of a matrix commutes with those of its inverse. -/
theorem commute_coef_of_inverse {X Y : Module.End K V ⊗[K] A} (hXY : X * Y = 1) (hYX : Y * X = 1)
    {x : A} (h : ∀ v φ, Commute x (coef X v φ)) (v : V) (φ : Module.Dual K V) :
    Commute x (coef Y v φ) := by
  have h1 : Commute ((1 : Module.End K V) ⊗ₜ[K] x) X :=
    eq_of_coef (Module.finBasis K V) fun i j => by
      rw [(coef_scalar_mul x X _ _).1, (coef_scalar_mul x X _ _).2]
      exact h _ _
  have h2 : (1 : Module.End K V) ⊗ₜ[K] x * Y = Y * ((1 : Module.End K V) ⊗ₜ[K] x) :=
    (h1.units_inv_right (u := ⟨X, Y, hXY, hYX⟩)).eq
  exact ((coef_scalar_mul x Y v φ).1.symm.trans (congrArg (fun Z => coef Z v φ) h2)).trans
    (coef_scalar_mul x Y v φ).2

end Field

/-- A matrix with values in maps, read at a vector and a functional. -/
theorem entriesOf_afterMap {F : V →ₗ[k] W} (X : Module.End k V ⊗[k] A) (v : V)
    (φ : Module.Dual k W) :
    entriesOf (afterMap A F X) (φ ∘ₗ LinearMap.applyₗ (R := k) v) = coef X v (φ ∘ₗ F) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [coef]
  | tmul e a => simp [entriesOf_tmul]
  | add s t hs ht => simp only [coef, map_add, LinearMap.add_apply, hs, ht] at *

theorem entriesOf_beforeMap {F : V →ₗ[k] W} (X : Module.End k W ⊗[k] A) (v : V)
    (φ : Module.Dual k W) :
    entriesOf (beforeMap A F X) (φ ∘ₗ LinearMap.applyₗ (R := k) v) = coef X (F v) φ := by
  induction X using TensorProduct.induction_on with
  | zero => simp [coef]
  | tmul e a => simp [entriesOf_tmul]
  | add s t hs ht => simp only [coef, map_add, LinearMap.add_apply, hs, ht] at *

/-- Intertwined matrices have corresponding coefficients. -/
theorem EndIntertwines.coef_eq {F : V →ₗ[k] W} {X : Module.End k V ⊗[k] A}
    {X' : Module.End k W ⊗[k] A} (h : EndIntertwines F X X') (v : V) (φ : Module.Dual k W) :
    coef X' (F v) φ = coef X v (φ ∘ₗ F) := by
  rw [← entriesOf_beforeMap, ← h, entriesOf_afterMap]

theorem mapMul'_mul (m n : Module.End k W ⊗[k] A) (z : (V →ₗ[k] W) ⊗[k] A) :
    mapMul' (m * n) z = mapMul' m (mapMul' n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f c =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul e a =>
      induction n using TensorProduct.induction_on with
      | zero => simp
      | tmul e' a' => simp [LinearMap.comp_assoc, mul_assoc, Module.End.mul_eq_comp]
      | add s t hs ht => simp [mul_add, hs, ht]
    | add s t hs ht => simp [add_mul, hs, ht]
  | add s t hs ht => simp [hs, ht]

theorem mapMul'_one (z : (V →ₗ[k] W) ⊗[k] A) : mapMul' 1 z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f c => simp [Algebra.TensorProduct.one_def, Module.End.one_eq_id]
  | add s t hs ht => simp [hs, ht]

/-- The inverses of intertwined invertible matrices are intertwined. -/
theorem EndIntertwines.of_inverse {F : V →ₗ[k] W} {X Y : Module.End k V ⊗[k] A}
    {X' Y' : Module.End k W ⊗[k] A} (h : EndIntertwines F X X') (hXY : X * Y = 1)
    (hYX' : Y' * X' = 1) : EndIntertwines F Y Y' := by
  have h1 : mapMul' X' (afterMap A F Y) = beforeMap A F 1 := by
    rw [← mapMul_beforeMap, ← h, ← afterMap_mul, hXY]
    simp [Algebra.TensorProduct.one_def, Module.End.one_eq_id]
  have h2 := congrArg (mapMul' (U := V) Y') h1
  rw [← mapMul'_mul, hYX', mapMul'_one, ← beforeMap_mul, mul_one] at h2
  exact h2

end ChainFactorization

end
