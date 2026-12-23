/-
Tests for coboundary, quasitriangular and triangular QUE-algebras.
-/
import Canon.Hadic.QUEAlgebraPair
import Canon.Hadic.Quasitriangular.Sanity
import Canon.Lemmas.Hadic.EnvelopingCharacter
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.Hadic.QUEAlgebra
import Canon.Lemmas.Hadic.QuadRibbon
import Canon.Lemmas.Hadic.RMatrixFlip
import Canon.Lemmas.Hadic.RMatrixTwist
import Canon.Lemmas.Hadic.ScalarRMatrix
import Canon.Lemmas.Hadic.Unitarization
import Canon.Lemmas.Lie.Sl2Chevalley
import Canon.Lemmas.QuantumGroup.UhRMatrixLimit
import Canon.Lemmas.RootSystem.RankOneWord

/-!
# Tests for coboundary, quasitriangular and triangular QUE-algebras

* Examples: the Drinfeld–Jimbo algebra `U_h(𝔤)` with its universal R-matrix is a
  quasitriangular QUE-algebra; for `𝔤 = 𝔰𝔩₂` it is neither triangular nor coboundary.
* Examples with `R ≠ 1`: for an abelian Lie algebra `𝔤` and `x`, `y` in `𝔤`, the series
  `U(𝔤)[[h]]` with the constant structure and `R = exp (h (x ⊗̂ y - y ⊗̂ x))` are a triangular,
  hence a coboundary and a quasitriangular, QUE-algebra; `R ≠ 1` for independent `x`, `y`.
* A non-example that fails only `R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)`: on the same algebra,
  `R = exp (h (x ⊗̂ 1 - 1 ⊗̂ x))` for `x ≠ 0` satisfies the other conditions of a coboundary
  QUE-algebra.
* The degenerate case `R = 1`: the pair `(A, 1)` is a QUE-algebra of any of the three kinds
  exactly when `A` is a cocommutative QUE-algebra.
* The power series ring: a scalar `R` gives a QUE-algebra of any of the three kinds only for
  `R = 1`.
* Properties: a triangular QUE-algebra is the same as one that is both quasitriangular and
  coboundary; in a coboundary QUE-algebra `R` is invertible with inverse `R₂₁`; in all three
  kinds `(ε ⊗ ε)(R) = 1`.
* Unitarization: for a quasitriangular QUE-algebra `(A, R)` over a field of characteristic
  zero, `(A, R̃)` with `R̃ = R (R₂₁ R) ^ (-1/2)` is a coboundary QUE-algebra; for `U_h(𝔰𝔩₂)` this
  is a coboundary structure with `R̃ ≠ R`, while `R` itself is not one.
* A non-example: the functions on the group `ℤ/2 × ℤ/2`, a cocommutative topological Hopf
  algebra for which `1` is a universal R-matrix, but not a QUE-algebra.
-/

namespace Hadic.QUEAlgebraPairSanity

open PowerSeries

universe u

/-! ### The Drinfeld–Jimbo algebra -/

section DrinfeldJimbo

open QuantumGroup

/-- **The Drinfeld–Jimbo algebra is a quasitriangular QUE-algebra.**  Let `𝔤` be a
finite-dimensional Lie algebra over a field `K` of characteristic zero with Chevalley generators
whose matrix is that of a Cartan datum `C`, let `w` be a reduced word of the longest element of
the Weyl group and `t` a power series with nonzero constant term.  The algebra `U_h(𝔤)` at
`q = e^{t h}` with its universal R-matrix `R̃ R̊` along `w` is a quasitriangular QUE-algebra. -/
theorem isQuasitriangularQUEAlgebra_uhB {I : Type u} [DecidableEq I] [Fintype I] (K : Type u)
    [Field K] [CharZero K] [Algebra ℚ K] (C : CartanDatum I) (t : K⟦X⟧) {g : Type u} [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥)
    (w : List I) (hw : C.IsLongestWord w) (ht : constantCoeff t ≠ 0)
    (hb : ∀ i j, b.A i j = C.cartan j i) :
    IsQuasitriangularQUEAlgebra K (UhB.comul K C t) (UhB.counit K C t) (UhB.antipode K C t)
      (UhB.rMatrix K C t hw.isFiniteType w) :=
  ⟨UhB.isQUEAlgebra K C t b w hw ht hb,
    UhB.isUniversalRMatrix_rMatrix_of_ne_zero K C t _ ht hw,
    UhB.exists_rMatrix_eq_one_add_X_smul K C t _ w⟩

/-- **`U_h(𝔰𝔩₂)` is a quasitriangular QUE-algebra**, for every Cartan datum of rank one, over a
field of characteristic zero and for `t` with nonzero constant term. -/
theorem isQuasitriangularQUEAlgebra_uhB_sl2 (K : Type) [Field K] [CharZero K] [Algebra ℚ K]
    (C : CartanDatum Unit) (t : K⟦X⟧) (ht : constantCoeff t ≠ 0) :
    IsQuasitriangularQUEAlgebra K (UhB.comul K C t) (UhB.counit K C t) (UhB.antipode K C t)
      (UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()]) :=
  isQuasitriangularQUEAlgebra_uhB K C t (LieAlgebra.Sl2Chevalley.basis K) [()]
    (C.isLongestWord_singleton ()) ht fun i _ => (C.cartan_diag i).symm

/-- The example over the rational numbers at `q = e^{h/2}`: `U_h(𝔰𝔩₂)` with its universal
R-matrix is a quasitriangular QUE-algebra. -/
theorem isQuasitriangularQUEAlgebra_uhB_sl2_rat (C : CartanDatum Unit) :
    IsQuasitriangularQUEAlgebra ℚ (UhB.comul ℚ C (PowerSeries.C (1 / 2 : ℚ)))
      (UhB.counit ℚ C (PowerSeries.C (1 / 2 : ℚ))) (UhB.antipode ℚ C (PowerSeries.C (1 / 2 : ℚ)))
      (UhB.rMatrix ℚ C (PowerSeries.C (1 / 2 : ℚ)) (C.isLongestWord_singleton ()).isFiniteType
        [()]) :=
  isQuasitriangularQUEAlgebra_uhB_sl2 ℚ C _ (by rw [constantCoeff_C]; norm_num)

/-- **`U_h(𝔰𝔩₂)` with its universal R-matrix is not a triangular QUE-algebra**: `R R₂₁ ≠ 1`. -/
theorem not_isTriangularQUEAlgebra_uhB_sl2 (K : Type) [Field K] [CharZero K] [Algebra ℚ K]
    (C : CartanDatum Unit) (t : K⟦X⟧) (ht : constantCoeff t ≠ 0) :
    ¬ IsTriangularQUEAlgebra K (UhB.comul K C t) (UhB.counit K C t) (UhB.antipode K C t)
      (UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()]) :=
  fun h => UhB.rMatrix_mul_comm_ne_one K C t _ ht h.mul_comm

/-- **`U_h(𝔰𝔩₂)` with its universal R-matrix is not a coboundary QUE-algebra**: `R R₂₁ ≠ 1`. -/
theorem not_isCoboundaryQUEAlgebra_uhB_sl2 (K : Type) [Field K] [CharZero K] [Algebra ℚ K]
    (C : CartanDatum Unit) (t : K⟦X⟧) (ht : constantCoeff t ≠ 0) :
    ¬ IsCoboundaryQUEAlgebra K (UhB.comul K C t) (UhB.counit K C t) (UhB.antipode K C t)
      (UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()]) :=
  fun h => UhB.rMatrix_mul_comm_ne_one K C t _ ht h.mul_comm

end DrinfeldJimbo

/-! ### The degenerate case `R = 1` -/

section One

variable {k : Type*} [Field k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The degenerate case of the source: the pair `(A, 1)` is a quasitriangular QUE-algebra
exactly when `A` is a cocommutative QUE-algebra. -/
theorem isQuasitriangularQUEAlgebra_one_iff (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (S : A →ₗ[k⟦X⟧] A) :
    IsQuasitriangularQUEAlgebra k Δ ε S 1 ↔
      IsQUEAlgebra k Δ ε S ∧ ∀ x : A, completedTensorComm k A A (Δ x) = Δ x :=
  ⟨fun h => ⟨h.isQUEAlgebra, (isUniversalRMatrix_one_iff k Δ).1 h.isUniversalRMatrix⟩,
    fun h => ⟨h.1, isUniversalRMatrix_one_of_comm k h.2, ⟨0, by rw [smul_zero, add_zero]⟩⟩⟩

/-- The pair `(A, 1)` is a triangular QUE-algebra exactly when `A` is a cocommutative
QUE-algebra. -/
theorem isTriangularQUEAlgebra_one_iff (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (S : A →ₗ[k⟦X⟧] A) :
    IsTriangularQUEAlgebra k Δ ε S 1 ↔
      IsQUEAlgebra k Δ ε S ∧ ∀ x : A, completedTensorComm k A A (Δ x) = Δ x :=
  ⟨fun h => (isQuasitriangularQUEAlgebra_one_iff Δ ε S).1 h.isQuasitriangularQUEAlgebra,
    fun h => ⟨(isQuasitriangularQUEAlgebra_one_iff Δ ε S).2 h,
      (one_mul _).trans (map_one (completedTensorComm k A A))⟩⟩

/-- The pair `(A, 1)` is a coboundary QUE-algebra exactly when `A` is a cocommutative
QUE-algebra. -/
theorem isCoboundaryQUEAlgebra_one_iff (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (S : A →ₗ[k⟦X⟧] A) :
    IsCoboundaryQUEAlgebra k Δ ε S 1 ↔
      IsQUEAlgebra k Δ ε S ∧ ∀ x : A, completedTensorComm k A A (Δ x) = Δ x :=
  ⟨fun h => ⟨h.isQUEAlgebra, fun x =>
      ((one_mul _).symm.trans ((h.mul_comul x).trans (mul_one _))).symm⟩,
    fun h => ⟨h.1, fun x => (one_mul _).trans ((h.2 x).symm.trans (mul_one _).symm),
      (one_mul _).trans (map_one (completedTensorComm k A A)),
      completedTensorAssoc_one_mul k Δ, ⟨0, by rw [smul_zero, add_zero]⟩⟩⟩

end One

/-! ### The power series ring -/

section PowerSeries

/-- A power series `r` over a field with `r² = 1` and `r ≡ 1` modulo `X` is `1`. -/
theorem eq_one_of_mul_self_eq_one {k : Type*} [Field k] {r d : k⟦X⟧} (h1 : r * r = 1)
    (h2 : r = 1 + X * d) : r = 1 := by
  have h3 : (r - 1) * (r + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h3 with h | h
  · exact sub_eq_zero.1 h
  · have h4 : r = -1 := eq_neg_of_add_eq_zero_left h
    have h5 := congrArg constantCoeff h2
    rw [h4, map_neg, map_one, map_add, map_one, map_mul, constantCoeff_X, zero_mul,
      add_zero] at h5
    rw [h4, ← map_one (PowerSeries.C : k →+* k⟦X⟧), ← map_neg, h5]

variable (k : Type u) [Field k]

/-- The power series ring, whose classical limit is the zero Lie algebra: a scalar `r` makes it
a quasitriangular QUE-algebra only for `r = 1`. -/
theorem isQuasitriangularQUEAlgebra_powerSeries_iff (r : k⟦X⟧) :
    IsQuasitriangularQUEAlgebra k (Algebra.ofId k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧))
        (AlgHom.id k⟦X⟧ k⟦X⟧) LinearMap.id
        (algebraMap k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧) r) ↔ r = 1 := by
  constructor
  · intro h
    exact (isUniversalRMatrix_algebraMap_iff k r).1 h.isUniversalRMatrix
  · rintro rfl
    rw [map_one]
    exact (isQuasitriangularQUEAlgebra_one_iff _ _ _).2
      ⟨isQUEAlgebra_ofId k, fun x => AlgHom.commutes (completedTensorComm k k⟦X⟧ k⟦X⟧) x⟩

/-- A scalar `r` makes the power series ring a triangular QUE-algebra only for `r = 1`. -/
theorem isTriangularQUEAlgebra_powerSeries_iff (r : k⟦X⟧) :
    IsTriangularQUEAlgebra k (Algebra.ofId k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧))
        (AlgHom.id k⟦X⟧ k⟦X⟧) LinearMap.id
        (algebraMap k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧) r) ↔ r = 1 := by
  constructor
  · intro h
    exact (isQuasitriangularQUEAlgebra_powerSeries_iff k r).1 h.isQuasitriangularQUEAlgebra
  · rintro rfl
    rw [map_one]
    exact (isTriangularQUEAlgebra_one_iff _ _ _).2
      ⟨isQUEAlgebra_ofId k, fun x => AlgHom.commutes (completedTensorComm k k⟦X⟧ k⟦X⟧) x⟩

/-- A scalar `r` makes the power series ring a coboundary QUE-algebra only for `r = 1`.  The
scalar `r = -1` satisfies the axioms of a coboundary Hopf algebra and is not `1` modulo `h`;
the scalar `r = 1 + h` is `1` modulo `h` and fails `R₁₂ R₂₁ = 1`. -/
theorem isCoboundaryQUEAlgebra_powerSeries_iff (r : k⟦X⟧) :
    IsCoboundaryQUEAlgebra k (Algebra.ofId k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧))
        (AlgHom.id k⟦X⟧ k⟦X⟧) LinearMap.id
        (algebraMap k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧) r) ↔ r = 1 := by
  constructor
  · intro h
    have hφ : ∀ s : k⟦X⟧, completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) (AlgHom.id k⟦X⟧ k⟦X⟧)
        (fun _ _ => Commute.all _ _) (algebraMap k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧) s) = s :=
      fun s => AlgHom.commutes _ s
    have h1 := congrArg (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) (AlgHom.id k⟦X⟧ k⟦X⟧)
      (fun _ _ => Commute.all _ _)) h.mul_comm
    rw [map_mul, AlgHom.commutes (completedTensorComm k k⟦X⟧ k⟦X⟧) r, hφ, map_one] at h1
    obtain ⟨c, hc⟩ := h.exists_eq_one_add_X_smul
    have h2 := congrArg (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) (AlgHom.id k⟦X⟧ k⟦X⟧)
      (fun _ _ => Commute.all _ _)) hc
    rw [hφ, map_add, map_one, map_smul, smul_eq_mul] at h2
    exact eq_one_of_mul_self_eq_one h1 h2
  · rintro rfl
    rw [map_one]
    exact (isCoboundaryQUEAlgebra_one_iff _ _ _).2
      ⟨isQUEAlgebra_ofId k, fun x => AlgHom.commutes (completedTensorComm k k⟦X⟧ k⟦X⟧) x⟩

end PowerSeries

/-! ### Properties -/

section Properties

variable {k : Type*} [Field k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A}

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- A universal R-matrix satisfies `R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)`: both sides are
`R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`, by the quantum Yang–Baxter equation. -/
theorem completedTensorAssoc_mul_comul_fst (h : IsUniversalRMatrix k Δ R) :
    completedTensorAssoc k A
        (inl k (completedTensor k A A) A R * completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) R) =
      inr k A (completedTensor k A A) R * completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ R := by
  have e1 : inl k (completedTensor k A A) A R * completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) R =
      completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) R *
          completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) R *
        inl k (completedTensor k A A) A R :=
    (congrArg (inl k (completedTensor k A A) A R * ·) h.comul_fst).trans
      (yangBaxter_of_isUniversalRMatrix k h)
  have e2 : completedTensorAssoc k A
      (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) R *
          completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) R *
        inl k (completedTensor k A A) A R) =
      inr k A (completedTensor k A A) R *
          completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) R *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) R :=
    (map_mul _ _ _).trans (congrArg₂ (· * ·)
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) (completedTensorAssoc_map_inr k R)
        (completedTensorAssoc_map_inl k R)))
      (completedTensorAssoc_inl k R))
  exact (congrArg (completedTensorAssoc k A) e1).trans (e2.trans ((mul_assoc _ _ _).trans
    (congrArg (inr k A (completedTensor k A A) R * ·) h.comul_snd.symm)))

/-- **A triangular QUE-algebra is a QUE-algebra that is quasitriangular and coboundary**, with
the same `R`.  In particular a triangular QUE-algebra is a coboundary QUE-algebra. -/
theorem isTriangularQUEAlgebra_iff :
    IsTriangularQUEAlgebra k Δ ε S R ↔
      IsQuasitriangularQUEAlgebra k Δ ε S R ∧ IsCoboundaryQUEAlgebra k Δ ε S R :=
  ⟨fun h => ⟨h.isQuasitriangularQUEAlgebra,
      ⟨h.isQuasitriangularQUEAlgebra.isQUEAlgebra,
        h.isQuasitriangularQUEAlgebra.isUniversalRMatrix.mul_comul, h.mul_comm,
        completedTensorAssoc_mul_comul_fst h.isQuasitriangularQUEAlgebra.isUniversalRMatrix,
        h.isQuasitriangularQUEAlgebra.exists_eq_one_add_X_smul⟩⟩,
    fun h => ⟨h.1, h.2.mul_comm⟩⟩

/-- For a coboundary QUE-algebra the flip of `R` is also a left inverse of `R`. -/
theorem comm_mul_self (h : IsCoboundaryQUEAlgebra k Δ ε S R) :
    completedTensorComm k A A R * R = 1 := by
  have h1 := congrArg (completedTensorComm k A A) h.mul_comm
  rwa [map_mul, completedTensorComm_completedTensorComm, map_one] at h1

/-- In a coboundary QUE-algebra `R` is invertible, which is not asked. -/
theorem isUnit_of_isCoboundaryQUEAlgebra (h : IsCoboundaryQUEAlgebra k Δ ε S R) : IsUnit R :=
  ⟨⟨R, completedTensorComm k A A R, h.mul_comm, comm_mul_self h⟩, rfl⟩

/-- In a coboundary QUE-algebra `(ε ⊗ ε)(R) = 1`; this normalisation is not asked: it follows
from `R₁₂ R₂₁ = 1` and `R ≡ 1` modulo `h`. -/
theorem counit_counit_of_isCoboundaryQUEAlgebra (h : IsCoboundaryQUEAlgebra k Δ ε S R) :
    completedTensorLift k ε ε (fun _ _ => Commute.all _ _) R = 1 := by
  have e : (completedTensorLift k ε ε (fun _ _ => Commute.all _ _)).comp
      (completedTensorComm k A A) = completedTensorLift k ε ε (fun _ _ => Commute.all _ _) :=
    completedTensorLift_unique k ε ε _ _
      (fun a => by
        rw [AlgHom.comp_apply, inl_apply, completedTensorComm_tmul, completedTensorLift_tmul,
          map_one, one_mul])
      (fun b => by
        rw [AlgHom.comp_apply, inr_apply, completedTensorComm_tmul, completedTensorLift_tmul,
          map_one, mul_one])
  have h1 := congrArg (completedTensorLift k ε ε (fun _ _ => Commute.all _ _)) h.mul_comm
  rw [map_mul, ← AlgHom.comp_apply, e, map_one] at h1
  obtain ⟨c, hc⟩ := h.exists_eq_one_add_X_smul
  have h2 := congrArg (completedTensorLift k ε ε (fun _ _ => Commute.all _ _)) hc
  rw [map_add, map_one, map_smul, smul_eq_mul] at h2
  exact eq_one_of_mul_self_eq_one h1 h2

/-- In a quasitriangular QUE-algebra `(ε ⊗ ε)(R) = 1`. -/
theorem counit_counit_of_isQuasitriangularQUEAlgebra
    (h : IsQuasitriangularQUEAlgebra k Δ ε S R) :
    completedTensorLift k ε ε (fun _ _ => Commute.all _ _) R = 1 := by
  have e : completedTensorLift k ε ε (fun _ _ => Commute.all _ _) =
      (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) ε (fun _ _ => Commute.all _ _)).comp
        (completedTensorMap k ε (AlgHom.id k⟦X⟧ A)) :=
    (completedTensorLift_unique k ε ε _ _
      (fun a => by
        rw [AlgHom.comp_apply, inl_apply, completedTensorMap_tmul, completedTensorLift_tmul,
          AlgHom.id_apply, AlgHom.id_apply, map_one, mul_one])
      (fun b => by
        rw [AlgHom.comp_apply, inr_apply, completedTensorMap_tmul, completedTensorLift_tmul,
          AlgHom.id_apply, AlgHom.id_apply, map_one, one_mul])).symm
  rw [e, AlgHom.comp_apply,
    completedTensorMap_counit_id_of_isUniversalRMatrix k h.isUniversalRMatrix ε
      (fun a => (h.isQUEAlgebra.isAntipode.isBialgebra.counit_comul a).trans
        (inr_apply k a).symm), map_one]

end Properties

/-! ### Unitarization: from a quasitriangular to a coboundary QUE-algebra -/

section Unitarization

variable {k : Type*} [Field k] [Algebra ℚ k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A}

/-- **Drinfeld's unitarization: every quasitriangular QUE-algebra gives a coboundary one.**  Let
`(A, R)` be a quasitriangular QUE-algebra over a field `k` of characteristic zero, `R₂₁` the flip
of `R`, and `(R₂₁ R) ^ (-1/2) = ∑ₘ binom(-1/2, m) (R₂₁ R - 1) ^ m` the inverse square root of
`R₂₁ R ≡ 1` modulo `h`.  Then `(A, R̃)` with `R̃ = R (R₂₁ R) ^ (-1/2)` is a coboundary
QUE-algebra. -/
theorem isCoboundaryQUEAlgebra_mul_invSqrt (h : IsQuasitriangularQUEAlgebra k Δ ε S R) :
    IsCoboundaryQUEAlgebra k Δ ε S (R * invSqrt k (completedTensorComm k A A R * R)) := by
  have hτ : ∀ x : completedTensor k A A,
      completedTensorComm k A A (completedTensorComm k A A x) = x :=
    completedTensorComm_completedTensorComm k
  have hR := h.exists_eq_one_add_X_smul
  have hU := h.isUniversalRMatrix
  have hM : ∃ c : completedTensor k A A,
      completedTensorComm k A A R * R = 1 + (X : k⟦X⟧) • c :=
    exists_mul_eq_one_add_X_smul (exists_map_eq_one_add_X_smul _ hR) hR
  have hcM : ∀ x : A, completedTensorComm k A A R * R * Δ x =
      Δ x * (completedTensorComm k A A R * R) :=
    fun x => (commute_map_mul_self _ hτ (hU.mul_comul x)).eq
  have hcN : ∀ x : A, invSqrt k (completedTensorComm k A A R * R) * Δ x =
      Δ x * invSqrt k (completedTensorComm k A A R * R) :=
    fun x => (commute_invSqrt hM (commute_map_mul_self _ hτ (hU.mul_comul x))).eq
  have hS : IsUnit (completedTensorComm k A A R) := hU.isUnit.map _
  exact
    { isQUEAlgebra := h.isQUEAlgebra
      mul_comul := fun x => mul_invSqrt_mul_of_mul_eq _ hτ hR (hU.mul_comul x)
      mul_comm := mul_invSqrt_mul_map_eq_one _ hτ hR
      mul_comul_fst := map_mul_invSqrt_mul_map_eq (completedTensorComm k A A)
        (inl k (completedTensor k A A) A) (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A))
        (inr k A (completedTensor k A A)) (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ)
        (completedTensorAssoc k A) hR (Ring.inverse_mul_cancel _ hS)
        (Ring.mul_inverse_cancel _ hS)
        (inl_mul_completedTensorMap_id k hcM) (inr_mul_completedTensorMap_id k hcM)
        (inl_mul_completedTensorMap_id k hcN) (inr_mul_completedTensorMap_id k hcN)
        (completedTensorAssoc_mul_comul_fst hU)
        (completedTensorAssoc_mul_comul_fst hU.inverse_completedTensorComm)
      exists_eq_one_add_X_smul :=
        exists_mul_eq_one_add_X_smul hR (exists_invSqrt_eq_one_add_X_smul hM) }

/-- The unitarization without a chosen square root: for a quasitriangular QUE-algebra `(A, R)`
and any `N ≡ 1` modulo `h` with `N² (R₂₁ R) = 1`, the pair `(A, R N)` is a coboundary
QUE-algebra.  There is exactly one such `N`, the sum of the binomial series. -/
theorem isCoboundaryQUEAlgebra_mul_of_mul_self_mul_eq_one
    (h : IsQuasitriangularQUEAlgebra k Δ ε S R) {N : completedTensor k A A}
    (hN : ∃ c : completedTensor k A A, N = 1 + (X : k⟦X⟧) • c)
    (hNN : N * N * (completedTensorComm k A A R * R) = 1) :
    IsCoboundaryQUEAlgebra k Δ ε S (R * N) := by
  have hM : ∃ c : completedTensor k A A,
      completedTensorComm k A A R * R = 1 + (X : k⟦X⟧) • c :=
    exists_mul_eq_one_add_X_smul
      (exists_map_eq_one_add_X_smul _ h.exists_eq_one_add_X_smul) h.exists_eq_one_add_X_smul
  rw [eq_invSqrt_of_mul_self_mul_eq_one hM hN hNN]
  exact isCoboundaryQUEAlgebra_mul_invSqrt h

/-- For a quasitriangular QUE-algebra `(A, R)` there is exactly one `N ≡ 1` modulo `h` with
`N² (R₂₁ R) = 1`. -/
theorem existsUnique_mul_self_mul_eq_one (h : IsQuasitriangularQUEAlgebra k Δ ε S R) :
    ∃! N : completedTensor k A A, (∃ c : completedTensor k A A, N = 1 + (X : k⟦X⟧) • c) ∧
      N * N * (completedTensorComm k A A R * R) = 1 := by
  have hM : ∃ c : completedTensor k A A,
      completedTensorComm k A A R * R = 1 + (X : k⟦X⟧) • c :=
    exists_mul_eq_one_add_X_smul
      (exists_map_eq_one_add_X_smul _ h.exists_eq_one_add_X_smul) h.exists_eq_one_add_X_smul
  exact ⟨invSqrt k (completedTensorComm k A A R * R),
    ⟨exists_invSqrt_eq_one_add_X_smul hM, invSqrt_mul_self_mul hM⟩,
    fun N hN => eq_invSqrt_of_mul_self_mul_eq_one hM hN.1 hN.2⟩

/-- A triangular QUE-algebra is its own unitarization: `(R₂₁ R) ^ (-1/2) = 1` and `R̃ = R`. -/
theorem mul_invSqrt_eq_of_isTriangularQUEAlgebra (h : IsTriangularQUEAlgebra k Δ ε S R) :
    R * invSqrt k (completedTensorComm k A A R * R) = R := by
  have h1 : completedTensorComm k A A R * R = 1 := by
    have h2 := congrArg (completedTensorComm k A A) h.mul_comm
    rwa [map_mul, completedTensorComm_completedTensorComm, map_one] at h2
  have h3 : (1 : completedTensor k A A) = invSqrt k (completedTensorComm k A A R * R) :=
    eq_invSqrt_of_mul_self_mul_eq_one ⟨0, by rw [h1, smul_zero, add_zero]⟩
      ⟨0, by rw [smul_zero, add_zero]⟩ (by rw [h1, mul_one, mul_one])
  rw [← h3, mul_one]

open QuantumGroup in
/-- **A coboundary structure on the Drinfeld–Jimbo algebra.**  For `U_h(𝔤)` at `q = e^{t h}` with
its universal R-matrix `R` along a reduced word of the longest element, as in
`isQuasitriangularQUEAlgebra_uhB`, the unitarization `R̃ = R (R₂₁ R) ^ (-1/2)` makes `U_h(𝔤)` a
coboundary QUE-algebra. -/
theorem isCoboundaryQUEAlgebra_uhB_mul_invSqrt {I : Type u} [DecidableEq I] [Fintype I]
    (K : Type u) [Field K] [CharZero K] [Algebra ℚ K] (C : CartanDatum I) (t : K⟦X⟧) {g : Type u}
    [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] {𝔥 : LieSubalgebra K g}
    (b : LieAlgebra.Basis I 𝔥) (w : List I) (hw : C.IsLongestWord w) (ht : constantCoeff t ≠ 0)
    (hb : ∀ i j, b.A i j = C.cartan j i) :
    IsCoboundaryQUEAlgebra K (UhB.comul K C t) (UhB.counit K C t) (UhB.antipode K C t)
      (UhB.rMatrix K C t hw.isFiniteType w *
        invSqrt K (completedTensorComm K (UhB K C t) (UhB K C t)
          (UhB.rMatrix K C t hw.isFiniteType w) * UhB.rMatrix K C t hw.isFiniteType w)) :=
  isCoboundaryQUEAlgebra_mul_invSqrt (isQuasitriangularQUEAlgebra_uhB K C t b w hw ht hb)

open QuantumGroup in
/-- **`U_h(𝔰𝔩₂)` is a coboundary QUE-algebra with the unitarization of its R-matrix, not with the
R-matrix itself**; in particular `R̃ ≠ R`. -/
theorem isCoboundaryQUEAlgebra_uhB_sl2_mul_invSqrt (K : Type) [Field K] [CharZero K]
    [Algebra ℚ K] (C : CartanDatum Unit) (t : K⟦X⟧) (ht : constantCoeff t ≠ 0) :
    IsCoboundaryQUEAlgebra K (UhB.comul K C t) (UhB.counit K C t) (UhB.antipode K C t)
        (UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()] *
          invSqrt K (completedTensorComm K (UhB K C t) (UhB K C t)
            (UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()]) *
              UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()])) ∧
      ¬ IsCoboundaryQUEAlgebra K (UhB.comul K C t) (UhB.counit K C t) (UhB.antipode K C t)
        (UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()]) ∧
      UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()] *
          invSqrt K (completedTensorComm K (UhB K C t) (UhB K C t)
            (UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()]) *
              UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()]) ≠
        UhB.rMatrix K C t (C.isLongestWord_singleton ()).isFiniteType [()] := by
  have h1 := isCoboundaryQUEAlgebra_mul_invSqrt (isQuasitriangularQUEAlgebra_uhB_sl2 K C t ht)
  have h2 := not_isCoboundaryQUEAlgebra_uhB_sl2 K C t ht
  exact ⟨h1, h2, fun e => h2 (e ▸ h1)⟩

end Unitarization

/-! ### The series over the enveloping algebra of an abelian Lie algebra -/

section Abelian

open EnvelopingSeries

variable {K : Type u} [Field K] [Algebra ℚ K] {g : Type u} [LieRing g] [LieAlgebra K g]

/-- **A triangular QUE-algebra.**  Let `𝔤` be an abelian Lie algebra over a field `K` of
characteristic zero and `x`, `y` elements of `𝔤`.  The series `U(𝔤)[[h]]` over the enveloping
algebra, with the constant coproduct `Δ z = z ⊗̂ 1 + 1 ⊗̂ z`, counit `ε z = 0` and antipode
`S z = -z` for `z` in `𝔤`, and `R = exp (h (x ⊗̂ y - y ⊗̂ x))` are a triangular QUE-algebra. -/
theorem isTriangularQUEAlgebra_expWedge (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x y : g) :
    IsTriangularQUEAlgebra K (comul K g) (counit K g) (antipodeHom hg).toLinearMap
      (expWedge K (gen K g x) (gen K g y)) :=
  ⟨⟨isQUEAlgebra hg, isUniversalRMatrix_expWedge hg x y,
    exists_expWedge_eq_one_add_X_smul K _ _⟩, expWedge_mul_comm K _ _⟩

/-- **A coboundary QUE-algebra**: the same pair of `U(𝔤)[[h]]`, for an abelian Lie algebra
`𝔤`, and `R = exp (h (x ⊗̂ y - y ⊗̂ x))`. -/
theorem isCoboundaryQUEAlgebra_expWedge (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x y : g) :
    IsCoboundaryQUEAlgebra K (comul K g) (counit K g) (antipodeHom hg).toLinearMap
      (expWedge K (gen K g x) (gen K g y)) :=
  (isTriangularQUEAlgebra_iff.1 (isTriangularQUEAlgebra_expWedge hg x y)).2

/-- **The triangular pair has `R ≠ 1`.**  When two linear forms `f₁`, `f₂` on the abelian Lie
algebra `𝔤` have `f₁(x) f₂(y) ≠ f₁(y) f₂(x)`, as for linearly independent `x` and `y`, the
element `R = exp (h (x ⊗̂ y - y ⊗̂ x))` of the triangular QUE-algebra `U(𝔤)[[h]]` is not `1`. -/
theorem isTriangularQUEAlgebra_expWedge_ne_one (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x y : g)
    (f₁ f₂ : g →ₗ[K] K) (h : f₁ x * f₂ y - f₁ y * f₂ x ≠ 0) :
    IsTriangularQUEAlgebra K (comul K g) (counit K g) (antipodeHom hg).toLinearMap
        (expWedge K (gen K g x) (gen K g y)) ∧
      expWedge K (gen K g x) (gen K g y) ≠ 1 :=
  ⟨isTriangularQUEAlgebra_expWedge hg x y, expWedge_gen_ne_one hg x y f₁ f₂ h⟩

/-- **A non-example that fails only the third condition on `R`.**  For an abelian Lie algebra
`𝔤` and `x` in `𝔤` at which some linear form does not vanish, the pair of `U(𝔤)[[h]]` and
`R = exp (h (x ⊗̂ 1 - 1 ⊗̂ x))` is not a coboundary QUE-algebra, although `U(𝔤)[[h]]` is a
QUE-algebra, `R Δ(a) = Δᵒᵖ(a) R`, `R₁₂ R₂₁ = 1` and `R ≡ 1` modulo `h`: the elements
`R₁₂ (Δ ⊗̂ id)(R)` and `R₂₃ (id ⊗̂ Δ)(R)` are `exp (h (2 x ⊗̂ 1 ⊗̂ 1 - 1 ⊗̂ 1 ⊗̂ x))` and
`exp (h (x ⊗̂ 1 ⊗̂ 1 - 2 (1 ⊗̂ 1 ⊗̂ x)))`, which differ. -/
theorem not_isCoboundaryQUEAlgebra_expWedge_gen_one (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x : g)
    (f : g →ₗ[K] K) (hf : f x ≠ 0) :
    ¬ IsCoboundaryQUEAlgebra K (comul K g) (counit K g) (antipodeHom hg).toLinearMap
        (expWedge K (gen K g x) 1) ∧
      IsQUEAlgebra K (comul K g) (counit K g) (antipodeHom hg).toLinearMap ∧
      (∀ a, expWedge K (gen K g x) 1 * comul K g a =
        completedTensorComm K _ _ (comul K g a) * expWedge K (gen K g x) 1) ∧
      expWedge K (gen K g x) 1 * completedTensorComm K _ _ (expWedge K (gen K g x) 1) = 1 ∧
      ∃ c, expWedge K (gen K g x) 1 = 1 + (X : K⟦X⟧) • c :=
  ⟨fun h => completedTensorLift_character_expWedge_gen_one_ne hg x f hf
      (completedTensorLift_mul_of_assoc_eq K _ _ _ _ _ h.mul_comul_fst),
    isQUEAlgebra hg, mul_comul_eq hg _, expWedge_mul_comm K _ _,
    exists_expWedge_eq_one_add_X_smul K _ _⟩

/-- **Triangular and coboundary QUE-algebras with `R ≠ 1` exist**, and so do pairs that fail
only the third condition of a coboundary QUE-algebra: over every field `K` of characteristic
zero there are an abelian Lie algebra `𝔤` and `x`, `y` in `𝔤`, the plane `K × K` with its
standard basis, for which `U(𝔤)[[h]]` with `R = exp (h (x ⊗̂ y - y ⊗̂ x)) ≠ 1` is a triangular
and a coboundary QUE-algebra, while `U(𝔤)[[h]]` with `exp (h (x ⊗̂ 1 - 1 ⊗̂ x))` is not a
coboundary QUE-algebra. -/
theorem exists_isTriangularQUEAlgebra_ne_one (K : Type u) [Field K] [Algebra ℚ K] :
    ∃ (g : Type u) (_ : LieRing g) (_ : LieAlgebra K g) (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x y : g),
      IsTriangularQUEAlgebra K (comul K g) (counit K g) (antipodeHom hg).toLinearMap
          (expWedge K (gen K g x) (gen K g y)) ∧
        IsCoboundaryQUEAlgebra K (comul K g) (counit K g) (antipodeHom hg).toLinearMap
          (expWedge K (gen K g x) (gen K g y)) ∧
        expWedge K (gen K g x) (gen K g y) ≠ 1 ∧
        ¬ IsCoboundaryQUEAlgebra K (comul K g) (counit K g) (antipodeHom hg).toLinearMap
          (expWedge K (gen K g x) 1) := by
  obtain ⟨g, i1, i2, hg, x, y, f₁, f₂, h11, h12, h21, h22⟩ := exists_abelian_dual_pair K
  have ht := isTriangularQUEAlgebra_expWedge (K := K) hg x y
  refine ⟨g, i1, i2, hg, x, y, ht, (isTriangularQUEAlgebra_iff.1 ht).2,
    expWedge_gen_ne_one hg x y f₁ f₂ ?_,
    (not_isCoboundaryQUEAlgebra_expWedge_gen_one hg x f₁ ?_).1⟩
  · rw [h11, h12, h21, h22, mul_one, zero_mul, sub_zero]
    exact one_ne_zero
  · rw [h11]
    exact one_ne_zero

end Abelian

/-! ### A cocommutative topological Hopf algebra that is not a QUE-algebra -/

section Quad

attribute [local instance] QuadFun.isAdicComplete

variable (k : Type u) [Field k]

/-- For the functions on the group `ℤ/2 × ℤ/2` with values in `k⟦X⟧`, whose coproduct is
cocommutative, `1` is a universal R-matrix. -/
theorem isUniversalRMatrix_one_quadFun : IsUniversalRMatrix k (QuadFun.comul k) 1 :=
  isUniversalRMatrix_one_of_comm k (QuadFun.completedTensorComm_comul (k := k))

/-- The functions on the group `ℤ/2 × ℤ/2`, with `R = 1`, are not a quasitriangular
QUE-algebra when `2 ≠ 0` in `k`: the algebra is not a QUE-algebra. -/
theorem not_isQuasitriangularQUEAlgebra_quadFun (h2 : (2 : k) ≠ 0) :
    ¬ IsQuasitriangularQUEAlgebra k (QuadFun.comul k)
      (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0) LinearMap.id 1 :=
  fun h => QuadFun.not_isQUEAlgebra k h2 h.isQUEAlgebra

/-- The functions on the group `ℤ/2 × ℤ/2`, with `R = 1`, are not a triangular QUE-algebra
when `2 ≠ 0` in `k`. -/
theorem not_isTriangularQUEAlgebra_quadFun (h2 : (2 : k) ≠ 0) :
    ¬ IsTriangularQUEAlgebra k (QuadFun.comul k)
      (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0) LinearMap.id 1 :=
  fun h => not_isQuasitriangularQUEAlgebra_quadFun k h2 h.isQuasitriangularQUEAlgebra

/-- The functions on the group `ℤ/2 × ℤ/2`, with `R = 1`, are not a coboundary QUE-algebra
when `2 ≠ 0` in `k`. -/
theorem not_isCoboundaryQUEAlgebra_quadFun (h2 : (2 : k) ≠ 0) :
    ¬ IsCoboundaryQUEAlgebra k (QuadFun.comul k)
      (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0) LinearMap.id 1 :=
  fun h => QuadFun.not_isQUEAlgebra k h2 h.isQUEAlgebra

end Quad

end Hadic.QUEAlgebraPairSanity
