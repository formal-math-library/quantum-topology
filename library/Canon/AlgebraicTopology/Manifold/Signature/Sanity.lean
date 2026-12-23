import Canon.AlgebraicTopology.Manifold.Signature
import Canon.Lemmas.ComplementaryLemmas.FibreSignature.Doubling
import Canon.Lemmas.ComplementaryLemmas.FibreSignature.EmptyFibre
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped Matrix

namespace LinearMap.BilinForm

/-- The inverse of `e8Matrix` (it has integer entries). -/
def e8MatrixInv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -3, 4, -5, 6, -4, 2, -3; -3, 6, -8, 10, -12, 8, -4, 6; 4, -8, 12, -15, 18, -12, 6, -9;
    -5, 10, -15, 20, -24, 16, -8, 12; 6, -12, 18, -24, 30, -20, 10, -15;
    -4, 8, -12, 16, -20, 14, -7, 10; 2, -4, 6, -8, 10, -7, 4, -5; -3, 6, -9, 12, -15, 10, -5, 8]

private lemma e8MatrixInv_mul : e8MatrixInv * e8Matrix = 1 := by decide

private lemma e8Matrix_mul_inv : e8Matrix * e8MatrixInv = 1 := by decide

private lemma e8_apply (x y : Fin 8 → ℤ) : e8 x y =
    2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6
      + x 7 * y 7) + (x 0 * y 1 + x 1 * y 0 + x 1 * y 2 + x 2 * y 1 + x 2 * y 3 + x 3 * y 2
      + x 3 * y 4 + x 4 * y 3 + x 4 * y 5 + x 5 * y 4 + x 5 * y 6 + x 6 * y 5 + x 4 * y 7
      + x 7 * y 4) := by
  simp [e8, e8Matrix, Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  ring

/-- The `E₈` form is a positive definite (so of signature `8 = rank`), even, unimodular
symmetric form on `ℤ⁸`. -/
theorem e8_isPosDefEvenUnimodular : e8.IsPosDefEvenUnimodular where
  finite := inferInstance
  free := inferInstance
  isSymm := ⟨fun x y => by rw [RingHom.id_apply, e8_apply, e8_apply]; ring⟩
  posDef := by
    intro x hx
    by_contra hlt
    have hle : e8 x x ≤ 0 := not_lt.mp hlt
    have key : 840 * e8 x x = 420 * (2 * x 0 + x 1) ^ 2 + 140 * (3 * x 1 + 2 * x 2) ^ 2
        + 70 * (4 * x 2 + 3 * x 3) ^ 2 + 42 * (5 * x 3 + 4 * x 4) ^ 2
        + 28 * (6 * x 4 + 5 * x 5 + 5 * x 7) ^ 2 + 20 * (7 * x 5 + 6 * x 6 - 5 * x 7) ^ 2
        + 15 * (8 * x 6 + 5 * x 7) ^ 2 + 105 * x 7 ^ 2 := by
      rw [e8_apply]; ring
    have s0 := sq_nonneg (2 * x 0 + x 1)
    have s1 := sq_nonneg (3 * x 1 + 2 * x 2)
    have s2 := sq_nonneg (4 * x 2 + 3 * x 3)
    have s3 := sq_nonneg (5 * x 3 + 4 * x 4)
    have s4 := sq_nonneg (6 * x 4 + 5 * x 5 + 5 * x 7)
    have s5 := sq_nonneg (7 * x 5 + 6 * x 6 - 5 * x 7)
    have s6 := sq_nonneg (8 * x 6 + 5 * x 7)
    have s7 := sq_nonneg (x 7)
    have t0 : 2 * x 0 + x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t1 : 3 * x 1 + 2 * x 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t2 : 4 * x 2 + 3 * x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t3 : 5 * x 3 + 4 * x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t4 : 6 * x 4 + 5 * x 5 + 5 * x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t5 : 7 * x 5 + 6 * x 6 - 5 * x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t6 : 8 * x 6 + 5 * x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t7 : x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have h6 : x 6 = 0 := by omega
    have h5 : x 5 = 0 := by omega
    have h4 : x 4 = 0 := by omega
    have h3 : x 3 = 0 := by omega
    have h2 : x 2 = 0 := by omega
    have h1 : x 1 = 0 := by omega
    have h0 : x 0 = 0 := by omega
    apply hx
    funext i
    fin_cases i <;> assumption
  even := fun x => ⟨x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
    + (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 6 + x 4 * x 7),
    by rw [e8_apply]; ring⟩
  bijective := by
    constructor
    · intro x y hxy
      have h : x ᵥ* e8Matrix = y ᵥ* e8Matrix := by
        funext i
        have := LinearMap.congr_fun hxy (Pi.single i 1)
        rwa [e8, Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply',
          Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, dotProduct_single,
          dotProduct_single, mul_one, mul_one] at this
      have := congrArg (· ᵥ* e8MatrixInv) h
      simpa [Matrix.vecMul_vecMul, e8Matrix_mul_inv, Matrix.vecMul_one] using this
    · intro φ
      refine ⟨(fun j => φ (Pi.single j 1)) ᵥ* e8MatrixInv, (Pi.basisFun ℤ (Fin 8)).ext fun i => ?_⟩
      rw [Pi.basisFun_apply, e8, Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, e8MatrixInv_mul, Matrix.vecMul_one, dotProduct_single, mul_one]

/-- Bourbaki's label of Davis–Kirk's `E₈` vertex `i` (chain `7 … 1` read as
`1, 3, 4, …, 8`, the extra vertex `8` as `2`; all indices shifted down by one). -/
def e8ToBourbaki : Fin 8 → Fin 8 := ![7, 6, 5, 4, 3, 2, 0, 1]

/-- The sign `(-1)ⁱ` of the vertex `i` for the bipartition of the `E₈` tree. -/
def e8Sign : Fin 8 → ℤ := ![1, -1, 1, -1, 1, -1, 1, -1]

/-- Agreement: the `E₈` form is Mathlib's Cartan matrix `CartanMatrix.E₈` after the signed
permutation `eᵢ ↦ (-1)ⁱ e_{π(i)}` of the basis, so the two describe the same lattice. -/
theorem e8Matrix_eq_cartanMatrix : e8Matrix = Matrix.of fun i j =>
    e8Sign i * e8Sign j * CartanMatrix.E₈ (e8ToBourbaki i) (e8ToBourbaki j) := by
  decide

end LinearMap.BilinForm

namespace AlgebraicTopology.FibreSignature

open ComplementaryLemmas Geometry SimplicialComplex AbstractSimplicialComplex

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The opposite of a quadratic form has the opposite signature. -/
private theorem signature_neg {M : Type*} [AddCommGroup M] [Module ℝ M] {Q Q' : QuadraticForm ℝ M}
    (h : ∀ a, Q' a = -Q a) : (sigPos Q' : ℤ) - sigNeg Q' = -(sigPos Q - sigNeg Q) := by
  obtain rfl : Q' = -Q := QuadraticMap.ext h
  rw [sigPos_neg, sigNeg_neg, neg_sub]

/-- The opposite orientation of a complex has the opposite signature. -/
theorem complexSignature_reverse {L : SimplicialComplex ℝ E} [LinearOrder L.vertices] {p : ℕ}
    (o : L.CycleOrientation (p + p)) : complexSignature o.reverse = -complexSignature o := by
  refine signature_neg (M := Published2.SimplicialCohomology.cocycles L.abstractComplex ℝ ℝ p)
    fun a => ?_
  have h : (L.signedSum (p + p) o.reverse.sign).mapRange ((↑) : ℤ → ℝ) Int.cast_zero =
      -(L.signedSum (p + p) o.sign).mapRange ((↑) : ℤ → ℝ) Int.cast_zero := by
    rw [o.signedSum_reverse]
    exact Finsupp.ext fun s => by simp
  rw [h]
  exact map_neg (Published2.SimplicialCup.cup (LinearMap.mul ℝ ℝ) p p a.1 a.1) _

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  {K : SimplicialComplex ℝ E} [LinearOrder K.vertices] {r i : ℕ}
  [LinearOrder (simplexSphereComplex r).vertices]

/-- A number is `σ(f)` as soon as it is the signature of almost all fibres: there is at most one
such number. -/
theorem signature_eq {F : FibreSignature K r i} {c : ℤ} (h : F.IsCommonSignature c) :
    F.signature = c :=
  signature_eq_of_isCommonSignature h

/-- Fibres that are finite sets have as signature the number of their points, with signs. -/
theorem signature_points {F : FibreSignature K r 0} {y : Fin (r + 2) → ℝ} (L : F.OrientedFibre y)
    [Fintype (L.complex.abstractComplex.Simplex 0)] :
    L.signature = ∑ t : L.complex.abstractComplex.Simplex 0,
      ((letI := L.order; L.orientation.sign t : ℤˣ) : ℤ) :=
  signature_eq_sum_sign L

/-- A constant map to a sphere of positive dimension has `σ(f) = 0`: almost all fibres are empty. -/
theorem signature_const {F : FibreSignature K r i} (hr : r ≠ 0)
    {q : (simplexSphereComplex r).space} (h : ∀ x, F.toFun x = q) : F.signature = 0 :=
  signature_eq_zero_of_forall_eq hr h

/-- The identity of the oriented sphere `Σʳ` has `σ = 1`. -/
theorem exists_signature_eq_one (o : (simplexSphereComplex r).CycleOrientation r) :
    ∃ F : FibreSignature (simplexSphereComplex r) r 0, F.toFun = id ∧ F.sphereOrientation = o ∧
      F.signature = 1 := by
  obtain ⟨F, hF, ho, ho'⟩ := exists_fibreSignature_id o o
  exact ⟨F, hF, ho', signature_eq_of_toFun_eq_id (c := 1) (fun x => congrFun hF x) fun s => by
    rw [ho, ho', one_mul]⟩

/-- The identity of the sphere `Σʳ`, from the opposite orientation, has `σ = -1`. -/
theorem exists_signature_eq_neg_one (o : (simplexSphereComplex r).CycleOrientation r) :
    ∃ F : FibreSignature (simplexSphereComplex r) r 0, F.toFun = id ∧ F.sphereOrientation = o ∧
      F.signature = -1 := by
  obtain ⟨F, hF, ho, ho'⟩ := exists_fibreSignature_id o.reverse o
  exact ⟨F, hF, ho', signature_eq_of_toFun_eq_id (c := -1) (fun x => congrFun hF x) fun s => by
    rw [ho, ho', neg_one_mul]
    rfl⟩

/-- The boundary of a triangle has a map to itself with `σ(f) = 2`, which wraps it twice around. -/
theorem exists_signature_eq_two : ∃ (_ : LinearOrder (simplexSphereComplex 1).vertices)
    (F : FibreSignature (simplexSphereComplex 1) 1 0), F.signature = 2 := by
  obtain ⟨o, -⟩ := exists_wellFoundedLT (simplexSphereComplex 1).vertices
  obtain ⟨F, -, -, -, hF⟩ := exists_fibreSignature_doubling
    (((isBasisRealization_simplexSphereComplex 1).cycleOrientationEquiv 1).symm
      ⟨simplexSphere.cycle 1, simplexSphere.isUnit_cycle_apply 1, simplexSphere.d_cycle 1⟩)
  exact ⟨o, F, hF⟩

/-- A segment has no map with fibre signatures: it is not a manifold without boundary. -/
theorem isEmpty_unitSegment [LinearOrder unitSegment.vertices] :
    IsEmpty (FibreSignature unitSegment r i) :=
  ⟨fun F => not_isRationalHomologyManifold_unitSegment _ F.isManifold⟩

omit [LinearOrder (simplexSphereComplex r).vertices] in
/-- The sphere `Σʳ` is not lower-dimensional: what holds at almost all of its points holds at one
of them. -/
theorem not_isLowerDimensional_sphere : ¬ IsLowerDimensional r (simplexSphereComplex r).space :=
  not_isLowerDimensional_space_simplexSphereComplex r

end AlgebraicTopology.FibreSignature
