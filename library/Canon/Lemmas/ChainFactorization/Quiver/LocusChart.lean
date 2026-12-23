/-
The chart from the quantised locus to the open locus of the moment map.
-/
import Canon.QuantumGroup.QuantumQuiver.FramedLocus
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusLift
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.NaturalAction
import Canon.Lemmas.ChainFactorization.GlModuleAlgebraTransport
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The chart of `M_fr(Q, d)°`

At a loop `(A, D) ↦ (X, Y) = (D⁻¹, D (A⁻¹ - 1))` carries `GL_N × GL_N` to the open subset
`det X ≠ 0` of the locus where `1 + X Y` and `1 + Y X` are invertible, equivariantly for the change
of basis.  With the identity at the other arrows this gives an injective equivariant homomorphism
from `O(M_fr(Q, d)°)` to `FramedCoordinateRing`.

## Main results

* `QuantumGroup.QuiverFrobenius.exists_locusChart`: the homomorphism.
-/

noncomputable section

universe u v

namespace QuantumGroup.QuiverFrobenius

open SourceTargetQuiver Matrix

section Pair

variable {I : Type*} {d : I → ℕ} {B : Type*} [CommRing B]

/-- The coordinate `X = D⁻¹` of the chart at a loop. -/
def chartFst {r c : I} (h : r = c) (D : Matrix (Fin (d c)) (Fin (d r)) B) :
    Matrix (Fin (d r)) (Fin (d c)) B := by
  subst h
  exact D⁻¹

/-- The coordinate `Y = D (A⁻¹ - 1)` of the chart at a loop. -/
def chartSnd {r c : I} (h : r = c) (A : Matrix (Fin (d r)) (Fin (d c)) B)
    (D : Matrix (Fin (d c)) (Fin (d r)) B) : Matrix (Fin (d c)) (Fin (d r)) B := by
  subst h
  exact D * (A⁻¹ - 1)

/-- The coordinate `A = (1 + X Y)⁻¹` of the inverse of the chart at a loop. -/
def chartInv {r c : I} (h : r = c) (X : Matrix (Fin (d r)) (Fin (d c)) B)
    (Y : Matrix (Fin (d c)) (Fin (d r)) B) : Matrix (Fin (d r)) (Fin (d c)) B := by
  subst h
  exact (1 + X * Y)⁻¹

/-- The coordinate `D = X⁻¹` of the inverse of the chart at a loop. -/
def chartInvSnd {r c : I} (h : r = c) (X : Matrix (Fin (d r)) (Fin (d c)) B) :
    Matrix (Fin (d c)) (Fin (d r)) B := by
  subst h
  exact X⁻¹

/-- At a pair of invertible matrices both factors `1 + X Y` and `1 + Y X` of the chart are
invertible. -/
theorem isUnit_chart {r c : I} (h : r = c) {A : Matrix (Fin (d r)) (Fin (d c)) B}
    {D : Matrix (Fin (d c)) (Fin (d r)) B}
    (hA : IsUnit (A.submatrix id (Fin.cast (congrArg d h))).det)
    (hD : IsUnit (D.submatrix id (Fin.cast (congrArg d h.symm))).det) :
    IsUnit (1 + chartFst h D * chartSnd h A D).det ∧
      IsUnit (1 + chartSnd h A D * chartFst h D).det := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hA hD
  have e₁ : (1 : Matrix _ _ B) + D⁻¹ * (D * (A⁻¹ - 1)) = A⁻¹ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD, Matrix.one_mul, add_sub_cancel]
  have hA' : IsUnit (A⁻¹).det := Matrix.isUnit_nonsing_inv_det _ hA
  have h₁ : IsUnit (1 + D⁻¹ * (D * (A⁻¹ - 1))).det := e₁.symm ▸ hA'
  exact ⟨h₁, by rwa [show chartSnd rfl A D * chartFst rfl D = D * (A⁻¹ - 1) * D⁻¹ from rfl,
    Matrix.det_one_add_mul_comm]⟩

/-- The coordinate `X = D⁻¹` of the chart is invertible. -/
theorem isUnit_det_chartFst {r c : I} (h : r = c) {D : Matrix (Fin (d c)) (Fin (d r)) B}
    (hD : IsUnit (D.submatrix id (Fin.cast (congrArg d h.symm))).det) :
    IsUnit ((chartFst h D).submatrix id (Fin.cast (congrArg d h))).det := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hD ⊢
  exact Matrix.isUnit_nonsing_inv_det _ hD

/-- The chart undoes its inverse where `X` and `1 + X Y` are invertible. -/
theorem chartInv_chart {r c : I} (h : r = c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {Y : Matrix (Fin (d c)) (Fin (d r)) B}
    (hX : IsUnit (X.submatrix id (Fin.cast (congrArg d h))).det) (hXY : IsUnit (1 + X * Y).det) :
    chartFst h (chartInvSnd h X) = X ∧
      chartSnd h (chartInv h X Y) (chartInvSnd h X) = Y := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hX
  refine ⟨Matrix.nonsing_inv_nonsing_inv _ hX, ?_⟩
  show X⁻¹ * ((1 + X * Y)⁻¹⁻¹ - 1) = Y
  rw [Matrix.nonsing_inv_nonsing_inv _ hXY, add_sub_cancel_left, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hX, Matrix.one_mul]

/-- The inverse of the chart gives a pair of invertible matrices. -/
theorem isUnit_chartInv {r c : I} (h : r = c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {Y : Matrix (Fin (d c)) (Fin (d r)) B}
    (hX : IsUnit (X.submatrix id (Fin.cast (congrArg d h))).det) (hXY : IsUnit (1 + X * Y).det) :
    IsUnit ((chartInv h X Y).submatrix id (Fin.cast (congrArg d h))).det ∧
      IsUnit ((chartInvSnd h X).submatrix id (Fin.cast (congrArg d h.symm))).det := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hX ⊢
  exact ⟨Matrix.isUnit_nonsing_inv_det _ hXY, Matrix.isUnit_nonsing_inv_det _ hX⟩

variable {C : Type*} [CommRing C]

/-- A ring homomorphism carries the inverse of an invertible matrix to the inverse of its image. -/
theorem map_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] (f : B →+* C) {M : Matrix n n B}
    (hM : IsUnit M.det) : (M⁻¹).map f = (M.map f)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hM]
  exact Matrix.map_one f (map_zero f) (map_one f)

/-- The chart commutes with ring homomorphisms. -/
theorem map_chart {r c : I} (h : r = c) (f : B →+* C) {A : Matrix (Fin (d r)) (Fin (d c)) B}
    {D : Matrix (Fin (d c)) (Fin (d r)) B}
    (hA : IsUnit (A.submatrix id (Fin.cast (congrArg d h))).det)
    (hD : IsUnit (D.submatrix id (Fin.cast (congrArg d h.symm))).det) :
    (chartFst h D).map f = chartFst h (D.map f) ∧
      (chartSnd h A D).map f = chartSnd h (A.map f) (D.map f) := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hA hD
  refine ⟨map_nonsing_inv f hD, ?_⟩
  show (D * (A⁻¹ - 1)).map f = D.map f * ((A.map f)⁻¹ - 1)
  rw [Matrix.map_mul, Matrix.map_sub _ (map_sub f), map_nonsing_inv f hA,
    Matrix.map_one f (map_zero f) (map_one f)]

end Pair

section Derivation

variable {I : Type*} {d : I → ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]

/-- A derivation applied entrywise satisfies the Leibniz rule for products of matrices. -/
theorem map_derivation_mul {l m n : Type*} [Fintype m] (D : Derivation ℂ B B)
    (M : Matrix l m B) (N : Matrix m n B) : (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

/-- A derivation kills the entries of the identity matrix. -/
theorem map_derivation_one {n : Type*} [DecidableEq n] (D : Derivation ℂ B B) :
    (1 : Matrix n n B).map D = 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- A derivation that differentiates a matrix by a commutator does the same to its inverse. -/
theorem derivation_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] (D : Derivation ℂ B B)
    (S : Matrix n n B) {M : Matrix n n B} (hM : IsUnit M.det) (h : M.map D = S * M - M * S) :
    (M⁻¹).map D = S * M⁻¹ - M⁻¹ * S := by
  have e := congrArg (fun Z => Z.map D) (Matrix.mul_nonsing_inv M hM)
  simp only [map_derivation_mul, map_derivation_one, h] at e
  have e' := congrArg (fun Z => M⁻¹ * Z) e
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.nonsing_inv_mul _ hM, Matrix.one_mul] at e'
  rw [Matrix.mul_assoc (M⁻¹ * S), Matrix.mul_nonsing_inv _ hM, Matrix.mul_one,
    add_eq_zero_iff_eq_neg'] at e'
  rw [e', neg_sub]

/-- A derivation that differentiates `A` and `D` by commutators does the same to the chart. -/
theorem derivation_chart (T : ∀ r : I, Matrix (Fin (d r)) (Fin (d r)) B) (D' : Derivation ℂ B B)
    {r c : I} (h : r = c) {A : Matrix (Fin (d r)) (Fin (d c)) B}
    {D : Matrix (Fin (d c)) (Fin (d r)) B}
    (hA : IsUnit (A.submatrix id (Fin.cast (congrArg d h))).det)
    (hD : IsUnit (D.submatrix id (Fin.cast (congrArg d h.symm))).det)
    (eA : A.map D' = T r * A - A * T c) (eD : D.map D' = T c * D - D * T r) :
    (chartFst h D).map D' = T r * chartFst h D - chartFst h D * T c ∧
      (chartSnd h A D).map D' = T c * chartSnd h A D - chartSnd h A D * T r := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hA hD
  refine ⟨derivation_nonsing_inv D' (T r) hD eD, ?_⟩
  show (D * (A⁻¹ - 1)).map D' = T r * (D * (A⁻¹ - 1)) - D * (A⁻¹ - 1) * T r
  rw [map_derivation_mul, Matrix.map_sub _ (map_sub D'), map_derivation_one, sub_zero,
    derivation_nonsing_inv D' (T r) hA eA, eD]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

end Derivation

section Localization

/-- Homomorphisms out of a localisation that intertwine derivations on the ring intertwine
them. -/
theorem intertwine_localization {P L M : Type*} [CommRing P] [CommRing L] [CommRing M]
    [Algebra ℂ L] [Algebra ℂ M] [Algebra P L] (S : Submonoid P) [IsLocalization S L]
    (f : L →ₐ[ℂ] M) (D : Derivation ℂ L L) (D' : Derivation ℂ M M)
    (h : ∀ p, f (D (algebraMap P L p)) = D' (f (algebraMap P L p))) (z : L) :
    f (D z) = D' (f z) := by
  obtain ⟨⟨p, s⟩, hz⟩ := IsLocalization.surj S z
  have hs : IsUnit (f (algebraMap P L (s : P))) := (IsLocalization.map_units L s).map f
  refine hs.mul_left_cancel ?_
  have e₁ := congrArg (fun x => f (D x)) hz
  have e₂ := congrArg (fun x => D' (f x)) hz
  simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add, h] at e₁ e₂
  linear_combination e₁ - e₂

/-- Localisations at equal elements are isomorphic, the algebra maps being preserved. -/
theorem exists_awayCongr {P : Type*} [CommRing P] [Algebra ℂ P] {f g : P} (h : f = g) :
    ∃ c : Localization.Away f ≃ₐ[ℂ] Localization.Away g,
      ∀ p, c (algebraMap P _ p) = algebraMap P (Localization.Away g) p := by
  subst h
  exact ⟨AlgEquiv.refl, fun _ => rfl⟩

end Localization

section Transport

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}
  {A A' : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']

/-- A `U(𝔤𝔩_d)`-module algebra carried along an isomorphism. -/
def glCongr (σ : GlModuleAlgebra d A) (e : A ≃ₐ[ℂ] A') : GlModuleAlgebra d A' where
  atVertex v := congrModuleAlgebra (σ.atVertex v) e
  commute v w hvw h h' := LinearMap.ext fun a => by
    obtain ⟨a, rfl⟩ := e.surjective a
    simp only [Module.End.mul_apply, congrModuleAlgebra_apply]
    exact congrArg e (DFunLike.congr_fun (σ.commute v w hvw h h').eq a)

/-- A natural action stays natural when it is carried along an isomorphism of coordinates. -/
theorem isNaturalAction_glCongr {G : Q.MatrixFamily d A} {G' : Q.MatrixFamily d A'}
    {σ : GlModuleAlgebra d A} (hσ : IsNaturalAction G σ) (e : A ≃ₐ[ℂ] A')
    (hG : ∀ x i j, e (G x i j) = G' x i j) : IsNaturalAction G' (glCongr σ e) := by
  constructor <;> intros <;>
    simp only [← hG, glCongr, congrModuleAlgebra_apply, hσ.act_h, hσ.act_e, hσ.act_f, map_smul,
      map_sub, apply_dite e, map_zero]

end Transport

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The coordinates of a family of matrices at the entry variables. -/
def familyEval {B : Type*} [CommRing B] [Algebra ℂ B] (G : Q.MatrixFamily d B) :
    MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] B :=
  MvPolynomial.aeval fun e => G e.1 e.2.1 e.2.2

/-- The evaluation at a family takes a variable to the corresponding entry. -/
theorem familyEval_X {B : Type*} [CommRing B] [Algebra ℂ B] (G : Q.MatrixFamily d B)
    (a : Q.Entry d) : familyEval G (MvPolynomial.X a) = G a.1 a.2.1 a.2.2 :=
  MvPolynomial.aeval_X _ a

/-- The evaluation at a family takes the coordinate matrix of an arrow to that of the family. -/
theorem familyEval_coord {B : Type*} [CommRing B] [Algebra ℂ B] (G : Q.MatrixFamily d B)
    (x : Q.I₁ ⊕ Q.I₁) : (coordMatrix x).map (familyEval G) = G x :=
  Matrix.ext fun _ _ => MvPolynomial.aeval_X _ _

/-- The values of `locusDeterminant` are the products of the determinants of the factors. -/
theorem familyEval_locusDeterminant [Fintype Q.I₁] {B : Type*} [CommRing B] [Algebra ℂ B]
    (G : Q.MatrixFamily d B) :
    familyEval G (locusDeterminant ℂ Q d) = ∏ e,
      let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
      let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
      (1 + X * D).det * (1 + D * X).det := by
  unfold locusDeterminant
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  have h := fun x => familyEval_coord G x
  simp only [map_mul, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_add _ (map_add _),
    Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← h (.inl e), ← h (.inr e)]
  rfl

/-- The values of `framedDeterminant` are the products of the determinants of the factors. -/
theorem familyEval_framedDeterminant [DecidableEq Q.I₀] [Fintype Q.I₁] {B : Type*} [CommRing B]
    [Algebra ℂ B] (G : Q.MatrixFamily d B) :
    familyEval G (framedDeterminant ℂ Q d) =
      ∏ e, (sourceFactor (1 : ℂ) G e).det * (targetFactor (1 : ℂ) G e).det := by
  unfold framedDeterminant
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_mul, AlgHom.map_det, AlgHom.mapMatrix_apply, map_sourceFactor, map_targetFactor]
  have hG : (fun x => ((coordMatrix x).map (familyEval G))) = G :=
    funext fun x => familyEval_coord G x
  exact congrArg
    (fun G' => (sourceFactor (1 : ℂ) G' e).det * (targetFactor (1 : ℂ) G' e).det) hG

variable [DecidableEq Q.I₀] [Fintype Q.I₁]

/-- The family of the chart: `(D⁻¹, D (A⁻¹ - 1))` at a loop, the coordinates elsewhere. -/
def chartFamily {B : Type*} [CommRing B] (G : Q.MatrixFamily d B) : Q.MatrixFamily d B
  | .inl e => if h : Q.s e = Q.t e then chartFst h (G (.inr e)) else G (.inl e)
  | .inr e => if h : Q.s e = Q.t e then chartSnd h (G (.inl e)) (G (.inr e)) else G (.inr e)

/-- The family of the inverse of the chart. -/
def chartInvFamily {B : Type*} [CommRing B] (G : Q.MatrixFamily d B) : Q.MatrixFamily d B
  | .inl e => if h : Q.s e = Q.t e then chartInv h (G (.inl e)) (G (.inr e)) else G (.inl e)
  | .inr e => if h : Q.s e = Q.t e then chartInvSnd h (G (.inl e)) else G (.inr e)

/-- The determinants of the factors at the coordinate functions are units. -/
theorem isUnit_det_factor_gen (e : Q.I₁) :
    IsUnit (sourceFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e).det ∧
      IsUnit (targetFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e).det := by
  let f : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] FramedCoordinateRing ℂ Q d :=
    familyEval (FramedCoordinateRing.gen ℂ Q d)
  have hf : f = (toFramed (Q := Q) (d := d) : _ →ₐ[ℂ] _) :=
    MvPolynomial.algHom_ext fun a => MvPolynomial.aeval_X _ a
  have h : IsUnit (f (framedDeterminant ℂ Q d)) := by
    rw [hf]
    exact IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (framedDeterminant ℂ Q d)) _
  rw [familyEval_framedDeterminant, IsUnit.prod_univ_iff] at h
  exact IsUnit.mul_iff.1 (h e)

/-- The chart carries `locusDeterminant` to a unit. -/
theorem isUnit_familyEval_chart :
    IsUnit (familyEval (chartFamily (FramedCoordinateRing.gen ℂ Q d))
      (locusDeterminant ℂ Q d)) := by
  rw [familyEval_locusDeterminant, IsUnit.prod_univ_iff]
  intro e
  obtain ⟨hs, ht⟩ := isUnit_det_factor_gen (Q := Q) (d := d) e
  rw [IsUnit.mul_iff]
  by_cases h : Q.s e = Q.t e
  · rw [sourceFactor, dif_pos h] at hs
    rw [targetFactor, dif_pos h] at ht
    simpa [chartFamily, h] using isUnit_chart h hs ht
  · rw [sourceFactor, dif_neg h] at hs
    rw [targetFactor, dif_neg h] at ht
    simp only [one_smul] at hs ht
    simpa [chartFamily, h] using And.intro hs ht

/-- The homomorphism `O(M_fr(Q, d)°) → FramedCoordinateRing` of the chart. -/
def locusChartAway :
    Localization.Away (locusDeterminant ℂ Q d) →ₐ[ℂ] FramedCoordinateRing ℂ Q d :=
  IsLocalization.Away.liftAlgHom (locusDeterminant ℂ Q d)
    (f := familyEval (chartFamily (FramedCoordinateRing.gen ℂ Q d))) isUnit_familyEval_chart

/-- The values of the chart on the polynomial ring. -/
theorem locusChartAway_algebraMap (p : MvPolynomial (Q.Entry d) ℂ) :
    locusChartAway (algebraMap _ _ p) =
      familyEval (chartFamily (FramedCoordinateRing.gen ℂ Q d)) p :=
  IsLocalization.Away.lift_eq _ isUnit_familyEval_chart p

/-- The chart, on `FramedLocusRing`. -/
def locusChart : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d :=
  locusChartAway

/-- The chart is injective on the polynomial ring. -/
theorem familyEval_chart_injective :
    Function.Injective (familyEval (chartFamily (FramedCoordinateRing.gen ℂ Q d))) := by
  let P := MvPolynomial (Q.Entry d) ℂ
  let K := FractionRing P
  let ι : P →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ P K
  let Kc : Q.MatrixFamily d K := fun x => (coordMatrix x).map ι
  have hι : Function.Injective ι := IsFractionRing.injective P K
  have hKc : familyEval Kc = ι := MvPolynomial.algHom_ext fun a => MvPolynomial.aeval_X _ a
  have hdet : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) P) (φ : P →ₐ[ℂ] ℂ),
      (M.map φ).det ≠ 0 → IsUnit (M.map ι).det := fun M φ h => by
    rw [show (M.map ι).det = ι M.det from (AlgHom.map_det ι M).symm]
    refine isUnit_iff_ne_zero.2 ((map_ne_zero_iff ι hι).2 fun h0 => h ?_)
    rw [show (M.map φ).det = φ M.det from (AlgHom.map_det φ M).symm, h0, map_zero]
  have hzero : ∀ {r c : ℕ} (X : Matrix (Fin r) (Fin c) P) (Y : Matrix (Fin c) (Fin r) P),
      X.map (familyEval (0 : Q.MatrixFamily d ℂ)) = 0 →
      IsUnit (1 + X.map ι * Y.map ι).det := fun X Y hX => by
    have e : (1 + X * Y).map ι = 1 + X.map ι * Y.map ι := by
      rw [Matrix.map_add _ (map_add ι), Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)]
    rw [← e]
    refine hdet _ (familyEval (0 : Q.MatrixFamily d ℂ)) ?_
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hX]
    simp
  let one : Q.MatrixFamily d ℂ := fun _ => Matrix.of fun i j => if (i : ℕ) = j then 1 else 0
  have hX : ∀ (e : Q.I₁) (h : Q.s e = Q.t e),
      IsUnit ((Kc (.inl e)).submatrix id (Fin.cast (congrArg d h))).det := fun e h => by
    let M : Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) P := Matrix.of fun i j =>
      coordMatrix (.inl e) i (Fin.cast (congrArg d h) j)
    have e1 : M.map (familyEval one) = 1 := Matrix.ext fun i j => by
      refine (MvPolynomial.aeval_X _ _).trans ?_
      change (if (i : ℕ) = (Fin.cast (congrArg d h) j : ℕ) then (1 : ℂ) else 0) = _
      simp [Matrix.one_apply, Fin.ext_iff]
    refine hdet M (familyEval one) ?_
    rw [e1, Matrix.det_one]
    exact one_ne_zero
  have hXY : ∀ e,
      let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) K := Kc (.inl e)
      let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) K := Kc (.inr e)
      IsUnit (1 + X * Y).det := fun e =>
    hzero (r := d (Q.s e)) (c := d (Q.t e)) (coordMatrix (.inl e)) (coordMatrix (.inr e))
      (familyEval_coord 0 (.inl e))
  have hu : IsUnit (familyEval (chartInvFamily Kc) (framedDeterminant ℂ Q d)) := by
    rw [familyEval_framedDeterminant, IsUnit.prod_univ_iff]
    intro e
    rw [IsUnit.mul_iff]
    by_cases h : Q.s e = Q.t e
    · rw [sourceFactor, dif_pos h, targetFactor, dif_pos h]
      simpa [chartInvFamily, h] using isUnit_chartInv h (hX e h) (hXY e)
    · rw [sourceFactor, dif_neg h, targetFactor, dif_neg h]
      simp only [chartInvFamily, dif_neg h, one_smul]
      exact ⟨hXY e, hzero (r := d (Q.t e)) (c := d (Q.s e)) (coordMatrix (.inr e))
        (coordMatrix (.inl e)) (familyEval_coord 0 (.inr e))⟩
  let ψ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] K :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (framedDeterminant ℂ Q d))
      (framedDeterminant ℂ Q d) (f := familyEval (chartInvFamily Kc)) hu
  have hψ : ∀ x, (FramedCoordinateRing.gen ℂ Q d x).map ψ = chartInvFamily Kc x := fun x =>
    Matrix.ext fun i j =>
      (IsLocalization.Away.lift_eq (S := Localization.Away (framedDeterminant ℂ Q d)) _ hu
        _).trans (MvPolynomial.aeval_X _ _)
  have hcomp : ψ.comp (familyEval (chartFamily (FramedCoordinateRing.gen ℂ Q d))) = ι := by
    rw [← hKc]
    refine MvPolynomial.algHom_ext fun a => ?_
    rw [AlgHom.comp_apply, familyEval, familyEval, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    refine congrFun (congrFun (?_ : (chartFamily (FramedCoordinateRing.gen ℂ Q d) a.1).map ψ =
      Kc a.1) a.2.1) a.2.2
    rcases a.1 with e | e <;> by_cases h : Q.s e = Q.t e
    · obtain ⟨hs, ht⟩ := isUnit_det_factor_gen (Q := Q) (d := d) e
      rw [sourceFactor, dif_pos h] at hs
      rw [targetFactor, dif_pos h] at ht
      simp only [chartFamily, dif_pos h]
      erw [(map_chart h ψ.toRingHom hs ht).1]
      change chartFst h ((FramedCoordinateRing.gen ℂ Q d (.inr e)).map ψ) = _
      rw [hψ]
      simpa [chartInvFamily, h] using (chartInv_chart h (hX e h) (hXY e)).1
    · simp only [chartFamily, dif_neg h]
      rw [hψ]
      simp [chartInvFamily, h]
      rfl
    · obtain ⟨hs, ht⟩ := isUnit_det_factor_gen (Q := Q) (d := d) e
      rw [sourceFactor, dif_pos h] at hs
      rw [targetFactor, dif_pos h] at ht
      simp only [chartFamily, dif_pos h]
      erw [(map_chart h ψ.toRingHom hs ht).2]
      change chartSnd h ((FramedCoordinateRing.gen ℂ Q d (.inl e)).map ψ)
        ((FramedCoordinateRing.gen ℂ Q d (.inr e)).map ψ) = _
      rw [hψ, hψ]
      simpa [chartInvFamily, h] using (chartInv_chart h (hX e h) (hXY e)).2
    · simp only [chartFamily, dif_neg h]
      rw [hψ]
      simp [chartInvFamily, h]
      rfl
  intro a b e
  refine hι ?_
  rw [← DFunLike.congr_fun hcomp a, ← DFunLike.congr_fun hcomp b]
  exact congrArg ψ e

/-- **The chart is injective.** -/
theorem locusChart_injective : Function.Injective (locusChart (Q := Q) (d := d)) := by
  refine (IsLocalization.lift_injective_iff (S := Localization.Away (locusDeterminant ℂ Q d))
    _).2 fun x y => ⟨fun e => ?_, fun e => by rw [familyEval_chart_injective e]⟩
  have h := congrArg locusChartAway e
  rwa [locusChartAway_algebraMap, locusChartAway_algebraMap] at h

/-- The natural derivations of `O(M_fr(Q, d)°)`. -/
def locusDerivation (w : Q.I₀) :
    (ReductiveDatum.gl (d w)).lieAlgebra ℂ →ₗ⁅ℂ⁆
      Derivation ℂ (Localization.Away (locusDeterminant ℂ Q d))
        (Localization.Away (locusDeterminant ℂ Q d)) :=
  (localizedDerivationHom (Submonoid.powers (locusDeterminant ℂ Q d))).comp (naturalDerivation w)

/-- The natural module algebra on `O(M_fr(Q, d)°)`. -/
def locusAction : GlModuleAlgebra d (FramedLocusRing ℂ Q d) where
  atVertex w := derivationModuleAlgebra (A := Localization.Away (locusDeterminant ℂ Q d)) _
    (locusDerivation w)
  commute _ _ h := commute_derivationAct (A := Localization.Away (locusDeterminant ℂ Q d)) _ _
    fun x y => (LieHom.map_lie (localizedDerivationHom
      (Submonoid.powers (locusDeterminant ℂ Q d))) _ _).symm.trans
        ((congrArg _ (lie_naturalDerivation h x y)).trans (map_zero _))

/-- The map from the polynomial ring to `O(M_fr(Q, d)°)`. -/
def toLocus : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] FramedLocusRing ℂ Q d :=
  IsScalarTower.toAlgHom ℂ (MvPolynomial (Q.Entry d) ℂ)
    (Localization.Away (locusDeterminant ℂ Q d))

omit [DecidableEq Q.I₀] in
/-- The coordinate functions of the locus are those of the polynomial ring. -/
theorem toLocus_gen (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    toLocus (QuiverCoordinateRing.gen ℂ Q d x i j) = FramedLocusRing.gen ℂ Q d x i j :=
  rfl

/-- The action on the locus extends that on the polynomial ring. -/
theorem locusAction_toLocus (w : Q.I₀) (h : (ReductiveDatum.gl (d w)).envelopingAlgebra ℂ)
    (z : QuiverCoordinateRing ℂ Q d) :
    (locusAction.atVertex w).act h (toLocus z) = toLocus ((naturalAction.atVertex w).act h z) := by
  induction h using envelopingAlgebra_induction (ReductiveDatum.gl (d w)) generalizing z with
  | hr r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (map_smul toLocus r z).symm
  | hι y =>
    exact (derivationAct_ι (A := Localization.Away (locusDeterminant ℂ Q d)) _ _ _ _).trans
      ((localizedDerivation_algebraMap (Submonoid.powers (locusDeterminant ℂ Q d))
        (naturalDerivation w y) (z : MvPolynomial (Q.Entry d) ℂ)).trans
          (congrArg toLocus (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _
            (naturalDerivation w) y z).symm))
  | hmul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha]
  | hadd a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

/-- The action on the locus is natural. -/
theorem isNaturalAction_locusAction :
    IsNaturalAction (FramedLocusRing.gen ℂ Q d) (locusAction (Q := Q) (d := d)) := by
  obtain ⟨hh, he, hf⟩ := isNaturalAction_naturalAction (Q := Q) (d := d)
  refine ⟨fun w x i j μ => ?_, fun w x i j p => ?_, fun w x i j p => ?_⟩
  · rw [← toLocus_gen, locusAction_toLocus, hh, map_smul]
  · rw [← toLocus_gen, locusAction_toLocus, he, map_sub]
    congr 1 <;> split_ifs <;> simp [toLocus_gen]
  · rw [← toLocus_gen, locusAction_toLocus, hf, map_sub]
    congr 1 <;> split_ifs <;> simp [toLocus_gen]

/-- The chart intertwines the derivations of a family of matrices at the vertices. -/
theorem familyEval_chart_derivation (M : ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (p : MvPolynomial (Q.Entry d) ℂ) :
    familyEval (chartFamily (FramedCoordinateRing.gen ℂ Q d)) (familyDerivation M p) =
      localizedDerivation (L := Localization.Away (framedDeterminant ℂ Q d))
        (Submonoid.powers (framedDeterminant ℂ Q d)) (familyDerivation M)
        (familyEval (chartFamily (FramedCoordinateRing.gen ℂ Q d)) p) := by
  let L := Localization.Away (framedDeterminant ℂ Q d)
  let D' : Derivation ℂ L L :=
    localizedDerivation (Submonoid.powers (framedDeterminant ℂ Q d)) (familyDerivation M)
  let T : ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) L := fun r =>
    (M r)ᵀ.map (algebraMap ℂ L)
  let G : Q.MatrixFamily d L := FramedCoordinateRing.gen ℂ Q d
  have hbr : ∀ (H : Q.MatrixFamily d L) (x : Q.I₁ ⊕ Q.I₁),
      ((coordMatrix x).map (familyDerivation M)).map (familyEval H) =
        T (Q.doubledSource x) * H x - H x * T (Q.doubledTarget x) := fun H x => by
    have hC : ∀ {n : Type} (S : Matrix n n ℂ),
        (constMatrix (Q.Entry d) S).map (familyEval H) = S.map (algebraMap ℂ L) := fun S =>
      Matrix.ext fun i j => MvPolynomial.aeval_C _ _
    rw [map_familyDerivation, bracketWith, Matrix.map_sub _ (map_sub _), Matrix.map_mul,
      Matrix.map_mul, hC, hC, familyEval_coord]
  have hG : ∀ x, (G x).map D' = T (Q.doubledSource x) * G x - G x * T (Q.doubledTarget x) :=
    fun x => by
    rw [← hbr G x]
    refine Matrix.ext fun i j => ?_
    have e : (familyEval G : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] L) =
        IsScalarTower.toAlgHom ℂ (MvPolynomial (Q.Entry d) ℂ) L :=
      MvPolynomial.algHom_ext fun a => MvPolynomial.aeval_X _ a
    simp only [Matrix.map_apply, e]
    exact localizedDerivation_algebraMap _ _ _
  have key : ∀ x, ((coordMatrix x).map (familyDerivation M)).map (familyEval (chartFamily G)) =
      (chartFamily G x).map D' := fun x => by
    rw [hbr]
    rcases x with e | e <;> by_cases h : Q.s e = Q.t e
    · obtain ⟨hs, ht⟩ := isUnit_det_factor_gen (Q := Q) (d := d) e
      rw [sourceFactor, dif_pos h] at hs
      rw [targetFactor, dif_pos h] at ht
      simp only [chartFamily, dif_pos h]
      exact ((derivation_chart T D' h hs ht (hG (.inl e)) (hG (.inr e))).1).symm
    · simp only [chartFamily, dif_neg h]
      exact (hG _).symm
    · obtain ⟨hs, ht⟩ := isUnit_det_factor_gen (Q := Q) (d := d) e
      rw [sourceFactor, dif_pos h] at hs
      rw [targetFactor, dif_pos h] at ht
      simp only [chartFamily, dif_pos h]
      exact ((derivation_chart T D' h hs ht (hG (.inl e)) (hG (.inr e))).2).symm
    · simp only [chartFamily, dif_neg h]
      exact (hG _).symm
  show familyEval (chartFamily G) (familyDerivation M p) = D' (familyEval (chartFamily G) p)
  induction p using MvPolynomial.induction_on with
  | C a => simp [familyEval]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    have hv : familyEval (chartFamily G) (familyDerivation M (MvPolynomial.X v)) =
        D' (familyEval (chartFamily G) (MvPolynomial.X v)) := by
      refine (congrFun (congrFun (key v.1) v.2.1) v.2.2).trans ?_
      exact congrArg D' (familyEval_X (chartFamily G) v).symm
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ha, hv]

/-- The chart intertwines the natural derivations. -/
theorem locusChartAway_derivation (w : Q.I₀) (y : (ReductiveDatum.gl (d w)).lieAlgebra ℂ)
    (z : Localization.Away (locusDeterminant ℂ Q d)) :
    (locusChartAway (locusDerivation w y z) : Localization.Away (framedDeterminant ℂ Q d)) =
      framedDerivation w y (locusChartAway z) := by
  refine intertwine_localization (Submonoid.powers (locusDeterminant ℂ Q d))
    (M := Localization.Away (framedDeterminant ℂ Q d))
    (locusChartAway (Q := Q) (d := d)) (locusDerivation w y) (framedDerivation w y) (fun p => ?_) z
  refine (congrArg locusChartAway (localizedDerivation_algebraMap _ _ p)).trans ?_
  refine (locusChartAway_algebraMap _).trans ((familyEval_chart_derivation _ p).trans ?_)
  exact congrArg (framedDerivation w y) (locusChartAway_algebraMap p).symm

/-- The chart is equivariant. -/
theorem locusChart_equivariant (w : Q.I₀) (h : (ReductiveDatum.gl (d w)).envelopingAlgebra ℂ)
    (z : FramedLocusRing ℂ Q d) :
    locusChart ((locusAction.atVertex w).act h z) =
      (framedAction.atVertex w).act h (locusChart z) := by
  induction h using envelopingAlgebra_induction (ReductiveDatum.gl (d w)) generalizing z with
  | hr r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact map_smul locusChart r z
  | hι y =>
    exact (congrArg locusChart
        (derivationAct_ι (A := Localization.Away (locusDeterminant ℂ Q d)) _ (locusDerivation w) y
          z)).trans
      ((locusChartAway_derivation w y z).trans
        (derivationAct_ι (A := Localization.Away (framedDeterminant ℂ Q d)) _ (framedDerivation w) y
          (locusChartAway z)).symm)
  | hmul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | hadd a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

/-- The chart sends the determinant of the matrix `X` of a loop to a unit, that of `D⁻¹`. -/
theorem isUnit_locusChart_det (e : Q.I₁) (h : Q.s e = Q.t e) :
    IsUnit (locusChart (((FramedLocusRing.gen ℂ Q d (.inl e)).submatrix id
      (Fin.cast (congrArg d h))).det)) := by
  obtain ⟨-, hD⟩ := isUnit_det_factor_gen (Q := Q) (d := d) e
  rw [targetFactor, dif_pos h] at hD
  have hg : (FramedLocusRing.gen ℂ Q d (.inl e)).map (locusChart (Q := Q) (d := d)) =
      chartFamily (FramedCoordinateRing.gen ℂ Q d) (.inl e) :=
    Matrix.ext fun i j =>
      (locusChartAway_algebraMap (MvPolynomial.X ⟨.inl e, (i, j)⟩)).trans (familyEval_X _ _)
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (FramedLocusRing ℂ Q d) :=
    FramedLocusRing.gen ℂ Q d (.inl e)
  have hX : X.map (locusChart (Q := Q) (d := d)) =
      chartFst h (FramedCoordinateRing.gen ℂ Q d (.inr e)) :=
    hg.trans (dif_pos h)
  have key := isUnit_det_chartFst h hD
  rw [← hX] at key
  exact ((AlgHom.map_det locusChart (X.submatrix id (Fin.cast (congrArg d h)))).symm ▸ key :)

/-- **The chart**: an injective equivariant homomorphism `O(M_fr(Q, d)°) → FramedCoordinateRing`. -/
theorem exists_locusChart :
    ∃ (σ : GlModuleAlgebra d (FramedLocusRing ℂ Q d))
      (χ : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d),
      IsNaturalAction (FramedLocusRing.gen ℂ Q d) σ ∧ Function.Injective χ ∧
        (∀ w h z, χ ((σ.atVertex w).act h z) = (framedAction.atVertex w).act h (χ z)) ∧
        ∀ e (h : Q.s e = Q.t e), IsUnit (χ (((FramedLocusRing.gen ℂ Q d (.inl e)).submatrix id
          (Fin.cast (congrArg d h))).det)) :=
  ⟨locusAction, locusChart, isNaturalAction_locusAction, locusChart_injective,
    locusChart_equivariant, isUnit_locusChart_det⟩

end QuantumGroup.QuiverFrobenius

end
