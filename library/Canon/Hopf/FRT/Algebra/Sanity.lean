/-
Tests for the algebra A(R).
-/
import Canon.Hopf.FRT.Algebra
import Canon.Hopf.FRT.Bialgebra
import Canon.Lemmas.QuantumMatrix.Inverse
import Canon.Lemmas.QuantumMatrix.OqM
import Canon.RingTheory.HopfAlgebra.Quantized.Triangular
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Tests for `FRTBialgebra` and its generators

* The generators satisfy the matrix identity `R T₁ T₂ = T₂ T₁ R`, and the algebra is universal
  with this property; the identity matrix always gives a character.
* For `R = 0` the algebra is free, for `R = 1` it is the polynomial algebra on the generators, and a
  diagonal `R` gives a relation of commutation up to a scalar.
* For the standard matrix of type `A` it is the quantum matrix algebra, generator to generator:
  its four families of relations define it. For `q = 2` two generators in a row do not commute.
* The matrix of generators is multiplicative: `Δ (t i j) = ∑ l, t i l ⊗ t l j`.
* It is the algebra with a spectral parameter `FRTAlgebra`, at a single value of the parameter.
-/

namespace FRTBialgebra.AlgebraSanity

open Bialgebra.FRT Matrix

variable {k : Type} [CommRing k] {ι : Type} [Fintype ι]

/-- The product `X₁ X₂`: in the row `(a, b)` and the column `(c, d)` it has `X a c * X b d`. -/
def tensorFirst {B : Type*} [Mul B] (X : Matrix ι ι B) : Matrix (ι × ι) (ι × ι) B :=
  Matrix.of fun p q => X p.1 q.1 * X p.2 q.2

/-- The product `X₂ X₁`: in the row `(a, b)` and the column `(c, d)` it has `X b d * X a c`. -/
def tensorSecond {B : Type*} [Mul B] (X : Matrix ι ι B) : Matrix (ι × ι) (ι × ι) B :=
  Matrix.of fun p q => X p.2 q.2 * X p.1 q.1

theorem isRTT_iff_matrix {B : Type} [Semiring B] [Algebra k B]
    (R : Matrix (ι × ι) (ι × ι) k) (X : Matrix ι ι B) :
    IsRTT R X ↔
      R.map (algebraMap k B) * tensorFirst X = tensorSecond X * R.map (algebraMap k B) := by
  simp only [IsRTT, ← Matrix.ext_iff, Prod.forall, Matrix.mul_apply, tensorFirst, tensorSecond,
    Fintype.sum_prod_type, Matrix.map_apply, Matrix.of_apply, ← Algebra.smul_def,
    ← Algebra.commutes]

/-- The generators satisfy `R T₁ T₂ = T₂ T₁ R`. -/
theorem gen_matrix_relation (R : Matrix (ι × ι) (ι × ι) k) :
    R.map (algebraMap k (FRTBialgebra R)) * tensorFirst (gen R) =
      tensorSecond (gen R) * R.map (algebraMap k (FRTBialgebra R)) :=
  (isRTT_iff_matrix R _).1 (isRTT_gen R)

/-- The universal property: a matrix over an algebra that satisfies the identity is the image of
the generators under exactly one homomorphism. -/
theorem existsUnique_hom (R : Matrix (ι × ι) (ι × ι) k) {B : Type} [Semiring B] [Algebra k B]
    (X : Matrix ι ι B)
    (h : R.map (algebraMap k B) * tensorFirst X = tensorSecond X * R.map (algebraMap k B)) :
    ∃! f : FRTBialgebra R →ₐ[k] B, ∀ i j, f (gen R i j) = X i j :=
  ⟨lift X ((isRTT_iff_matrix R X).2 h), lift_gen X _, fun f hf =>
    hom_ext fun i j => by rw [hf, lift_gen]⟩

/-- The generators generate. -/
theorem adjoin_gen (R : Matrix (ι × ι) (ι × ι) k) :
    Algebra.adjoin k (Set.range fun p : ι × ι => gen R p.1 p.2) = ⊤ :=
  adjoin_range_gen

/-- For every `R` there is a character that sends the generators to the identity matrix. -/
theorem exists_character [DecidableEq ι] (R : Matrix (ι × ι) (ι × ι) k) :
    ∃ f : FRTBialgebra R →ₐ[k] k, ∀ i j, f (gen R i j) = if i = j then 1 else 0 :=
  ⟨lift 1 isRTT_one, fun i j => by rw [lift_gen]; rfl⟩

/-- For `R = 0` the algebra is the free algebra on the generators. -/
theorem exists_algEquiv_free :
    ∃ e : FRTBialgebra (0 : Matrix (ι × ι) (ι × ι) k) ≃ₐ[k] FreeAlgebra k (ι × ι),
      ∀ i j, e (gen 0 i j) = FreeAlgebra.ι k (i, j) := by
  have h : IsRTT (0 : Matrix (ι × ι) (ι × ι) k)
      (Matrix.of fun i j => FreeAlgebra.ι k (i, j)) := by
    rw [isRTT_iff_matrix]; simp
  let f := lift (R := (0 : Matrix (ι × ι) (ι × ι) k))
    (Matrix.of fun i j => FreeAlgebra.ι k (i, j)) h
  let g := FreeAlgebra.lift k fun p : ι × ι => gen (0 : Matrix (ι × ι) (ι × ι) k) p.1 p.2
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, fun i j => lift_gen _ h i j⟩
  · ext p
    simp [f, g, lift_gen]
  · exact hom_ext fun i j => by simp [f, g, lift_gen]

/-- For `R = 1` any two generators commute. -/
theorem gen_commute [DecidableEq ι] (a b m l : ι) :
    gen (1 : Matrix (ι × ι) (ι × ι) k) a m * gen 1 b l = gen 1 b l * gen 1 a m := by
  have h := isRTT_gen (1 : Matrix (ι × ι) (ι × ι) k) a b m l
  simpa [Matrix.one_apply, Fintype.sum_prod_type', ite_and, Prod.mk.injEq] using h

/-- The four generators of the identity on the rational plane commute. -/
theorem gen_commute_two : ∀ a b m l : Fin 2,
    gen (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) a m * gen 1 b l =
      gen 1 b l * gen 1 a m :=
  gen_commute

/-- On the rational plane every `R` has the character of the identity matrix. -/
theorem exists_character_two : ∀ R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ,
    ∃ f : FRTBialgebra R →ₐ[ℚ] ℚ, ∀ i j, f (gen R i j) = if i = j then 1 else 0 :=
  exists_character

/-- For `R = 1` the algebra is the polynomial algebra on the generators. -/
theorem exists_algEquiv_polynomial [DecidableEq ι] :
    ∃ e : FRTBialgebra (1 : Matrix (ι × ι) (ι × ι) k) ≃ₐ[k] MvPolynomial (ι × ι) k,
      ∀ i j, e (gen 1 i j) = MvPolynomial.X (i, j) := by
  let A := FRTBialgebra (1 : Matrix (ι × ι) (ι × ι) k)
  have h : IsRTT (1 : Matrix (ι × ι) (ι × ι) k)
      (Matrix.of fun i j => (MvPolynomial.X (i, j) : MvPolynomial (ι × ι) k)) := by
    intro i j m l
    simp [Matrix.one_apply, Prod.mk.injEq, ite_and, mul_comm]
  let _ : CommRing (Algebra.adjoin k (Set.range fun p : ι × ι =>
      gen (1 : Matrix (ι × ι) (ι × ι) k) p.1 p.2)) :=
    Algebra.adjoinCommRingOfComm k (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      exact gen_commute p.1 q.1 p.2 q.2)
  let g : MvPolynomial (ι × ι) k →ₐ[k] A :=
    (Subalgebra.val _).comp (MvPolynomial.aeval fun p : ι × ι =>
      (⟨gen 1 p.1 p.2, Algebra.subset_adjoin ⟨p, rfl⟩⟩ : Algebra.adjoin k (Set.range fun p : ι × ι =>
        gen (1 : Matrix (ι × ι) (ι × ι) k) p.1 p.2)))
  have hg : ∀ p, g (MvPolynomial.X p) = gen 1 p.1 p.2 := fun p => by simp [g]
  refine ⟨AlgEquiv.ofAlgHom (lift _ h) g ?_ ?_, fun i j => lift_gen _ h i j⟩
  · ext p
    simp [hg, lift_gen]
  · exact hom_ext fun i j => by simp [hg, lift_gen]

/-- A diagonal matrix on the plane gives `q t₀₀ t₀₁ = t₀₁ t₀₀`. -/
theorem gen_qPlane (q : k) :
    let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
      Matrix.diagonal fun p => if p = (0, 0) then q else 1
    q • (gen R 0 0 * gen R 0 1) = gen R 0 1 * gen R 0 0 := by
  intro R
  have h := isRTT_gen R 0 0 0 1
  simpa [R, Matrix.diagonal_apply, Fin.sum_univ_two] using h

/-- With a single spectral value the algebra `FRTAlgebra` of `R` is `A(R)`, generator to
generator. -/
theorem exists_algEquiv_spectral [DecidableEq ι] (R : Matrix (ι × ι) (ι × ι) k) :
    ∃ e : FRTBialgebra R ≃ₐ[k] FRTAlgebra k (fun _ _ : Unit => R),
      ∀ i j, e (gen R i j) = FRTAlgebra.gen (fun _ _ : Unit => R) () i j := by
  let T : Matrix ι ι (FRTAlgebra k (fun _ _ : Unit => R)) :=
    Matrix.of (FRTAlgebra.gen (fun _ _ : Unit => R) ())
  have hT : IsRTT R T := fun i j m l => by
    have h := RingQuot.mkAlgHom_rel k (s := frtRel k fun _ _ : Unit => R)
      ⟨(), (), (i, j), (m, l), rfl, rfl⟩
    simpa [T, FRTAlgebra.gen, Fintype.sum_prod_type] using h
  let g : FRTAlgebra k (fun _ _ : Unit => R) →ₐ[k] FRTBialgebra R :=
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun p => gen R p.2.1 p.2.2, by
      rintro _ _ ⟨l, m, ⟨i, j⟩, ⟨a, b⟩, rfl, rfl⟩
      simpa [Fintype.sum_prod_type] using isRTT_gen R i j a b⟩
  have hg : ∀ i j, g (FRTAlgebra.gen (fun _ _ : Unit => R) () i j) = gen R i j := fun i j => by
    simp [g, FRTAlgebra.gen]
  refine ⟨AlgEquiv.ofAlgHom (lift T hT) g ?_ ?_, fun i j => lift_gen T hT i j⟩
  · refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun p => ?_))
    obtain ⟨⟨⟩, i, j⟩ := p
    show lift T hT (g (FRTAlgebra.gen (fun _ _ : Unit => R) () i j)) = _
    rw [hg, lift_gen]
    rfl
  · exact hom_ext fun i j => by simp [lift_gen, T, hg]

section QuantumMatrix

variable {n : ℕ}

/-- The standard matrix `q ∑ eᵢᵢ ⊗ eᵢᵢ + ∑_{i ≠ j} eᵢᵢ ⊗ eⱼⱼ + (q - q⁻¹) ∑_{i < j} eᵢⱼ ⊗ eⱼᵢ`. -/
def standardR (q : kˣ) : Matrix (Fin n × Fin n) (Fin n × Fin n) k :=
  Matrix.of fun p r =>
    (if r.1 = p.1 ∧ r.2 = p.2 then (if p.1 = p.2 then (q : k) else 1) else 0) +
      (if r.1 = p.2 ∧ r.2 = p.1 then (if p.1 < p.2 then (q : k) - ↑q⁻¹ else 0) else 0)

/-- A matrix satisfies the relations of the standard matrix exactly when it satisfies the four
families of relations of the quantum matrix algebra. -/
theorem isRTT_standardR_iff (q : kˣ) {B : Type} [Ring B] [Algebra k B]
    (X : Matrix (Fin n) (Fin n) B) :
    IsRTT (standardR q) X ↔
      (∀ i a b, a < b → X i b * X i a = (q : k) • (X i a * X i b)) ∧
      (∀ i j m, i < j → X j m * X i m = (q : k) • (X i m * X j m)) ∧
      (∀ i j a b, i < j → a < b → X i b * X j a = X j a * X i b) ∧
      (∀ i j a b, i < j → a < b →
        X j b * X i a - X i a * X j b = ((q : k) - ↑q⁻¹) • (X i b * X j a)) := by
  have key : ∀ i j m l : Fin n,
      (∑ a, ∑ b, standardR q (i, j) (a, b) • (X a m * X b l) =
        (if i = j then (q : k) else 1) • (X i m * X j l) +
          (if i < j then (q : k) - ↑q⁻¹ else 0) • (X j m * X i l)) ∧
      (∑ a, ∑ b, standardR q (a, b) (m, l) • (X j b * X i a) =
        (if m = l then (q : k) else 1) • (X j l * X i m) +
          (if l < m then (q : k) - ↑q⁻¹ else 0) • (X j m * X i l)) := by
    intro i j m l
    simp only [standardR, Matrix.of_apply, add_smul, ite_smul, zero_smul, ite_and,
      Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, and_self]
  have hiff : IsRTT (standardR q) X ↔ QuantumGroup.IsQMatrix q fun a b => X a b := by
    rw [QuantumGroup.isQMatrix_iff_forall]
    simp only [IsRTT, key]
    exact ⟨fun h i j a b => by simpa [eq_comm (a := j) (b := i)] using h j i a b,
      fun h i j a b => by simpa [eq_comm (a := j) (b := i)] using h j i a b⟩
  rw [hiff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (forall₄_congr fun i j a b => forall₂_congr fun _ _ => ?_)))
  constructor <;> intro h
  · rw [h]; module
  · rw [sub_eq_iff_eq_add] at h; rw [h]; module

/-- For the standard matrix the algebra is the quantum matrix algebra: its generators satisfy the
four families of relations, and a matrix with these relations gives exactly one homomorphism. -/
theorem quantumMatrix_presentation (q : kˣ) :
    let t := gen (standardR (n := n) q)
    ((∀ i a b, a < b → t i b * t i a = (q : k) • (t i a * t i b)) ∧
      (∀ i j m, i < j → t j m * t i m = (q : k) • (t i m * t j m)) ∧
      (∀ i j a b, i < j → a < b → t i b * t j a = t j a * t i b) ∧
      (∀ i j a b, i < j → a < b →
        t j b * t i a - t i a * t j b = ((q : k) - ↑q⁻¹) • (t i b * t j a))) ∧
    ∀ {B : Type} [Ring B] [Algebra k B] (X : Matrix (Fin n) (Fin n) B),
      (∀ i a b, a < b → X i b * X i a = (q : k) • (X i a * X i b)) →
      (∀ i j m, i < j → X j m * X i m = (q : k) • (X i m * X j m)) →
      (∀ i j a b, i < j → a < b → X i b * X j a = X j a * X i b) →
      (∀ i j a b, i < j → a < b →
        X j b * X i a - X i a * X j b = ((q : k) - ↑q⁻¹) • (X i b * X j a)) →
      ∃! f : FRTBialgebra (standardR q) →ₐ[k] B, ∀ i j, f (t i j) = X i j :=
  ⟨(isRTT_standardR_iff q _).1 (isRTT_gen _), fun X h₁ h₂ h₃ h₄ =>
    ⟨lift X ((isRTT_standardR_iff q X).2 ⟨h₁, h₂, h₃, h₄⟩), lift_gen X _, fun f hf =>
      hom_ext fun i j => by rw [hf, lift_gen]⟩⟩

/-- For `q = 2` the first two generators of quantum two-by-two matrices do not commute. -/
theorem standardR_two_not_commute :
    let t := gen (standardR (n := 2) (Units.mk0 (2 : ℚ) two_ne_zero))
    t 0 1 * t 0 0 = (2 : ℚ) • (t 0 0 * t 0 1) ∧ t 0 1 * t 0 0 ≠ t 0 0 * t 0 1 := by
  intro t
  refine ⟨((isRTT_standardR_iff _ _).1 (isRTT_gen _)).1 0 0 1 Fin.zero_lt_one, fun h => ?_⟩
  let a : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 2]
  let b : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  let X : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ) := !![a, b; 0, 0]
  have hX : IsRTT (standardR (n := 2) (Units.mk0 (2 : ℚ) two_ne_zero)) X := by
    refine (isRTT_standardR_iff _ X).2 ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Fin.forall_fin_two, X, a, b, ← Matrix.ext_iff]
  have h' := congr(lift X hX $h)
  simp only [map_mul, t, lift_gen] at h'
  simpa [X, a, b] using congr($h' 0 1)

end QuantumMatrix

/-- The comultiplication and counit are homomorphisms with the values of the matrix product and
the identity matrix on the generators. -/
theorem exists_comul_counit [DecidableEq ι] (R : Matrix (ι × ι) (ι × ι) k) :
    ∃ (f : FRTBialgebra R →ₐ[k] TensorProduct k (FRTBialgebra R) (FRTBialgebra R))
      (g : FRTBialgebra R →ₐ[k] k),
      (∀ i j, f (gen R i j) = ∑ l, gen R i l ⊗ₜ[k] gen R l j) ∧
        ∀ i j, g (gen R i j) = if i = j then 1 else 0 :=
  ⟨comulHom R, counitHom R, comulHom_gen R, counitHom_gen R⟩

end FRTBialgebra.AlgebraSanity
