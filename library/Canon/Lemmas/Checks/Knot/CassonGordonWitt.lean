/-
The Casson–Gordon invariant of a knot as an element of the rationalised Witt group.
-/
import Canon.Lemmas.Checks.HermitianForm.WittGroup
import Canon.Lemmas.Checks.HermitianSignature
import Canon.Lemmas.FurtherTheory.CassonGordonTau.Independence
import Canon.Lemmas.Inertia.QuadraticForm
import Canon.Lemmas.Manifold.SignaturePointValue
import Mathlib.RingTheory.Localization.BaseChange

/-!
# The Casson–Gordon invariant in the Witt group of `ℂ(t)`

The source defines the invariant of a character as an element of `W(ℂ(t)) ⊗ ℚ`: the class of the
twisted intersection form of a bounding pair, minus that of the ordinary one, divided by the number
of the boundary copies.  Here this element is built, with the Witt group of all nonsingular
hermitian forms over the field `ℂ(t)`.  It does not depend on the bounding pair, and it is zero
exactly when `Knot.HasZeroCassonGordonTau` holds.

## Main results

* `Checks.CassonGordonTau.isMetabolic_map_iff`: over `ℂ(t)` a matrix of Laurent polynomials is
  metabolic exactly when it is in the sense of the library.
* `Checks.CassonGordonTau.mk_laurentForm_constant`: a constant form has the class of its signature
  times `⟨1⟩`.
* `Checks.CassonGordonTau.hasZero_iff_tau_eq_zero`: the invariant is zero exactly when the library
  says so.
* `Checks.CassonGordonTau.tau_eq_of_pairs`: two bounding pairs give the same element.
-/

open scoped LaurentPolynomial Matrix TensorProduct nonZeroDivisors
open Matrix Module LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix (conjugate conjugateHom conjugateHom_apply
  conjugate_conjugate)
open Knot.HasZeroCassonGordonTau (IsMetabolicForm hermitianValue differenceMatrix)
open Checks.HermitianForm (Form WittGroup IsMetabolic)
open Checks.HermitianSignature
open FarTopology.CG.WittCircle (ev circleArgs)

noncomputable section

namespace Checks.CassonGordonTau

/-- The field `ℂ(t)` of rational functions. -/
abbrev RationalFunctions : Type := FractionRing ℂ[T;T⁻¹]

/-- The conjugation of Laurent polynomials is injective. -/
theorem injective_conjugateHom : Function.Injective conjugateHom := fun f g h => by
  rw [← conjugate_conjugate f, ← conjugate_conjugate g]
  exact congrArg conjugate h

/-- The involution of `ℂ(t)` that conjugates the coefficients and inverts `t`. -/
def involution : RationalFunctions →+* RationalFunctions :=
  IsFractionRing.map injective_conjugateHom

/-- On Laurent polynomials it is the involution of the library. -/
theorem involution_algebraMap (f : ℂ[T;T⁻¹]) :
    involution (algebraMap ℂ[T;T⁻¹] RationalFunctions f) =
      algebraMap ℂ[T;T⁻¹] RationalFunctions (conjugate f) := by
  rw [involution, IsFractionRing.map, IsLocalization.map_eq, conjugateHom_apply]

/-- The involution squares to the identity. -/
theorem involution_involution (f : RationalFunctions) : involution (involution f) = f :=
  RingHom.congr_fun (f := involution.comp involution) (g := RingHom.id RationalFunctions)
    (IsFractionRing.ringHom_ext (A := ℂ[T;T⁻¹]) fun x => by
      rw [RingHom.comp_apply, involution_algebraMap, involution_algebraMap, conjugate_conjugate,
        RingHom.id_apply]) f

/-- The field `ℂ(t)` with its involution. -/
abbrev starRing : StarRing RationalFunctions where
  star := involution
  star_involutive := involution_involution
  star_mul f g := by rw [map_mul, mul_comm]
  star_add := map_add involution

attribute [local instance] starRing

/-- On Laurent polynomials the star is the involution of the library. -/
theorem star_algebraMap (f : ℂ[T;T⁻¹]) : star (algebraMap ℂ[T;T⁻¹] RationalFunctions f) =
    algebraMap ℂ[T;T⁻¹] RationalFunctions (conjugate f) :=
  involution_algebraMap f

variable {ι : Type} [Fintype ι]

/-- The value of the form of a Laurent matrix at Laurent vectors. -/
theorem algebraMap_hermitianValue (B : Matrix ι ι ℂ[T;T⁻¹]) (v w : ι → ℂ[T;T⁻¹]) :
    (algebraMap _ RationalFunctions ∘ v) ⬝ᵥ B.map (algebraMap _ _) *ᵥ
      star (algebraMap _ RationalFunctions ∘ w) = algebraMap _ _ (hermitianValue B v w) := by
  simp [hermitianValue, dotProduct, Matrix.mulVec, Finset.mul_sum, star_algebraMap, mul_assoc]

/-- **The two notions of a metabolic form agree**: over `ℂ(t)` a matrix of Laurent polynomials
vanishes on a subspace of half the dimension exactly when it does on independent vectors of
Laurent polynomials. -/
theorem isMetabolic_map_iff [DecidableEq ι] {B : Matrix ι ι ℂ[T;T⁻¹]} (hB : B.det ≠ 0) :
    IsMetabolic (B.map (algebraMap _ RationalFunctions)) ↔ IsMetabolicForm B := by
  have hinj := IsFractionRing.injective ℂ[T;T⁻¹] RationalFunctions
  constructor
  · rintro ⟨L, hL, h⟩
    let b := finBasis RationalFunctions L
    obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite ℂ[T;T⁻¹]⁰
      fun x : Fin (finrank RationalFunctions L) × ι => (b x.1 : ι → RationalFunctions) x.2
    choose w hw using hc
    have hw' : ∀ i, algebraMap _ RationalFunctions ∘ (fun j => w (i, j)) =
        algebraMap _ RationalFunctions c.1 • (b i : ι → RationalFunctions) := fun i =>
      funext fun j => (hw (i, j)).trans (Algebra.smul_def _ _)
    refine ⟨hB, finrank RationalFunctions L, fun i j => w (i, j), hL, ?_, fun i j => hinj ?_⟩
    · refine Fintype.linearIndependent_iff.2 fun g hg i => hinj ?_
      have h0 : ∑ i,
          (algebraMap ℂ[T;T⁻¹] RationalFunctions (g i) * algebraMap _ _ c.1) • b i = 0 := by
        refine Subtype.ext (funext fun j => ?_)
        have h1 := congrArg (algebraMap _ RationalFunctions) (congrFun hg j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Pi.zero_apply,
          map_zero] at h1
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, mul_assoc]
        rw [← h1]
        exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun (hw' i) j).symm
      rw [map_zero]
      have h1 := Fintype.linearIndependent_iff.1 b.linearIndependent _ h0 i
      exact (mul_eq_zero.1 h1).resolve_right
        fun hc => nonZeroDivisors.ne_zero c.2 (hinj (hc.trans (map_zero _).symm))
    · rw [← algebraMap_hermitianValue, map_zero, hw', hw']
      exact h _ (L.smul_mem _ (b i).2) _ (L.smul_mem _ (b j).2)
  · rintro ⟨-, d, v, hd, hv, h⟩
    have hli : LinearIndependent RationalFunctions
        fun i => algebraMap ℂ[T;T⁻¹] RationalFunctions ∘ v i := by
      refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
      obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite ℂ[T;T⁻¹]⁰ g
      choose g' hg' using hc
      have h0 : ∑ i, g' i • v i = 0 := funext fun j => hinj (by
        have h1 := congrArg (algebraMap _ RationalFunctions c.1 * ·) (congrFun hg j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
          Finset.mul_sum, ← mul_assoc] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Pi.zero_apply,
          map_zero]
        rw [← h1]
        exact Finset.sum_congr rfl fun i _ =>
          congrArg (· * _) ((hg' i).trans (Algebra.smul_def _ _)))
      have h2 := hg' i
      rw [Fintype.linearIndependent_iff.1 hv _ h0 i, map_zero, Algebra.smul_def] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left
        fun hc => nonZeroDivisors.ne_zero c.2 (hinj (hc.trans (map_zero _).symm))
    refine ⟨Submodule.span RationalFunctions (Set.range fun i => algebraMap _ _ ∘ v i), ?_, ?_⟩
    · rw [finrank_span_eq_card hli, Fintype.card_fin, hd]
    · intro x hx y hy
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j, rfl⟩ := hy
          exact (algebraMap_hermitianValue B _ _).trans (by rw [h i j, map_zero])
        | zero => rw [star_zero, Matrix.mulVec_zero, dotProduct_zero]
        | add y z _ _ hy hz => rw [star_add, Matrix.mulVec_add, dotProduct_add, hy, hz, add_zero]
        | smul c y _ hy => rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, hy, smul_zero]
      | zero => exact zero_dotProduct _
      | add x z _ _ hx hz => rw [add_dotProduct, hx, hz, add_zero]
      | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- The form over `ℂ(t)` of a nonsingular hermitian matrix of Laurent polynomials. -/
def laurentForm [DecidableEq ι] (B : Matrix ι ι ℂ[T;T⁻¹]) (hB : ∀ i j, conjugate (B j i) = B i j)
    (hdet : B.det ≠ 0) : Form RationalFunctions where
  index := ι
  matrix := B.map (algebraMap _ _)
  isHermitian := Matrix.IsHermitian.ext fun i j => (star_algebraMap _).trans (congrArg _ (hB i j))
  det_ne_zero := fun h => hdet (IsFractionRing.injective ℂ[T;T⁻¹] RationalFunctions (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h, map_zero]))

/-- The form `⟨1⟩`. -/
def unitForm : Form RationalFunctions where
  index := Unit
  matrix := Matrix.of fun _ _ => 1
  isHermitian := Matrix.IsHermitian.ext fun _ _ => star_one _
  det_ne_zero := by rw [det_unique]; exact one_ne_zero

/-- The diagonal form with `|s|` entries equal to `-sign s`. -/
def signForm (s : ℤ) : Form RationalFunctions where
  index := Fin s.natAbs
  matrix := diagonal fun _ => -(s.sign : RationalFunctions)
  isHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun _ => by simp)
  det_ne_zero := by
    rw [det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => neg_ne_zero.2 ?_
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · simp [Int.sign_eq_neg_one_of_neg hs]
    · exact i.elim0
    · simp [Int.sign_eq_one_of_pos hs]

/-- It has the class `-s ⟨1⟩`. -/
theorem mk_signForm (s : ℤ) : WittGroup.mk (signForm s) = -s • WittGroup.mk unitForm := by
  have key : ∀ A : Form RationalFunctions, ∀ e : A.index ≃ Unit,
      (s ≠ 0 → ∀ i j, A.matrix i j = -(s.sign : RationalFunctions)) →
      WittGroup.mk (signForm s) = s.natAbs • WittGroup.mk A := fun A e h => by
    rw [← WittGroup.mk_copies]
    refine WittGroup.mk_eq_mk_iff.2 (Form.equivalent_of_equiv
      ((Equiv.punitProd (Fin s.natAbs)).symm.trans (Equiv.prodCongr e.symm (Equiv.refl _)))
      (ext fun i j => ?_))
    rcases eq_or_ne i j with rfl | hij
    · refine (if_pos rfl).trans ((h ?_ _ _).trans (diagonal_apply_eq
        (n := Fin s.natAbs) (fun _ => -(s.sign : RationalFunctions)) i).symm)
      rintro rfl
      exact i.elim0
    · exact (if_neg hij).trans (diagonal_apply_ne (n := Fin s.natAbs) _ hij).symm
  rcases lt_or_ge s 0 with hs | hs
  · rw [key unitForm (Equiv.refl _) fun _ _ _ => show (1 : RationalFunctions) = _ by
        simp [Int.sign_eq_neg_one_of_neg hs],
      ← natCast_zsmul, Int.natCast_natAbs, abs_of_neg hs]
  · rw [key unitForm.neg (Equiv.refl _) fun h _ _ => congrArg Neg.neg
        (show (1 : RationalFunctions) = _ by
          simp [Int.sign_eq_one_of_pos (lt_of_le_of_ne hs h.symm)]),
      ← natCast_zsmul, Int.natCast_natAbs, abs_of_nonneg hs, WittGroup.mk_neg, smul_neg, neg_smul]

/-- The difference matrices of the library are, over `ℂ(t)`, those of copies of a sum. -/
theorem map_differenceMatrix {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : ∀ i j, conjugate (A j i) = A i j) (hdet : A.det ≠ 0) (s : ℤ) (N : ℕ) :
    (WittGroup.copies N ((laurentForm A hA hdet).sum (signForm s))).matrix.submatrix
      (Equiv.prodComm _ _) (Equiv.prodComm _ _) =
      (differenceMatrix A s N).map (algebraMap _ RationalFunctions) := by
  have key : ∀ (a b : Fin N) (i j : Fin k ⊕ Fin s.natAbs),
      (if a = b then fromBlocks (A.map (algebraMap _ RationalFunctions)) 0 0
        (diagonal fun _ => -(s.sign : RationalFunctions)) i j else 0) =
      algebraMap _ _ (differenceMatrix A s N (a, i) (b, j)) := fun a b i j => by
    rcases eq_or_ne a b with rfl | hab
    · rcases i with i | i <;> rcases j with j | j <;>
        simp [differenceMatrix, diagonal_apply, apply_ite (algebraMap ℂ[T;T⁻¹] RationalFunctions)]
    · simp [differenceMatrix, hab]
  exact ext fun x y => key x.1 y.1 x.2 y.2

/-- The difference matrices are hermitian. -/
theorem conjugate_differenceMatrix {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : ∀ i j, conjugate (A j i) = A i j) (s : ℤ) (N : ℕ) :
    ∀ x y, conjugate (differenceMatrix A s N y x) = differenceMatrix A s N x y := by
  rintro ⟨a, b⟩ ⟨c, e⟩
  by_cases hac : a = c
  · subst hac
    rcases b with b | b <;> rcases e with e | e
    · simpa [differenceMatrix] using hA b e
    · simp [differenceMatrix, ← conjugateHom_apply]
    · simp [differenceMatrix, ← conjugateHom_apply]
    · rcases eq_or_ne b e with rfl | hbe
      · simp [differenceMatrix, ← conjugateHom_apply]
      · simp [differenceMatrix, hbe, hbe.symm, ← conjugateHom_apply]
  · simp [differenceMatrix, hac, Ne.symm hac, ← conjugateHom_apply]

section Difference

variable {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} (hA : ∀ i j, conjugate (A j i) = A i j)
  (hdet : A.det ≠ 0) (s : ℤ) (N : ℕ)

include hA hdet

/-- The difference matrices are nonsingular. -/
theorem det_differenceMatrix_ne_zero : (differenceMatrix A s N).det ≠ 0 := fun h0 => by
  have h1 : ((differenceMatrix A s N).map (algebraMap _ RationalFunctions)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  exact (WittGroup.copies N ((laurentForm A hA hdet).sum (signForm s))).det_ne_zero
    ((det_submatrix_equiv_self (Equiv.prodComm _ _) _).symm.trans
      ((congrArg det (map_differenceMatrix hA hdet s N)).trans h1))

/-- **The difference matrices in the Witt group** have the class `N ([A] - s ⟨1⟩)`. -/
theorem mk_differenceMatrix :
    WittGroup.mk (laurentForm (differenceMatrix A s N) (conjugate_differenceMatrix hA s N)
      (det_differenceMatrix_ne_zero hA hdet s N)) =
      N • (WittGroup.mk (laurentForm A hA hdet) - s • WittGroup.mk unitForm) := by
  rw [sub_eq_add_neg, ← neg_smul, ← mk_signForm, ← WittGroup.mk_sum, ← WittGroup.mk_copies]
  exact WittGroup.mk_eq_mk_iff.2 (Form.equivalent_of_equiv (Equiv.prodComm _ _)
    (map_differenceMatrix hA hdet s N))

/-- **The condition of the library in the Witt group**: the difference of `N` copies is metabolic
exactly when `N ([A] - s ⟨1⟩)` is zero. -/
theorem isMetabolicForm_differenceMatrix_iff : IsMetabolicForm (differenceMatrix A s N) ↔
    N • (WittGroup.mk (laurentForm A hA hdet) - s • WittGroup.mk unitForm) = 0 := by
  rw [← mk_differenceMatrix, WittGroup.mk_eq_zero_iff,
    ← isMetabolic_map_iff (det_differenceMatrix_ne_zero hA hdet s N)]
  rfl

omit hA hdet in
/-- The signature of a difference matrix at a point of the circle. -/
theorem hermitianSignature_differenceMatrix (x : ℝ) :
    ((differenceMatrix A s N).map (ev x)).hermitianSignature =
      N * ((A.map (ev x)).hermitianSignature - s) := by
  have hne : (A.map (ev x)).charpoly * (Polynomial.X + Polynomial.C (s.sign : ℂ)) ^ s.natAbs ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (pow_ne_zero _ (Polynomial.monic_X_add_C _).ne_zero)
  simp only [Matrix.hermitianSignature, Knot.HasZeroCassonGordonTau.charpoly_map_differenceMatrix,
    Polynomial.roots_pow, Polynomial.roots_mul hne, Polynomial.roots_X_add_C, Multiset.filter_nsmul,
    Multiset.card_nsmul, Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp [Int.sign_eq_neg_one_of_neg hs, abs_of_neg hs, (zero_lt_one' ℝ).not_gt]
    ring
  · simp
    ring
  · simp [Int.sign_eq_one_of_pos hs, abs_of_pos hs, (zero_lt_one' ℝ).not_gt]
    ring

end Difference

/-- A real quadratic form has a basis in which it is a nonsingular block and zero. -/
theorem exists_basis_toMatrix_eq_fromBlocks {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (Q : QuadraticForm ℝ V) :
    ∃ (l j : ℕ) (S : Matrix (Fin l) (Fin l) ℝ) (b : Basis (Fin l ⊕ Fin j) ℝ V), S.det ≠ 0 ∧
      Q.toMatrix b = fromBlocks S 0 0 0 := by
  classical
  obtain ⟨v, hv⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (QuadraticForm.associated_isSymm ℝ Q)
  let e : Fin (finrank ℝ V) ≃ Fin _ ⊕ Fin _ := (Equiv.sumCompl fun i => Q (v i) ≠ 0).symm.trans
    (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
  refine ⟨_, _, diagonal fun i => Q (v (e.symm (.inl i))), v.reindex e, ?_, ext fun i j => ?_⟩
  · rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => ((Fintype.equivFin {i // Q (v i) ≠ 0}).symm i).2
  · rw [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply, Basis.reindex_apply, Basis.reindex_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [QuadraticMap.associated_eq_self_apply]
      rcases i with i | i
      · simp
      · exact not_not.1 ((Fintype.equivFin {i // ¬ Q (v i) ≠ 0}).symm i).2
    · rw [show QuadraticMap.associated Q (v (e.symm i)) (v (e.symm j)) = 0 from
        hv (e.symm.injective.ne hij)]
      rcases i with i | i <;> rcases j with j | j <;> simp_all

omit [Fintype ι] in
/-- The values on the circle are hermitian. -/
theorem isHermitian_map_ev {B : Matrix ι ι ℂ[T;T⁻¹]} (hB : ∀ i j, conjugate (B j i) = B i j)
    (x : ℝ) : (B.map (ev x)).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    rw [Matrix.map_apply, Matrix.map_apply, Complex.star_def, ev,
      ← Knot.IsTwistedIntersectionMatrix.eval_conjugate, hB]

omit [Fintype ι] in
/-- The difference of two hermitian matrices is hermitian. -/
theorem conjugate_fromBlocks_neg {κ : Type} {B : Matrix ι ι ℂ[T;T⁻¹]} {C : Matrix κ κ ℂ[T;T⁻¹]}
    (hB : ∀ i j, conjugate (B j i) = B i j) (hC : ∀ i j, conjugate (C j i) = C i j) :
    ∀ i j, conjugate (fromBlocks B 0 0 (-C) j i) = fromBlocks B 0 0 (-C) i j := by
  have h0 : conjugate 0 = 0 := map_zero conjugateHom
  rintro (i | i) (j | j)
  · exact hB i j
  · exact h0
  · exact h0
  · exact (map_neg conjugateHom _).trans (congrArg _ (hC i j))

omit [Fintype ι] in
/-- Homomorphisms carry the difference of two matrices to the difference of their images. -/
theorem map_fromBlocks_neg {κ R : Type} [Ring R] (B : Matrix ι ι ℂ[T;T⁻¹])
    (C : Matrix κ κ ℂ[T;T⁻¹]) (f : ℂ[T;T⁻¹] →+* R) :
    (fromBlocks B 0 0 (-C)).map f = fromBlocks (B.map f) 0 0 (-C.map f) := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
  congr 1
  exact Matrix.map_neg _ (map_neg _) C

/-- **Signatures determine the class**: two matrices of Laurent polynomials with the same signature
at almost all points of the circle have the same class. -/
theorem mk_laurentForm_eq {κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {B : Matrix ι ι ℂ[T;T⁻¹]} {C : Matrix κ κ ℂ[T;T⁻¹]} (hB : ∀ i j, conjugate (B j i) = B i j)
    (hB' : B.det ≠ 0) (hC : ∀ i j, conjugate (C j i) = C i j) (hC' : C.det ≠ 0)
    (h : ∀ᶠ x in circleArgs,
      (B.map (ev x)).hermitianSignature = (C.map (ev x)).hermitianSignature) :
    WittGroup.mk (laurentForm B hB hB') = WittGroup.mk (laurentForm C hC hC') := by
  have hdet : (fromBlocks B 0 0 (-C)).det ≠ 0 := by
    rw [det_fromBlocks_zero₁₂, det_neg]
    exact mul_ne_zero hB' (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hC')
  have hm : IsMetabolicForm (fromBlocks B 0 0 (-C)) := by
    refine FarTopology.CG.WittCircle.isMetabolicForm_of_balanced
      (conjugate_fromBlocks_neg hB hC) hdet ?_
    filter_upwards [h] with x hx
    have h1 := hermitianSignature_fromBlocks_neg (isHermitian_map_ev hB x) (isHermitian_map_ev hC x)
    rw [hx, sub_self, ← map_fromBlocks_neg] at h1
    exact_mod_cast sub_eq_zero.1 h1
  have hm' := (isMetabolic_map_iff hdet).2 hm
  rw [map_fromBlocks_neg] at hm'
  exact WittGroup.mk_eq_mk_iff.2 hm'

/-- **The ordinary form**: a nonsingular hermitian complex matrix has over `ℂ(t)` the class of its
signature times `⟨1⟩`. -/
theorem mk_laurentForm_constant {l : ℕ} {S : Matrix (Fin l) (Fin l) ℂ}
    (hS : ∀ i j, conjugate (S.map LaurentPolynomial.C j i) = S.map LaurentPolynomial.C i j)
    (hS' : (S.map LaurentPolynomial.C).det ≠ 0) :
    WittGroup.mk (laurentForm (S.map LaurentPolynomial.C) hS hS') =
      S.hermitianSignature • WittGroup.mk unitForm := by
  have h := (isMetabolicForm_differenceMatrix_iff hS hS' S.hermitianSignature 1).1
    (FarTopology.CG.WittCircle.isMetabolicForm_differenceMatrix hS hS'
      (Filter.Eventually.of_forall fun x => ?_) 1)
  · rwa [one_nsmul, sub_eq_zero] at h
  · rw [Matrix.map_map, show ev x ∘ LaurentPolynomial.C = id from
      funext (FarTopology.CG.WittCircle.ev_C x), Matrix.map_id]
    rfl

section Invariant

open scoped Manifold ContDiff
open AlgebraicTopology Metric
open SingularHomology (integralH1)
open Knot (Link IsSmoothCyclicBranchedCover IsCassonGordonBoundingPair IsTwistedIntersectionMatrix
  IsCassonGordonSignature HasZeroCassonGordonTau)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {n m : ℕ} {χ : integralH1 M →+ ZMod m}

/-- The element of `ℚ ⊗ W(ℂ(t))` given by a twisted form, an ordinary form and the number of the
boundary copies. -/
def tau (A S : Form RationalFunctions) (r : ℕ) : ℚ ⊗[ℤ] WittGroup RationalFunctions :=
  (1 / r : ℚ) ⊗ₜ (WittGroup.mk A - WittGroup.mk S)

/-- It is zero exactly when a positive multiple of the difference is. -/
theorem tau_eq_zero_iff {A S : Form RationalFunctions} {r : ℕ} (hr : 0 < r) :
    tau A S r = 0 ↔ ∃ N : ℕ, 0 < N ∧ N • (WittGroup.mk A - WittGroup.mk S) = 0 := by
  set x := WittGroup.mk A - WittGroup.mk S
  have h1 : tau A S r = (1 / r : ℚ) • TensorProduct.mk ℤ ℚ (WittGroup RationalFunctions) 1 x := by
    rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  rw [h1, smul_eq_zero_iff_right (one_div_ne_zero (Nat.cast_ne_zero.2 hr.ne')),
    IsLocalizedModule.eq_zero_iff ℤ⁰]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.1.natAbs, Int.natAbs_pos.2 (nonZeroDivisors.ne_zero c.2), ?_⟩
    rcases Int.natAbs_eq c.1 with h | h
    · rw [← natCast_zsmul, ← h]
      exact hc
    · rw [← natCast_zsmul, ← neg_eq_zero, ← neg_smul, ← h]
      exact hc
  · rintro ⟨N, hN, h⟩
    exact ⟨⟨N, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hN.ne')⟩,
      (natCast_zsmul x N).trans h⟩

/-- Two differences with proportional multiples give the same element. -/
theorem tau_eq_tau {A S A' S' : Form RationalFunctions} {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r')
    (h : r' • (WittGroup.mk A - WittGroup.mk S) = r • (WittGroup.mk A' - WittGroup.mk S')) :
    tau A S r = tau A' S' r' := by
  have key : ∀ (a b : ℕ) (x : WittGroup RationalFunctions), 0 < a → 0 < b →
      (1 / a : ℚ) ⊗ₜ[ℤ] x = (1 / (a * b) : ℚ) ⊗ₜ[ℤ] (b • x) := fun a b x ha hb => by
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
    rw [← natCast_zsmul, ← TensorProduct.smul_tmul, zsmul_eq_mul]
    congr 1
    push_cast
    field_simp
  rw [tau, tau, key r r' _ hr hr', h, key r' r _ hr' hr, mul_comm]

section Pair

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
  {a : singularCochain W (ZMod m × ℤ) 1} {k l : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
  {S : Matrix (Fin l) (Fin l) ℝ}

/-- The nonsingular matrix `S` is that of the intersection form of `W` on `H²(W, ∂W; ℝ)`, read on
the chain `z`, modulo its radical: some basis has it as a block, and the rest is zero. -/
def IsOrdinaryMatrix (z : singularChain W 4) (S : Matrix (Fin l) (Fin l) ℝ) : Prop :=
  S.det ≠ 0 ∧ ∃ (Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) (2 * 1)))
    (j : ℕ) (b : Basis (Fin l ⊕ Fin j) ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) (2 * 1))),
    (∀ φ : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) (2 * 1), Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1) φ.1 φ.1) z) ∧
      Q.toMatrix b = fromBlocks S 0 0 0

/-- If the cohomology has finite dimension there is such a matrix. -/
theorem exists_isOrdinaryMatrix
    [Module.Finite ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) (2 * 1))]
    (hz : Manifold.IsFundamentalCycle oW z) :
    ∃ (l : ℕ) (S : Matrix (Fin l) (Fin l) ℝ), IsOrdinaryMatrix z S := by
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem
    (X := W) (m := 2 * 1) hz.2.1
  obtain ⟨l, j, S, b, hS, hb⟩ := exists_basis_toMatrix_eq_fromBlocks Q
  exact ⟨l, S, hS, Q, j, b, hQ, hb⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The matrix of the ordinary form is symmetric. -/
theorem IsOrdinaryMatrix.isHermitian (h : IsOrdinaryMatrix z S) : S.IsHermitian := by
  obtain ⟨-, Q, j, b, -, hb⟩ := h
  have h' := Q.isHermitian_toMatrix b
  rw [hb] at h'
  exact (isHermitian_fromBlocks_iff.1 h').1

/-- Its signature is the signature of the manifold. -/
theorem IsOrdinaryMatrix.isSignature (hz : Manifold.IsFundamentalCycle oW z)
    (h : IsOrdinaryMatrix z S) : Manifold.IsSignature 1 oW S.signature := by
  obtain ⟨-, Q, j, b, hQ, hb⟩ := h
  refine Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨z, Q, hz, hQ, ?_⟩
  rw [← Q.posInertia_toMatrix b, ← Q.negInertia_toMatrix b, hb, posInertia_fromBlocks_zero,
    negInertia_fromBlocks_zero]
  have h0 : (0 : Matrix (Fin j) (Fin j) ℝ).posInertia = 0 := by
    rw [← diagonal_zero, posInertia_diagonal]
    simp
  rw [negInertia_eq_posInertia_neg (0 : Matrix (Fin j) (Fin j) ℝ), neg_zero, h0, add_zero, add_zero]
  rfl

/-- The form over `ℂ(t)` of the ordinary intersection matrix `S`. -/
def ordinaryForm (hS : IsOrdinaryMatrix z S) : Form RationalFunctions :=
  laurentForm ((S.map Complex.ofReal).map LaurentPolynomial.C)
    (fun i j => by
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
        Knot.IsTwistedIntersectionMatrix.conjugate_C, Complex.conj_ofReal,
        ← hS.isHermitian.apply i j, star_trivial])
    (by
      rw [Matrix.map_map, show (LaurentPolynomial.C : ℂ → ℂ[T;T⁻¹]) ∘ Complex.ofReal =
          (LaurentPolynomial.C.comp Complex.ofRealHom : ℝ →+* ℂ[T;T⁻¹]) from rfl,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff _ (RingHom.injective _)).2 hS.1)

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Its class is the signature times `⟨1⟩`. -/
theorem mk_ordinaryForm (hS : IsOrdinaryMatrix z S) :
    WittGroup.mk (ordinaryForm hS) = S.signature • WittGroup.mk unitForm := by
  rw [ordinaryForm, mk_laurentForm_constant]
  exact congrArg (· • _) (hermitianSignature_map_ofReal hS.isHermitian)

/-- The form over `ℂ(t)` of the twisted intersection matrix `A` of a bounding pair. -/
def twistedForm (hn : IsPrimePow n) (hm : IsPrimePow m) (hc : IsSmoothCyclicBranchedCover n K o p)
    (h : IsCassonGordonBoundingPair K o p χ oW r z a) (hA : IsTwistedIntersectionMatrix oW a z A) :
    Form RationalFunctions :=
  laurentForm A (IsTwistedIntersectionMatrix.isHermitian hA.2.2.1.2.1 hA.2.2.2)
    (h.det_ne_zero_and_isHermitian hn hm hc hA).1

/-- **The invariant `τ` of the page is zero exactly when the library says so**, whatever bounding
pair, twisted form and ordinary form it is computed from. -/
theorem hasZero_iff_tau_eq_zero (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p) (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) (hS : IsOrdinaryMatrix z S) :
    HasZeroCassonGordonTau K o p χ ↔ tau (twistedForm hn hm hc h hA) (ordinaryForm hS) r = 0 := by
  have hs := hS.isSignature hA.2.2.1
  have key := fun N hN => FurtherTheory.CassonGordonTau.hasZero_iff_isMetabolicForm hn hm hc h hA hs
    (N := N) hN
  rw [tau_eq_zero_iff h.2.1, mk_ordinaryForm]
  refine ⟨fun h0 => ⟨1, one_pos, (isMetabolicForm_differenceMatrix_iff _ _ _ _).1
    ((key 1 one_pos).1 h0)⟩, fun ⟨N, hN, h0⟩ => (key N hN).2
      ((isMetabolicForm_differenceMatrix_iff _ _ _ _).2 h0)⟩

/-- At almost every point of the circle the signature invariant of the character is the difference
of the signatures, divided by the number of copies. -/
theorem eventually_isCassonGordonSignature (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p) (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) {s : ℤ} (hs : Manifold.IsSignature 1 oW s) :
    ∀ᶠ x in circleArgs, IsCassonGordonSignature K o p χ (Circle.exp x)
      ((((A.map (ev x)).hermitianSignature : ℚ) - s) / r) := by
  have hdet := (h.det_ne_zero_and_isHermitian hn hm hc hA).1
  have hherm := IsTwistedIntersectionMatrix.isHermitian hA.2.2.1.2.1 hA.2.2.2
  filter_upwards [FarTopology.CG.WittCircle.eventually_ev_ne_zero hdet] with x hx
  have hcont : Continuous fun y => A.map (ev y) :=
    continuous_matrix fun i j => IsCassonGordonSignature.continuous_eval_exp (A i j)
  have hev := IsCassonGordonSignature.eventually_hermitianSignature_eq
    (fun y => IsTwistedIntersectionMatrix.isHermitian_map_eval hherm (Circle.exp y))
    hcont.continuousAt (show (A.map (ev x)).det ≠ 0 by
      rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det])
  exact ⟨W, _, _, ‹_›, oW, r, z, a, k, A, s, h, hA, hs, (A.map (ev x)).hermitianSignature,
    ⟨x, _, _, rfl, hev.filter_mono nhdsWithin_le_nhds, hev.filter_mono nhdsWithin_le_nhds,
      (add_self_div_two _).symm⟩, rfl⟩

/-- **The invariant `τ` is well defined**: two bounding pairs of the same character give the same
element of `ℚ ⊗ W(ℂ(t))`, with any twisted and ordinary forms. -/
theorem tau_eq_of_pairs (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p) (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) (hS : IsOrdinaryMatrix z S)
    {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
    [IsManifold (𝓡∂ 4) ∞ W'] {oW' : Manifold.Orientation (𝓡∂ 4) W'} {r' : ℕ}
    {z' : singularChain W' 4} {a' : singularCochain W' (ZMod m × ℤ) 1} {k' l' : ℕ}
    {A' : Matrix (Fin k') (Fin k') ℂ[T;T⁻¹]} {S' : Matrix (Fin l') (Fin l') ℝ}
    (h' : IsCassonGordonBoundingPair K o p χ oW' r' z' a')
    (hA' : IsTwistedIntersectionMatrix oW' a' z' A') (hS' : IsOrdinaryMatrix z' S') :
    tau (twistedForm hn hm hc h hA) (ordinaryForm hS) r =
      tau (twistedForm hn hm hc h' hA') (ordinaryForm hS') r' := by
  refine tau_eq_tau h.2.1 h'.2.1 ?_
  rw [mk_ordinaryForm, mk_ordinaryForm, twistedForm, twistedForm, ← mk_differenceMatrix,
    ← mk_differenceMatrix]
  refine mk_laurentForm_eq _ _ _ _ ?_
  filter_upwards [eventually_isCassonGordonSignature hn hm hc h hA (hS.isSignature hA.2.2.1),
    eventually_isCassonGordonSignature hn hm hc h' hA' (hS'.isSignature hA'.2.2.1)] with x hx hx'
  have e := hx.unique hn hc hx'
  have hr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.2.1.ne'
  have hr' : (r' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h'.2.1.ne'
  rw [div_eq_div_iff hr hr'] at e
  rw [hermitianSignature_differenceMatrix, hermitianSignature_differenceMatrix]
  have e' : ((A.map (ev x)).hermitianSignature - S.signature) * (r' : ℤ) =
      ((A'.map (ev x)).hermitianSignature - S'.signature) * (r : ℤ) := by exact_mod_cast e
  linarith

end Pair

end Invariant

end Checks.CassonGordonTau
