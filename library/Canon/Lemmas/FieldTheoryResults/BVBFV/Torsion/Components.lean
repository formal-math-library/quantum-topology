/-
Torsion factors of several components are powers of that of one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.GaussianProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.StandardConstant
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.TorsionMonomial

/-!
# Torsion factors of several components

The lines, the quadratic exponent and the frame of a fibre integral over several components are
those of one component, once for each.  So its constant is a power of that of one component, and so
is the torsion factor of a space of residual fields.

## Main results

* `Supplements.ResidualTorsion.gaussianFactor_components`: Gaussian factors of repeated data.
* `Supplements.ResidualTorsion.fibreConstant_eq_pow`: the constants of fibre integrals.
* `Supplements.ResidualTorsion.isTorsionFactor_iff_pow`: **the torsion factors.**
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.ResidualTorsion

section Blocks

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

/-- The characteristic polynomial of a repeated matrix. -/
theorem charpoly_blockDiagonal_const (A : Matrix α α ℝ) :
    (blockDiagonal fun _ : ι => A).charpoly = A.charpoly ^ Fintype.card ι := by
  have h : charmatrix (blockDiagonal fun _ : ι => A) = blockDiagonal fun _ : ι => charmatrix A := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hij : i = j <;> simp [charmatrix, blockDiagonal_apply, diagonal_apply, hij]
  rw [charpoly, h, det_blockDiagonal, Finset.prod_const, Finset.card_univ]
  rfl

/-- The signature of a repeated matrix. -/
theorem signature_blockDiagonal_const (A : Matrix α α ℝ) :
    (blockDiagonal fun _ : ι => A).signature = Fintype.card ι * A.signature := by
  simp only [signature, posInertia, negInertia, charpoly_blockDiagonal_const, Polynomial.roots_pow,
    Multiset.filter_nsmul, Multiset.card_nsmul]
  push_cast
  ring

variable (Q : α → Prop) [DecidablePred Q]

omit [Fintype α] [Fintype ι] [DecidableEq α] [DecidablePred Q] in
/-- The part of a repeated matrix. -/
theorem submatrix_part_blockDiagonal (A : Matrix α α ℝ) :
    (blockDiagonal fun _ : ι => A).submatrix (fun x : {x : α × ι // Q x.1} => x.1) (fun x => x.1) =
      (blockDiagonal fun _ : ι =>
          A.submatrix (fun a : {a // Q a} => a.1) fun a : {a // Q a} => a.1).submatrix
        Equiv.prodSubtypeFstEquivSubtypeProd Equiv.prodSubtypeFstEquivSubtypeProd := by
  ext ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩
  simp [blockDiagonal_apply, Equiv.prodSubtypeFstEquivSubtypeProd]

/-- The determinant of a part of a repeated matrix. -/
theorem det_part_blockDiagonal (A : Matrix α α ℝ) :
    ((blockDiagonal fun _ : ι => A).submatrix (fun x : {x : α × ι // Q x.1} => x.1)
        fun x => x.1).det =
      (A.submatrix (fun a : {a // Q a} => a.1) fun a => a.1).det ^ Fintype.card ι := by
  rw [submatrix_part_blockDiagonal, det_submatrix_equiv_self, det_blockDiagonal, Finset.prod_const,
    Finset.card_univ]

/-- The signature of a part of a repeated matrix. -/
theorem signature_part_blockDiagonal (A : Matrix α α ℝ) :
    ((blockDiagonal fun _ : ι => A).submatrix (fun x : {x : α × ι // Q x.1} => x.1)
        fun x => x.1).signature =
      Fintype.card ι * (A.submatrix (fun a : {a // Q a} => a.1) fun a => a.1).signature := by
  rw [submatrix_part_blockDiagonal, _root_.BVBFV.signature_submatrix_equiv,
    signature_blockDiagonal_const]

/-- The Berezinian of a repeated matrix. -/
theorem parityBerezinian_blockDiagonal (d : α → ℤ) (A : Matrix α α ℝ) :
    parityBerezinian (fun x : α × ι => d x.1) (blockDiagonal fun _ : ι => A) =
      parityBerezinian d A ^ Fintype.card ι := by
  rw [parityBerezinian, parityBerezinian, det_part_blockDiagonal fun a => Even (d a),
    det_part_blockDiagonal fun a => Odd (d a), abs_pow, abs_pow, div_pow]

end Blocks

section Factor

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m₁ m : ℕ} (φ : Fin m₁ × ι ≃ Fin m)
  {de₁ : Fin m₁ → ℤ} {de : Fin m → ℤ} {q₁ : Matrix (Fin m₁) (Fin m₁) ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ}

/-- The square root of a power. -/
theorem sqrt_pow {x : ℝ} (hx : 0 ≤ x) (N : ℕ) : √(x ^ N) = √x ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx N), ih, pow_succ]

/-- **The Gaussian factor of repeated lines** is a power of that of the lines. -/
theorem gaussianFactor_components (hde : ∀ x, de (φ x) = de₁ x.1)
    (hq : q.submatrix φ φ = blockDiagonal fun _ => q₁)
    (heven : Even (Fintype.card {r // Even (de₁ r)}))
    (hodd : Even (Fintype.card {r // Odd (de₁ r)})) {B : ℝ} (hB : 0 ≤ B) :
    gaussianFactor de q (B ^ Fintype.card ι) = gaussianFactor de₁ q₁ B ^ Fintype.card ι := by
  have hcard : ∀ (Q : ℤ → Prop) [DecidablePred Q],
      Fintype.card {r // Q (de r)} = Fintype.card ι * Fintype.card {r // Q (de₁ r)} := fun Q _ => by
    rw [mul_comm, ← Fintype.card_prod, ← Fintype.card_congr (φ.subtypeEquiv
      (p := fun x => Q (de₁ x.1)) (q := fun r => Q (de r)) fun x => by rw [hde])]
    exact Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun r => Q (de₁ r)))
  have hpart : ∀ (Q : ℤ → Prop) [DecidablePred Q],
      (q.submatrix (fun r : {r // Q (de r)} => r.1) fun r => r.1).det =
          (q₁.submatrix (fun r : {r // Q (de₁ r)} => r.1) fun r => r.1).det ^ Fintype.card ι ∧
        (q.submatrix (fun r : {r // Q (de r)} => r.1) fun r => r.1).signature = Fintype.card ι *
          (q₁.submatrix (fun r : {r // Q (de₁ r)} => r.1) fun r => r.1).signature := fun Q _ => by
    let τ : {x : Fin m₁ × ι // Q (de₁ x.1)} ≃ {r // Q (de r)} :=
      φ.subtypeEquiv fun x => by rw [hde]
    have hτ : (q.submatrix (fun r : {r // Q (de r)} => r.1) fun r => r.1).submatrix τ τ =
        (blockDiagonal fun _ : ι => q₁).submatrix
          (fun x : {x : Fin m₁ × ι // Q (de₁ x.1)} => x.1) fun x => x.1 := by
      rw [← hq]
      rfl
    constructor
    · rw [← det_submatrix_equiv_self τ, hτ]
      convert det_part_blockDiagonal (ι := ι) (fun r => Q (de₁ r)) q₁ using 3
    · rw [← _root_.BVBFV.signature_submatrix_equiv _ τ, hτ]
      convert signature_part_blockDiagonal (ι := ι) (fun r => Q (de₁ r)) q₁ using 3
  obtain ⟨a, ha⟩ := heven.two_dvd
  obtain ⟨b, hb⟩ := hodd.two_dvd
  have hdiv : ∀ N k : ℕ, N * (2 * k) / 2 = N * k := fun N k => by
    rw [mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  rw [gaussianFactor, gaussianFactor, HahnSeries.single_pow, hcard fun z => Even z,
    hcard fun z => Odd z, ha, hb, hdiv, hdiv, Nat.mul_div_cancel_left _ two_pos,
    Nat.mul_div_cancel_left _ two_pos]
  congr 1
  · refine congrArg _ ?_
    rw [nsmul_eq_mul]
    push_cast
    ring
  · rw [gaussianNormalisation, gaussianNormalisation, (hpart fun z => Even z).1,
      (hpart fun z => Even z).2, (hpart fun z => Odd z).1, hcard fun z => Even z,
      hcard fun z => Odd z, ha, hb, hdiv, Nat.mul_div_cancel_left _ two_pos, abs_pow, abs_pow,
      sqrt_pow (abs_nonneg _), sqrt_pow (abs_nonneg _), sqrt_pow hB]
    simp only [mul_pow, ← Complex.exp_nat_mul, ← Complex.cpow_nat_mul, ← pow_mul]
    push_cast
    ring_nf

end Factor

open scoped Classical

section Fibre

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {ι : Type}

/-- The coordinates of several components are those of one, once for each. -/
def componentEquiv (ι β : Type) : (Bool × Unit × β) × ι ≃ Bool × ι × β where
  toFun x := (x.1.1, x.2, x.1.2.2)
  invFun y := ((y.1, (), y.2.2), y.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The vectors of one component, put into one of several. -/
theorem componentVector_componentEquiv {ρ : Type} (k : Bool) (i j : ι) (a : ρ → ℝ)
    (y : Bool × Unit × ρ) : componentVector k i a (componentEquiv ι ρ (y, j)) =
      if i = j then componentVector k () a y else 0 := by
  rw [componentVector_apply, componentVector_apply]
  by_cases h : i = j <;> simp [componentEquiv, h, eq_comm]

/-- A matrix on all components has that of one component in each. -/
theorem componentMatrix_componentEquiv {ρ ρ' : Type} (N : Bool → ρ' → ρ → ℝ) (x : Bool × Unit × ρ')
    (y : Bool × Unit × ρ) (i j : ι) :
    componentMatrix ι N (componentEquiv ι ρ' (x, i)) (componentEquiv ι ρ (y, j)) =
      if i = j then componentMatrix Unit N x y else 0 := by
  by_cases h : i = j <;> simp [componentMatrix, componentEquiv, h]

/-- The action couples only fields of one component. -/
theorem actionCoefficient_componentEquiv [DecidableEq Unit] (x y : Bool × Unit × W.Res) (i j : ι) :
    W.actionCoefficient (componentEquiv ι _ (x, i)) (componentEquiv ι _ (y, j)) =
      if i = j then W.actionCoefficient x y else 0 := by
  obtain ⟨_ | _, ⟨⟩, r⟩ := x <;> obtain ⟨_ | _, ⟨⟩, s⟩ := y <;>
    simp [ResidualSpace.actionCoefficient, componentEquiv, eq_comm]

variable [Fintype ι]

/-- The action on vectors of two components. -/
theorem actionValue_components [DecidableEq Unit] {v w : Bool × ι × W.Res → ℝ}
    {v₁ w₁ : Bool × Unit × W.Res → ℝ} {i j : ι} (hv : ∀ y k, v (componentEquiv ι _ (y, k)) = if i = k then v₁ y else 0)
    (hw : ∀ y k, w (componentEquiv ι _ (y, k)) = if j = k then w₁ y else 0) :
    actionValue W v w = if i = j then actionValue W v₁ w₁ else 0 := by
  have h : ∀ F : Bool × ι × W.Res → ℝ, ∑ y, F y = ∑ y : Bool × Unit × W.Res, ∑ k : ι,
      F (componentEquiv ι _ (y, k)) := fun F => by
    rw [← (componentEquiv ι W.Res).sum_comp, Fintype.sum_prod_type]
  simp only [actionValue, h, hv, hw, actionCoefficient_componentEquiv]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

variable (hM : IsResidualReduction W W' M) (hW' : ∀ a b, W'.differential a b = 0)

include hM hW'

/-- **The constant of a fibre integral over several components** is a power of that over one. -/
theorem fibreConstant_eq_pow {hd₁ : DecidableEq Unit} {hd : DecidableEq ι}
    {Ψ₁ : List (compositeSpace n P.N Unit W'.Res P.aPart W'.deg).Point → StateRing}
    {Ψ : List (compositeSpace n P.N ι W'.Res P.aPart W'.deg).Point → StateRing}
    {κ₁ κ : LaurentSeries ℂ}
    (h₁ : ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix Unit M) L
      (exp W.residualAction) Ψ₁ κ₁)
    (h : ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
      (exp W.residualAction) Ψ κ) : κ = κ₁ ^ Fintype.card ι := by
  obtain rfl : hd₁ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨S⟩ := exists_splitting hM
  obtain ⟨m₁, ⟨η₁⟩⟩ : ∃ m₁, Nonempty (Fin m₁ ≃ Bool × Unit × S.Index) :=
    ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨m, ⟨φ⟩⟩ : ∃ m, Nonempty (Fin m₁ × ι ≃ Fin m) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  let η := φ.symm.trans ((η₁.prodCongr (Equiv.refl ι)).trans (componentEquiv ι S.Index))
  have hS₁ := isStandardFrame Unit hM hW' S η₁
  have hS := isStandardFrame ι hM hW' S η
  obtain ⟨σ₁, hσ₁, heven, hdet⟩ := hS₁.exists_frameIndex h₁
  -- the frame of several components is that of one, once for each
  let Ξ : ((Bool × Unit × W'.Res) ⊕ Fin m₁ ⊕ Fin m₁) × ι ≃ (Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m :=
    (Equiv.sumProdDistrib _ _ _).trans ((componentEquiv ι W'.Res).sumCongr
      ((Equiv.sumProdDistrib _ _ _).trans (φ.sumCongr φ)))
  let σ := Ξ.symm.trans ((σ₁.prodCongr (Equiv.refl ι)).trans (componentEquiv ι W.Res))
  have hdeg : ∀ x : (Bool × ι × S.Index), S.lineDegree x = S.lineDegree (x.1, (), x.2.2) := by
    rintro ⟨_ | _, i, u⟩ <;> rfl
  have hη : ∀ r i, η (φ (r, i)) = componentEquiv ι _ (η₁ r, i) := fun r i => by simp [η]
  have hde : ∀ x, S.lineDegree (η (φ x)) = S.lineDegree (η₁ x.1) := fun ⟨r, i⟩ => by
    rw [hη, hdeg]
    rfl
  have hσ : ∀ z, Even (coordinateDegree W.deg (σ z)) ↔
      Even (frameDegree W'.deg (fun r => S.lineDegree (η r)) z) := fun z => by
    obtain ⟨⟨z, i⟩, rfl⟩ := Ξ.surjective z
    have h1 : σ (Ξ (z, i)) = componentEquiv ι _ (σ₁ z, i) := by simp [σ]
    rw [h1]
    refine (hσ₁ z).trans (iff_of_eq (congrArg Even ?_))
    rcases z with x | r | r
    · rfl
    · exact (hde (r, i)).symm
    · exact congrArg (-1 - ·) (hde (r, i)).symm
  have hline : ∀ (x : Bool × Unit × S.Index) i y j,
      S.line (componentEquiv ι _ (x, i)) (componentEquiv ι _ (y, j)) =
        (if i = j then S.line x y else 0) ∧
      S.conjugate (componentEquiv ι _ (x, i)) (componentEquiv ι _ (y, j)) =
        if i = j then S.conjugate x y else 0 := by
    rintro ⟨_ | _, ⟨⟩, u⟩ i y j <;> refine ⟨componentVector_componentEquiv _ _ _ _ _, ?_⟩ <;>
      refine (congrArg (_ * ·) (componentVector_componentEquiv _ _ _ _ _)).trans ?_ <;>
      by_cases hij : i = j <;> simp [hij, Splitting.conjugate]
  have hB : frameBerezinian W'.deg (fun r => S.lineDegree (η r)) σ (componentMatrix ι M)
      (fun r => S.line (η r)) (fun r => S.conjugate (η r)) =
        frameBerezinian W'.deg (fun r => S.lineDegree (η₁ r)) σ₁ (componentMatrix Unit M)
          (fun r => S.line (η₁ r)) (fun r => S.conjugate (η₁ r)) ^ Fintype.card ι := by
    rw [← parityBerezinian_eq_frameBerezinian, ← parityBerezinian_eq_frameBerezinian,
      ← parityBerezinian_submatrix_equiv Ξ, ← parityBerezinian_blockDiagonal]
    congr 1
    · funext ⟨z, i⟩
      rcases z with x | r | r
      exacts [rfl, hde (r, i), congrArg (-1 - ·) (hde (r, i))]
    · ext ⟨x, i⟩ ⟨y, j⟩
      have h1 : σ (Ξ (y, j)) = componentEquiv ι _ (σ₁ y, j) := by simp [σ]
      rw [submatrix_apply, of_apply, h1, blockDiagonal_apply, of_apply]
      rcases x with x | r | r
      · exact componentMatrix_componentEquiv M x (σ₁ y) i j
      · exact (congrFun (congrArg S.line (hη r i)) _).trans (hline _ _ _ _).1
      · exact (congrFun (congrArg S.conjugate (hη r i)) _).trans (hline _ _ _ _).2
  rw [hS₁.fibreConstant_eq σ₁ hσ₁ h₁, hS.fibreConstant_eq σ hσ h, hB]
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  refine gaussianFactor_components φ hde (Matrix.ext fun x y => ?_) heven
    (even_card_odd (fun r s => ⟨?_, fun h0 => ?_⟩) hdet) (div_nonneg (abs_nonneg _) (abs_nonneg _))
  · obtain ⟨r, i⟩ := x
    obtain ⟨s, j⟩ := y
    rw [submatrix_apply, of_apply, hη, hη, blockDiagonal_apply, of_apply]
    exact actionValue_components (fun y k => (hline _ _ _ _).1) fun y k => (hline _ _ _ _).1
  · exact actionValue_symm W _ _ (hS₁.degree_line r) (hS₁.degree_line s)
  · exact actionValue_eq_zero W _ _ (hS₁.degree_line r) (hS₁.degree_line s) h0

end Fibre

/-- **The torsion factor of a space of residual fields with several components** is the power of
that with one. -/
theorem isTorsionFactor_iff_pow {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P} {ι : Type}
    [Fintype ι] {κ : LaurentSeries ℂ} :
    W.IsTorsionFactor ι κ ↔ ∃ κ₁, W.IsTorsionFactor Unit κ₁ ∧ κ = κ₁ ^ Fintype.card ι := by
  constructor
  · rintro ⟨gf, c, M, Ψ₀, κ₀, hM, hF, hτ⟩
    obtain ⟨T, hT, hκ⟩ := isTorsionFactor_iff.1 hτ
    obtain ⟨Ψ₁, κ₁, h₁⟩ := exists_isFibreIntegral_exp (ι := Unit) hM
    have h0 : κ₁ ≠ 0 := fibreConstant_ne_zero
      (isSymplecticEmbedding_componentMatrix hM).1 h₁
    refine ⟨T * κ₁⁻¹, ⟨gf, c, M, Ψ₁, κ₁, hM, h₁, isTorsionFactor_iff.2 ⟨T, hT, ?_⟩⟩, ?_⟩
    · rw [inv_mul_cancel_right₀ h0, Fintype.card_unit, pow_one]
    · rw [mul_pow, ← hκ, fibreConstant_eq_pow hM (fun _ _ => rfl) h₁ hF, inv_pow,
        mul_inv_cancel_right₀ (pow_ne_zero _ h0)]
  · rintro ⟨κ₁, ⟨gf, c, M, Ψ₁, κ₀, hM, h₁, hτ⟩, rfl⟩
    obtain ⟨T, hT, hκ⟩ := isTorsionFactor_iff.1 hτ
    obtain ⟨Ψ, κ, h⟩ := exists_isFibreIntegral_exp (ι := ι) hM
    refine ⟨gf, c, M, Ψ, κ, hM, h, isTorsionFactor_iff.2 ⟨T, hT, ?_⟩⟩
    rw [fibreConstant_eq_pow hM (fun _ _ => rfl) h₁ h, ← mul_pow, hκ, Fintype.card_unit, pow_one]

end Supplements.ResidualTorsion
