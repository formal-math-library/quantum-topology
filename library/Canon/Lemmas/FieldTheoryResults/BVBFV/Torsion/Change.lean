/-
The torsion half-density in other coordinates of the residual fields.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.Torsion.Pushforward

/-!
# Changes of residual coordinates

A reduction between spaces with equally many coordinates is a change of coordinates.  It multiplies
the half-density by the power `-1` of the Berezinian of its matrix on the `A`-fields, which is the
product over the form degrees `p` of `|det| ^ ((-1) ^ (p + 1))`.

## Main results

* `Supplements.ResidualTorsion.isTorsionFactor_change`: **the transformation law.**
-/

open scoped Manifold ContDiff
open Module BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV
open Matrix hiding one

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.ResidualTorsion

section Blocks

variable {T : Type} [Fintype T] [DecidableEq T]

/-- The determinant of a part of a matrix that keeps a degree. -/
theorem det_part_eq_prod {N : ℕ} {d : T → ℕ} (hd : ∀ t, d t < N) {A : Matrix T T ℝ}
    (hA : ∀ t t', A t t' ≠ 0 → d t = d t') (Q : ℕ → Prop) [DecidablePred Q] :
    (A.submatrix (fun t : {t // Q (d t)} => t.1) fun t => t.1).det =
      ∏ p ∈ Finset.range N, if Q p then (A.toSquareBlock d p).det else 1 := by
  have hB : (A.submatrix (fun t : {t // Q (d t)} => t.1) fun t => t.1).BlockTriangular
      fun t => d t.1 := fun t t' h => by_contra fun h' => h.ne' (hA _ _ h')
  rw [hB.det]
  refine (Finset.prod_subset (fun p hp => ?_) fun p _ hp => ?_).trans
    (Finset.prod_congr rfl fun p _ => ?_)
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_range.2 (hd t.1)
  · have : IsEmpty {t : {t // Q (d t)} // d t.1 = p} :=
      ⟨fun t => hp (Finset.mem_image.2 ⟨t.1, Finset.mem_univ _, t.2⟩)⟩
    exact det_isEmpty
  · split_ifs with hp
    · let E : {t : {t // Q (d t)} // d t.1 = p} ≃ {t // d t = p} :=
        { toFun := fun t => ⟨t.1.1, t.2⟩
          invFun := fun t => ⟨⟨t.1, by rw [t.2]; exact hp⟩, t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact det_submatrix_equiv_self E (A.toSquareBlock d p)
    · have : IsEmpty {t : {t // Q (d t)} // d t.1 = p} := ⟨fun t => hp (t.2 ▸ t.1.2)⟩
      exact det_isEmpty

/-- **The Berezinian of a matrix that keeps a degree**, by the determinants in each degree. -/
theorem inv_parityBerezinian_eq_prod {N : ℕ} {d : T → ℕ} (hd : ∀ t, d t < N) {A : Matrix T T ℝ}
    (hA : ∀ t t', A t t' ≠ 0 → d t = d t') : (parityBerezinian (fun t => (d t : ℤ)) A)⁻¹ =
      ∏ p ∈ Finset.range N, |(A.toSquareBlock d p).det| ^ ((-1 : ℤ) ^ (p + 1)) := by
  rw [parityBerezinian, inv_div, det_part_eq_prod hd hA fun p => Even (p : ℤ),
    det_part_eq_prod hd hA fun p => Odd (p : ℤ), Finset.abs_prod, Finset.abs_prod,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rcases p.even_or_odd with hp | hp
  · have hz : Even (p : ℤ) := (Int.even_coe_nat _).2 hp
    simp [hz, Int.not_odd_iff_even.2 hz, hp.add_one.neg_one_pow]
  · have hz : Odd (p : ℤ) := (Int.odd_coe_nat _).2 hp
    simp [hz, Int.not_even_iff_odd.2 hz, hp.add_one.neg_one_pow]

/-- The Berezinian of the transpose. -/
theorem parityBerezinian_transpose (d : T → ℤ) (A : Matrix T T ℝ) :
    parityBerezinian d Aᵀ = parityBerezinian d A := by
  rw [parityBerezinian, parityBerezinian, ← transpose_submatrix, ← transpose_submatrix,
    det_transpose, det_transpose]

/-- The Berezinian for the opposite parity is the inverse. -/
theorem parityBerezinian_odd (d : T → ℤ) (A : Matrix T T ℝ) :
    parityBerezinian (fun t => 1 - d t) A = (parityBerezinian d A)⁻¹ := by
  have hE : ∀ t, Even (1 - d t) ↔ Odd (d t) := fun t => by simp [Int.even_sub]
  have hO : ∀ t, Odd (1 - d t) ↔ Even (d t) := fun t => by simp [Int.odd_sub]
  rw [parityBerezinian, parityBerezinian, inv_div]
  exact congrArg₂ (fun a b : ℝ => |a| / |b|)
    (det_submatrix_equiv_self (Equiv.subtypeEquivRight hE)
      (A.submatrix (fun b : {b // Odd (d b)} => b.1) (fun b => b.1)))
    (det_submatrix_equiv_self (Equiv.subtypeEquivRight hO)
      (A.submatrix (fun b : {b // Even (d b)} => b.1) (fun b => b.1)))

end Blocks

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} (hM : IsResidualReduction W W' M) (e : W'.Res ≃ W.Res)
  (he : ∀ t, W.deg (e t) = W'.deg t)

include hM he

open Classical in
/-- The free action has a fibre integral along a change of coordinates, without lines, and its
constant is the power `-1` of the Berezinian of the matrix on the `A`-fields. -/
theorem exists_isFibreIntegral_change [hd₁ : DecidableEq Unit] :
    ∃ Ψ, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix Unit M) ⊥
      (exp (W.residualAction (ι := Unit))) Ψ (HahnSeries.single 0
        (((parityBerezinian (fun t => (W'.deg t : ℤ)) (of fun t t' => M true t (e t')))⁻¹ : ℝ) :
          ℂ)) := by
  obtain rfl : hd₁ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  let A : Bool → Matrix W'.Res W'.Res ℝ := fun k => of fun t t' => M k t (e t')
  have hA : ∀ k t t', A k t t' ≠ 0 → W'.deg t = W'.deg t' := fun k t t' h => by
    by_contra h'
    exact h (hM.1 k t (e t') fun h'' => h' ((he t').symm.trans h'').symm)
  have hAA : A true * (A false)ᵀ = 1 := by
    ext t t'
    rw [mul_apply, one_apply, ← hM.2.1 t t']
    exact e.sum_comp fun r => M true t r * M false t' r
  let σ : (Bool × Unit × W'.Res) ⊕ Fin 0 ⊕ Fin 0 ≃ Bool × Unit × W.Res :=
    (Equiv.sumEmpty _ _).trans
      ((Equiv.refl Bool).prodCongr ((Equiv.refl Unit).prodCongr e))
  have hσ : ∀ x, Even (coordinateDegree W.deg (σ x)) ↔
      Even (frameDegree W'.deg (fun r : Fin 0 => r.elim0) x) := by
    rintro (⟨_ | _, ⟨⟩, t⟩ | r | r)
    · exact iff_of_eq (congrArg (fun d : ℕ => Even ((d : ℤ) - 2)) (he t))
    · exact iff_of_eq (congrArg (fun d : ℕ => Even (1 - (d : ℤ))) (he t))
    · exact r.elim0
    · exact r.elim0
  have hdual : ∀ k t t', ∑ r, M k t r * M (!k) t' r = if t = t' then 1 else 0 := fun k t t' => by
    cases k
    · simpa only [Bool.not_false, mul_comm, eq_comm] using hM.2.1 t' t
    · exact hM.2.1 t t'
  have hspan : Submodule.span ℝ (Set.range (componentMatrix Unit M)) = ⊤ := by
    refine (Fintype.linearIndependent_iff.2 fun g hg => ?_ :
      LinearIndependent ℝ (componentMatrix Unit M)).span_eq_top_of_card_eq_finrank' ?_
    · rintro ⟨k, ⟨⟩, t⟩
      have h1 : ∀ r, ∑ t, g (k, (), t) * M k t r = 0 := fun r => by
        have := congrFun hg (k, (), r)
        simpa [Fintype.sum_prod_type, componentMatrix, Finset.sum_apply] using this
      have h2 : ∑ r, (∑ t, g (k, (), t) * M k t r) * M (!k) t r = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [h1, zero_mul]
      simp only [Finset.sum_mul, mul_assoc] at h2
      rw [Finset.sum_comm] at h2
      simpa [← Finset.mul_sum, hdual] using h2
    · rw [finrank_fintype_fun_eq_card, ← Fintype.card_congr σ]
      simp
  have hB : frameBerezinian W'.deg (fun r : Fin 0 => r.elim0) σ (componentMatrix Unit M)
      (fun r => r.elim0) (fun r => r.elim0) =
        (parityBerezinian (fun t => (W'.deg t : ℤ)) (A true))⁻¹ ^ 2 := by
    let ψ : W'.Res ⊕ W'.Res ≃ (Bool × Unit × W'.Res) ⊕ Fin 0 ⊕ Fin 0 :=
      { toFun := Sum.elim (fun t => Sum.inl (true, (), t)) fun t => Sum.inl (false, (), t)
        invFun := Sum.elim (fun x => if x.1 then Sum.inl x.2.2 else Sum.inr x.2.2)
          (Sum.elim (fun r => r.elim0) fun r => r.elim0)
        left_inv := by rintro (t | t) <;> rfl
        right_inv := by
          rintro (⟨_ | _, ⟨⟩, t⟩ | r | r)
          exacts [rfl, rfl, r.elim0, r.elim0] }
    have h1 : (Matrix.of fun z z' : (Bool × Unit × W'.Res) ⊕ Fin 0 ⊕ Fin 0 =>
        (Sum.elim (componentMatrix Unit M) (Sum.elim (fun r => r.elim0) fun r => r.elim0) z
          (σ z') : ℝ)).submatrix ψ ψ = fromBlocks (A true) 0 0 (A false) := by
      ext (t | t) (t' | t') <;> simp [ψ, σ, componentMatrix, A]
    have h2 : parityBerezinian (fun t => (W'.deg t : ℤ)) (A true) *
        parityBerezinian (fun t => (W'.deg t : ℤ)) (A false) = 1 := by
      rw [← parityBerezinian_eq_one (fun t => (W'.deg t : ℤ)) hAA,
        parityBerezinian_mul fun t t' h => by rw [hA true t t' h], parityBerezinian_transpose]
    have h3 : ∀ t, Even ((W'.deg t : ℤ) - 2) ↔ Even (W'.deg t : ℤ) := fun t => by simp
    rw [← parityBerezinian_eq_frameBerezinian, ← parityBerezinian_rename ψ, h1, sq]
    refine (parityBerezinian_fromBlocks _ _ _).trans (congrArg₂ (· * ·)
      (parityBerezinian_odd (fun t => (W'.deg t : ℤ)) (A true)) ?_)
    exact (parityBerezinian_congr h3 (A false)).trans (eq_inv_of_mul_eq_one_right h2)
  obtain ⟨Ψ, hΨ, -⟩ := exists_isFibreIntegral_of_frame (ι := Unit) hM
    (de := fun r : Fin 0 => r.elim0) (e := fun r => r.elim0) (f := fun r => r.elim0) σ
    (fun r => r.elim0) (fun r => r.elim0) (fun r => r.elim0)
    (by simpa [Set.range_eq_empty] using hspan) hσ (by simp) (by simp)
    (fun r => r.elim0) (R := one) one_mem (fun y y' => by simp [one]) fun K l =>
      ⟨0, fun res hres => by
        rw [one, if_neg (by rw [List.length_append, List.length_map]; omega), map_zero]⟩
  rw [mul_one', Set.range_eq_empty, Submodule.span_empty, hB, gaussianFactor] at hΨ
  refine ⟨Ψ, ?_⟩
  have h0 : 0 ≤ parityBerezinian (fun t => (W'.deg t : ℤ)) (A true) :=
    div_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [Real.sqrt_sq (inv_nonneg.2 h0)] at hΨ
  simpa [gaussianNormalisation, Matrix.signature, Matrix.posInertia, Matrix.negInertia,
    Matrix.charpoly, Matrix.det_isEmpty] using hΨ

open Classical in
/-- **The transformation law**: a change of the residual coordinates multiplies the half-density by
the product over the form degrees `p` of `|det| ^ ((-1) ^ (p + 1))` for the matrices on the
`A`-fields. -/
theorem isTorsionFactor_change {κ : LaurentSeries ℂ} (h : W.IsTorsionFactor Unit κ) :
    W'.IsTorsionFactor Unit (κ * HahnSeries.single 0 ((∏ p ∈ Finset.range (n + 2),
      |((of fun t t' => M true t (e t')).toSquareBlock W'.deg p).det| ^ ((-1 : ℤ) ^ (p + 1)) : ℝ) :
        ℂ)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_isFibreIntegral_change hM e he
  rw [inv_parityBerezinian_eq_prod (fun t => Nat.lt_succ_of_le (W'.deg_le t)) fun t t' h => ?_]
    at hΨ
  · exact isTorsionFactor_mul hM h ⟨_, hΨ⟩
  · by_contra h'
    exact h (hM.1 true t (e t') fun h'' => h' ((he t').symm.trans h'').symm)

end Supplements.ResidualTorsion
