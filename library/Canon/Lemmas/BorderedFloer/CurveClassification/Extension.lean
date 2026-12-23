/-
Reduced extendable type D structures on corners.
-/
import Canon.BorderedFloer.ExtendedTypeD
import Canon.Lemmas.BorderedFloer.CurveClassification.Corners

/-!
# Extensions on corners

The matrix on corners of a reduced structure runs strictly upwards, and the part at `U` of an
extension is a contracting homotopy for it.

## Main statements

* `BorderedFloer.CurveClassification.cornerMatrix_apply_eq_zero_of_isReduced`: strictly upwards.
* `BorderedFloer.CurveClassification.exists_contraction_of_isExtendable`: the homotopy.
-/

namespace BorderedFloer.CurveClassification

variable {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}

/-- A reduced structure has no entries within a side or from a side to a lower one. -/
theorem cornerMatrix_apply_eq_zero_of_isReduced (hN : N.IsReduced) {p q : Corner N}
    (h : ¬ p.side < q.side) : cornerMatrix N N N.δ p q = 0 := by
  obtain ⟨⟨x, k⟩, hx⟩ := p
  obtain ⟨⟨y, l⟩, hy⟩ := q
  simp only [Corner.side, not_lt] at h
  show (N.δ x y).1 k l = 0
  rcases lt_or_eq_of_le h with h' | h'
  · exact (N.δ x y).2.1 k l h'
  · subst h'
    obtain ⟨h0, h1⟩ := hN x y
    obtain ⟨-, h02, h13⟩ := (N.δ x y).2
    fin_cases l
    · exact h0
    · exact h1
    · exact h02 ▸ h0
    · exact h13 ▸ h1

/-- An entry of a product in the extended algebra. -/
theorem coe_extended_mul_apply (a b : extendedTorusSubalgebra) (k l : Fin 4) :
    (a * b).1 k l = ∑ m, a.1 k m * b.1 m l :=
  Matrix.mul_apply

/-- An entry of an idempotent of the extended algebra. -/
theorem coe_extended_ι_apply (i : ZMod 2) (k l : Fin 4) :
    (ExtendedTorusAlgebra.ι i).1 k l =
      if k = l ∧ sideIdem k = i then (1 : DualNumber (ZMod 2)) else 0 := by
  show algebraMap (ZMod 2) (DualNumber (ZMod 2)) ((TorusAlgebra.ι i).1 k l) = _
  rw [coe_ι_apply]
  split_ifs <;> simp

/-- An extended structure has no coefficients outside the corners of its idempotents. -/
theorem extended_apply_eq_zero (E : ExtendedTypeD G) {x y : G} {k l : Fin 4}
    (h : ¬ (E.idem x = sideIdem k ∧ E.idem y = sideIdem l)) : (E.δ x y).1 k l = 0 := by
  rw [← E.idem_mul_δ_mul_idem x y]
  simp only [coe_extended_mul_apply, coe_extended_ι_apply, ite_and, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h2.symm, h1.symm⟩ h

/-- An extendable structure has a contracting homotopy on corners. -/
theorem exists_contraction_of_isExtendable (hN : N.IsExtendable) :
    ∃ e : Matrix (Corner N) (Corner N) (ZMod 2),
      cornerMatrix N N N.δ * e + e * cornerMatrix N N N.δ = 1 := by
  obtain ⟨E, rfl⟩ := hN
  refine ⟨Matrix.of fun p q => TrivSqZeroExt.snd ((E.δ p.1.1 q.1.1).1 p.1.2 q.1.2), ?_⟩
  ext ⟨⟨x, k⟩, hx⟩ ⟨⟨z, l⟩, hz⟩
  have h := congrArg (fun a : extendedTorusSubalgebra => TrivSqZeroExt.snd (a.1 k l))
    (congrFun (congrFun E.δ_mul_δ x) z)
  have hU : TrivSqZeroExt.snd
      ((Matrix.diagonal (fun x => ExtendedTorusAlgebra.U * ExtendedTorusAlgebra.ι (E.idem x)) x z).1
        k l) = if (x, k) = (z, l) then (1 : ZMod 2) else 0 := by
    by_cases hxz : x = z
    · subst hxz
      rw [Matrix.diagonal_apply_eq, coe_extended_mul_apply]
      simp only [coe_extended_ι_apply, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      have hl : sideIdem l = E.idem x := hz.symm
      rw [if_pos hl]
      by_cases hkl : k = l
      · subst hkl
        simp [ExtendedTorusAlgebra.U, ExtendedTorusAlgebra.epsPart]
      · simp [ExtendedTorusAlgebra.U, ExtendedTorusAlgebra.epsPart, Matrix.one_apply_ne hkl, hkl]
    · simp [hxz]
  rw [hU] at h
  have hz0 : ∀ (y : G) (m : Fin 4), ¬ E.idem y = sideIdem m → (E.δ x y).1 k m = 0 :=
    fun y m hne => extended_apply_eq_zero E fun h' => hne h'.2
  simp only [Matrix.mul_apply (M := E.δ), AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply,
    coe_extended_mul_apply, TrivSqZeroExt.snd_sum] at h
  simp only [Matrix.add_apply, Matrix.one_apply, Subtype.mk.injEq]
  rw [← h, ← Fintype.sum_prod_type']
  erw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  have e := Finset.sum_subtype (F := inferInstanceAs (Fintype (Corner E.underlying)))
    (Finset.univ.filter fun r : G × Fin 4 => E.underlying.idem r.1 = sideIdem r.2)
    (p := fun r => E.underlying.idem r.1 = sideIdem r.2) (by simp)
    (fun r => TrivSqZeroExt.snd ((E.δ x r.1).1 k r.2 * (E.δ r.1 z).1 r.2 l))
  rw [Finset.sum_filter] at e
  refine Eq.trans ?_ (e.symm.trans (Finset.sum_congr rfl fun r _ => ?_))
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
    simp only [smul_eq_mul]
    rw [mul_comm (TrivSqZeroExt.fst ((E.δ r.1.1 z).1 r.1.2 l))]
    rfl
  · split_ifs with hr
    · rfl
    · rw [hz0 r.1 r.2 hr, zero_mul, TrivSqZeroExt.snd_zero]

end BorderedFloer.CurveClassification
