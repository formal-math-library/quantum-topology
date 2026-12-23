import Canon.Anyon.MeasurementOnly.Layout
import Canon.Lemmas.Anyon.MeasurementOnly.FourPoints
import Canon.Lemmas.Anyon.MeasurementOnly.ThreeProjections
import Canon.Lemmas.FSymbol.Fibonacci

/-!
# The two sides of an anyon between the ends of a segment

If the square of the braiding of `a` with itself is no scalar, the vacuum projection along the
segment from the second anyon of the row `a, ā, a, a` to the fourth differs with the side on which
the segment passes the third. The Fibonacci anyon is an example.

## Main results

* `FSymbol.Fibonacci.Fib.braiding_tau_sq_ne_smul`: the double braiding of `τ` with itself is no
  scalar.
* `Anyon.segmentProj_ne_curveProj_below`: the two projections differ.
* `Anyon.pairInRow_comp_segmentProj_ne`: the pair created between the computational anyons is not in
  the vacuum of that segment.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace FSymbol.Fibonacci

attribute [local instance] Fib.isFusion

/-- The double braiding of `τ` with itself takes different values on the two channels. -/
theorem Fib.braiding_tau_sq_ne_smul (z : ℂ) :
    (β_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom ≫
      (β_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom ≠ z • 𝟙 _ := by
  intro h
  have hval : ∀ u : Fin 2, fusion 1 1 u →
      z = rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 u ^ 2 := by
    intro u hu
    have hv := FusionMat.vec_braidHom (k := ℂ) symmFusion (rSymbol (zeta ^ 6) (zeta ^ 3)) 1 1 u
    change (Fib.realization complexDatum).v 1 1 u ≫
      (β_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom =
        rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 u • (Fib.realization complexDatum).v 1 1 u at hv
    have hv' : z • (Fib.realization complexDatum).v 1 1 u =
        rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 u ^ 2 • (Fib.realization complexDatum).v 1 1 u := by
      have hl := (congrArg ((Fib.realization complexDatum).v 1 1 u ≫ ·) h).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv).trans
          ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg (_ • ·) hv))))
      rw [sq, mul_smul]
      exact ((Linear.comp_smul _ _ _ ((Fib.realization complexDatum).v 1 1 u) z (𝟙 _)).trans
        (congrArg (z • ·) (Category.comp_id _))).symm.trans hl
    rw [← sub_eq_zero, ← sub_smul] at hv'
    rcases smul_eq_zero.1 hv' with h0 | h0
    · exact sub_eq_zero.1 h0
    · have h4 := (Fib.realization complexDatum).coeff_id u
      rw [← (Fib.realization complexDatum).v_w 1 1 u hu, h0, Limits.zero_comp,
        FSymbol.Realization.coeff_zero] at h4
      exact absurd h4 zero_ne_one
  have h0 := (hval 0 (by decide)).symm.trans (hval 1 (by decide))
  simp [rSymbol, fusion] at h0
  have h5 := zeta_pow_five
  have h6 : zeta ^ 6 = -zeta := by rw [pow_succ, h5, neg_one_mul]
  have hne : zeta ≠ 0 := by
    intro h'
    rw [h'] at h5
    norm_num at h5
  have h4' : zeta ^ 4 = 1 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hne) ?_
    rw [mul_one]
    linear_combination (-1 : ℂ) * h0 + (zeta ^ 6 - zeta) * h6
  have h1 : zeta = -1 := by linear_combination h5 - zeta * h4'
  exact zeta_ne_neg_one h1

end FSymbol.Fibonacci

namespace Anyon

open Measurement (atFirst pairFirst)
open Braid (BraidGroup)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  [IsCStarFusion C] {a : C} [Simple a]

/-- The vacuum projection along the segment from the second to the fourth anyon of the row, which
passes behind the third, is not that of the curve in front of it, if the double braiding of `a` with
itself is no scalar. -/
theorem segmentProj_ne_curveProj_below (p : UnitaryDual a)
    (hβ : ∀ z : ℂ, (β_ a a).hom ≫ (β_ a a).hom ≠ z • 𝟙 _) :
    segmentProj (SimpleClass.unit ℂ C) (rowCharges p) 1 3 ≠
      curveProj (SimpleClass.unit ℂ C) ((BraidGroup.σ (2 : Fin 3), (1 : Fin 3)) : PairCurve 4)
        (rowCharges p) := by
  intro h
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨τ, hτ, hov⟩ := exists_overlap_scalar a
  obtain ⟨-, -, m32⟩ := pairInRow_overlaps p (hov p)
  obtain ⟨-, v2, v3⟩ := pairInRow_values p
  -- the pair between the computational anyons, and the crossing of the last two anyons
  let F : a ⊗ (a ⊗ 𝟙_ C) ⟶ a ⊗ (p.dual ⊗ (a ⊗ (a ⊗ 𝟙_ C))) :=
    a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C)
  let S := a ◁ p.dual ◁ atFirst (β_ a a).hom (𝟙_ C)
  let S' := a ◁ p.dual ◁ atFirst (β_ a a).inv (𝟙_ C)
  have hSS' : S ≫ S' = 𝟙 _ := by
    simp only [S, S', ← MonoidalCategory.whiskerLeft_comp, Measurement.atFirst_comp,
      Iso.hom_inv_id, Measurement.atFirst_id, MonoidalCategory.whiskerLeft_id]
  have hS'S : S' ≫ S = 𝟙 _ := by
    simp only [S, S', ← MonoidalCategory.whiskerLeft_comp, Measurement.atFirst_comp,
      Iso.inv_hom_id, Measurement.atFirst_id, MonoidalCategory.whiskerLeft_id]
  have hdS : dagger S = S' := by
    simp only [S, S', IsUnitaryFusion.dagger_whiskerLeft, Measurement.dagger_atFirst,
      IsUnitaryBraidedFusion.dagger_braiding]
  have hdS' : dagger S' = S := by rw [← hdS, dagger_dagger]
  have hF : F ≫ dagger F = 𝟙 _ := Measurement.whiskerLeft_comp_dagger
    (Measurement.pairFirst_comp_dagger p.unitPair'_isometry _)
  have hτF : F ≫ S' ≫ dagger F = starRingEnd ℂ τ • 𝟙 _ := by
    rw [v2, v3] at m32
    exact (Category.assoc F S' (dagger F)).symm.trans m32
  have hτF' : F ≫ S ≫ dagger F = τ • 𝟙 _ := by
    have := congrArg dagger hτF
    simpa only [dagger_comp, dagger_dagger, hdS', dagger_smul, dagger_id, Complex.conj_conj,
      Category.assoc] using this
  -- the two projections are those on the pair moved behind and in front of the third anyon
  have heq : dagger (F ≫ S') ≫ F ≫ S' = dagger (F ≫ S) ≫ F ≫ S := by
    have hb : ∀ i, rowCharges p (BraidGroup.toPerm 4 (BraidGroup.σ (2 : Fin 3)) i) =
        rowCharges p i := fun i => by
      rw [BraidGroup.toPerm_σ_eq_swap]; fin_cases i <;> rfl
    have hb' : ∀ i, rowCharges p (BraidGroup.toPerm 4 (BraidGroup.σ (2 : Fin 3))⁻¹ i) =
        rowCharges p i := fun i => by
      rw [map_inv, BraidGroup.toPerm_σ_eq_swap, Equiv.swap_inv]; fin_cases i <;> rfl
    have h3 := segmentProj_eq p (x := 3) (by decide)
    rw [v3] at h3
    refine h3.symm.trans (h.trans ((curveProj_of_fix _ _ _ _ hb hb').trans ?_))
    refine (conj_proj (adjacentProj_eq p) (dagger_braidMor _ _ _ hb hb')).trans ?_
    exact congrArg (fun f => dagger (F ≫ f) ≫ F ≫ f) (braidMor_last p hb hb').1
  have hK : F ≫ S' = (F ≫ S' ≫ S' ≫ dagger F) ≫ F ≫ S := by
    calc F ≫ S' = F ≫ S' ≫ dagger (F ≫ S') ≫ F ≫ S' := by
          rw [dagger_comp, hdS', Category.assoc, reassoc_of% hS'S, reassoc_of% hF]
      _ = _ := by rw [heq, dagger_comp, hdS]; simp only [Category.assoc]
  set c := τ⁻¹ * starRingEnd ℂ τ with hc
  have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero hτ) (by simpa using hτ)
  have hKc : F ≫ S' ≫ S' ≫ dagger F = c • 𝟙 _ := by
    have h1 := congrArg (· ≫ dagger F) hK
    simp only [Category.assoc, hτF, hτF', Linear.comp_smul, Category.comp_id] at h1
    rw [hc, mul_smul, h1, inv_smul_smul₀ hτ]
  have h2 : F ≫ S' ≫ S' = c • F := by
    have h1 := congrArg (· ≫ S') hK
    rw [hKc] at h1
    simpa only [Category.assoc, Linear.smul_comp, Category.id_comp, hSS', Category.comp_id] using h1
  have h3 : pairFirst p.unitPair' (a ⊗ 𝟙_ C) ≫
      p.dual ◁ atFirst ((β_ a a).inv ≫ (β_ a a).inv) (𝟙_ C) =
        c • pairFirst p.unitPair' (a ⊗ 𝟙_ C) := by
    refine Measurement.eq_of_whiskerLeft_eq p.unitPair'_isometry ?_
    rw [← Measurement.atFirst_comp, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      MonoidalLinear.whiskerLeft_smul]
    exact h2
  have h4 := Measurement.eq_smul_of_atFirst_unit
    (Measurement.eq_smul_of_pairFirst_comp p.exactPairing p.unitPair'_isometry h3)
  refine hβ c⁻¹ ?_
  calc (β_ a a).hom ≫ (β_ a a).hom
      = c⁻¹ • ((β_ a a).hom ≫ (β_ a a).hom ≫ (c • 𝟙 (a ⊗ a))) := by
        rw [Linear.comp_smul, Category.comp_id, Linear.comp_smul, inv_smul_smul₀ hc0]
    _ = c⁻¹ • 𝟙 _ := by
        rw [← h4, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- The pair created between the computational anyons is not sure to be in the vacuum of the segment
from its `ā` to the last anyon, if the braiding of `a` with itself is no scalar. -/
theorem pairInRow_comp_segmentProj_ne (p : UnitaryDual a)
    (hβ : ∀ z : ℂ, (β_ a a).hom ≠ z • 𝟙 _) :
    pairInRow p 2 ≫ segmentProj (SimpleClass.unit ℂ C) (rowCharges p) 1 3 ≠ pairInRow p 2 := by
  have hs : segmentProj (SimpleClass.unit ℂ C) (rowCharges p) 1 3 =
      curveProj (SimpleClass.unit ℂ C) (((BraidGroup.σ (2 : Fin 3))⁻¹, (1 : Fin 3)) : PairCurve 4)
        (rowCharges p) := by
    simp [segmentProj, segmentBraid]
  rw [hs, (pairInRow_values p).2.1]
  exact middlePair_comp_curveProj_ne hβ p

end Anyon
