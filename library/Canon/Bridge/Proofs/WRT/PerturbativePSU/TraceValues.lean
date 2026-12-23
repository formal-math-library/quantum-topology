/-
The values of the traces of the symmetrised integral in the colours of sl_n.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.WRT.PerturbativePSU.ColouredTraceValue
import Canon.Bridge.Proofs.WRT.PerturbativePSU.DiagonalLinks
import Canon.Lemmas.LieSuper.SlTrace.WeylColours

/-!
# The values of the traces of `σ Ž`

The Weyl denominator times the traces is the same at a point with decreasing entries and at the
one with the entries reversed, where it is the value of the coloured invariant.

## Main results

* `WRT.hasTraceValues`
-/

noncomputable section

open Finset Canon CartanDatum LusztigSpecialisation OhtsukiGauss Jacobi SlTrace
open scoped Manifold

namespace WRT

variable {m : ℕ}

/-- **The values of the traces**: those of the coloured invariants of the closures. -/
theorem hasTraceValues [NeZero m] : HasTraceValues m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne m)
  intro n r N T L hT hTL fr hfr hn β lab hlab b hb w _ t ht
  obtain ⟨word, rfl⟩ := BraidGroup.ofWord_surjective β
  set L₀ := (typeA (m + 1)).weightDenominator
  have hL₀ : (L₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (typeA (m + 1)).weightDenominator_pos.ne'
  set s : (LaurentSeries ℂ)ˣ := Units.map (HahnSeries.ofPowerSeries ℤ ℂ).toMonoidHom
    (QuantumGroup.quantizedEnveloping.expUnit ((2 * L₀ : ℂ)⁻¹))
  have hD := (QuantumGroup.CartanDatum.typeA (m + 1)).isFiniteType_toOther
    (QuantumGroup.CartanDatum.isFiniteType_typeA _)
  obtain ⟨y, hy⟩ := exists_isColouredInvariant_weylModule (D := typeA (m + 1)) w hD (s := s) rfl
    (BraidGroup.ofWord word) lab fun p => (hlab.apply_eq_iff _ _).2 ⟨-1, by simp⟩
  obtain ⟨e, he, helab⟩ := Braid.exists_isFramedClosure_of_isLabelledClosure hlab (Equiv.refl _)
    (L := L.toSphere) ((congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L.toLink)).symm ▸
      Knot.Link.IsotopicB.refl L.toLink.toSphere)
    fun c => (hn c).symm
  -- the point with the entries reversed
  choose u hu using fun x : Colour r => MvPolynomial.exists_cartanCoordinates (K := ℂ)
    fun i : Fin (m + 1) => -((w x i : ℂ) + 1)
  let t' : Colour r × Fin (m + 1 + 1 - 1) → ℂ := fun p => u p.1 p.2
  have hu' : ∀ (x : Colour r) (i : Fin (m + 1)),
      ∑ j, t' (x, j) * MvPolynomial.cartanVector ℂ i.castSucc j -
        ∑ j, t' (x, j) * MvPolynomial.cartanVector ℂ i.succ j = -((w x i : ℂ) + 1) := hu
  have hrev : ∀ (x : Colour r) (i : Fin (m + 1 + 1)),
      ∑ j, t' (x, j) * MvPolynomial.cartanVector ℂ i j =
        ∑ j, t (x, j) * MvPolynomial.cartanVector ℂ (Fin.rev i) j := fun x => congrFun <| by
    refine MvPolynomial.eq_of_sum_eq_of_sub_succ_eq ?_ fun i => ?_
    · exact ((MvPolynomial.sum_cartanCombination _).trans
        (MvPolynomial.sum_cartanCombination fun j => t (x, j)).symm).trans
        (Equiv.sum_comp Fin.revPerm fun i => ∑ j, t (x, j) * MvPolynomial.cartanVector ℂ i j).symm
    · rw [Fin.rev_castSucc, Fin.rev_succ]
      have h := ht x i.rev
      rw [Fin.rev_rev] at h
      linear_combination hu' x i + h
  refine ⟨s ^ L₀, s, y, rfl, ?_, hy, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← pow_mul, Units.val_pow_eq_pow_val, Units.coe_map]
    change HahnSeries.ofPowerSeries ℤ ℂ _ ^ _ = _
    rw [← map_pow, QuantumGroup.quantizedEnveloping.expUnit_val, ← map_pow,
      PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
    rw [show ((L₀ * 2 : ℕ) : ℂ) * (2 * L₀ : ℂ)⁻¹ = 1 by push_cast; field_simp]
    simp
  · have key := ofPowerSeries_eval_weylDenominator_mul_traceColours_symmetrizedIntegral b hb w t'
      (fun x i => by linear_combination -(hu' x i)) hT hTL he helab (s := s) rfl hy
    rw [eval_rhoVector_vandermondeProd] at key
    rw [← key]
    congr 1
    ext d
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact (eval_weylDenominator_mul_eq (traceColours_monomial_one fun a => (b a).1)
      (fun e x σ => rename_tracePolynomial (fun a => (b a).1) σ
        (MvPolynomial.monomial (MvPolynomial.colourPart e x) 1))
      (fun _ => Fin.revPerm) hrev _).symm

end WRT

end
