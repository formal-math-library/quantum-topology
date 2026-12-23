/-
The curves joining translations in the cosets of a split loop group.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Uniqueness

/-!
# Curves through translations

For a root `i` and `e < ⟨i, x⟩` the points `x_i(c t^e) t^x` of `G(k((t)))/G(k⟦t⟧)` form an
affine line, and in the coordinate `1/c` they are points of the line through
`t^(x - (⟨i, x⟩ - e) i^∨)` of the opposite root.  So the closure of the first line contains that
translation.

## Main results

* `HopfAlgebra.CellDatum.exists_curve`: the identity between the two lines.
* `HopfAlgebra.CellDatum.single_mem_loopRoot`: their root points are in the filtration.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The monomial root point `x_i(c t^e)` lies in the filtration step `e`. -/
theorem single_mem_loopRoot (i : ι) (e : ℤ) (c : k) :
    D.x i (HahnSeries.single e c) ∈ D.loopRoot i e :=
  D.x_mem_loopRoot (single_mem_degreeGE e c)

/-- Moving a monomial root point past a translation. -/
theorem single_mul_tpow (i : ι) (e : ℤ) (c : k) (x : Y) :
    D.x i (HahnSeries.single e c) * D.tpow (ofAdd x) =
      D.tpow (ofAdd x) * D.x i (HahnSeries.single (e - D.P.root' i x) c) := by
  have h := D.tor_x (cocharacterPoint (D.P.toLinearMap.flip x) (unitT k)) i
    (HahnSeries.single (e - D.P.root' i x) c)
  have he : cocharacterPoint (D.P.toLinearMap.flip x) (unitT k) (ofAdd (D.P.root i)) =
      HahnSeries.single (D.P.root' i x) (1 : k) := by
    rw [← coe_unitT_zpow]
    rfl
  rw [he, HahnSeries.single_mul_single, add_sub_cancel, one_mul] at h
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

variable [Infinite k] [D.P.IsReduced]

/-- A point of the line of `i` at `t^x` is a point of the line of the opposite root at the other
end. -/
theorem exists_curve (i : ι) : ∃ d : k, ∀ (x : Y) (e : ℤ), e < D.P.root' i x → ∀ c : k, c ≠ 0 →
    (D.x (D.opp i) (HahnSeries.single (-e) (d * c⁻¹)) *
        D.tpow (ofAdd (x - (D.P.root' i x - e) • D.P.coroot i)))⁻¹ *
      (D.x i (HahnSeries.single e c) * D.tpow (ofAdd x)) ∈
        (ArcGroup.toLoopGroup k H k).range := by
  obtain ⟨d, hd⟩ := D.exists_x_eq i
  refine ⟨d, fun x e he c hc => ?_⟩
  set m := D.P.root' i x with hm
  set p := m - e with hp
  set cu : (LaurentSeries k)ˣ :=
    Units.map (algebraMap k (LaurentSeries k) : k →* LaurentSeries k) (Units.mk0 c hc) with hcu
  set u : (LaurentSeries k)ˣ := cu * unitT k ^ (-p) with hu
  have halg : ∀ (a : k) (n : ℤ), algebraMap k (LaurentSeries k) a *
      ((unitT k ^ n : (LaurentSeries k)ˣ) : LaurentSeries k) = HahnSeries.single n a := by
    intro a n
    rw [coe_unitT_zpow, ← AlgHom.commutes (ofPowerSeriesAlgHom k k) a, PowerSeries.algebraMap_eq]
    change HahnSeries.ofPowerSeries ℤ k (PowerSeries.C a) * _ = _
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
      mul_one]
  have hval : (u : LaurentSeries k) = HahnSeries.single (e - m) c := by
    rw [hu, Units.val_mul, hcu, Units.coe_map, show -p = e - m by omega]
    exact halg c _
  have hinv : ((u⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) = HahnSeries.single p c⁻¹ := by
    rw [hu, mul_inv, ← zpow_neg, neg_neg, hcu, ← map_inv, Units.val_mul, Units.coe_map,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    exact halg _ _
  have hK : D.x (D.opp i) (↑u⁻¹ : LaurentSeries k) ∈ (ArcGroup.toLoopGroup k H k).range := by
    rw [hinv]
    exact D.loopRoot_le_range (by omega) (D.single_mem_loopRoot _ p _)
  have hcot : D.cotor i u = D.cotor i cu * D.tpow (ofAdd (-(p • D.P.coroot i))) := by
    rw [hu, cotor_mul]
    refine congrArg _ ?_
    change D.tor _ = D.tor _
    refine congrArg _ (MonoidHom.ext fun y => ?_)
    simp only [cocharacterPoint, MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply,
      ← zpow_mul]
    refine congrArg (fun n : ℤ => ((unitT k ^ n : (LaurentSeries k)ˣ) : LaurentSeries k)) ?_
    simp
  have hck : D.cotor i cu ∈ D.torusArcs := D.cotor_mem_torusArcs i
    (by rw [hcu, Units.coe_map]; exact algebraMap_mem_degreeGE _)
    (by rw [hcu, ← map_inv, Units.coe_map]; exact algebraMap_mem_degreeGE _)
  have hmove : D.tpow (ofAdd x) * D.x (D.opp i) (HahnSeries.single p (d * c⁻¹)) =
      D.x (D.opp i) (HahnSeries.single (-e) (d * c⁻¹)) * D.tpow (ofAdd x) := by
    have hopp : D.P.root' (D.opp i) x = -m := by
      rw [hm, RootPairing.root', opp, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self, map_neg]
      rfl
    rw [D.single_mul_tpow, hopp, show -e - -m = p by omega]
  set κ := D.cotor i cu
  set T' := D.tpow (ofAdd (-(p • D.P.coroot i)))
  have hcomm : κ * T' = T' * κ :=
    (mul_inv_eq_iff_eq_mul.1 (D.tpow_torusArcs (-(p • D.P.coroot i)) hck)).symm
  have key : D.x i (HahnSeries.single e c) * D.tpow (ofAdd x) =
      D.x (D.opp i) (HahnSeries.single (-e) (d * c⁻¹)) *
        D.tpow (ofAdd (x - p • D.P.coroot i)) *
          (κ * D.w i * D.x (D.opp i) (↑u⁻¹ : LaurentSeries k)) := by
    have hsplit : D.tpow (ofAdd (x - p • D.P.coroot i)) = D.tpow (ofAdd x) * T' := by
      rw [← map_mul, ← ofAdd_add, ← sub_eq_add_neg]
    have hdu : algebraMap k (LaurentSeries k) d * (↑u⁻¹ : LaurentSeries k) =
        HahnSeries.single p (d * c⁻¹) := by
      rw [hinv, ← halg c⁻¹ p, ← mul_assoc, ← map_mul, halg]
    rw [D.single_mul_tpow, ← hm, ← hval, hd, hdu, hcot, hcomm, hsplit,
      ← mul_assoc (D.x (D.opp i) (HahnSeries.single (-e) (d * c⁻¹))), ← hmove]
    simp only [mul_assoc]
  rw [key, ← mul_assoc, inv_mul_cancel, one_mul]
  exact mul_mem (mul_mem (D.torusArcs_le_range hck) (D.w_mem_range i)) hK

end HopfAlgebra.CellDatum
