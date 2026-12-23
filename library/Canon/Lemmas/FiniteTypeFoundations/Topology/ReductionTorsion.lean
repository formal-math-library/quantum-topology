/-
Torsion in homology, detected one degree higher after reduction.
-/
import Canon.Lemmas.SingularHomology.CoefficientChange
import Mathlib.Data.ZMod.Basic

/-!
# Torsion and reduction modulo `m`

The short exact sequence `0 → ℤ → ℤ → ℤ/m → 0` of coefficients gives the Bockstein sequence: a
class of `H_n(X; ℤ)` killed by `m` comes from `H_{n+1}(X; ℤ/m)`.  Only the vanishing form is
proved, on chains: if every cycle modulo `m` of degree `n + 1` bounds, then no nonzero class of
degree `n` is killed by `m`.

## Main results

* `FiniteTypeFoundations.eq_zero_of_nsmul_eq_zero_of_subsingleton_homology`: no `m`-torsion in
  degree `n` when the homology modulo `m` of degree `n + 1` vanishes.
-/

open CategoryTheory AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations

variable (X : Type) [TopologicalSpace X] (m n : ℕ)

/-- Every chain modulo `m` is the reduction of an integral chain. -/
theorem changeCoeff_zmod_surjective :
    Function.Surjective (singularChainComplexB.changeCoeff (Int.castRingHom (ZMod m)) X n) := by
  intro y
  obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective (Int.castRingHom (ZMod m)) (map_zero _)
    ZMod.intCast_surjective (singularChainLinearEquivFinsupp (ZMod m) X n y)
  refine ⟨(singularChainLinearEquivFinsupp ℤ X n).symm c, ?_⟩
  change (singularChainLinearEquivFinsupp (ZMod m) X n).symm
    (Finsupp.mapRange (Int.castRingHom (ZMod m)) (map_zero _)
      (singularChainLinearEquivFinsupp ℤ X n
        ((singularChainLinearEquivFinsupp ℤ X n).symm c))) = y
  rw [LinearEquiv.apply_symm_apply, hc, LinearEquiv.symm_apply_apply]

variable {X m n} in
/-- An integral chain which reduces to zero modulo `m` is `m` times a chain. -/
theorem exists_nsmul_eq_of_changeCoeff_zmod_eq_zero
    {x : (singularChainComplexB ℤ X).X n}
    (h : singularChainComplexB.changeCoeff (Int.castRingHom (ZMod m)) X n x = 0) :
    ∃ v, x = (m : ℤ) • v := by
  let e := singularChainLinearEquivFinsupp ℤ X n
  have h0 : Finsupp.mapRange (Int.castRingHom (ZMod m)) (map_zero _) (e x) = 0 :=
    (singularChainLinearEquivFinsupp (ZMod m) X n).symm.map_eq_zero_iff.1 h
  refine ⟨e.symm (Finsupp.mapRange (· / (m : ℤ)) (Int.zero_ediv _) (e x)),
    e.injective (Finsupp.ext fun σ => ?_)⟩
  have hσ : (m : ℤ) ∣ e x σ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using DFunLike.congr_fun h0 σ)
  rw [map_zsmul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
    smul_eq_mul, Int.mul_ediv_cancel' hσ]

variable {X m n} in
/-- **No `m`-torsion below a degree without homology modulo `m`.** -/
theorem eq_zero_of_nsmul_eq_zero_of_subsingleton_homology (hm : m ≠ 0)
    (h : Subsingleton ((singularChainComplexB (ZMod m) X).homology (n + 1)))
    (z : (singularChainComplexB ℤ X).homology n) (hz : (m : ℤ) • z = 0) : z = 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ n z
  have hmx : IsCycle ℤ (singularChainComplexB ℤ X) n ((m : ℤ) • x) := by
    rw [← int_smul_eq_zsmul ((singularChainComplexB ℤ X).X n).isModule]
    exact hx.smul ℤ n (m : ℤ)
  obtain ⟨w, hw⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ n _ hmx (by
    rw [← int_smul_eq_zsmul ((singularChainComplexB ℤ X).X n).isModule]
    exact (cycleClass_smul ℤ n (m : ℤ) x hx).trans ((int_smul_eq_zsmul _ _ _).trans hz))
  -- the reduction of `w` is a cycle, hence a boundary
  let ρ := fun k => singularChainComplexB.changeCoeff (Int.castRingHom (ZMod m)) X k
  have hwc : IsCycle (ZMod m) (singularChainComplexB (ZMod m) X) (n + 1) (ρ (n + 1) w) := by
    rw [isCycle_succ_iff, ← singularChainComplexB.changeCoeff_d, hw]
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod m), Int.cast_natCast, ZMod.natCast_self,
      zero_smul]
  obtain ⟨u, hu⟩ := exists_d_eq_of_cycleClass_eq_zero (ZMod m) (n + 1) _ hwc
    (Subsingleton.elim _ _)
  obtain ⟨u', rfl⟩ := changeCoeff_zmod_surjective X m (n + 2) u
  obtain ⟨v, hv⟩ := exists_nsmul_eq_of_changeCoeff_zmod_eq_zero (m := m)
    (x := w - ((singularChainComplexB ℤ X).d (n + 2) (n + 1)).hom u') (by
      rw [map_sub, singularChainComplexB.changeCoeff_d, hu, sub_self])
  -- so `x` is the boundary of `v`
  have hdd : ((singularChainComplexB ℤ X).d (n + 1) n).hom
      (((singularChainComplexB ℤ X).d (n + 2) (n + 1)).hom u') = 0 :=
    congrArg (fun f => f.hom u') ((singularChainComplexB ℤ X).d_comp_d (n + 2) (n + 1) n)
  have e : (m : ℤ) • x = (m : ℤ) • ((singularChainComplexB ℤ X).d (n + 1) n).hom v := by
    rw [← map_zsmul, ← hv, map_sub, hw, hdd, sub_zero]
  have hxe : x = ((singularChainComplexB ℤ X).d (n + 1) n).hom v := by
    let q := singularChainLinearEquivFinsupp ℤ X n
    refine q.injective (Finsupp.ext fun σ => ?_)
    have e' := DFunLike.congr_fun (congrArg q e) σ
    simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul] at e'
    exact mul_left_cancel₀ (Int.natCast_ne_zero.2 hm) e'
  rw [hxe, cycleClass_d]

end FiniteTypeFoundations

end
