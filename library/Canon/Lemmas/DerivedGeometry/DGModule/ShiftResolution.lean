import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.Shift

/-!
# Resolutions of shifted modules

If a dg module differs from another only in that every degree is raised by `a`, then the shift by
`a` of a semifree resolution of the second is one of the first: the map changes by the sign
`(-1)^(a m)` in degree `m`.

## Main results

* `DerivedGeometry.DGModule.exists_quasiIso_shift`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

open Twist

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M M' : DGModule A} {L : SemifreeModule A}

/-- A resolution of a module gives, shifted by `a`, one of the module with all degrees raised by
`a`. -/
theorem exists_quasiIso_shift {a : ℤ} (e : M.carrier ≃ₗ[A.carrier] M'.carrier)
    (hdeg : ∀ m x, e x ∈ M'.deg (m + a) ↔ x ∈ M.deg m) (hd : ∀ x, e (M.d x) = M'.d (e x))
    {q : L.toDGModule ⟶ M} (hq : quasiIsomorphisms A q) :
    ∃ q' : (L.shift a).toDGModule ⟶ M', quasiIsomorphisms A q' := by
  let v : L.basis → M'.carrier := fun i =>
    ((a * L.degree i).negOnePow : ℤ) • e (q.toLinearMap (L.gen i).val)
  have key : ∀ {m : ℤ} {x : L.basis →₀ A.carrier}, x ∈ L.degSubgroup m →
      Finsupp.linearCombination A.carrier v (L.suspend a x) =
        ((a * m).negOnePow : ℤ) • e (q.toLinearMap x) := fun {m x} hx => by
    conv_lhs => rw [← x.sum_single]
    conv_rhs => rw [← x.sum_single]
    rw [Finsupp.sum, map_sum, map_sum]
    erw [map_sum, map_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgen : q.toLinearMap (Finsupp.single i (x i)) = x i • q.toLinearMap (L.gen i).val := by
      rw [← map_smul]
      congr 1
      exact (Finsupp.smul_single' (x i) i 1).trans (by rw [mul_one]) |>.symm
    rw [L.suspend_single, Finsupp.linearCombination_single, twistPow_apply a (hx i), smul_assoc]
    change _ = _ • e (q.toLinearMap _)
    rw [hgen, map_smul]
    change ((a * (m - L.degree i)).negOnePow : ℤ) •
      x i • (((a * L.degree i).negOnePow : ℤ) • e (q.toLinearMap (L.gen i).val)) = _
    rw [smul_comm (x i), smul_smul, ← Units.val_mul, ← Int.negOnePow_add, ← mul_add,
      sub_add_cancel]
  let q' : (L.shift a).toDGModule ⟶ M' := (L.shift a).lift v
    (fun i => zsmul_mem ((hdeg _ _).2 (q.map_mem (L.gen_mem i))) _) (fun i => by
      show M'.d (((a * L.degree i).negOnePow : ℤ) • e (q.toLinearMap (L.gen i).val)) =
        Finsupp.linearCombination A.carrier v ((a.negOnePow : ℤ) • L.suspend a (L.differential i))
      rw [map_zsmul, map_zsmul, key (fun j => L.differential_mem i j), ← hd, ← q.map_d]
      erw [L.d_gen]
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        show a + a * (L.degree i - 1) = a * L.degree i by ring])
  have hq' : ∀ {m : ℤ} {x : L.basis →₀ A.carrier}, x ∈ L.degSubgroup m →
      q'.toLinearMap (L.suspend a x) = ((a * m).negOnePow : ℤ) • e (q.toLinearMap x) := key
  refine ⟨q', fun n => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + a := ⟨n - a, by ring⟩
  have hcast : m + a + 1 = m + 1 + a := by ring
  refine ⟨fun y hy => ?_, fun y hy hb => ?_⟩
  · obtain ⟨y₀, rfl⟩ := e.surjective y
    have hy₀ : y₀ ∈ M.cycles m :=
      ⟨(hdeg _ _).1 hy.1, e.injective ((hd y₀).trans (hy.2.trans (map_zero e).symm))⟩
    obtain ⟨x, hx, w, hw, hwx⟩ := (hq m).1 y₀ hy₀
    refine ⟨((a * m).negOnePow : ℤ) • L.suspend a x,
      ⟨zsmul_mem (L.suspend_mem a hx.1) _, ?_⟩, e w, hcast ▸ (hdeg _ _).2 hw, ?_⟩
    · show SemifreeModule.extendD A (L.shiftDifferential a) _ = 0
      rw [map_zsmul]
      erw [L.extendD_suspend]
      rw [show SemifreeModule.extendD A L.differential x = 0 from
        hx.2, map_zero, smul_zero, smul_zero]
    · rw [← hd, hwx, map_sub]
      erw [map_zsmul, hq' hx.1]
      rw [smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul]
  · obtain ⟨x, rfl⟩ : ∃ x, L.suspend a x = y := ⟨_, L.suspend_suspend a y⟩
    have hx : x ∈ L.degSubgroup m := fun i => by
      have h := twistPow_mem a (hy.1 i)
      change twistPow A a ((L.suspend a x : L.basis →₀ A.carrier) i) ∈ _ at h
      rw [SemifreeModule.suspend, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
        twistPow_twistPow_self] at h
      convert h using 2
      show m - L.degree i = m + a - (L.degree i + a)
      ring
    have hdx : SemifreeModule.extendD A L.differential x = 0 := by
      have h : SemifreeModule.extendD A (L.shiftDifferential a) (L.suspend a x) = 0 := hy.2
      rw [L.extendD_suspend] at h
      have h' := congrArg (fun t => L.suspend a ((a.negOnePow : ℤ) • t)) h
      simpa [smul_smul, L.suspend_suspend] using h'
    rw [hq' hx] at hb
    have hb' := zsmul_mem hb ((a * m).negOnePow : ℤ)
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at hb'
    obtain ⟨w, hw, hwx⟩ := hb'
    obtain ⟨w, rfl⟩ := e.surjective w
    obtain ⟨u, hu, hux⟩ := (hq m).2 x ⟨hx, hdx⟩
      ⟨w, (hdeg _ _).1 (hcast ▸ hw), e.injective ((hd w).trans hwx)⟩
    refine ⟨(a.negOnePow : ℤ) • L.suspend a u, hcast ▸ zsmul_mem (L.suspend_mem a hu) _, ?_⟩
    show SemifreeModule.extendD A (L.shiftDifferential a) _ = _
    rw [map_zsmul]
    erw [L.extendD_suspend]
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul]
    exact congrArg (L.suspend a) hux

end DerivedGeometry.DGModule
