import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.AbelJacobi
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The torsion of the divisor classes of a compact Riemann surface

The periods are a free group of rank twice the dimension `g` of the holomorphic forms, so `n ^ (2g)`
classes of degree zero are killed by `n`.

## Main results

* `natCard_torsion`.
-/

open Set StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace CurveField.Complex

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- **Torsion.** There are `n ^ (2g)` classes of degree zero killed by `n`. -/
theorem natCard_torsion [ConnectedSpace X] {n : ℕ} (hn : n ≠ 0) :
    Nat.card {c : degreeZero X ⧸ (principalDivisors X).addSubgroupOf (degreeZero X) //
      n • c = 0} = n ^ (2 * Module.finrank ℂ (holomorphicOneForms X)) := by
  have : Module.Finite ℤ (Bruschlinsky.H1 X) := (finrank_H1_eq_two_mul_finsum_genus X).1
  have := isTorsionFree_H1 X
  let b := Module.finBasis ℤ (Bruschlinsky.H1 X)
  set m := Module.finrank ℤ (Bruschlinsky.H1 X)
  have hm : m = 2 * Module.finrank ℂ (holomorphicOneForms X) :=
    (two_mul_finrank_holomorphicOneForms X).symm
  rw [← hm]
  let e : (Fin m → ℤ) ≃+ periods X :=
    b.equivFun.symm.toAddEquiv.trans (periodsEquiv X).symm
  let Q := Module.Dual ℂ (holomorphicOneForms X) ⧸ periods X
  have hcard : Nat.card {c : degreeZero X ⧸ (principalDivisors X).addSubgroupOf (degreeZero X) //
      n • c = 0} = Nat.card {c : Q // n • c = 0} :=
    Nat.card_congr ((classEquiv X).toEquiv.subtypeEquiv fun c => by
      rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_nsmul,
        AddEquivClass.map_eq_zero_iff])
  rw [hcard]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hkill : ∀ c : Fin m → ℤ,
      n • (QuotientAddGroup.mk ((n : ℂ)⁻¹ • (e c).1) : Q) = 0 := fun c => by
    rw [← QuotientAddGroup.mk_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn',
      one_smul, QuotientAddGroup.eq_zero_iff]
    exact (e c).2
  let ψ : (Fin m → ℤ) →+ Q :=
    AddMonoidHom.mk' (fun c => QuotientAddGroup.mk ((n : ℂ)⁻¹ • (e c).1)) fun a a' => by
      simp [map_add, smul_add]
  let π' : (Fin m → ℤ) →+ Fin m → ZMod n :=
    (Int.castAddHom (ZMod n)).compLeft (Fin m)
  have hker : ψ.ker = π'.ker := by
    ext a
    rw [AddMonoidHom.mem_ker, show ψ a = QuotientAddGroup.mk ((n : ℂ)⁻¹ • (e a).1) from rfl,
      QuotientAddGroup.eq_zero_iff]
    simp only [AddMonoidHom.mem_ker, π', funext_iff, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom,
      Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h i
      obtain ⟨a', ha'⟩ := e.surjective ⟨_, h⟩
      have : e a = n • e a' := Subtype.ext (by
        rw [ha', AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          mul_inv_cancel₀ hn', one_smul])
      rw [← map_nsmul] at this
      exact ⟨a' i, by rw [e.injective this, Pi.smul_apply, nsmul_eq_mul]⟩
    · intro h
      choose a' ha' using h
      have : a = n • a' := funext fun i => by rw [ha' i, Pi.smul_apply, nsmul_eq_mul]
      rw [this, map_nsmul, AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ hn', one_smul]
      exact (e a').2
  have hrange : (ψ.range : Set Q) = {c | n • c = 0} := by
    ext c
    constructor
    · rintro ⟨a, rfl⟩
      exact hkill a
    · intro hc
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective c
      rw [mem_ofPred_eq, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hc
      obtain ⟨a, ha⟩ := e.surjective ⟨_, hc⟩
      refine ⟨a, ?_⟩
      simp only [ψ, AddMonoidHom.mk'_apply, ha, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ hn', one_smul]
  have hπ : Function.Surjective π' := fun x =>
    ⟨fun i => (ZMod.cast (x i) : ℤ), funext fun i => by simp [π']⟩
  calc Nat.card {c : Q // n • c = 0} = Nat.card ψ.range :=
        Nat.card_congr (Equiv.setCongr hrange.symm)
    _ = Nat.card ((Fin m → ℤ) ⧸ ψ.ker) :=
        (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv).symm
    _ = Nat.card ((Fin m → ℤ) ⧸ π'.ker) :=
        Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hker).toEquiv
    _ = Nat.card (Fin m → ZMod n) :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π' hπ).toEquiv
    _ = n ^ m := by rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

end CurveField.Complex
