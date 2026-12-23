/-
The exponents of a slope of the given torus in the coordinates of a straight split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.FlatSplit
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.SlopeDistance

/-!
# Tubing in the coordinates of the given torus

A split straight at the torus `τ ∘ Ψ` with surface slope `±r` is read in a filling along a slope
`s` of `τ`: in the coordinates of the split the meridian is homotopic to a monomial circle whose
second exponent is, up to sign, the distance of `r` and `s`.

## Main results

* `CyclicSurgery.exists_slope_coordinates`: the exponents of the meridian.
-/

open Set Topology
open scoped unitInterval NNReal

noncomputable section

namespace CyclicSurgery

/-- The loop `u ↦ (u ^ p, u ^ q)` after a monomial map. -/
theorem monomialMap_comp_loop (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) :
    (Torus.monomialMap A).comp ⟨fun u : Circle => (u ^ v.1, u ^ v.2), by fun_prop⟩ =
      ⟨fun u : Circle => (u ^ (A 0 0 * v.1 + A 0 1 * v.2), u ^ (A 1 0 * v.1 + A 1 1 * v.2)),
        by fun_prop⟩ := by
  ext u : 1
  show Torus.monomialMap A (u ^ v.1, u ^ v.2) = (u ^ _, u ^ _)
  rw [Torus.monomialMap_apply, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add,
    ← zpow_add, mul_comm v.1, mul_comm v.2, mul_comm v.1, mul_comm v.2]

/-- **The exponents of the meridian.** In coordinates whose first circle has the slope `±r` a
circle of slope `s` is homotopic to a monomial one, with the distance as second exponent. -/
theorem exists_slope_coordinates (Ψ : Circle × Circle ≃ₜ Circle × Circle) {r s : ℤ × ℤ}
    (hr : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ r.1, z ^ r.2), by fun_prop⟩ ∨
        ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ (-r.1), z ^ (-r.2)), by fun_prop⟩)
    (hs : IsCoprime s.1 s.2) :
    ∃ a b : ℤ, IsCoprime a b ∧ b.natAbs = Manifold3.slopeDistance r s ∧
      ((Ψ.symm : C(Circle × Circle, Circle × Circle)).comp
        ⟨fun u : Circle => (u ^ s.1, u ^ s.2), by fun_prop⟩).Homotopic
          ⟨fun u => (u ^ a, u ^ b), by fun_prop⟩ := by
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap (Ψ.symm : C(_, _))
  obtain ⟨B, hB, -⟩ := Torus.exists_homotopic_monomialMap (Ψ : C(_, _))
  have hBA : B * A = 1 := Torus.monomialMap_homotopic_iff.1 (by
    rw [Torus.monomialMap_mul, Torus.monomialMap_one]
    have h := hB.symm.comp hA.symm
    rwa [show (Ψ : C(Circle × Circle, Circle × Circle)).comp (Ψ.symm : C(_, _)) =
      ContinuousMap.id _ from ContinuousMap.ext Ψ.apply_symm_apply] at h)
  set a := A 0 0 * s.1 + A 0 1 * s.2
  set b := A 1 0 * s.1 + A 1 1 * s.2
  have hBA' : ∀ i j, B i 0 * A 0 j + B i 1 * A 1 j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j :=
    fun i j => by rw [← hBA, Matrix.mul_apply, Fin.sum_univ_two]
  have e00 := hBA' 0 0
  have e01 := hBA' 0 1
  have e10 := hBA' 1 0
  have e11 := hBA' 1 1
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10 e11
  have hs1 : B 0 0 * a + B 0 1 * b = s.1 := by linear_combination s.1 * e00 + s.2 * e01
  have hs2 : B 1 0 * a + B 1 1 * b = s.2 := by linear_combination s.1 * e10 + s.2 * e11
  refine ⟨a, b, ?_, ?_, ?_⟩
  · obtain ⟨u, v, huv⟩ := hs
    exact ⟨u * B 0 0 + v * B 1 0, u * B 0 1 + v * B 1 1, by
      linear_combination u * hs1 + v * hs2 + huv⟩
  · have hdet : IsUnit (B 0 0 * B 1 1 - B 0 1 * B 1 0) :=
      IsUnit.of_mul_eq_one (A 0 0 * A 1 1 - A 0 1 * A 1 0) (by
        have h := congrArg Matrix.det hBA
        simp only [Matrix.det_mul, Matrix.det_fin_two, Matrix.one_apply_eq,
          Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
          Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h
        linear_combination h)
    obtain ⟨ε, hε, hr1, hr2⟩ : ∃ ε : ℤ, ε.natAbs = 1 ∧ r.1 = ε * B 0 0 ∧ r.2 = ε * B 1 0 := by
      have key : ∀ v : ℤ × ℤ,
          ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
            ⟨fun z => (z ^ v.1, z ^ v.2), by fun_prop⟩ → v.1 = B 0 0 ∧ v.2 = B 1 0 := by
        intro v hv
        have h := Torus.loopClass_eq_of_homotopic hv
        rw [show (⟨fun u : Circle => (u, 1), by fun_prop⟩ : C(Circle, Circle × Circle)) =
          Torus.loopFst from rfl, Torus.loopClass_comp_of_homotopic hB, Torus.loopClass_loopFst] at h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        rw [show Torus.loopClass (⟨fun z => (z ^ v.1, z ^ v.2), by fun_prop⟩ :
          C(Circle, Circle × Circle)) 0 = v.1 from Circle.degree_zpow v.1] at h0
        rw [show Torus.loopClass (⟨fun z => (z ^ v.1, z ^ v.2), by fun_prop⟩ :
          C(Circle, Circle × Circle)) 1 = v.2 from Circle.degree_zpow v.2] at h1
        constructor
        · rw [← h0]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · rw [← h1]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rcases hr with hr | hr
      · exact ⟨1, rfl, by rw [one_mul]; exact (key r hr).1, by rw [one_mul]; exact (key r hr).2⟩
      · obtain ⟨h0, h1⟩ := key (-r.1, -r.2) hr
        simp only at h0 h1
        exact ⟨-1, rfl, by linarith, by linarith⟩
    rw [Manifold3.slopeDistance, hr1, hr2, ← hs1, ← hs2,
      show ε * B 0 0 * (B 1 0 * a + B 1 1 * b) - ε * B 1 0 * (B 0 0 * a + B 0 1 * b) =
        ε * ((B 0 0 * B 1 1 - B 0 1 * B 1 0) * b) by ring,
      Int.natAbs_mul, Int.natAbs_mul, hε, Int.isUnit_iff_natAbs_eq.1 hdet, one_mul, one_mul]
  · rw [← monomialMap_comp_loop]
    exact hA.comp (ContinuousMap.Homotopic.refl _)

end CyclicSurgery
