/-
Fans in which the walls stand at equal angles.
-/
import Canon.Lemmas.DefectTQFT.SmoothSphere.Proofs.FanAngles
import Canon.Lemmas.DefectTQFT.SmoothSphere.Proofs.FanOfOrder

/-!
# Fans adapted to the walls

Around every vertex of a triangulated surface there is a fan in which marked neighbours, no two of
them next to each other, stand at equal angles.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isFan`
* `DefectTQFT.StratifiedComplex.exists_isFan_marked`
-/

open Manifold3
open scoped Real

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {v : ℕ} (C : CyclicOrder (S.link v))
  (hS : ∀ x : S.Space, ∃ φ : OpenPartialHomeomorph S.Space (EuclideanSpace ℝ (Fin 2)),
    x ∈ φ.source)

include hS in
theorem exists_isFan_apply {ℓ : ℤ → ℂ} (hℓ : IsFanLog C.size ℓ) :
    ∃ z : ℕ → ℂ, S.IsFan v z ∧ ∀ i : ℕ, z (C.vertex i) = Complex.exp (ℓ i) := by
  classical
  let z : ℕ → ℂ := fun w => if h : ∃ i, C.vertex i = w then Complex.exp (ℓ h.choose) else 0
  have hz (i : ℕ) : z (C.vertex i) = Complex.exp (ℓ i) := by
    have h : ∃ j, C.vertex j = C.vertex i := ⟨i, rfl⟩
    rw [show z (C.vertex i) = _ from dif_pos h]
    exact hℓ.exp_eq_of_dvd (Nat.modEq_iff_dvd.1 (C.vertex_eq_iff.1 h.choose_spec).symm)
  have h0 : z v = 0 := dif_neg fun ⟨i, hi⟩ => FurtherNotions.RTDefect.ne_vertex C i hi.symm
  exact ⟨z, isFan_of_isFanLog C hℓ h0 hz hS, hz⟩

include C hS in
/-- Every vertex has a fan. -/
theorem exists_isFan : ∃ z : ℕ → ℂ, S.IsFan v z := by
  have h3 : (3 : ℝ) ≤ C.size := by exact_mod_cast C.three_le
  have hn : (C.size : ℝ) ≠ 0 := by linarith
  have hℓ : IsFanLog C.size fun k => ((2 * π * k / C.size : ℝ) : ℂ) * Complex.I := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have h : 2 * π * ((k + C.size : ℤ) : ℝ) / C.size = 2 * π * k / C.size + 2 * π := by
        push_cast
        field_simp
      rw [h]
      push_cast
      ring
    · have h : 2 * π * ((k + 1 : ℤ) : ℝ) / C.size - 2 * π * k / C.size = 2 * π / C.size := by
        push_cast
        ring
      simp only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, h]
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
  obtain ⟨z, hz, -⟩ := exists_isFan_apply C hS hℓ
  exact ⟨z, hz⟩

include hS in
/-- Every vertex has a fan in which marked neighbours, no two of them next to each other, stand at
equal angles. -/
theorem exists_isFan_marked {W : ℕ → Prop} [DecidablePred fun i => W (C.vertex i)]
    (h0 : W (C.vertex 0)) (hadj : ∀ i, W (C.vertex i) → ¬ W (C.vertex (i + 1))) :
    ∃ z : ℕ → ℂ, S.IsFan v z ∧ ∀ i, W (C.vertex i) → z (C.vertex i) =
      Complex.exp ((2 * π * Nat.count (fun i => W (C.vertex i)) i /
        Nat.count (fun i => W (C.vertex i)) C.size : ℝ) * Complex.I) := by
  obtain ⟨ℓ, hℓ, h⟩ := exists_isFanLog (W := fun i => W (C.vertex i)) C.three_le
    (fun i => by rw [C.periodic]) h0 hadj
  obtain ⟨z, hz, hz'⟩ := exists_isFan_apply C hS hℓ
  exact ⟨z, hz, fun i hi => by rw [hz', h i hi]⟩

end DefectTQFT.StratifiedComplex
