import Canon.CobordismGeneral.Generation.Proofs.Exports.PlanarData
import Mathlib.Analysis.Real.Sqrt

/-!
# Saddles of the plane in planar models

A critical point of a planar model over a saddle of the function on the plane is a Morse point of
index one more than the number of negative vectors.  Its label may have for planar covector any
one which vanishes on a vector on which the saddle is positive: the negative direction is then not
killed.

## Main results

* `CobordismGeneral.Generation.exists_negative_eigenvector`: the negative direction of a saddle.
* `CobordismGeneral.Generation.isMorse_of_saddle`: the index.
-/

open Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ}

/-- A symmetric bilinear form of the plane in coordinates. -/
theorem apply_eq_of_symm {G : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ} (hG : ∀ x y, G x y = G y x)
    (x y : Coord 2) : G x y = x 0 * y 0 * G (Pi.single 0 1) (Pi.single 0 1) +
      (x 0 * y 1 + x 1 * y 0) * G (Pi.single 0 1) (Pi.single 1 1) +
      x 1 * y 1 * G (Pi.single 1 1) (Pi.single 1 1) := by
  have e : ∀ z : Coord 2, z = z 0 • (Pi.single 0 1 : Coord 2) + z 1 • Pi.single 1 1 := fun z ↦
    funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  conv_lhs => rw [e x, e y]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    hG (Pi.single 1 1) (Pi.single 0 1)]
  ring

/-- **The negative direction of a saddle.** A symmetric form of negative determinant has a unit
negative eigenvector, orthogonally to which it is positive. -/
theorem exists_negative_eigenvector {G : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ}
    (hG : ∀ x y, G x y = G y x)
    (hdet : G (Pi.single 0 1) (Pi.single 0 1) * G (Pi.single 1 1) (Pi.single 1 1) <
      G (Pi.single 0 1) (Pi.single 1 1) ^ 2) :
    ∃ (e : Coord 2) (lam : ℝ), e ⬝ᵥ e = 1 ∧ lam < 0 ∧ (∀ y, G e y = lam * (e ⬝ᵥ y)) ∧
      ∀ y, e ⬝ᵥ y = 0 → y ≠ 0 → 0 < G y y := by
  obtain ⟨α, hα⟩ : ∃ α, G (Pi.single 0 1) (Pi.single 0 1) = α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, G (Pi.single 0 1) (Pi.single 1 1) = β := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, G (Pi.single 1 1) (Pi.single 1 1) = γ := ⟨_, rfl⟩
  have happ := apply_eq_of_symm hG
  simp only [hα, hβ, hγ] at happ hdet
  let D := Real.sqrt ((α - γ) ^ 2 + 4 * β ^ 2)
  have hD : D ^ 2 = (α - γ) ^ 2 + 4 * β ^ 2 := Real.sq_sqrt (by positivity)
  have hD' : |α + γ| < D := (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; nlinarith)
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hD'
  let lam := (α + γ - D) / 2
  obtain ⟨u₀, u₁, hu, he₀, he₁⟩ : ∃ u₀ u₁ : ℝ, 0 < u₀ ^ 2 + u₁ ^ 2 ∧
      u₀ * α + u₁ * β = lam * u₀ ∧ u₀ * β + u₁ * γ = lam * u₁ := by
    by_cases hb : β = 0
    · subst hb
      have hfac : (lam - α) * (lam - γ) = 0 := by simp only [lam]; nlinarith
      rcases mul_eq_zero.1 hfac with h | h
      · exact ⟨1, 0, by norm_num, by linarith, by norm_num⟩
      · exact ⟨0, 1, by norm_num, by norm_num, by linarith⟩
    · exact ⟨β, lam - α, add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero hb) (sq_nonneg _),
        by ring, by simp only [lam]; nlinarith⟩
  let N := Real.sqrt (u₀ ^ 2 + u₁ ^ 2)
  have hN : 0 < N := Real.sqrt_pos.2 hu
  have hN2 : N ^ 2 = u₀ ^ 2 + u₁ ^ 2 := Real.sq_sqrt hu.le
  refine ⟨![u₀ / N, u₁ / N], lam, ?_, by simp only [lam]; linarith, fun y ↦ ?_,
    fun y hy hy0 ↦ ?_⟩
  · simp [dotProduct, Fin.sum_univ_two]
    field_simp
    linarith
  · simp only [happ, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    field_simp
    linear_combination y 0 * he₀ + y 1 * he₁
  · simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one] at hy
    have hy' : u₀ * y 0 + u₁ * y 1 = 0 := by
      field_simp at hy
      linarith
    have key : (u₀ ^ 2 + u₁ ^ 2) * G y y =
        (α + γ - lam) * (u₀ * y 1 - u₁ * y 0) ^ 2 := by
      have hk₀ : (u₀ ^ 2 + u₁ ^ 2) * y 0 = -((u₀ * y 1 - u₁ * y 0) * u₁) := by
        linear_combination u₀ * hy'
      have hk₁ : (u₀ ^ 2 + u₁ ^ 2) * y 1 = (u₀ * y 1 - u₁ * y 0) * u₀ := by
        linear_combination u₁ * hy'
      have hq : u₁ ^ 2 * α - 2 * u₀ * u₁ * β + u₀ ^ 2 * γ =
          (α + γ - lam) * (u₀ ^ 2 + u₁ ^ 2) := by
        linear_combination -u₀ * he₀ - u₁ * he₁
      refine mul_left_cancel₀ hu.ne' ?_
      rw [happ, show (u₀ ^ 2 + u₁ ^ 2) * ((u₀ ^ 2 + u₁ ^ 2) *
          (y 0 * y 0 * α + (y 0 * y 1 + y 1 * y 0) * β + y 1 * y 1 * γ)) =
          ((u₀ ^ 2 + u₁ ^ 2) * y 0) ^ 2 * α +
            2 * ((u₀ ^ 2 + u₁ ^ 2) * y 0) * ((u₀ ^ 2 + u₁ ^ 2) * y 1) * β +
            ((u₀ ^ 2 + u₁ ^ 2) * y 1) ^ 2 * γ by ring, hk₀, hk₁]
      linear_combination (u₀ * y 1 - u₁ * y 0) ^ 2 * hq
    have hpos : 0 < (u₀ * y 1 - u₁ * y 0) ^ 2 := by
      have hne : 0 < y 0 ^ 2 + y 1 ^ 2 := by
        by_contra hle
        refine hy0 (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
          exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
            (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]) (sq_nonneg _))
      nlinarith [mul_pos hu hne]
    have hlam : 0 < α + γ - lam := by simp only [lam]; linarith
    exact pos_of_mul_pos_right (key ▸ mul_pos hlam hpos) hu.le

/-- **Saddles of the plane give Morse points of one index more.** -/
theorem isMorse_of_saddle {B : Fin (c + 2) → Coord (j + 3)}
    (hB : ∀ i l, B i ⬝ᵥ B l = if i = l then 1 else 0) {J : CriticalData (j + 3)}
    {G : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ} (hG : ∀ x y, G x y = G y x)
    (hH : ∀ x y, J.hessian x y = G (plane j (timedRow B x)) (plane j (timedRow B y)) +
      2 * modelBilin c B x y)
    (hdet : G (Pi.single 0 1) (Pi.single 0 1) * G (Pi.single 1 1) (Pi.single 1 1) <
      G (Pi.single 0 1) (Pi.single 1 1) ^ 2)
    {v w : Coord 2} (hv : 0 < G v v) (hw : w ≠ 0) (hwv : w ⬝ᵥ v = 0)
    (hlabel : ∀ l : Fin (c + 1), ∀ hl : (l : ℕ) < j + 3, J.label ⟨l, hl⟩ =
      Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) (fun _ : Fin 1 ↦ planeVector B w) l) :
    J.IsMorse (c + 1) := by
  obtain ⟨e, lam, he, hlam, heig, hpos⟩ := exists_negative_eigenvector hG hdet
  refine isMorse_of_plane hB hH (e := fun _ ↦ e) (fun s t ↦ by simp [he, Subsingleton.elim s t])
    (lam := fun _ ↦ lam) (fun _ ↦ hlam) (fun _ y ↦ ⟨heig y, (hG y e).trans (heig y)⟩)
    (fun y hy ↦ hpos y (hy 0)) (w := fun _ ↦ w) ?_ hlabel
  refine LinearIndependent.of_subsingleton 0 fun h ↦ ?_
  have hew : e 0 * w 0 + e 1 * w 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using congrFun h 0
  simp only [dotProduct, Fin.sum_univ_two] at hwv he
  -- then `v` is along `e`, on which the form is negative
  have hve : v = (e ⬝ᵥ v) • e := by
    have hcr : v 0 * e 1 - v 1 * e 0 = 0 := by
      have h₀ : w 0 * (v 0 * e 1 - v 1 * e 0) = 0 := by linear_combination e 1 * hwv - v 1 * hew
      have h₁ : w 1 * (v 0 * e 1 - v 1 * e 0) = 0 := by linear_combination v 0 * hew - e 0 * hwv
      by_contra hne
      exact hw (funext (Fin.forall_fin_two.2
        ⟨(mul_eq_zero.1 h₀).resolve_right hne, (mul_eq_zero.1 h₁).resolve_right hne⟩))
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    · linear_combination e 1 * hcr - v 0 * he
    · linear_combination -e 0 * hcr - v 1 * he
  refine (hv.trans_le ?_).false
  rw [hve, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, heig e, ← mul_assoc]
  refine mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) ?_
  simp only [dotProduct, Fin.sum_univ_two, he, mul_one]
  exact hlam.le

end CobordismGeneral.Generation
