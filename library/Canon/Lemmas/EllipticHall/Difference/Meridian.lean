/-
The vertical elements act on a vacuum vector by scalars.
-/
import Canon.Lemmas.EllipticHall.Difference.VacuumModule

/-!
# The vertical elements on a vacuum vector

In a module over an algebra with the bracket let a vector be an eigenvector of `P (0, ± 1)`, and
let the vectors `P (± 1, k)` send it where `P (± 1, 0)` does, times `v ^ (± k)`.  Then it is an
eigenvector of every `P (0, n)`, with the eigenvalue `(v^(-n) - v^n) / (s^n - s^(-n))`.

## Main results

* `EllipticHall.Difference.vertical_vacuum`: the eigenvalues.
* `EllipticHall.Difference.prod_vertical_vacuum`: products of vertical elements on the vacuum.
-/

noncomputable section

namespace EllipticHall.Difference

variable {K : Type*} [Field K] (s v : Kˣ) {A : Type*} [Ring A] [Algebra K A]
  {C : Type*} [AddCommGroup C] [Module K C] (P : ℤ × ℤ → A) (ρ : A →ₐ[K] Module.End K C) (vac : C)
  (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
  (hP : ∀ x y, P x * P y - P y * P x = qDiff s (det x y) • P (x + y))
  (hcircle : ∀ e : ℤ, (e = 1 ∨ e = -1) → ρ (P (0, e)) vac = vacuumEigen s v e • vac)
  (htwist : ∀ u : ℤ, (u = 1 ∨ u = -1) → ∀ k : ℤ,
    ρ (P (u, k)) vac = ((v ^ (u * k) : Kˣ) : K) • ρ (P (u, 0)) vac)

include hs in
/-- The eigenvalue times the difference. -/
theorem qDiff_mul_vacuumEigen {n : ℤ} (hn : n ≠ 0) :
    qDiff s n * vacuumEigen s v n = qDiff v (-n) := by
  rw [vacuumEigen, mul_div_cancel₀ _ (qDiff_ne_zero s hs hn)]

include hs hP hcircle htwist in
/-- **The vertical elements act on the vacuum by scalars.** -/
theorem vertical_vacuum {n : ℤ} (hn : n ≠ 0) :
    ρ (P (0, n)) vac = vacuumEigen s v n • vac := by
  obtain ⟨e, m, he, hm, rfl⟩ : ∃ (e : ℤ) (m : ℕ), (e = 1 ∨ e = -1) ∧ 1 ≤ m ∧ n = e * m := by
    refine ⟨Int.sign n, n.natAbs, ?_, Int.natAbs_pos.2 hn, (Int.sign_mul_natAbs n).symm⟩
    rcases lt_or_gt_of_ne hn with h | h <;>
      simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]
  induction m, hm using Nat.le_induction with
  | base => simpa using hcircle e he
  | succ m hm ih =>
    have hem : e * (m : ℤ) ≠ 0 := mul_ne_zero (by omega) (by omega)
    have ih := ih hem
    have br : ∀ (x y : ℤ × ℤ) (F : C), ρ (P x) (ρ (P y) F) =
        qDiff s (det x y) • ρ (P (x + y)) F + ρ (P y) (ρ (P x) F) := fun x y F => by
      have := LinearMap.congr_fun (congrArg ρ (hP x y)) F
      simp only [map_sub, map_mul, map_smul, LinearMap.sub_apply, Module.End.mul_apply,
        LinearMap.smul_apply] at this
      rw [← this, sub_add_cancel]
    set W := ρ (P (1, 0)) (ρ (P (-1, 0)) vac)
    have hW : ρ (P (-1, 0)) (ρ (P (1, 0)) vac) = W := by
      rw [br (-1, 0) (1, 0)]
      simp [W, det, qDiff]
    have e1 : ρ (P (1, e)) vac = ((v ^ e : Kˣ) : K) • ρ (P (1, 0)) vac := by
      simpa using htwist 1 (Or.inl rfl) e
    have e2 : ρ (P (-1, e * m)) vac = ((v ^ (-(e * m)) : Kˣ) : K) • ρ (P (-1, 0)) vac := by
      simpa using htwist (-1) (Or.inr rfl) (e * m)
    have d0 : det ((1 : ℤ), e) (-1, e * (m : ℤ)) = e * (m + 1 : ℕ) := by
      simp [det]; ring
    have d1 : det ((1 : ℤ), e) (-1, 0) = e := by simp [det]
    have d2 : det ((-1 : ℤ), e * (m : ℤ)) (1, 0) = -(e * m) := by simp [det]
    have h := br (1, e) (-1, e * m) vac
    rw [d0, e1, e2, map_smul, map_smul, br (1, e) (-1, 0), br (-1, e * m) (1, 0), d1, d2, e1, e2,
      map_smul, map_smul, hW] at h
    simp only [Prod.mk_add_mk, add_neg_cancel, neg_add_cancel, add_zero] at h
    rw [show e + e * (m : ℤ) = e * (m + 1 : ℕ) by push_cast; ring, hcircle e he, ih] at h
    refine smul_right_injective C (qDiff_ne_zero s hs
      (mul_ne_zero (by omega : e ≠ 0) (by omega : ((m + 1 : ℕ) : ℤ) ≠ 0))) ?_
    simp only [smul_smul, smul_add] at h ⊢
    rw [qDiff_neg] at h
    have q0 := qDiff_mul_vacuumEigen s v hs (n := e) (by omega)
    have q1 := qDiff_mul_vacuumEigen s v hs hem
    have q2 := qDiff_mul_vacuumEigen s v hs
      (mul_ne_zero (by omega : e ≠ 0) (by omega : ((m + 1 : ℕ) : ℤ) ≠ 0))
    have key : ((v ^ (-(e * (m : ℤ))) : Kˣ) : K) * qDiff v (-e) +
        ((v ^ e : Kˣ) : K) * qDiff v (-(e * (m : ℤ))) = qDiff v (-(e * (m + 1 : ℕ))) := by
      simp only [qDiff, neg_neg, mul_sub, ← Units.val_mul, ← zpow_add]
      push_cast
      ring_nf
    linear_combination (norm := skip) -h
    match_scalars
    · ring
    · simp only [Units.val_zpow_eq_zpow_val] at q0 q1 q2 key ⊢
      push_cast at q0 q1 q2 key ⊢
      linear_combination ((v : K) ^ (-(e * (m : ℤ)))) * q0 + ((v : K) ^ e) * q1 + key - q2
    · ring

include hs hP hcircle htwist in
/-- **Products of vertical elements act on the vacuum by the products of the eigenvalues.** -/
theorem prod_vertical_vacuum (l : List ℤ) (hl : ∀ m ∈ l, m ≠ 0) :
    ρ (l.map fun m => P (0, m)).prod vac = (l.map (vacuumEigen s v)).prod • vac := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
    rw [ih fun x hx => hl x (by simp [hx]), map_smul,
      vertical_vacuum s v P ρ vac hs hP hcircle htwist (hl m (by simp)), smul_smul,
      mul_comm]

end EllipticHall.Difference
