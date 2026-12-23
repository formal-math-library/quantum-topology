/-
Smooth increasing reparametrisations of the line carrying finitely many points to given points.
-/
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Pushing finitely many points of the line

A smooth function of the line with positive derivative which is the identity outside an open
interval may carry any increasing finite sequence of points of the interval to any other.

## Main results

* `SmoothReparam.exists_contDiff_deriv_pos_apply_eq_of_mem`: one point of an interval is carried
  to another by a smooth function with positive derivative which is the identity outside the
  interval.
* `SmoothReparam.exists_contDiff_deriv_pos_apply_eq`: the same for two increasing sequences of
  `n` points of the interval.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace SmoothReparam

/-- **Pushing a point.**  For two points `p` and `q` of an open interval `(a, b)` there is a
smooth function with everywhere positive derivative which is the identity on `(-∞, a]` and on
`[b, ∞)` and carries `p` to `q`. -/
theorem exists_contDiff_deriv_pos_apply_eq_of_mem {a b p q : ℝ} (hap : a < p) (hpb : p < b)
    (haq : a < q) (hqb : q < b) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧ (∀ x, x ≤ a → θ x = x) ∧
      (∀ x, b ≤ x → θ x = x) ∧ θ p = q := by
  -- the shift by `q - p` to the right of `p`, the identity to the left of `a`
  obtain ⟨φ, hφ, hφd, hφa, hφp⟩ := exists_contDiff_deriv_pos_eq_affine (a := a) (b := p)
    (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := q - p) hap one_pos one_pos (by linarith)
  -- the identity to the left of `q`, the shift back to the right of `b + (q - p)`
  obtain ⟨ψ, hψ, hψd, hψq, hψb⟩ := exists_contDiff_deriv_pos_eq_affine (a := q)
    (b := b + (q - p)) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := -(q - p)) (by linarith) one_pos
    one_pos (by linarith)
  refine ⟨ψ ∘ φ, hψ.comp hφ, fun x => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have h1 : DifferentiableAt ℝ ψ (φ x) := (hψ.differentiable (by simp)).differentiableAt
    have h2 : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
    rw [deriv_comp x h1 h2]
    exact mul_pos (hψd _) (hφd x)
  · have h1 : φ x = x := by rw [hφa x hx]; ring
    rw [Function.comp_apply, h1, hψq x (by linarith)]
    ring
  · have h1 : φ x = x + (q - p) := by rw [hφp x (by linarith)]; ring
    rw [Function.comp_apply, h1, hψb _ (by linarith)]
    ring
  · have h1 : φ p = q := by rw [hφp p le_rfl]; ring
    rw [Function.comp_apply, h1, hψq q le_rfl]
    ring

/-- **Pushing finitely many points.**  For two strictly increasing sequences `p` and `q` of `n`
points of an open interval `(a, b)` there is a smooth function with everywhere positive
derivative which is the identity on `(-∞, a]` and on `[b, ∞)` and carries `p i` to `q i` for
every `i`. -/
theorem exists_contDiff_deriv_pos_apply_eq {n : ℕ} {a b : ℝ} {p q : Fin n → ℝ}
    (hp : StrictMono p) (hq : StrictMono q) (hpa : ∀ i, a < p i) (hpb : ∀ i, p i < b)
    (hqa : ∀ i, a < q i) (hqb : ∀ i, q i < b) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧ (∀ x, x ≤ a → θ x = x) ∧
      (∀ x, b ≤ x → θ x = x) ∧ ∀ i, θ (p i) = q i := by
  induction n generalizing a with
  | zero =>
    refine ⟨id, contDiff_id, fun x => ?_, fun x _ => rfl, fun x _ => rfl, fun i => i.elim0⟩
    rw [deriv_id]
    exact one_pos
  | succ n ih =>
    -- push the first point, then the others inside the interval to the right of its image
    obtain ⟨π, hπ, hπd, hπa, hπb, hπ0⟩ := exists_contDiff_deriv_pos_apply_eq_of_mem
      (hpa 0) (hpb 0) (hqa 0) (hqb 0)
    have hπm : StrictMono π := strictMono_of_deriv_pos hπd
    obtain ⟨θ, hθ, hθd, hθa, hθb, hθp⟩ := ih (a := q 0) (p := fun i => π (p i.succ))
      (q := fun i => q i.succ) (hπm.comp (hp.comp Fin.strictMono_succ))
      (hq.comp Fin.strictMono_succ)
      (fun i => by rw [← hπ0]; exact hπm (hp (Fin.succ_pos i)))
      (fun i => by rw [← hπb b le_rfl]; exact hπm (hpb i.succ))
      (fun i => hq (Fin.succ_pos i)) (fun i => hqb i.succ)
    refine ⟨θ ∘ π, hθ.comp hπ, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun i => ?_⟩
    · have h1 : DifferentiableAt ℝ θ (π x) := (hθ.differentiable (by simp)).differentiableAt
      have h2 : DifferentiableAt ℝ π x := (hπ.differentiable (by simp)).differentiableAt
      rw [deriv_comp x h1 h2]
      exact mul_pos (hθd _) (hπd x)
    · rw [Function.comp_apply, hπa x hx, hθa x (hx.trans (hqa 0).le)]
    · rw [Function.comp_apply, hπb x hx, hθb x hx]
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [Function.comp_apply, hπ0, hθa _ le_rfl]
      · exact hθp j

end SmoothReparam
