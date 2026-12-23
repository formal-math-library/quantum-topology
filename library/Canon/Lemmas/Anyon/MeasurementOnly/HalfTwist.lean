/-
The curve of a pairwise measurement is determined by its half twist.
-/
import Canon.Lemmas.Anyon.MeasurementOnly.CurveStabiliser
import Canon.Lemmas.Braid.HalfTwistCentraliser

/-!
# Curves with the same half twist

A simple closed curve around two points is the boundary of a disc, and the half twist of that disc
depends on the curve alone: for the curve that the braid `g` makes of the small curve around the
points `j`, `j + 1` it is `g σ_j g⁻¹`. So two pairs `(g, j)`, `(g', j')` that give one curve have
`g σ_j g⁻¹ = g' σ_{j'} g'⁻¹`, and these two pairs then give the same projection.

## Main results

* `Anyon.exists_halfTwist_last`: every pair has one with the last index, of the same half twist
  and the same projections.
* `Anyon.curveProj_eq_of_halfTwist_eq`: pairs with one half twist have the same projections.
* `Anyon.curveProj_comp_braidMor`: a braid carries the measurement of a curve along.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

open Braid (BraidGroup)
open Braid.BraidGroup (σ)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [BraidedCategory C]

/-- Moving the index of a pair to the last place keeps the half twist and the projections. -/
theorem exists_halfTwist_last {m : ℕ} (γ : PairCurve (m + 2)) :
    ∃ g : BraidGroup (m + 2),
      g * σ (⟨m, by omega⟩ : Fin (m + 2 - 1)) * g⁻¹ = γ.1 * σ γ.2 * γ.1⁻¹ ∧
        ∀ (z : SimpleClass C) (x : Fin (m + 2) → C),
          curveProj z γ x =
            curveProj z ((g, ⟨m, by omega⟩) : PairCurve (m + 2)) x := by
  obtain ⟨g, ⟨j, hj⟩⟩ := γ
  obtain ⟨d, hd⟩ : ∃ d, j + d = m := ⟨m - j, by omega⟩
  induction d generalizing g j with
  | zero =>
    obtain rfl : j = m := by omega
    exact ⟨g, rfl, fun _ _ => rfl⟩
  | succ d ih =>
    let a : Fin (m + 2 - 1) := ⟨j, hj⟩
    let b : Fin (m + 2 - 1) := ⟨j + 1, by omega⟩
    obtain ⟨g', h1, h2⟩ := ih (g * (σ a * σ b)⁻¹) (j + 1) (by omega) (by omega)
    refine ⟨g', h1.trans ?_, fun z x => ?_⟩
    · change g * (σ a * σ b)⁻¹ * σ b * (g * (σ a * σ b)⁻¹)⁻¹ = g * σ a * g⁻¹
      have hab : σ a * σ b * σ a = σ b * σ a * σ b := Braid.BraidGroup.σ_braid rfl
      calc g * (σ a * σ b)⁻¹ * σ b * (g * (σ a * σ b)⁻¹)⁻¹ =
            g * (σ a * σ b)⁻¹ * (σ b * σ a * σ b) * g⁻¹ := by group
        _ = g * (σ a * σ b)⁻¹ * (σ a * σ b * σ a) * g⁻¹ := by rw [hab]
        _ = g * σ a * g⁻¹ := by group
    · rw [← h2 z x, ← curveProj_mul_moveRight z (g * (σ a * σ b)⁻¹) x a b rfl,
        inv_mul_cancel_right]

/-- A braid that commutes with the last half twist does not change the projections of the last
index. -/
theorem curveProj_mul_of_commute_last {m : ℕ} (z : SimpleClass C) (g : BraidGroup (m + 2))
    {h : BraidGroup (m + 2)} (hh : Commute h (σ (⟨m, by omega⟩ : Fin (m + 2 - 1))))
    (x : Fin (m + 2) → C) :
    curveProj z ((g * h, ⟨m, by omega⟩) : PairCurve (m + 2)) x =
      curveProj z ((g, ⟨m, by omega⟩) : PairCurve (m + 2)) x := by
  rw [← Braid.Combing.gen_of_lt (show m < m + 2 - 1 by omega),
    ← Braid.mem_closure_lastPairBraids_iff] at hh
  induction hh using Subgroup.closure_induction generalizing g with
  | mem b hb =>
    rcases hb with (rfl | ⟨i, hi, rfl⟩) | ⟨k, hk, rfl⟩
    · rw [Braid.Combing.gen_of_lt (show m < m + 2 - 1 by omega)]
      exact curveProj_mul_σ_self z g x _
    · simp only [Set.mem_ofPred_eq] at hi
      rw [Braid.Combing.gen_of_lt (show i < m + 2 - 1 by omega)]
      exact curveProj_mul_σ_far z g x _ _ (Or.inl (by simp only; omega))
    · subst hk
      rw [Braid.Combing.gen_of_lt (show k < k + 1 + 2 - 1 by omega),
        Braid.Combing.gen_of_lt (show k + 1 < k + 1 + 2 - 1 by omega)]
      exact curveProj_mul_doubleCrossLeft z g x _ _ rfl
  | one => rw [mul_one]
  | mul a b _ _ iha ihb => rw [← mul_assoc, ihb, iha]
  | inv a _ iha =>
    have h := iha (g * a⁻¹)
    rw [inv_mul_cancel_right] at h
    exact h.symm

/-- **Pairs with one half twist, so all pairs of one curve, give the same projections.** -/
theorem curveProj_eq_of_halfTwist_eq {N : ℕ} {γ γ' : PairCurve N}
    (h : γ.1 * σ γ.2 * γ.1⁻¹ = γ'.1 * σ γ'.2 * γ'.1⁻¹) (z : SimpleClass C) (x : Fin N → C) :
    curveProj z γ x = curveProj z γ' x := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by have := γ.2.isLt; omega⟩
  obtain ⟨g, hg, hz⟩ := exists_halfTwist_last (C := C) γ
  obtain ⟨g', hg', hz'⟩ := exists_halfTwist_last (C := C) γ'
  rw [hz, hz', ← mul_inv_cancel_left g' g]
  refine curveProj_mul_of_commute_last z g' ?_ x
  have e := hg.trans (h.trans hg'.symm)
  set s := σ (⟨m, by omega⟩ : Fin (m + 2 - 1))
  calc g'⁻¹ * g * s = g'⁻¹ * (g * s * g⁻¹) * g := by group
    _ = g'⁻¹ * (g' * s * g'⁻¹) * g := by rw [e]
    _ = s * (g'⁻¹ * g) := by group

end Anyon

namespace Anyon

open Braid (BraidGroup)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [BraidedCategory C]

/-- A braid `h` carries the measurement along the curve of `(g, j)` to that of `(h g, j)`. -/
theorem curveProj_comp_braidMor {N : ℕ} (z : SimpleClass C) (h : BraidGroup N) (γ : PairCurve N)
    (x y : Fin N → C) (hy : ∀ i, y (Braid.BraidGroup.toPerm N h i) = x i) :
    curveProj z γ x ≫ braidMor h x y hy =
      braidMor h x y hy ≫ curveProj z ((h * γ.1, γ.2) : PairCurve N) y := by
  obtain ⟨g, j⟩ := γ
  have hp : ∀ i, y (Braid.BraidGroup.toPerm N (h * g) i) =
      x (Braid.BraidGroup.toPerm N g i) := fun i => by rw [map_mul]; exact hy _
  have key : ∀ (w : Fin N → C) (_ : w = fun i => x (Braid.BraidGroup.toPerm N g i))
      (h₁ : ∀ i, w (Braid.BraidGroup.toPerm N (h * g)⁻¹ i) = y i)
      (h₂ : ∀ i, y (Braid.BraidGroup.toPerm N (h * g) i) = w i),
      curveProj z (g, j) x ≫ braidMor h x y hy =
        braidMor h x y hy ≫ braidMor (h * g)⁻¹ y w h₁ ≫
          adjacentProj z j.val (List.ofFn w) ≫ braidMor (h * g) w y h₂ := by
    rintro _ rfl h₁ h₂
    rw [← reassoc_of% braidMor_mul (h * g)⁻¹ h x y _ hy h₁ (fun i => by
        rw [show (h * g)⁻¹ * h = g⁻¹ by group]; simp [map_inv]),
      braidMor_congr (show (h * g)⁻¹ * h = g⁻¹ by group),
      braidMor_mul h g _ x y (fun _ => rfl) hy h₂]
    simp only [curveProj, Category.assoc]
  exact key _ (funext hp) _ _

end Anyon
