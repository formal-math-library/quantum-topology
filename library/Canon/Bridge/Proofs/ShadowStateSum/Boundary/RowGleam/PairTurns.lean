/-
Turns of pairs of points carried by families of maps of the circle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.FibreTurning
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.LoopTurning

/-!
# Turns of carried pairs

A pair of points carried out by a family of maps of the circle and back by the inverse family does
not turn.  Along a band the angles are turned by one family near each end and by a change of phase
in between, and the turns of a pair add up.

## Main results

* `Canon.ShadowRow.turnsAlong_comp`: turns in another parameter.
* `Canon.ShadowRow.turnsAlong_add_undo`: out and back.
* `Canon.ShadowRow.turnsAlong_band`: the turns of a pair along a band.
* `Canon.ShadowRow.sideTurns_eq_turnsAlong`: the turns along a side.
-/

noncomputable section

open Set Function Topology
open scoped Real

namespace Canon.ShadowRow

/-- The turns in another parameter are those between the values at the ends. -/
theorem turnsAlong_comp {f : ℝ → Circle} (hf : Continuous f) {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) :
    turnsAlong (fun s => f (g s)) a b = turnsAlong f (g a) (g b) := by
  obtain ⟨L, hL, hLe⟩ := exists_turns hf
  rw [turnsAlong_eq hL.continuousOn fun s _ => hLe s,
    turnsAlong_eq (L := fun s => L (g s)) (hL.comp_continuousOn hg) fun s _ => hLe _]

/-- The turns see only the values between the ends. -/
theorem turnsAlong_congr {f f' : ℝ → Circle} {a b : ℝ} (h : EqOn f f' (uIcc a b)) :
    turnsAlong f a b = turnsAlong f' a b := by
  unfold turnsAlong
  refine congrArg (fun u : unitInterval → ℂ => (Complex.logChange u).im / (2 * π))
    (funext fun t => ?_)
  rw [h (segment_eq_uIcc a b ▸ lineMap_mem_segment ℝ a b t.2)]

/-- **Out and back.** A pair carried out by a family and back by the inverse family does not
turn. -/
theorem turnsAlong_add_undo {T T' : ℝ → Circle → Circle} (hT : Continuous (uncurry T))
    (hT' : Continuous (uncurry T')) (h₀ : ∀ w, T 0 w = w) (h₀' : ∀ w, T' 0 w = w)
    (hinv : ∀ τ w, T τ (T' τ w) = w) (p q : Circle) :
    turnsAlong (fun τ => T τ p * T τ q) 0 1 +
      turnsAlong (fun τ => T 1 (T' τ p) * T 1 (T' τ q)) 0 1 = 0 := by
  have hc : ∀ w : Circle, Continuous fun x : ℝ × ℝ => T x.1 (T' x.2 w) := fun w =>
    hT.comp (continuous_fst.prodMk (hT'.comp (continuous_snd.prodMk continuous_const)))
  obtain ⟨L, hL, hLe⟩ := exists_turns ((hc p).mul (hc q))
  simp only [Pi.mul_apply] at hLe
  rw [turnsAlong_eq (L := fun τ => L (τ, 0)) (by fun_prop) fun τ _ => by rw [hLe, h₀', h₀'],
    turnsAlong_eq (L := fun τ => L (1, τ)) (by fun_prop) fun τ _ => hLe _]
  have := sub_eq_sub_of_exp_turns_eq (f := fun τ : ℝ => L (τ, τ)) (g := fun _ => L (0, 0))
    (by fun_prop) continuous_const (fun τ => by rw [hLe, hLe, hinv, hinv, h₀', h₀', h₀, h₀]) 1 0
  simp at this
  linarith

/-- **A pair along a band**: the turns by the family at the far end, twice the change of phase,
and less the turns by the family at the near end. -/
theorem turnsAlong_band {T₀ T₁ : ℝ → Circle → Circle} (hT₀ : Continuous (uncurry T₀))
    (hT₁ : Continuous (uncurry T₁)) (h₀ : ∀ w, T₀ 0 w = w) (h₁ : ∀ w, T₁ 0 w = w) {a b : ℝ}
    {t₀ t₁ θ : ℝ → ℝ} (ht₀ : ContinuousOn t₀ (uIcc a b)) (ht₁ : ContinuousOn t₁ (uIcc a b))
    (hθ : ContinuousOn θ (uIcc a b)) (e₀ : t₀ b = 0) (e₁ : t₁ a = 0) (p q : Circle) :
    turnsAlong (fun s => T₁ (t₁ s) (T₀ (t₀ s) (Circle.exp (2 * π * θ s) * p)) *
        T₁ (t₁ s) (T₀ (t₀ s) (Circle.exp (2 * π * θ s) * q))) a b =
      turnsAlong (fun τ => T₁ τ (Circle.exp (2 * π * θ b) * p) *
          T₁ τ (Circle.exp (2 * π * θ b) * q)) 0 (t₁ b) + 2 * (θ b - θ a) -
        turnsAlong (fun τ => T₀ τ (Circle.exp (2 * π * θ a) * p) *
          T₀ τ (Circle.exp (2 * π * θ a) * q)) 0 (t₀ a) := by
  have he : Continuous fun x : ℝ × ℝ × ℝ => Circle.exp (2 * π * x.2.2) := by fun_prop
  have hc : ∀ w : Circle, Continuous fun x : ℝ × ℝ × ℝ =>
      T₁ x.1 (T₀ x.2.1 (Circle.exp (2 * π * x.2.2) * w)) := fun w =>
    hT₁.comp (continuous_fst.prodMk (hT₀.comp
      ((continuous_fst.comp continuous_snd).prodMk (he.mul continuous_const))))
  obtain ⟨L, hL, hLe⟩ := exists_turns ((hc p).mul (hc q))
  simp only [Pi.mul_apply] at hLe
  obtain ⟨c, hc'⟩ := exists_exp_turns (p * q)
  have hmid := sub_eq_sub_of_exp_turns_eq (f := fun x : ℝ => L (0, 0, x)) (g := fun x => 2 * x + c)
    (by fun_prop) (by fun_prop) (fun x => by
      rw [hLe, h₀, h₀, h₁, h₁, mul_mul_mul_comm, ← Circle.exp_add, ← hc', ← Circle.exp_add]
      ring_nf) (θ b) (θ a)
  rw [turnsAlong_eq (L := fun s => L (t₁ s, t₀ s, θ s))
      (hL.comp_continuousOn (ht₁.prodMk (ht₀.prodMk hθ))) fun s _ => hLe _,
    turnsAlong_eq (L := fun τ => L (τ, 0, θ b)) (by fun_prop) fun τ _ => by rw [hLe, h₀, h₀],
    turnsAlong_eq (L := fun τ => L (0, τ, θ a)) (by fun_prop) fun τ _ => by rw [hLe, h₁, h₁]]
  simp only [e₀, e₁] at hmid ⊢
  linarith

section Sides

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

open Geometry in
/-- The turns along a side are those of the product of the angles. -/
theorem sideTurns_eq_turnsAlong (K : SimplicialComplex ℝ E) (X : Set E) (A : E → Bool → Set E)
    (ν : E → Circle) (Ψ : ℝ → E → E) (v w : E) (t : Finset E) :
    sideTurns K X A ν Ψ v w t = turnsAlong (pairAngle K X A ν Ψ v w t) 0 1 := by
  simp [sideTurns, turnsAlong, AffineMap.lineMap_apply_ring]

end Sides

end Canon.ShadowRow

end
