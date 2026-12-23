import Canon.Lemmas.ComplementaryLemmas.Slice.CircleFlip

/-!
# The arc around the half turn

The arc `l ↦ turnBy (l + 2)` in the isometry group of the circle has all properties of a slice of
the trivial subgroup but one: it runs around the half turn, not around `1`.
-/

open Gauge.HalfTwistTorus Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.SliceExample

/-- The rotation by `l / 4 + 1 / 2` of a full turn. -/
def shiftedTurn (l : ℝ) : CircleFlip := turnBy (l + 2)

theorem turnBy_four : turnBy 4 = 1 := by
  refine CircleFlip.ext ?_ rfl
  refine (FlatTorus.proj_eq_proj_iff.2 fun i => ⟨-1, ?_⟩).trans FlatTorus.proj_zero
  rw [Subsingleton.elim i 0, quarter_apply]
  norm_num

theorem contMDiff_shiftedTurn : ContMDiff 𝓘(ℝ, ℝ) groupModel ∞ shiftedTurn :=
  contMDiff_turnBy.comp (contDiff_id.add contDiff_const).contMDiff

theorem coordinate_mfderiv_shiftedTurn (v : ℝ) :
    coordinate (mfderiv 𝓘(ℝ, ℝ) groupModel shiftedTurn 0 v) = v := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) groupModel shiftedTurn 0 (quarter.prod (0 : ℝ →L[ℝ] E₀)) :=
    HasMFDerivAt.comp (f := fun x : ℝ => x + 2) 0 (hasMFDerivAt_turnBy (0 + 2))
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).add_const 2).hasMFDerivAt
  rw [h.mfderiv]
  change 4 * quarter v 0 = v
  rw [quarter_apply]
  ring

theorem shiftedTurn_inv_mul (l x : ℝ) :
    (shiftedTurn l)⁻¹ * shiftedTurn x = (turnBy l)⁻¹ * turnBy x := by
  rw [shiftedTurn, shiftedTurn, ← turnBy_neg, ← turnBy_neg, ← turnBy_add, ← turnBy_add]
  congr 1
  ring

theorem shiftedTurn_neg (l : ℝ) : shiftedTurn (-l) = (shiftedTurn l)⁻¹ := by
  rw [shiftedTurn, shiftedTurn, ← turnBy_neg, neg_add, ← mul_one (turnBy (-l + -2)), ← turnBy_four,
    ← turnBy_add]
  congr 1
  ring

theorem shiftedTurn_injective {l l' : ℝ} (hl : ‖l‖ ≤ 1) (hl' : ‖l'‖ ≤ 1)
    (e : shiftedTurn l = shiftedTurn l') : l = l' := by
  have e' := (shiftedTurn_inv_mul l l').symm.trans (inv_mul_eq_one.2 e)
  exact (turnBy_mul_injective (h := 1) (h' := 1) rfl rfl hl hl'
    (congrArg (· * 1) (inv_mul_eq_one.1 e'))).1

theorem mfderivWithin_shiftedTurn_inv_mul (l : ℝ) (hl : ‖l‖ ≤ 1) (v : ℝ) :
    coordinate (mfderivWithin 𝓘(ℝ, ℝ) groupModel (fun x => (shiftedTurn l)⁻¹ * shiftedTurn x)
      (Metric.closedBall 0 1) l v) = v := by
  have h : ∀ f : ℝ → CircleFlip, f = (fun x => (turnBy l)⁻¹ * turnBy x) →
      coordinate (mfderivWithin 𝓘(ℝ, ℝ) groupModel f (Metric.closedBall 0 1) l v) = v := by
    rintro _ rfl
    exact mfderivWithin_turnBy_inv_mul l hl v
  exact h _ (funext (shiftedTurn_inv_mul l))

theorem isOpen_shiftedTurn_tube :
    IsOpen {g : CircleFlip | ∃ q : ℝ × (⊥ : Subgroup CircleFlip), ‖q.1‖ < 1 ∧
      g = shiftedTurn q.1 * q.2} := by
  have := topologicalGroup_of_lieGroup groupModel ∞ (G := CircleFlip)
  convert (isOpenMap_mul_left (turnBy 2)) _ (isOpen_turnBy_tube (⊥ : Subgroup CircleFlip)) using 1
  have e : ∀ q : ℝ × (⊥ : Subgroup CircleFlip), turnBy 2 * (turnBy q.1 * q.2) =
      shiftedTurn q.1 * q.2 := fun q => by rw [← mul_assoc, ← turnBy_add, add_comm, shiftedTurn]
  ext g
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, e q⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, e q⟩

/-- The arc stays away from `1`. -/
theorem shiftedTurn_ne_one {l : ℝ} (hl : ‖l‖ < 1) : shiftedTurn l ≠ 1 := fun e => by
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1
    (FlatTorus.proj_zero.trans (congrArg CircleFlip.turn e.symm)) 0
  rw [quarter_apply] at hn
  rw [Real.norm_eq_abs, abs_lt] at hl
  have h1 : (l + 2) / 4 = n := by simpa using hn
  have h2 : (0 : ℝ) < n := by linarith
  have h3 : (n : ℝ) < 1 := by linarith
  have h2' : 0 < n := by exact_mod_cast h2
  have h3' : n < 1 := by exact_mod_cast h3
  omega

end ComplementaryLemmas.SliceExample
