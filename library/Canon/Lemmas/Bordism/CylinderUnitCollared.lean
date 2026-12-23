/-
Gluing a cylinder to a bordism with a function that is constant along a collar.
-/
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ShorterCollars

/-!
# The unit laws for bordisms with a function that is constant along a collar

A bordism is a gluing of itself and the cylinder over one of its ends.  When a function on the
bordism is constant along the collar of that end, the two maps can be chosen so that they preserve
it.

## Main results

* `BordismB.exists_isGluing_cylinder_left_of_collared`: the incoming end.
* `BordismB.exists_isGluing_cylinder_right_of_collared`: the outgoing end.
-/

open Manifold

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {α : Type*} {δ : ℝ}

/-- The values of a function that is constant along a collar, after that collar is shrunk. -/
theorem apply_shrunkCollar {F W : Type*} {c : EuclideanHalfSpace 1 × F → W} {f : W → α} {g : F → α}
    (hδ : 0 < δ) (h : ∀ p, p.1.1 0 < δ → f (c p) = g p.2) (p : EuclideanHalfSpace 1 × F) :
    f (shrunkCollar c δ p) = g p.2 :=
  h (halfLineMap (SmoothReparam.shrink δ) p.1, p.2) (halfLineCoord_halfLineMap_shrink_lt hδ p.1)

/-- A map along a collar keeps the values of a function that is constant along the collar. -/
theorem apply_collarTwist {F W : Type*} {c : EuclideanHalfSpace 1 × F → W}
    (hc : Function.Injective c) {f : W → α} {g : F → α} (h : ∀ p, f (c p) = g p.2) (φ : ℝ → ℝ)
    (w : W) : f (collarTwist c φ w) = f w := by
  by_cases hw : w ∈ Set.range c
  · obtain ⟨q, rfl⟩ := hw
    rw [collarTwist_apply hc, h, h]
  · rw [collarTwist_of_notMem_range hw]

/-- **Left unit law** for a bordism with a function that is constant along the incoming collar. -/
theorem exists_isGluing_cylinder_left_of_collared (W : BordismB M N) {f : W.carrier → α}
    {g : M.carrier → α} (hδ : 0 < δ) (h : ∀ p, p.1.1 0 < δ → f (W.inCollar p) = g p.2) :
    ∃ (j₁ : (cylinder M).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
      IsGluing (cylinder M) W W j₁ j₂ ∧ (∀ z, f (j₁ z) = g (cylinderDiffeomorph M z).2) ∧
        ∀ y, f (j₂ y) = f y := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id one_pos
  exact ⟨_, _, FurtherTheorems.LinksInSpheres.isGluing_of_shrinkInCollar hδ
    (isGluing_cylinder_left (W.shrinkInCollar hδ) (cylinder M) (cylinderDiffeomorph M)
      (fun _ => rfl) (fun _ => rfl) hβ Φ hmono hΦ0 fun t ht => hΦR t (by linarith)),
    fun z => apply_shrunkCollar hδ h _,
    apply_collarTwist (W.shrinkInCollar hδ).injective_inCollar (apply_shrunkCollar hδ h) _⟩

/-- **Right unit law** for a bordism with a function that is constant along the outgoing collar. -/
theorem exists_isGluing_cylinder_right_of_collared (W : BordismB M N) {f : W.carrier → α}
    {g : N.carrier → α} (hδ : 0 < δ) (h : ∀ p, p.1.1 0 < δ → f (W.outCollar p) = g p.2) :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder N).carrier → W.carrier),
      IsGluing W (cylinder N) W j₁ j₂ ∧ (∀ y, f (j₁ y) = f y) ∧
        ∀ z, f (j₂ z) = g (cylinderDiffeomorph N z).2 := by
  obtain ⟨σ, β, -, -, hG⟩ := exists_isGluing_cylinder_shrink W hδ
  exact ⟨_, _, hG,
    apply_collarTwist (W.shrinkOutCollar hδ).injective_outCollar (apply_shrunkCollar hδ h) _,
    fun z => apply_shrunkCollar hδ h _⟩

end BordismB
