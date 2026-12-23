/-
Piecewise linear maps of complexes in the coordinates at their vertices.
-/
import Canon.Bridge.Proofs.DefectTQFT.RTDefect.FullSubdivision
import Canon.Lemmas.DefectTQFT.Bord.TopIso

/-!
# Piecewise linear maps in coordinates

A map of complexes is piecewise linear if it is so in the coordinates at their vertices.

## Main results

* `DefectTQFT.StratifiedComplex.isPLAt_of_coords`
-/

open Geometry Canon

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- The coordinates at the vertices, extended by zero, are the coordinates. -/
theorem extend_coords {x : ℕ → ℝ} (hx : x ∈ P.points) :
    Function.extend Subtype.val (P.coords x) 0 = x := funext fun v => by
  by_cases hv : v ∈ P.vertexFinset
  · exact Subtype.val_injective.extend_apply (P.coords x) 0 ⟨v, hv⟩
  · rw [Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => hv (hw ▸ w.2), hx.2.1 v hv]
    rfl

/-- A map is piecewise linear if it is so in the coordinates at the vertices. -/
theorem isPLAt_of_coords {K : SimplicialComplex ℝ (P.vertexFinset → ℝ)} (e : P.Space ≃ₜ K.space)
    (he : ∀ x, (e x : P.vertexFinset → ℝ) = P.coords x.1)
    {τ : (P.vertexFinset → ℝ) → Q.vertexFinset → ℝ} (hτ : IsPiecewiseAffineOn τ K.space)
    {g : P.Space → Q.Space} (hg : ∀ x, τ (e x) = Q.coords (g x).1) (x : P.Space) :
    IsPLAt g x := by
  classical
  obtain ⟨U, hU, A, hA, hUA⟩ := hτ.2 (e x) (e x).2
  refine ⟨e ⁻¹' (Subtype.val ⁻¹' U),
    e.continuous.continuousAt (preimage_coe_mem_nhds_subtype.2 hU),
    hA.toFinset.image fun a : (P.vertexFinset → ℝ) →ᴬ[ℝ] Q.vertexFinset → ℝ =>
      (Function.ExtendByZero.linearMap ℝ Subtype.val).toAffineMap.comp
        (a.toAffineMap.comp P.coords.toAffineMap), fun y hy => ?_⟩
  obtain ⟨a, ha, hay⟩ := hUA _ hy
  refine ⟨_, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 ha),
    (extend_coords (g y).2).symm.trans ?_⟩
  rw [← hg, hay, he]
  rfl

end DefectTQFT.StratifiedComplex
