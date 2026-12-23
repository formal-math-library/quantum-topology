/-
Arcs in connected open subsets of manifolds.
-/
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Arcs in connected open sets

Two points of a connected open subset of a boundaryless manifold of dimension at least two are
the ends of an arc in it: a short segment of a chart at the first point, moved by a
diffeomorphism which fixes this point and the outside of the set.

## Main results

* `Bridge.exists_arc_of_isPreconnected`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Bridge

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]

/-- Two different points of a connected open set are joined by an arc in it. -/
theorem exists_arc_of_isPreconnected (hn : 1 < n) {W : Set X} (hWo : IsOpen W)
    (hW : IsPreconnected W) {a b : X} (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b) :
    ∃ c : ℝ → X, ContinuousOn c (Icc (-1) 1) ∧ InjOn c (Icc (-1) 1) ∧
      MapsTo c (Icc (-1) 1) W ∧ c (-1) = a ∧ c 1 = b := by
  set ψ := chartAt (EuclideanSpace ℝ (Fin n)) a
  have haψ : a ∈ ψ.source := mem_chart_source _ a
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (ψ.isOpen_inter_preimage_symm hWo) (ψ a)
    ⟨ψ.map_source haψ, by rwa [mem_preimage, ψ.left_inv haψ]⟩
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (r / 4)
  have hv : v ≠ 0 := by simp [v, hr.ne']
  set p : ℝ → EuclideanSpace ℝ (Fin n) := fun x => ψ a + (x + 1) • v
  have hp : ∀ x ∈ Icc (-1 : ℝ) 1, p x ∈ ψ.target ∩ ψ.symm ⁻¹' W := fun x hx => hball <| by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 4), abs_of_nonneg (by linarith [hx.1])]
    nlinarith [hx.2]
  have hinj : InjOn (ψ.symm ∘ p) (Icc (-1) 1) := fun x hx y hy e => by
    have := ψ.symm.injOn (hp x hx).1 (hp y hy).1 e
    exact add_right_cancel (smul_left_injective ℝ hv (add_left_cancel this))
  have hne : ψ.symm (p 1) ≠ a := fun e => by
    have : (ψ.symm ∘ p) 1 = (ψ.symm ∘ p) (-1) := by
      rw [comp_apply, comp_apply, e]
      simp [p, ψ.left_inv haψ]
    have := hinj (right_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num)) this
    norm_num at this
  have h1 : ψ.symm (p 1) ∈ W := (hp 1 (right_mem_Icc.2 (by norm_num))).2
  obtain ⟨φ, hφ, hout, hfix, -, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_finite
    (I := 𝓡 n) (by simpa using hn) hWo hW (fun x _ => BoundarylessManifold.isInteriorPoint)
    (finite_singleton a) (a := ψ.symm (p 1)) (b := b) ⟨h1, hne⟩ ⟨hb, hab.symm⟩
  refine ⟨φ ∘ ψ.symm ∘ p, φ.continuous.comp_continuousOn
      (ψ.continuousOn_symm.comp (by fun_prop) fun x hx => (hp x hx).1),
    φ.injective.comp_injOn hinj, fun x hx => ?_, ?_, hφ⟩
  · by_contra h
    refine h ?_
    have e : φ (ψ.symm (p x)) = ψ.symm (p x) := φ.injective (hout _ h)
    change φ (ψ.symm (p x)) ∈ W
    rw [e]
    exact (hp x hx).2
  · simp [p, ψ.left_inv haψ, hfix a rfl]

end Bridge

end
