/-
The circles of a dot configuration as a link of period one.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Kirby.DotUnlink
import Canon.Lemmas.Knot.StereographicParallel

/-!
# The link of a dot configuration

The circles `{w = a}`, for the centres `a` of a dot configuration, read in space by stereographic
projection, form a link of period one.

## Main results

* `Kirby.range_eq_setOf_secondCoord`: a dot circle is the set `{w = c}` of the 3-sphere.
* `Kirby.exists_circleLink`
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Kirby

/-- A point of the 3-sphere with `‖w - c‖ ≤ ε`, where `‖c‖ + ε < 1`, is not the pole. -/
theorem ne_spherePole_of_norm_sub_le {c : ℂ} {ε : ℝ} (hc : ‖c‖ + ε < 1)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : ‖secondCoord (x : EuclideanSpace ℝ (Fin 4)) - c‖ ≤ ε) : x ≠ Knot.spherePole := by
  rintro rfl
  have h1 : ‖secondCoord (Knot.spherePole : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    simp [secondCoord, Knot.spherePole, Complex.norm_def, Complex.normSq_apply]
  linarith [norm_sub_norm_le (secondCoord (Knot.spherePole : EuclideanSpace ℝ (Fin 4))) c]

/-- A dot circle is the set `{w = c}` of the 3-sphere. -/
theorem range_eq_setOf_secondCoord {c : ℂ} (hc : ‖c‖ < 1)
    {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hγ : ∀ t, (γ t : EuclideanSpace ℝ (Fin 4)) = overDisc ((Circle.exp t : ℂ), c)) :
    range γ = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      secondCoord (x : EuclideanSpace ℝ (Fin 4)) = c} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨t, rfl⟩
    simp [hγ, secondCoord_overDisc]
  · obtain ⟨ζ, -, hζ⟩ := exists_overDisc_eq (mem_sphere_zero_iff_norm.1 x.2).le
    rw [show secondCoord (x : EuclideanSpace ℝ (Fin 4)) = c from hx] at hζ
    have hn : ‖ζ‖ = 1 := (norm_overDisc_eq_one_iff (q := (ζ, c)) hc).1
      ((congrArg norm hζ).trans (mem_sphere_zero_iff_norm.1 x.2))
    obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨ζ, mem_sphere_zero_iff_norm.2 hn⟩
    exact ⟨t, Subtype.ext ((hγ t).trans (by rw [ht, hζ]))⟩

/-- The circles of a dot configuration are the components of a link of period one. -/
theorem exists_circleLink {S : Set ℂ} {ε : ℝ} (hc : IsDotConfiguration S ε) :
    ∃ (L : Canon.Link) (c : Fin L.numComponents → ℂ), Function.Injective c ∧ range c = S ∧
      ∀ i, range (L.curve i) = {y | secondCoord (Canon.toSphereThree y).1 = c i} := by
  obtain ⟨k, c, hinj, rfl⟩ := hc.1.fin_param
  obtain ⟨L₀, T₀, hL₀, -⟩ := exists_dotCircles_tube hc hinj
  have hc1 : ∀ i, ‖c i‖ + ε < 1 := fun i => hc.2.2.1 _ (mem_range_self i)
  obtain ⟨K, rfl, -⟩ := Knot.Link.exists_toSphere_eq L₀ fun i t =>
    ne_spherePole_of_norm_sub_le (hc1 i) (by rw [hL₀, secondCoord_overDisc]; simp [hc.2.1.le])
  refine ⟨K.toPeriodOne, c, hinj, rfl, fun i => ?_⟩
  have hp : Function.Surjective fun t : ℝ => 2 * Real.pi * t :=
    fun y => ⟨y / (2 * Real.pi), mul_div_cancel₀ y (by positivity)⟩
  show range (K i ∘ fun t : ℝ => 2 * Real.pi * t) = _
  rw [hp.range_comp]
  ext y
  have h := Set.ext_iff.1 (range_eq_setOf_secondCoord (by linarith [hc1 i, hc.2.1]) (hL₀ i))
    (Knot.stereoInv y)
  rw [Knot.toSphereThree_eq_stereoInv]
  refine ⟨fun ⟨t, ht⟩ => h.1 ⟨t, congrArg Knot.stereoInv ht⟩, fun hy => ?_⟩
  obtain ⟨t, ht⟩ := h.2 hy
  exact ⟨t, Knot.stereoInv_injective ht⟩

end Kirby

end
