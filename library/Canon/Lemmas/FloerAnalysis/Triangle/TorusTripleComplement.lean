/-
The torus without one or two circles of the straight triple is connected.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleCurves

/-!
# Complements of the three straight circles

Cut along one of the three circles of `FloerAnalysis.TorusTriple` the torus is the image of an open
strip of the plane, and cut along two of them that of an open parallelogram, so it is connected.

## Main results

* `FloerAnalysis.TorusTriple.isPreconnected_compl_range_curve`.
* `FloerAnalysis.TorusTriple.isPreconnected_compl_union`.
-/

noncomputable section

namespace FloerAnalysis.TorusTriple

open Set HeegaardFloer TorusCircles
open scoped Manifold ContDiff Real Topology

/-- The shift of the plane that raises the `j`-th form by one unit. -/
def shift : Fin 3 → ℂ := ![1, Complex.I, 1]

/-- A point off the `j`-th circle lies over a point between two neighbouring lines. -/
theorem exists_form_mem_Ioo {j : Fin 3} {p : AngleTorus} (hp : p ∉ range (curve j)) :
    ∃ n : ℤ, n * (2 * π) < form j (lift p) ∧ form j (lift p) < (n + 1) * (2 * π) := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  exact ⟨turns (form j (lift p)), lt_of_le_of_ne ((le_div_iff₀ hπ).1 (Int.floor_le _)) fun h => hp
      (proj_lift p ▸ (proj_mem_range_curve _ j).2 (Circle.exp_eq_one.2 ⟨_, h.symm⟩)),
    (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one _)⟩

/-- No point between two neighbouring lines lies over the `j`-th circle. -/
theorem notMem_range_curve {j : Fin 3} {z : ℂ} (h : form j z ∈ Ioo 0 (2 * π)) :
    AngleTorus.proj z ∉ range (curve j) := fun hz => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 ((proj_mem_range_curve z j).1 hz)
  obtain ⟨h1, h2⟩ := h
  have hπ : (0 : ℝ) < 2 * π := by positivity
  rw [hm] at h1 h2
  have a1 : (0 : ℝ) < m := pos_of_mul_pos_left h1 hπ.le
  have a2 : (m : ℝ) < 1 := by nlinarith
  norm_cast at a1 a2
  omega

/-- The points of the plane between two neighbouring lines of one direction are a convex set. -/
theorem convex_form_preimage (j : Fin 3) : Convex ℝ (form j ⁻¹' Ioo 0 (2 * π)) := by
  have h1 : IsLinearMap ℝ fun z : ℂ => z.re + z.im :=
    ⟨fun x y => by simp; ring, fun a x => by simp; ring⟩
  fin_cases j
  · exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)
  · exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt _)
  · have e : form 2 ⁻¹' Ioo 0 (2 * π) =
        {z : ℂ | π < z.re + z.im} ∩ {z | z.re + z.im < 3 * π} := by
      ext z
      simp [form]
      intro _
      constructor <;> intro h <;> linarith
    exact e ▸ (convex_halfSpace_gt h1 π).inter (convex_halfSpace_lt h1 (3 * π))

/-- The torus without one of the circles is connected. -/
theorem isPreconnected_compl_range_curve (j : Fin 3) : IsPreconnected (range (curve j))ᶜ := by
  have hS : (range (curve j))ᶜ = AngleTorus.proj '' (form j ⁻¹' Ioo 0 (2 * π)) := by
    refine Subset.antisymm (fun p hp => ?_) ?_
    · obtain ⟨n, h1, h2⟩ := exists_form_mem_Ioo hp
      refine ⟨lift p - ((n * (2 * π) : ℝ) : ℂ) * shift j, ?_, ?_⟩
      · fin_cases j <;> simp [form, shift] at h1 h2 ⊢ <;> constructor <;> linarith
      · conv_rhs => rw [← proj_lift p]
        refine Prod.ext (Circle.exp_eq_exp.2 ?_) (Circle.exp_eq_exp.2 ?_)
        · exact ⟨![-n, 0, -n] j, by fin_cases j <;> simp [shift] <;> ring⟩
        · exact ⟨![0, -n, 0] j, by fin_cases j <;> simp [shift]; ring⟩
    · rintro _ ⟨z, h, rfl⟩
      exact notMem_range_curve h
  rw [hS]
  exact (convex_form_preimage j).isPreconnected.image _ AngleTorus.continuous_proj.continuousOn

/-- The torus without two of the circles is connected. -/
theorem isPreconnected_compl_union {j k : Fin 3} (hjk : j ≠ k) :
    IsPreconnected (range (curve j) ∪ range (curve k))ᶜ := by
  have hS : (range (curve j) ∪ range (curve k))ᶜ =
      AngleTorus.proj '' (form j ⁻¹' Ioo 0 (2 * π) ∩ form k ⁻¹' Ioo 0 (2 * π)) := by
    refine Subset.antisymm (fun p hp => ?_) ?_
    · rw [mem_compl_iff, mem_union, not_or] at hp
      obtain ⟨n, h1, h2⟩ := exists_form_mem_Ioo hp.1
      obtain ⟨l, h3, h4⟩ := exists_form_mem_Ioo hp.2
      let a : ℤ := ![![0, n, n], ![l, 0, l - n], ![l, n - l, 0]] j k
      let b : ℤ := ![![0, l, l - n], ![n, 0, n], ![n - l, l, 0]] j k
      refine ⟨lift p - ⟨a * (2 * π), b * (2 * π)⟩, ?_, ?_⟩
      · fin_cases j <;> fin_cases k <;> simp [form, a, b] at hjk h1 h2 h3 h4 ⊢ <;>
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · conv_rhs => rw [← proj_lift p]
        exact Prod.ext (Circle.exp_eq_exp.2 ⟨-a, by simp; ring⟩)
          (Circle.exp_eq_exp.2 ⟨-b, by simp; ring⟩)
    · rintro _ ⟨z, h, rfl⟩
      exact fun hz => hz.elim (notMem_range_curve h.1) (notMem_range_curve h.2)
  rw [hS]
  exact ((convex_form_preimage j).inter (convex_form_preimage k)).isPreconnected.image _
    AngleTorus.continuous_proj.continuousOn

end FloerAnalysis.TorusTriple

end
