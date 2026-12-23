/-
A way out of the cylinder of a twist.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.CylinderTwist

/-!
# Leaving the cylinder off its wall and off curves

From every point off the wall of the cylinder and off finitely many curves a connected open set
with the same property leads out of the cylinder: near the point the vertical lines that meet
neither are dense.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_isPreconnected_leaving_cylinder`
-/

open Set Filter Topology Module
open Canon (twistWall twistCylinder)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- **A way out of the cylinder.** -/
theorem exists_isPreconnected_leaving_cylinder {ι : Type*} [Countable ι] {γ : ι → ℝ → E}
    (hγ : ∀ i, ContDiff ℝ 1 (γ i)) (hcl : IsClosed (⋃ i, range (γ i))) {a : E}
    (haW : a ∉ twistWall) (haγ : a ∉ ⋃ i, range (γ i)) :
    ∃ (Ω : Set E) (q : E), IsOpen Ω ∧ IsPreconnected Ω ∧ Disjoint Ω twistWall ∧
      Disjoint Ω (⋃ i, range (γ i)) ∧ a ∈ Ω ∧ q ∈ Ω ∧ q ∉ twistCylinder := by
  set F := twistWall ∪ ⋃ i, range (γ i) with hF
  have hW : IsClosed twistWall := by
    have h1 : Continuous fun p : E => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
    have h2 : Continuous fun p : E => |p 2| := by fun_prop
    exact (isClosed_eq h1 continuous_const).inter (isClosed_le h2 continuous_const)
  have hFc : IsClosed F := hW.union hcl
  set Ω := connectedComponentIn Fᶜ a with hΩdef
  have haF : a ∈ Fᶜ := fun h => h.elim haW haγ
  have hΩo : IsOpen Ω := hFc.isOpen_compl.connectedComponentIn
  have haΩ : a ∈ Ω := mem_connectedComponentIn haF
  have hΩF : Ω ⊆ Fᶜ := connectedComponentIn_subset _ _
  -- the plan of the curves and of the wall is small
  obtain ⟨π, hπ⟩ : ∃ π : E →L[ℝ] ℝ × ℝ, ∀ p, π p = (p 0, p 1) :=
    ⟨(PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).prod (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1),
      fun p => rfl⟩
  have hd : Dense ((⋃ i, (π ∘ γ i) '' univ) ∪
      (fun t => (Real.cos t, Real.sin t)) '' univ)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_union, dimH_iUnion]
    have h1 : ∀ δ : ℝ → ℝ × ℝ, ContDiff ℝ 1 δ → dimH (δ '' univ) ≤ 1 := fun δ hδ =>
      (Canon.dimH_image_le_of_contDiffAt fun t _ => hδ.contDiffAt).trans_eq
        (by rw [finrank_self]; norm_num)
    refine lt_of_le_of_lt (max_le (iSup_le fun i => h1 _ (π.contDiff.comp (hγ i)))
      (h1 _ (Real.contDiff_cos.prodMk Real.contDiff_sin))) ?_
    rw [finrank_prod, finrank_self]
    norm_num
  have hopen : IsOpenMap π := by
    refine π.isOpenMap fun z => ⟨!₂[z.1, z.2, 0], ?_⟩
    simp [hπ]
  obtain ⟨x, ⟨p, hp, rfl⟩, hx⟩ := hd.inter_open_nonempty _ (hopen Ω hΩo) ⟨π a, a, haΩ, rfl⟩
  simp only [mem_compl_iff, mem_union, mem_iUnion, mem_image, mem_univ, true_and, not_or,
    not_exists, Function.comp_apply] at hx
  let v : ℝ → E := fun s => !₂[p 0, p 1, p 2 + s]
  have hv : Continuous v := by fun_prop
  have hπv : ∀ s, π (v s) = π p := fun s => by simp [hπ, v]
  have hvF : ∀ s, v s ∈ Fᶜ := fun s hs => by
    rcases hs with hs | hs
    · obtain ⟨t, htc, hts⟩ : ∃ t, Real.cos t = p 0 ∧ Real.sin t = p 1 := by
        have h1 : p 0 ^ 2 + p 1 ^ 2 = 1 := by simpa [v] using hs.1
        have hz : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
          rw [← one_pow 2, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
            Complex.normSq_apply]
          simpa [sq] using h1
        exact ⟨Complex.arg ⟨p 0, p 1⟩,
          by rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz]; norm_num)), hz, div_one],
          by rw [Complex.sin_arg, hz, div_one]⟩
      exact hx.2 t (by rw [hπ, htc, hts])
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hs
      exact hx.1 i t (by rw [ht, hπv])
  refine ⟨Ω, v (|p 2| + 2), hΩo, isPreconnected_connectedComponentIn,
    disjoint_left.2 fun y hy hm => hΩF hy (.inl hm), disjoint_left.2 fun y hy hm => hΩF hy (.inr hm),
    haΩ, ?_, fun h => ?_⟩
  · have h0 : v 0 = p := by ext i; fin_cases i <;> simp [v]
    rw [hΩdef, connectedComponentIn_eq (h0 ▸ hp : v 0 ∈ connectedComponentIn Fᶜ a)]
    exact (isPreconnected_range hv).subset_connectedComponentIn (mem_range_self _)
      (range_subset_iff.2 hvF) (mem_range_self _)
  · have h2 : |p 2 + (|p 2| + 2)| ≤ 1 := by simpa [v] using h.2
    linarith [(abs_le.1 h2).2, neg_abs_le (p 2)]

end FiniteTypeFoundations.RelativeKirby

end
