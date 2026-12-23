/-
The all-A state surface of a given plane diagram, with arbitrarily thin tubes about the link.
-/
import Canon.Knot.StateSurface.Proofs.Model.Exterior

/-!
# Thin tubes about a drawn state surface

Every plane diagram has an all-`A` state surface with an exterior adapted to it, and shrinking the
tubes of an adapted exterior along their radii gives one whose tubes lie in any neighbourhood of
the link.

## Main results

* `SkeinStructure.StateSurface.exists_isExteriorAdaptedTo_compl_subset`
* `SkeinStructure.StateSurface.exists_adapted_surface`
-/

open scoped Manifold
open Metric Set Topology Filter

noncomputable section

namespace SkeinStructure.StateSurface

/-- An adapted exterior can be enlarged into one whose tubes lie in a given neighbourhood of the
link. -/
theorem exists_isExteriorAdaptedTo_compl_subset {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : L.IsExteriorAdaptedTo F E)
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) (hLU : L.carrier ⊆ U) :
    ∃ E', L.IsExteriorAdaptedTo F E' ∧ E'ᶜ ⊆ U := by
  obtain ⟨ν, hν, hcore, hdisj, hF, -⟩ := h
  have hev : ∀ᶠ w : ℂ in 𝓝 0, ∀ i z, ν i (z, w) ∈ U := eventually_all.2 fun i => by
    refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
      (P := fun w z => ν i (z, w) ∈ U) fun z _ => ?_).mono fun w hw z => hw z (mem_univ z)
    exact (hU.preimage ((hν i).continuous.comp continuous_swap)).mem_nhds
      (hLU (mem_iUnion.2 ⟨i, (hcore i).subset ⟨(z, 0), rfl, rfl⟩⟩))
  obtain ⟨c, hc, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set r : ℝ := min c 1 with hr
  have hr0 : 0 < r := lt_min hc one_pos
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  let shrink : Circle × ℂ → Circle × ℂ := Prod.map id ((r : ℂ) * ·)
  have hshrink : IsOpenEmbedding shrink :=
    IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ _ hr').isOpenEmbedding
  have hnorm : ∀ w : ℂ, ‖(r : ℂ) * w‖ = r * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  refine ⟨(⋃ i, (ν i ∘ shrink) '' {p | ‖p.2‖ < 1})ᶜ, ⟨fun i => ν i ∘ shrink,
    fun i => (hν i).comp hshrink, fun i => ?_, fun i j hij =>
      (hdisj hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _), fun i => ?_,
    rfl⟩, ?_⟩
  · rw [← hcore i, image_comp]
    congr 1
    ext ⟨z, w⟩
    exact ⟨fun ⟨q, (hq : q.2 = 0), e⟩ => by rw [← e]; simp [shrink, hq],
      fun hw => ⟨(z, w), hw, Prod.ext rfl (by simp [show w = 0 from hw, shrink])⟩⟩
  · obtain ⟨σ, hσ⟩ := hF i
    refine ⟨σ, fun z w hw => (hσ z ((r : ℂ) * w) ?_).trans ?_⟩
    · rw [hnorm]
      exact mul_le_one₀ (min_le_right _ _) (norm_nonneg w) hw
    · rw [hnorm, Complex.ofReal_mul, mul_assoc, mul_right_inj' hr']
  · rw [compl_compl]
    refine iUnion_subset fun i => ?_
    rintro _ ⟨⟨z, w⟩, (hw : ‖w‖ < 1), rfl⟩
    refine hball (y := (r : ℂ) * w) ?_ i z
    rw [dist_zero_right, hnorm]
    exact (mul_lt_of_lt_one_right hr0 hw).trans_le (min_le_left _ _)

variable {n : ℕ}

/-- **A standard drawing of a given diagram.** Every plane diagram has an all-`A` state surface
with adapted exteriors in every neighbourhood of the link. -/
theorem exists_adapted_surface (D : Diagram.PlaneDiagram n) :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (F : Set (EuclideanSpace ℝ (Fin 3))), D.IsAllAStateSurface L F ∧
      ∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen U → L.toSphere.carrier ⊆ U →
        ∃ E, L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E ∧ Eᶜ ⊆ U := by
  obtain ⟨X⟩ := nonempty_boxSystem D
  obtain ⟨S⟩ := X.nonempty_stateDiscs
  obtain ⟨δ, hδ⟩ := X.exists_isLow
  obtain ⟨L, hL, hax, hflat, hbox⟩ := X.exists_link hδ.1
  obtain ⟨E, hE⟩ := S.exists_isExteriorAdaptedTo hδ hL hax hflat hbox
  exact ⟨L, S.surface δ, S.isAllAStateSurface hδ hL hflat hbox,
    fun U hU hLU => exists_isExteriorAdaptedTo_compl_subset hE hU hLU⟩

end SkeinStructure.StateSurface

end
