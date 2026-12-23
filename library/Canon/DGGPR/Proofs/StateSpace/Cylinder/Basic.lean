/-
Mapping cylinders over decorated surfaces without marked points.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.Lemmas.CGP.CylinderIsotopy

/-!
# Mapping cylinders over surfaces without marked points

Over surfaces without marked points every orientation-preserving diffeomorphism has an admissible
mapping cylinder, whatever the Lagrangian subspaces are, and a mapping cylinder does not change
when the diffeomorphism moves by an isotopy.

## Main results

* `DGGPR.DecoratedCobordism.IsMappingCylinder.isAdmissible`.
* `DGGPR.DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty`.
* `DGGPR.DecoratedCobordism.IsMappingCylinder.trans_isotopy`.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

universe v u

namespace DGGPR

open CategoryTheory MonoidalCategory

variable {C : Type u}

/-- A surface without marked points has no vertical ribbon. -/
theorem verticalFigure_of_marks_eq_empty [Category.{v} C] {S : DecoratedSurface C}
    (hS : S.marks = ∅) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → S.surface.carrier → X) :
    verticalFigure S j = (∅, ∅) := by
  refine Prod.ext (eq_empty_of_forall_notMem ?_) rfl
  rintro z ⟨p, hp, -⟩
  exact notMem_empty p (hS ▸ hp)

/-- Between surfaces without marked points the marked points are preserved. -/
theorem MarkedPoint.image_map_of_eq_empty {S T : DecoratedSurface C}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) (hS : S.marks = ∅)
    (hT : T.marks = ∅) : MarkedPoint.map f '' S.marks = T.marks := by
  rw [hS, hT, image_empty]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace DecoratedCobordism

variable {S T U : DecoratedSurface C}

/-- Mapping cylinders are admissible: every component reaches the incoming end. -/
theorem IsMappingCylinder.isAdmissible {M : DecoratedCobordism S T}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (hM : M.IsMappingCylinder f) :
    M.IsAdmissible := by
  obtain ⟨ψ, hψ, -, -⟩ := hM
  intro x hx
  exfalso
  have hc : IsPreconnected
      ((fun t : Icc (0 : ℝ) 1 => ψ.symm (t, (ψ x).2)) '' univ) :=
    isPreconnected_univ.image _ (ψ.symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hx1 : x ∈ (fun t : Icc (0 : ℝ) 1 => ψ.symm (t, (ψ x).2)) '' univ :=
    ⟨(ψ x).1, trivial, ψ.symm_apply_apply x⟩
  refine disjoint_left.1 hx
    (hc.subset_connectedComponent hx1 ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, trivial, rfl⟩)
    ⟨f.symm (ψ x).2, ψ.injective ?_⟩
  change ψ (M.toBordismB.inEnd (f.symm (ψ x).2)) = ψ (ψ.symm (⟨0, _⟩, (ψ x).2))
  rw [hψ.apply_inEnd_eq, ψ.apply_symm_apply, f.apply_symm_apply]

/-- **Every orientation-preserving diffeomorphism of surfaces without marked points has an
admissible mapping cylinder.** -/
theorem exists_isMappingCylinder_of_marks_eq_empty (hS : S.marks = ∅) (hT : T.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    ∃ M : DecoratedCobordism S T, M.IsAdmissible ∧ M.IsMappingCylinder f :=
  exists_isMappingCylinder_of_image_marks f hf (MarkedPoint.image_map_of_eq_empty f hS hT)

/-- **A mapping cylinder does not change when the diffeomorphism moves by an isotopy.** -/
theorem IsMappingCylinder.trans_isotopy (hT : T.marks = ∅) {M : DecoratedCobordism S T}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (hM : M.IsMappingCylinder f)
    (H : ℝ → T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × T.surface.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) : M.IsMappingCylinder (f.trans (H 1)) := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := hM
  obtain ⟨Φ, hΦ, -, hΦo⟩ := CGP.exists_cylinderTrack T.surface H hH h0
  obtain ⟨ho, ε, hε, hin, hout⟩ := hψ
  refine ⟨ψ.trans Φ, ⟨Manifold.Orientation.Preserves.diffeomorph_trans ho hΦo, min ε (1 / 3),
    lt_min hε (by norm_num), fun p hp => ?_, fun p hp => ?_⟩,
    hfig.trans ((verticalFigure_of_marks_eq_empty hT _).trans
      (verticalFigure_of_marks_eq_empty hT _).symm), hw⟩
  · obtain ⟨h1, h2⟩ := hin p (hp.trans_le (min_le_left _ _))
    have h3 : ((ψ (M.toBordismB.inCollar p)).1 : ℝ) ≤ 1 / 3 := by
      rw [h1]
      exact (div_le_self p.1.2 (by linarith [p.1.2])).trans (hp.le.trans (min_le_right _ _))
    rw [show (ψ.trans Φ) (M.toBordismB.inCollar p) = _ from hΦ (ψ (M.toBordismB.inCollar p))]
    refine ⟨h1, ?_⟩
    change H _ _ = H 1 (f p.2)
    rw [h2, CGP.isotopyTime_of_le h3]
  · obtain ⟨h1, h2⟩ := hout p (hp.trans_le (min_le_left _ _))
    have h3 : 2 / 3 ≤ ((ψ (M.toBordismB.outCollar p)).1 : ℝ) := by
      rw [h1]
      have := div_le_self p.1.2 (show (1 : ℝ) ≤ 1 + 2 * p.1.1 0 by linarith [p.1.2])
      linarith [hp.le.trans (min_le_right ε (1 / 3))]
    rw [show (ψ.trans Φ) (M.toBordismB.outCollar p) = _ from hΦ (ψ (M.toBordismB.outCollar p))]
    refine ⟨h1, ?_⟩
    change H _ _ = p.2
    rw [h2, CGP.isotopyTime_of_ge h3, h0]

end DecoratedCobordism

end DGGPR

end
