/-
Two mapping cylinders of one diffeomorphism are diffeomorphic, for colours in a category.
-/
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.CGP.CylinderUnique

/-!
# Uniqueness of mapping cylinders

The points of the graph of a mapping cylinder are the points over the marked points, and two
mapping cylinders of one diffeomorphism are diffeomorphic decorated cobordisms.

## Main results

* `DGGPR.DecoratedCobordism.mem_support_iff_of_isCylinderMap`: the points of the graph.
* `DGGPR.DecoratedCobordism.IsMappingCylinder.isDiffeomorphic`: uniqueness.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace DecoratedCobordism


variable {S S' : DecoratedSurface C} {M : DecoratedCobordism S S'}
  {f : S.surface.carrier → S'.surface.carrier}
  {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
    (Icc (0 : ℝ) 1 × S'.surface.carrier)}

/-- The points inside the bordism of a graph whose figure is formed by the vertical ribbons over
the marked points of `S'`, in a manifold parametrised as a cylinder by `ψ`: the points of the
open segments over the marked points. -/
theorem iUnion_chart_image_support_of_figure_eq_verticalFigure
    (hfig : M.graph.figure =
      verticalFigure S' (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x))) :
    (⋃ h, M.graph.chart h '' (M.graph.diagram.support ∩ RibbonGraphB.openCube)) =
      {x | ∃ p ∈ S'.marks, ∃ t ∈ Ioo (0 : ℝ) 1,
        x = ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, p.pt)} := by
  rw [M.graph.iUnion_chart_image_support_eq, hfig]
  rw [show (verticalFigure S' fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)).2 =
      ∅ from rfl,
    biUnion_empty, union_empty]
  ext x
  constructor
  · rintro ⟨z, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨p, hp, t, ht, rfl⟩
  · rintro ⟨p, hp, t, ht, rfl⟩
    exact ⟨_, ⟨p, hp, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The points of a graph whose figure is formed by the vertical ribbons over the marked points
of `S'`, in a manifold parametrised as a cylinder by `ψ`: the points of the open segments over
the marked points, and the marked points of the two ends. -/
theorem support_eq_of_figure_eq_verticalFigure
    (hfig : M.graph.figure =
      verticalFigure S' (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x))) :
    M.graph.support = {x | ∃ p ∈ S'.marks, ∃ t ∈ Ioo (0 : ℝ) 1,
        x = ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, p.pt)} ∪
      M.toBordismB.inEnd '' (MarkedPoint.pt '' S.marks) ∪
      M.toBordismB.outEnd '' (MarkedPoint.pt '' S'.marks) := by
  rw [← iUnion_chart_image_support_of_figure_eq_verticalFigure hfig]
  rfl

/-- Let `M` be identified with the cylinder over `S'` through a map `f` which carries the marked
points of `S` onto those of `S'`, with its graph formed by the vertical ribbons over the marked
points of `S'`.  Then the points of the graph are the points over the marked points. -/
theorem mem_support_iff_of_isCylinderMap (hψ : CGP.IsCylinderMap M.toBordismB f ψ)
    (hfig : M.graph.figure =
      verticalFigure S' (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)))
    (hmarks : f '' (MarkedPoint.pt '' S.marks) = MarkedPoint.pt '' S'.marks)
    (x : M.toBordismB.carrier) :
    x ∈ M.graph.support ↔ (ψ x).2 ∈ MarkedPoint.pt '' S'.marks := by
  rw [support_eq_of_figure_eq_verticalFigure hfig]
  constructor
  · rintro ((hx | ⟨y, hy, rfl⟩) | ⟨y, ⟨p, hp, rfl⟩, rfl⟩)
    · obtain ⟨p, hp, t, ht, rfl⟩ := hx
      rw [Diffeomorph.apply_symm_apply]
      exact ⟨p, hp, rfl⟩
    · rw [hψ.apply_inEnd_eq, ← hmarks]
      exact mem_image_of_mem f hy
    · rw [hψ.apply_outEnd_eq]
      exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, hpx⟩
    rcases eq_or_lt_of_le (ψ x).1.2.1 with h0 | h0
    · left
      right
      obtain ⟨y, hy, hfy⟩ : p.pt ∈ f '' (MarkedPoint.pt '' S.marks) :=
        hmarks ▸ mem_image_of_mem _ hp
      refine ⟨y, hy, ψ.injective ?_⟩
      change ψ (M.toBordismB.inEnd y) = ψ x
      rw [hψ.apply_inEnd_eq]
      exact Prod.ext (Subtype.ext h0) (hfy.trans hpx)
    · rcases eq_or_lt_of_le (ψ x).1.2.2 with h1 | h1
      · right
        refine ⟨p.pt, ⟨p, hp, rfl⟩, ψ.injective ?_⟩
        change ψ (M.toBordismB.outEnd p.pt) = ψ x
        rw [hψ.apply_outEnd_eq]
        exact Prod.ext (Subtype.ext h1.symm) hpx
      · left
        left
        refine ⟨p, hp, ((ψ x).1 : ℝ), ⟨h0, h1⟩, ?_⟩
        rw [projIcc_val, hpx, Prod.mk.eta, Diffeomorph.symm_apply_apply]

/-- **Uniqueness of mapping cylinders.** -/
theorem IsMappingCylinder.isDiffeomorphic {S S' : DecoratedSurface C}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M M' : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) (h' : M'.IsMappingCylinder f) : M.IsDiffeomorphic M' := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  obtain ⟨ψ', hψ', hfig', hw'⟩ := h'
  refine ⟨ψ.trans ψ'.symm, hψ.isBordismEquiv hψ', ?_, hw.trans hw'.symm⟩
  have hd : ∀ (g : Icc (0 : ℝ) 1 × S'.surface.carrier → M'.toBordismB.carrier),
      ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ g → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
        MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1))
          (fun q : ℝ × S'.surface.carrier => g (projIcc (0 : ℝ) 1 zero_le_one q.1, q.2)) (t, x) :=
    fun g hg t ht x => (hg.contMDiffAt.comp (t, x)
      (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp)
  rw [hfig', hfig, verticalFigure_map]
  · refine congrArg (verticalFigure S') (funext fun t => funext fun x => ?_)
    change ψ'.symm (ψ (ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x))) = _
    rw [Diffeomorph.apply_symm_apply]
  · exact fun p _ t _ => (ψ.trans ψ'.symm).mdifferentiable (by simp) _
  · exact fun t ht x => (ψ.symm.contMDiff.contMDiffAt.comp (t, x)
      (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp)
  · exact hd _ (((ψ.trans ψ'.symm).contMDiff).comp ψ.symm.contMDiff)

end DecoratedCobordism

end DGGPR

end
