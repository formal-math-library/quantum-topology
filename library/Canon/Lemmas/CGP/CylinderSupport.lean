/-
The graph of a cylinder over a decorated surface lies over the marked points.
-/
import Canon.CGP.Cylinder
import Canon.Lemmas.CGP.CylinderEnds
import Canon.Lemmas.CGP.FigureSupport

/-!
# The graph of a cylinder

Let `M` be a decorated cobordism from `S` to `S'`, identified with the cylinder `[0, 1] × S'` by
a cylinder map `ψ` over a map which carries the marked points of `S` onto those of `S'`, whose
graph is formed by the vertical ribbons over the marked points.  Then the points of the graph
are the points of the cylinder over the marked points.  Over the identity of `S`, the vertical
segment over a base point is a path of the complement of the graph, from a base point of the
incoming end to a base point of the outgoing end.

## Main results

* `CGP.IsCylinderMap.apply_inEnd_eq`, `CGP.IsCylinderMap.apply_outEnd_eq`: a cylinder map
  carries the two ends to the bottom and the top of the cylinder.
* `CGP.DecoratedCobordism.iUnion_chart_image_support_of_figure_eq_verticalFigure`,
  `CGP.DecoratedCobordism.support_eq_of_figure_eq_verticalFigure`,
  `CGP.DecoratedCobordism.mem_support_iff_of_isCylinderMap`: the points of the graph.
* `CGP.DecoratedCobordism.exists_verticalPath`: the vertical paths over the base points.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

namespace CGP

/-- A cylinder map carries the point `x` of the incoming end to the point `(0, f x)` of the
bottom of the cylinder. -/
theorem IsCylinderMap.apply_inEnd_eq {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    {f : M.carrier → N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) (x : M.carrier) :
    ψ (W.inEnd x) = (⟨0, left_mem_Icc.2 zero_le_one⟩, f x) :=
  Prod.ext (Subtype.ext (h.apply_inEnd x).1) (h.apply_inEnd x).2

/-- A cylinder map carries the point `y` of the outgoing end to the point `(1, y)` of the top
of the cylinder. -/
theorem IsCylinderMap.apply_outEnd_eq {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    {f : M.carrier → N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) (y : N.carrier) :
    ψ (W.outEnd y) = (⟨1, right_mem_Icc.2 zero_le_one⟩, y) :=
  Prod.ext (Subtype.ext (h.apply_outEnd y).1) (h.apply_outEnd y).2

namespace DecoratedCobordism

section Support

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {M : DecoratedCobordism S S'}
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
  have h2 : M.graph.figure.2 = ∅ := by rw [hfig]; rfl
  rw [M.graph.iUnion_chart_image_support h2, hfig]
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
theorem mem_support_iff_of_isCylinderMap (hψ : IsCylinderMap M.toBordismB f ψ)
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

end Support

variable {r : ℕ} [NeZero r] {S : DecoratedSurface r} {M : DecoratedCobordism S S}
  {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
    (Icc (0 : ℝ) 1 × S.surface.carrier)}

/-- In a cylinder over a decorated surface whose graph is formed by the vertical ribbons over
the marked points, the vertical segment over the `i`-th base point is a path of the complement
of the graph, from the `i`-th base point of the incoming end to the `i`-th base point of the
outgoing end. -/
theorem exists_verticalPath (hψ : IsCylinderMap M.toBordismB id ψ)
    (hfig : M.graph.figure =
      verticalFigure S (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)))
    (i : Fin S.numComponentsB) :
    ∃ (y₀ y₁ : ↥(M.graph.support)ᶜ) (_ : y₀ ∈ M.graph.basePoints)
      (_ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
      M.toBordismB.inEnd (S.base i) = (y₀ : M.toBordismB.carrier) ∧
        M.toBordismB.outEnd (S.base i) = (y₁ : M.toBordismB.carrier) ∧
        ∀ t : unitInterval, (γ t : M.toBordismB.carrier) = ψ.symm (t, S.base i) := by
  have hnot : ∀ t : unitInterval, ψ.symm (t, S.base i) ∉ M.graph.support := by
    intro t ht
    have h1 := (mem_support_iff_of_isCylinderMap hψ hfig (image_id _) _).1 ht
    rw [Diffeomorph.apply_symm_apply] at h1
    exact S.base_notMem i h1
  have hin : M.toBordismB.inEnd (S.base i) = ψ.symm ((0 : unitInterval), S.base i) := by
    rw [← ψ.symm_apply_apply (M.toBordismB.inEnd (S.base i)), hψ.apply_inEnd_eq]
    rfl
  have hout : M.toBordismB.outEnd (S.base i) = ψ.symm ((1 : unitInterval), S.base i) := by
    rw [← ψ.symm_apply_apply (M.toBordismB.outEnd (S.base i)), hψ.apply_outEnd_eq]
    rfl
  refine ⟨⟨_, hnot 0⟩, ⟨_, hnot 1⟩, Or.inl ⟨S.base i, ⟨i, rfl⟩, hin⟩,
    Or.inr ⟨S.base i, ⟨i, rfl⟩, hout⟩,
    { toFun := fun t => ⟨ψ.symm (t, S.base i), hnot t⟩
      continuous_toFun :=
        (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
      source' := rfl
      target' := rfl }, hin, hout, fun t => rfl⟩

end DecoratedCobordism

end CGP
