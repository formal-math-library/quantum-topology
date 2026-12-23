/-
The parts of a stack of three expressions drawn in a coordinate cube of a manifold.
-/
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# The parts of a stack of three expressions drawn in a coordinate cube

Let `A ≫ D ≫ B` be a closed expression in elementary graphs, drawn in an oriented coordinate
cube `β` of a manifold (`RibbonSkein.cubeGraph`).  The middle expression `D` is drawn in the
image of the slab of the cube.

## Main results

* `RibbonSkein.part_figure_cubeGraph_comp`: in the image of the slab the graph is the image of
  the figure of `D`, and outside it is the part there of the image of the figures of `A` and
  `B`, whatever `D`.
* `RibbonSkein.support_cubeGraph_comp_subset`: the points of the graph drawn by `A ≫ D ≫ B` are
  points of the graph drawn by `A ≫ D' ≫ B` or points of the image of the slab.
* `RibbonSkein.cubeGraph_comp_diffeomorph`: the graph drawn in the image of a coordinate cube
  under an orientation-preserving diffeomorphism is the image of the graph drawn in the cube.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {β : ℝ × ℝ × ℝ → M}

/-- **The parts of a stack of three expressions drawn in a coordinate cube.**  In the image of
the slab the graph drawn by `A ≫ D ≫ B` is the image of the figure of `D`, and outside it is the
part there of the image of the figures of `A` and `B`. -/
theorem part_figure_cubeGraph_comp (hβ : IsOrientedCube o β)
    {X Y : FreeMonoidalCategory (C × Bool)}
    (A : RibbonDiagramB C FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB C Y FreeMonoidalCategory.unit) (D : RibbonDiagramB C X Y) :
    ManifoldFigure.part (cubeGraph hβ (A.comp (D.comp B))).figure ((β ∘ slab) '' Icc 0 1) =
        Figure.image I (β ∘ slab) D.figure ∧
      ManifoldFigure.part (cubeGraph hβ (A.comp (D.comp B))).figure ((β ∘ slab) '' Icc 0 1)ᶜ =
        ManifoldFigure.part
          (Figure.image I β (A.figure.map (squeeze false) ⊔
            (B.figure.map (squeeze true)).map (squeeze true))) ((β ∘ slab) '' Icc 0 1)ᶜ := by
  have hβd : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I β := fun p => (hβ.1 p).mdifferentiableAt (by simp)
  have hsd : Differentiable ℝ slab := contDiff_slab.differentiable (by simp)
  have hsc : MapsTo slab (Icc 0 1) (Icc 0 1) := fun p hp =>
    squeeze_mem_Icc true (squeeze_mem_Icc false hp)
  obtain ⟨hG, hG', hpt, hsq⟩ := RibbonDiagramB.stack_outer A B
  rw [figure_cubeGraph, RibbonDiagramB.figure_comp_comp, Figure.image_sup,
    Figure.image_map hβd hsd]
  obtain ⟨Λ, hΛ⟩ := D.isDrawn
  have hcube := Λ.figure_subset_cube
  rw [hΛ] at hcube
  refine ManifoldFigure.part_sup ?_ ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.1, hcube.1 z hz, rfl⟩
  · rintro w ⟨w₀, hw₀, -, hs⟩ x hx
    rw [hs.range_eq] at hx
    obtain ⟨q, rfl⟩ := hx
    exact ⟨w₀.1 q, interior_subset (openCube_subset_interior_cube (hcube.2 w₀ hw₀ q)), rfl⟩
  · rintro _ ⟨g, hg, rfl⟩ ⟨u, hu, hug⟩
    have hgu : slab u = g.1 := hβ.2.2 (hsc hu) (hG g hg) hug
    rw [← Figure.image_map hβd hsd]
    exact ⟨g, hpt D g hg ⟨u, hu, hgu⟩, rfl⟩
  · rintro w ⟨w₀, hw₀, -, hs⟩
    rw [hs.range_eq]
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨u, hu, huq⟩
    have hqu : slab u = w₀.1 q := hβ.2.2 (hsc hu) (hG' w₀ hw₀ (mem_range_self q)) huq
    exact disjoint_left.1 (hsq w₀ hw₀) (mem_range_self q) ⟨u, hu, hqu⟩

/-- The points of a graph drawn in a coordinate cube are points of the image of the cube. -/
theorem support_cubeGraph_subset (hβ : IsOrientedCube o β)
    (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (cubeGraph hβ D).support ⊆ β '' Icc 0 1 := by
  obtain ⟨Λ, hΛ⟩ := D.isDrawn
  have hcube := Λ.figure_subset_cube
  rw [hΛ] at hcube
  intro x hx
  rw [InManifold.support_eq_figure] at hx
  change x ∈ Sigma.fst '' (cubeGraph hβ D).figure.1 ∪
    ⋃ w ∈ (cubeGraph hβ D).figure.2, range w.1 at hx
  rw [figure_cubeGraph, Figure.image_fst_union_iUnion_range] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  refine mem_image_of_mem β ?_
  rcases hp with ⟨z, hz, rfl⟩ | hp
  · exact hcube.1 z hz
  · simp only [mem_iUnion, mem_range, exists_prop] at hp
    obtain ⟨w, hw, q, rfl⟩ := hp
    exact interior_subset (openCube_subset_interior_cube (hcube.2 w hw q))

/-- The points of the graph drawn by `A ≫ D ≫ B` in a coordinate cube are points of the graph
drawn by `A ≫ D' ≫ B` or points of the image of the slab. -/
theorem support_cubeGraph_comp_subset (hβ : IsOrientedCube o β)
    {X Y : FreeMonoidalCategory (C × Bool)}
    (A : RibbonDiagramB C FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB C Y FreeMonoidalCategory.unit) (D D' : RibbonDiagramB C X Y) :
    (cubeGraph hβ (A.comp (D.comp B))).support ⊆
      (cubeGraph hβ (A.comp (D'.comp B))).support ∪ (β ∘ slab) '' Icc 0 1 := by
  have hsupp : ∀ D₀ : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
      (cubeGraph hβ D₀).support =
        β '' (Prod.fst '' D₀.figure.1 ∪ ⋃ w ∈ D₀.figure.2, range w.1) := by
    intro D₀
    rw [InManifold.support_eq_figure, ← Figure.image_fst_union_iUnion_range (I := I),
      ← figure_cubeGraph hβ D₀]
    rfl
  obtain ⟨Λ, hΛ⟩ := D.isDrawn
  have hcube := Λ.figure_subset_cube
  rw [hΛ] at hcube
  have hslab : ∀ p ∈ Prod.fst '' (D.figure.map slab).1 ∪ ⋃ w ∈ (D.figure.map slab).2, range w.1,
      p ∈ slab '' Icc 0 1 := by
    intro p hp
    rw [Figure.image_fst_union_iUnion_range_map] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    refine mem_image_of_mem slab ?_
    rcases hu with ⟨z, hz, rfl⟩ | hu
    · exact hcube.1 z hz
    · simp only [mem_iUnion, mem_range, exists_prop] at hu
      obtain ⟨w, hw, q, rfl⟩ := hu
      exact interior_subset (openCube_subset_interior_cube (hcube.2 w hw q))
  rw [hsupp, hsupp, RibbonDiagramB.figure_comp_comp, RibbonDiagramB.figure_comp_comp]
  rintro _ ⟨p, hp, rfl⟩
  rcases hp with ⟨z, hz | hz, rfl⟩ | hp
  · exact Or.inl ⟨z.1, Or.inl ⟨z, Or.inl hz, rfl⟩, rfl⟩
  · obtain ⟨u, hu, hup⟩ := hslab z.1 (Or.inl ⟨z, hz, rfl⟩)
    exact Or.inr ⟨u, hu, congrArg β hup⟩
  · simp only [mem_iUnion, exists_prop] at hp
    obtain ⟨w, hw | hw, hpw⟩ := hp
    · refine Or.inl ⟨p, Or.inr ?_, rfl⟩
      simp only [mem_iUnion, exists_prop]
      exact ⟨w, Or.inl hw, hpw⟩
    · obtain ⟨u, hu, hup⟩ := hslab p (Or.inr (by
        simp only [mem_iUnion, exists_prop]
        exact ⟨w, hw, hpw⟩))
      exact Or.inr ⟨u, hu, congrArg β hup⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- The graph drawn by a closed expression in the image of a coordinate cube under an
orientation-preserving diffeomorphism is the image of the graph drawn in the cube. -/
theorem cubeGraph_comp_diffeomorph (hβ : IsOrientedCube o β) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ)
    (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    cubeGraph (hβ.comp_diffeomorph ψ hψ) D = (cubeGraph hβ D).mapDiffeomorph ψ hψ :=
  InManifold.Drawing.mapDiffeomorph_graph (cubeDrawing hβ (Classical.choose D.isDrawn)) ψ hψ

end RibbonSkein
