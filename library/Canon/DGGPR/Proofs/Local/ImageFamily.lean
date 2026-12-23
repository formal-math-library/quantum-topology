/-
Cube families carried into another bordism.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily

/-!
# Cube families carried into another bordism

Let the bordism of a cube family be mapped into another bordism, an open embedding at the chart.
Cobordisms that show the images of the members together with one further figure, outside finitely
many points, form a cube family in the composite chart: at the finitely many points the ribbons are
determined by continuity, which does not see the column.

## Main results

* `DGGPR.Spanning.map_figureImage`: the image of the image of a figure of space.
* `DGGPR.Spanning.IsCubeFamilyIn.isCubeFamily_image`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set Function

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image under a map of the image of a figure of space is the image under the composite,
for maps that are differentiable at its points. -/
theorem map_figureImage {M M' : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M']
    [IsManifold (𝓡∂ (2 + 1)) ∞ M'] (χ : ℝ × ℝ × ℝ → M) (j : M → M') (T : Figure C)
    (hχ : ∀ z ∈ T.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z.1)
    (hj : ∀ z ∈ T.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (χ z.1)) :
    BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) χ T) =
      Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) T := by
  refine Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩)
  · show (fun z => _) '' ((fun z => _) '' T.1) = (fun z => _) '' T.1
    rw [image_image]
    exact image_congr fun z hz => map_pushPoint z (hj z hz) (hχ z hz)
  · rintro ⟨w', ⟨w₀, hw₀, he, hs⟩, rfl⟩
    exact ⟨w₀, hw₀, he, hs.comp_left j⟩
  · rintro ⟨w₀, hw₀, he, ρ, hρ, hb⟩
    exact ⟨(χ ∘ w₀.1 ∘ ρ, w.2), ⟨w₀, hw₀, he, ρ, fun _ => rfl, hb⟩,
      Prod.ext (funext fun q => (hρ q).symm) rfl⟩

variable {S S' R R' : DecoratedSurface C} {ι : Type w}
  {X Y : FreeMonoidalCategory (C × Bool)} {W : ι → DecoratedCobordism S S'}
  {E : ι → RibbonDiagramB C X Y} {B : BordismB S.surface S'.surface}
  {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} {rest : BordismFigure C B.carrier} {n : ℤ}

namespace IsCubeFamilyIn

variable (h : IsCubeFamilyIn W E B χ U rest n)
include h

theorem mdifferentiableAt {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p :=
  (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)

/-- The chart avoids the boundary of the bordism. -/
theorem notMem_boundary {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    χ p ∉ (𝓡∂ (2 + 1)).boundary B.carrier := by
  obtain ⟨A, hA, -⟩ := h.preservesAt p hp
  have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p : ℝ × ℝ × ℝ → _) = A :=
    funext fun v => (hA v).symm
  have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (χ p) :=
    MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv (h.mdifferentiableAt hp)
      (e ▸ A.surjective) BoundarylessManifold.isInteriorPoint
  exact fun hb => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hb

/-- The image of the column is compact. -/
theorem isCompact_image_column : IsCompact (χ '' column) :=
  isCompact_column.image_of_continuousOn (h.contMDiffOn.continuousOn.mono h.column_subset)

/-- The image of a family in another bordism: members that show the images of the members and one
further figure `R₀` outside the finite set `F` are a family in the composite chart. -/
theorem isCubeFamily_image {B' : BordismB R.surface R'.surface} (j : B.carrier → B'.carrier)
    (hjc : Continuous j) (hji : Injective j)
    (hjl : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j (χ p) ∧
      B.orientation.PreservesAt B'.orientation j (χ p))
    (R₀ : BordismFigure C B'.carrier) (hR₁ : ∀ z ∈ R₀.1, z.1 ∉ j '' (χ '' column))
    (hR₂ : ∀ w ∈ R₀.2, ∀ q, w.1 q ∉ j '' (χ '' column)) {F : Set B'.carrier} (hF : F.Finite)
    (hFc : Disjoint F (j '' (χ '' column))) (n' : ℤ) (V : ι → DecoratedCobordism R R')
    (hV : ∀ i, ∃ ψ : (V i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B'.carrier,
      CGP.IsBordismEquiv (V i).toBordismB B' ψ ∧ (V i).weight = n' ∧
      ∃ T : CobordismGraph (S := R) (S' := R') B', T.figure = (V i).graph.figure.map ψ ∧
        F ⊆ T.support ∧
        {z ∈ T.figure.1 | z.1 ∉ F} =
          (BordismFigure.map j (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i)))).1 ∪
            R₀.1 ∧
        T.figure.2 =
          (BordismFigure.map j (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i)))).2 ∪
            R₀.2) :
    IsCubeFamily V E := by
  choose ψ hψ hn T hT hFT hT₁ hT₂ using hV
  have hsub : columnSlab ⊆ U := columnSlab_subset_column.trans h.column_subset
  have hcol : ∀ i, BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i))) =
      Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (columnFigure (E i)) := fun i =>
    map_figureImage χ j _ (fun z hz => h.mdifferentiableAt (hsub hz.2))
      fun z hz => (hjl _ (hsub hz.2)).1.mdifferentiableAt (by simp)
  have hmap₁ : ∀ i, (BordismFigure.map j
      (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i)))).1 =
        (BordismFigure.map j rest).1 ∪
          (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (columnFigure (E i))).1 := fun i => by
    rw [← hcol i]
    exact image_union _ _ _
  have hmap₂ : ∀ i, (BordismFigure.map j
      (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i)))).2 =
        (BordismFigure.map j rest).2 ∪
          (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (columnFigure (E i))).2 := fun i => by
    rw [← hcol i]
    exact image_union _ _ _
  set K := (j ∘ χ) '' columnSlab
  have hKc : ∀ {x}, x ∈ K → x ∈ j '' (χ '' column) := fun {x} hx => by
    rw [← image_comp]
    exact image_mono columnSlab_subset_column hx
  have hrestK : ∀ z ∈ (BordismFigure.map j rest).1, z.1 ∉ K := by
    rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, he⟩
    exact h.rest_ribbons z hz ⟨p, hp, hji he⟩
  have hcolK : ∀ i, ∀ z ∈ (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (columnFigure (E i))).1,
      z.1 ∈ K := by
    rintro i _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ hz.2
  have hoff : ∀ i i', ∀ z ∈ (T i).figure.1, z.1 ∉ F → z.1 ∉ K → z ∈ (T i').figure.1 := by
    intro i i' z hz hzF hzK
    have hz' := (hT₁ i).subset ⟨hz, hzF⟩
    rw [hmap₁] at hz'
    refine ((hT₁ i').ge ?_).1
    rw [hmap₁]
    rcases hz' with (hz' | hz') | hz'
    · exact .inl (.inl hz')
    · exact absurd (hcolK i z hz') hzK
    · exact .inr hz'
  have key : ∀ i i', ∀ z ∈ (T i).figure.1, z.1 ∉ K → z ∈ (T i').figure.1 := by
    intro i i' z hz hzK
    by_cases hzF : z.1 ∈ F
    · refine CobordismGraph.figure_fst_subset_on (T i) (T i') hF
        (O := (j '' (χ '' column))ᶜ)
        ((h.isCompact_image_column.image hjc).isClosed.isOpen_compl)
        (fun x hx => hFT i' hx.2) ?_ ⟨hz, disjoint_left.1 hFc hzF⟩
      rintro z' ⟨hz', hz'F, hz'O⟩
      exact hoff i i' z' hz' hz'F fun hk => hz'O (hKc hk)
    · exact hoff i i' z hz hzF hzK
  have hin : ∀ i, ∀ z ∈ (T i).figure.1, z.1 ∈ K →
      z ∈ (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (columnFigure (E i))).1 := by
    intro i z hz hzK
    have hz' := (hT₁ i).subset ⟨hz, fun hzF => disjoint_left.1 hFc hzF (hKc hzK)⟩
    rw [hmap₁] at hz'
    rcases hz' with (hz' | hz') | hz'
    · exact absurd hzK (hrestK z hz')
    · exact hz'
    · exact absurd (hKc hzK) (hR₁ z hz')
  let rest' : BordismFigure C B'.carrier :=
    (⋃ i, {z ∈ (T i).figure.1 | z.1 ∉ K}, (BordismFigure.map j rest).2 ∪ R₀.2)
  refine ⟨B', j ∘ χ, U, rest', n',
    ⟨h.isOpen, h.column_subset, fun p hp => ?_, hji.comp_injOn h.injOn, fun p hp => ?_,
      fun z hz => ?_, fun w hw q => ?_, fun i => ⟨ψ i, hψ i, hn i, ?_⟩⟩⟩
  · exact (hjl p hp).1.contMDiffAt.comp_contMDiffWithinAt p (h.contMDiffOn p hp)
  · exact (hjl p hp).2.comp (h.preservesAt p hp) ((hjl p hp).1.mdifferentiableAt (by simp))
      (h.mdifferentiableAt hp)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact hi.2
  · rw [image_comp]
    rcases hw with ⟨w, hw, rfl⟩ | hw
    · rintro ⟨x, hx, he⟩
      exact h.rest_coupons w hw q (hji he ▸ hx)
    · exact hR₂ w hw q
  · rw [← hT i]
    refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩) ?_
    · by_cases hzK : z.1 ∈ K
      · exact .inr (hin i z hz hzK)
      · exact .inl (mem_iUnion.2 ⟨i, hz, hzK⟩)
    · rcases hz with hz | hz
      · obtain ⟨i', hi'⟩ := mem_iUnion.1 hz
        exact key i' i z hi'.1 hi'.2
      · exact ((hT₁ i).ge (.inl ((hmap₁ i).ge (.inr hz)))).1
    · rw [hT₂ i, hmap₂ i]
      exact union_right_comm _ _ _

end IsCubeFamilyIn

end DGGPR.Spanning

end
