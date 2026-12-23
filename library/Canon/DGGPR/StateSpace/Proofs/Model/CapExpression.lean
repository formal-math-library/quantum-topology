/-
An expression for a coupon under straight ribbons of which two are joined by a cap.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.PlanarCap
import Canon.DGGPR.StateSpace.Proofs.Twists.ColumnPlaces
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedColumn

/-!
# The column with a cap

Over a coupon without source the two ribbons of the middle part of a row `L ⊗ ((B, +)(B, -) ⊗ R)`
are joined by a cap, and the other ones stay straight.  A diffeomorphism supported in the open
block carries this figure of the column onto that of an expression with the value of the coupon
followed by the cap, and fixes the coupon of that value under straight ribbons over `L` and `R`.

## Main definitions

* `FieldTheoryResults.DGGPR.cappedColumn`.

## Main results

* `FieldTheoryResults.DGGPR.exists_cappedExpression`.
-/

open scoped ContDiff Manifold Topology
open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR.Spanning

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The column with a cap**: the coupon, and over it the cap between straight ribbons. -/
def cappedColumn (y z : ℝ → ℝ) (L R : FreeMonoidalCategory (C × Bool)) (B : C)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor ((capRow B).tensor R))) : Figure C :=
  blockColumn L R FreeMonoidalCategory.unit f (capFigure y z B)

/-- A map supported in the block fixes a coupon under straight ribbons beside the block. -/
theorem map_straightColumn (L R : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor (FreeMonoidalCategory.unit.tensor R)))
    {K : Set (ℝ × ℝ × ℝ)}
    (Ψ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) (hK : IsCompact K)
    (hKo : K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Ioo (1 / 2 : ℝ) 1)
    (hfix : ∀ x ∉ K, Ψ x = x) :
    (columnFigure ((RibbonDiagramB.coupon _ _ f).comp (RibbonDiagramB.id _))).map Ψ =
      columnFigure ((RibbonDiagramB.coupon _ _ f).comp (RibbonDiagramB.id _)) := by
  have hY : ∀ b ∈ rowSpots (L.tensor (FreeMonoidalCategory.unit.tensor R)),
      b.1 ∉ Ioo (1 / 2 : ℝ) (3 / 4) := by
    intro b hb
    rw [rowSpots_tensor, rowSpots_tensor, List.map_append, List.map_map] at hb
    simp only [List.mem_append, List.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    · exact fun h => absurd h.1 (by linarith [(rowSpots_mem ha).2])
    · simp [rowSpots, RibbonDiagramB.places] at ha
    · exact fun h => absurd h.2 (by linarith [(rowSpots_mem ha).1])
  obtain ⟨hc1, hc2⟩ := fst_mem_coupon f
  refine map_eq_self_of_block Ψ hK hKo hfix ?_ ?_
  · rintro z ⟨hz, -⟩ hm
    obtain ⟨-, ⟨m1, m2⟩, m3, m4⟩ := hm
    simp only [RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union] at hz
    rcases hz with (⟨z₁, hz₁, rfl⟩ | hz) | ⟨z₁, hz₁, rfl⟩
    · obtain ⟨-, -, ht⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary _) hz₁
      simp only [shift] at m3
      linarith [ht.2]
    · rcases hz with ⟨z₁, hz₁, rfl⟩ | ⟨z₁, hz₁, rfl⟩
      · have := hc1 z₁ hz₁
        simp only [squeeze, level, Bool.false_eq_true, if_false] at m3
        linarith
      · obtain ⟨a, ha, s, -, x, -, y, -, w, rfl⟩ := hz₁
        obtain ⟨b, hb, rfl⟩ := (mem_boundary_iff _ a).1 ha
        exact hY b hb ⟨by simpa [squeeze] using m1, by simpa [squeeze] using m2⟩
    · obtain ⟨-, -, ht⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary _) hz₁
      simp only [shift] at m4
      linarith [ht.1]
  · rintro w hw q hm
    change w ∈ ((RibbonDiagramB.coupon _ _ f).figure.map (squeeze false) ⊔
      (RibbonDiagramB.boundary (L.tensor (FreeMonoidalCategory.unit.tensor R))).cylinder.map
        (squeeze true)).2 at hw
    simp only [Prod.snd_sup, sup_eq_union, mem_union] at hw
    rcases hw with ⟨w₁, hw₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩
    · have := hm.2.2.1
      simp only [Function.comp_apply, squeeze, level, Bool.false_eq_true, if_false] at this
      linarith [hc2 w₁ hw₁ q]
    · simp [Boundary.cylinder] at hw₁

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The column with a cap is carried onto an expression** with the value of the capped coupon,
by a diffeomorphism which fixes that coupon under straight ribbons. -/
theorem exists_cappedExpression {y z : ℝ → ℝ} (h : IsCapProfile y z)
    (hθ : TensorCat.IsRibbon θ) (L R : FreeMonoidalCategory (C × Bool)) (B : C)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor ((capRow B).tensor R))) :
    ∃ f' : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
        RibbonDiagramB.obj (L.tensor (FreeMonoidalCategory.unit.tensor R)),
      f' = f ≫ RibbonDiagramB.obj L ◁
        (ModifiedTrace.twistedEvaluation θ B ▷ RibbonDiagramB.obj R) ∧
      ∃ E : RibbonDiagramB C FreeMonoidalCategory.unit
          (L.tensor (FreeMonoidalCategory.unit.tensor R)),
        RibbonDiagramB.eval θ E =
          RibbonDiagramB.eval θ ((RibbonDiagramB.coupon _ _ f').comp (RibbonDiagramB.id _)) ∧
        ∃ (Ψ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
          (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧
            K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Ioo (1 / 2 : ℝ) 1 ∧
            (∀ x ∉ K, Ψ x = x) ∧
            (∀ x, 0 < det3 (fderiv ℝ Ψ x (1, 0, 0)) (fderiv ℝ Ψ x (0, 1, 0))
              (fderiv ℝ Ψ x (0, 0, 1))) ∧
            columnFigure E = (cappedColumn y z L R B f).map Ψ ∧
            (columnFigure ((RibbonDiagramB.coupon _ _ f').comp (RibbonDiagramB.id _))).map Ψ =
              columnFigure ((RibbonDiagramB.coupon _ _ f').comp (RibbonDiagramB.id _)) := by
  obtain ⟨D, hD, Θ, K₀, hK₀, hK₀o, hfix, hdet, hfig⟩ := exists_capExpression h hθ B
  obtain ⟨Ψ, K, hK, hKo, hfix', hdet', hΨ⟩ :=
    exists_blockExpression L R f D Θ hK₀ hK₀o hfix hdet hfig
  refine ⟨_, rfl, _, ?_, Ψ, K, hK, hKo, hfix', hdet', hΨ,
    map_straightColumn L R _ Ψ hK hKo hfix'⟩
  simp only [RibbonDiagramB.eval, hD]
  exact (congrArg (f ≫ ·) ((id_tensorHom _ _).trans
    (congrArg (_ ◁ ·) (tensorHom_id _ _)))).trans (Category.comp_id _).symm

end FieldTheoryResults.DGGPR

end
