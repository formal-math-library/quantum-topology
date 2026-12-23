/-
Paths between triangles with the same short sides.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.CellBoxes

/-!
# Paths between triangles with the same short sides

In the pinned space of an injectively fibrant diagram with Segal columns two pinned triangles
with the same short sides are joined by a path which fixes both.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_trianglePath`: triangles with the same short sides.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open CobordismLow CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension
open MonoidalCategory CartesianMonoidalCategory SSet.modelCategoryQuillen
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

variable {Z : Local.Diagram 2} (hF : Canon.IsInjectivelyFibrant Z)
  (hcols : ∀ b, IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj b))

include hF hcols in
/-- **Triangles with the same short sides** are joined by a path which fixes both. -/
theorem exists_trianglePath (θ θ' : levelPoint (pinned (diagramCells Z)) 2)
    (h₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) θ' = levelMap (SimplexCategory.δ (2 : Fin 3)) θ)
    (h₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) θ' =
      levelMap (SimplexCategory.δ (0 : Fin 3)) θ) :
    ∃ Θ : Δ[1] ⟶ (pinned (diagramCells Z) _⦋2⦌) _⦋0⦌,
      intervalVertex 0 ≫ Θ = SSet.const θ ∧ intervalVertex 1 ≫ Θ = SSet.const θ' ∧
      Θ ≫ ((pinned (diagramCells Z)).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) =
        SSet.const (levelMap (SimplexCategory.δ (2 : Fin 3)) θ) ∧
      Θ ≫ ((pinned (diagramCells Z)).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) =
        SSet.const (levelMap (SimplexCategory.δ (0 : Fin 3)) θ) := by
  let P := pinned (diagramCells Z)
  let ι₂ := ((pinnedι (diagramCells Z)).app (op ⦋2⦌)).app (op ⦋0⦌)
  have hnat : ∀ {a c : ℕ} (φ : ⦋c⦌ ⟶ ⦋a⦌), (P.map φ.op).app (op ⦋0⦌) ≫
      ((pinnedι (diagramCells Z)).app (op ⦋c⦌)).app (op ⦋0⦌) =
      ((pinnedι (diagramCells Z)).app (op ⦋a⦌)).app (op ⦋0⦌) ≫
        ((diagramCells Z).map φ.op).app (op ⦋0⦌) := fun φ =>
    congrArg (fun t => t.app (op ⦋0⦌)) ((pinnedι (diagramCells Z)).naturality φ.op)
  have hι : ∀ {a c : ℕ} (φ : ⦋c⦌ ⟶ ⦋a⦌) (s : levelPoint P a),
      levelMap φ (mapPoint (pinnedι (diagramCells Z)) s) =
        mapPoint (pinnedι (diagramCells Z)) (levelMap φ s) := fun φ s =>
    (congrArg (fun t => t.app (op ⦋0⦌) s) (hnat φ)).symm
  -- the three vertices agree
  have hvert : ∀ w : Fin 3, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) θ' =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) θ := by
    have key : ∀ (j : Fin 3) (v : Fin 2) (w : Fin 3),
        SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.δ j = SimplexCategory.const ⦋0⦌ ⦋2⦌ w →
          levelMap (SimplexCategory.δ j) θ' = levelMap (SimplexCategory.δ j) θ →
          levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) θ' =
            levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) θ := fun j v w e h =>
      ((IsPinned.levelMap_levelMap e θ').symm.trans
        ((congrArg (levelMap _) h).trans (IsPinned.levelMap_levelMap e θ)))
    intro w
    fin_cases w
    · exact key 2 0 0 (by decide) h₂
    · exact key 2 1 1 (by decide) h₂
    · exact key 0 1 2 (by decide) h₀
  -- the path of unpinned triangles
  let t : Fin 2 → levelPoint (diagramCells Z) 2 := fun c =>
    mapPoint (pinnedι (diagramCells Z)) (![θ, θ'] c)
  have hside : ∀ (c : Fin 2) (j : Fin 3), j = 2 ∨ j = 0 →
      (SSet.const (t c) : Δ[0] ⟶ _) ≫ sideFace Z 1 j =
        SSet.const (levelMap (SimplexCategory.δ j) (t 0)) := fun c j hj => by
    rw [SSet.const_comp]
    refine congrArg SSet.const ?_
    fin_cases c
    · rfl
    · refine (hι _ θ').trans (Eq.trans ?_ (hι _ θ).symm)
      rcases hj with rfl | rfl
      · exact congrArg _ h₂
      · exact congrArg _ h₀
  let v : Δ[1] ⟶ pullback (endMap Z 1 1) (endMap Z 1 0) :=
    (SSet.stdSimplex.isTerminalObj₀.from _ ≫ (SSet.const (t 0) : Δ[0] ⟶ _)) ≫ spineRestrict Z 1
  have hv : ∀ j, j = 2 ∨ j = 0 →
      (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ (SSet.const (t 0) : Δ[0] ⟶ _)) ≫
          sideFace Z 1 j = SSet.const (levelMap (SimplexCategory.δ j) (t 0)) := fun j hj => by
    rw [Category.assoc, hside 0 j hj, SSet.comp_const]
  obtain ⟨l, hl, hlp⟩ := SSet.exists_lift_of_family
    (rlp_spineRestrict 1 hF (hcols (op ⦋0⦌))) (fun c : Fin 2 => intervalVertex c)
    (fun c => (SSet.const (t c) : Δ[0] ⟶ _)) v
    (fun c => by
      refine pullback.hom_ext ?_ ?_ <;>
        simp only [v, Category.assoc, spineRestrict, pullback.lift_fst, pullback.lift_snd]
      · rw [hside c 2 (.inl rfl), hside 0 2 (.inl rfl), SSet.comp_const, SSet.comp_const]
      · rw [hside c 0 (.inr rfl), hside 0 0 (.inr rfl), SSet.comp_const, SSet.comp_const])
    fun i j m z z' h => by
      obtain rfl : i = j := congrArg (fun r : (Δ[1] : SSet.{0}).obj m =>
        SSet.stdSimplex.asOrderHom r 0) h
      obtain rfl : z = z' := SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      rfl
  have hlside : ∀ j, j = 2 ∨ j = 0 →
      l ≫ sideFace Z 1 j = SSet.const (levelMap (SimplexCategory.δ j) (t 0)) := fun j hj => by
    refine Eq.trans ?_ (hv j hj)
    rcases hj with rfl | rfl
    · have e := hlp =≫ pullback.fst _ _
      simp only [v, spineRestrict, Category.assoc, pullback.lift_fst] at e ⊢
      exact e
    · have e := hlp =≫ pullback.snd _ _
      simp only [v, spineRestrict, Category.assoc, pullback.lift_snd] at e ⊢
      exact e
  have hvs : ∀ {a : ℕ} (w : Fin (a + 1)) (s : levelPoint P a),
      (SSet.const s : Δ[0] ⟶ _) ≫ vertexApp P (op ⦋a⦌) (op ⦋0⦌) w =
        SSet.const (levelMap (SimplexCategory.const ⦋0⦌ ⦋a⦌ w) s) := fun w s =>
    SSet.const_comp _ _
  have hcomp : ∀ (j : Fin 3) (v : Fin 2) (w : Fin 3),
      SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.δ j =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ w →
      ∀ (Y : SimplicialObject (SimplicialObject SSet.{0})),
        (Y.map (SimplexCategory.δ j).op).app (op ⦋0⦌) ≫ vertexApp Y (op ⦋1⦌) (op ⦋0⦌) v =
          vertexApp Y (op ⦋2⦌) (op ⦋0⦌) w := fun j v w e Y => by
    refine congrArg (fun t => t.app (op ⦋0⦌)) ((Y.map_comp _ _).symm.trans ?_)
    rw [← op_comp, e]
  -- with constant pins
  obtain ⟨Θ, hΘ, hΘv⟩ := exists_pinned_lift (Y := diagramCells Z) (a := op ⦋2⦌) (b := op ⦋0⦌) l
    (fun w : Fin 3 => SSet.const (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) θ))
    (fun w => by
      rw [SSet.const_comp]
      have key : ∀ (j : Fin 3) (u : Fin 2) (w : Fin 3), j = 2 ∨ j = 0 →
          SimplexCategory.const ⦋0⦌ ⦋1⦌ u ≫ SimplexCategory.δ j =
            SimplexCategory.const ⦋0⦌ ⦋2⦌ w →
          l ≫ vertexApp (diagramCells Z) (op ⦋2⦌) (op ⦋0⦌) w =
            SSet.const (mapPoint (pinnedι (diagramCells Z))
              (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) θ)) := fun j u w hj e => by
        rw [← hcomp j u w e, ← Category.assoc, hlside j hj, SSet.const_comp]
        exact congrArg SSet.const ((IsPinned.levelMap_levelMap e (t 0)).trans (hι _ θ))
      fin_cases w
      · exact (key 2 0 0 (.inl rfl) (by decide)).symm
      · exact (key 2 1 1 (.inl rfl) (by decide)).symm
      · exact (key 0 1 2 (.inr rfl) (by decide)).symm)
  have hend : ∀ c : Fin 2, intervalVertex c ≫ Θ = SSet.const (![θ, θ'] c) := fun c => by
    refine pinned_hom_ext ?_ fun w => ?_
    · rw [Category.assoc, hΘ, hl c, SSet.const_comp]
    · rw [Category.assoc, hΘv w, SSet.comp_const]
      refine Eq.trans ?_ (hvs (a := 2) w _).symm
      refine congrArg SSet.const ?_
      fin_cases c
      · rfl
      · exact (hvert w).symm
  have hface : ∀ (j : Fin 3), j = 2 ∨ j = 0 → ∀ wv : Fin 2 → Fin 3,
      (∀ v, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.δ j =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ (wv v)) →
      Θ ≫ (P.map (SimplexCategory.δ j).op).app (op ⦋0⦌) =
        SSet.const (levelMap (SimplexCategory.δ j) θ) := fun j hj wv e => by
    refine pinned_hom_ext ?_ fun v => ?_
    · rw [Category.assoc, hnat, reassoc_of% hΘ, hlside j hj, SSet.const_comp]
      exact congrArg SSet.const (hι _ θ)
    · rw [Category.assoc, hcomp j v (wv v) (e v) P, hΘv, SSet.const_comp]
      exact congrArg SSet.const (IsPinned.levelMap_levelMap (e v) θ).symm
  exact ⟨Θ, hend 0, hend 1, hface 2 (.inl rfl) ![0, 1] (by decide),
    hface 0 (.inr rfl) ![1, 2] (by decide)⟩

end FusionFieldTheory.BicatCoslice

end
