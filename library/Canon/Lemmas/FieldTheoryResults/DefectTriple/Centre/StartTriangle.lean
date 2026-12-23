/-
An edge of arrows as a change of target followed by a change of start.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.CellArrows

/-!
# Edges of arrows in two steps

An edge of arrows out of values of `F` is the long side of a triangle whose first side keeps the
start and whose second side keeps the target.  An edge that keeps the target is one of the cell
over its edge of starts.

## Main results

* `FieldTheoryResults.DefectTriple.Squares.exists_start_triangle`.
* `FieldTheoryResults.DefectTriple.Squares.exists_cell_vertex`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.Squares

variable {C D : SSet.{u}} {F : C ⟶ D}

/-- The first degeneracy at the end `0` and the second at the end `1`. -/
def shear : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun y => stdSimplex.objMk
    ⟨fun i => if stdSimplex.asOrderHom y.2 i = 0
        then (SimplexCategory.σ (0 : Fin 2)).toOrderHom (stdSimplex.asOrderHom y.1 i)
        else (SimplexCategory.σ (1 : Fin 2)).toOrderHom (stdSimplex.asOrderHom y.1 i),
      fun i j hij => by
        have h₂ := (stdSimplex.asOrderHom y.2).monotone hij
        have h₁ := (stdSimplex.asOrderHom y.1).monotone hij
        show (if _ then _ else _) ≤ (if _ then _ else _)
        revert h₁ h₂
        generalize stdSimplex.asOrderHom y.1 i = a
        generalize stdSimplex.asOrderHom y.1 j = b
        generalize stdSimplex.asOrderHom y.2 i = c
        generalize stdSimplex.asOrderHom y.2 j = d
        revert a b c d
        decide⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => SSet.stdSimplex.ext _ _ fun _ => rfl

/-- A morphism of simplices with a retraction, on the standard simplices. -/
theorem map_σ_δ_one :
    SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 3)) ≫
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 _ := by
  rw [map_comp_map]
  exact (congrArg _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by decide))))).trans
    (SSet.stdSimplex.map_id _)

/-- **An edge of arrows is the long side of a triangle** that first changes the target and then
the start. -/
theorem exists_start_triangle (l : (Δ[1] : SSet.{u}) ⟶ arrowsFrom F) :
    ∃ z : (Δ[2] : SSet.{u}) ⟶ arrowsFrom F,
      SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ z = l ∧
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ z ≫ arrowsFrom.base F =
        l ≫ arrowsFrom.base F ∧
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ z ≫ arrowsFrom.π F =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ vertexMap 1 ≫ l ≫ arrowsFrom.π F ∧
      SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ z ≫ arrowsFrom.π F =
        l ≫ arrowsFrom.π F ∧
      SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ z ≫ arrowsFrom.base F =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ vertexMap 0 ≫ l ≫ arrowsFrom.base F := by
  let s := lift shear.{u} (snd (Δ[2] : SSet.{u}) Δ[1])
  let H := s ≫ arrowsFrom.homotopy l
  have h₀ : ι₀ ≫ s = SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ ι₀ := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun i => rfl) rfl
  have h₁ : ι₁ ≫ s = SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ ι₁ := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun i => rfl) rfl
  let z := arrowsFrom.mk (F := F) (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫
    l ≫ arrowsFrom.base F) H (by
      rw [show H = s ≫ arrowsFrom.homotopy l from rfl, ← Category.assoc, h₀, Category.assoc,
        arrowsFrom.ι₀_homotopy]
      simp only [Category.assoc])
  have hb : z ≫ arrowsFrom.base F =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ l ≫ arrowsFrom.base F :=
    arrowsFrom.mk_base _ _ _
  have hp : z ≫ arrowsFrom.π F =
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ l ≫ arrowsFrom.π F := by
    rw [← arrowsFrom.ι₁_homotopy, show arrowsFrom.homotopy z = H from arrowsFrom.homotopy_mk _ _ _,
      show H = s ≫ arrowsFrom.homotopy l from rfl, ← Category.assoc, h₁, Category.assoc,
      arrowsFrom.ι₁_homotopy]
  have hvert : ∀ (i : Fin 2) (j : Fin 3) (k : Fin 2), (∀ a : Fin 2,
      (SimplexCategory.σ k).toOrderHom ((SimplexCategory.δ j).toOrderHom a) = i) →
      SSet.stdSimplex.map (SimplexCategory.δ j) ≫ SSet.stdSimplex.map (SimplexCategory.σ k) =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ vertexMap.{u} i := fun i j k h => by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact SSet.stdSimplex.ext _ _ fun a => h _
  refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
  · refine arrowsFrom.hom_ext ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, map_σ_δ_one, Category.id_comp]
    · rw [arrowsFrom.homotopy_comp, show arrowsFrom.homotopy z = H from arrowsFrom.homotopy_mk _ _ _,
        show H = s ≫ arrowsFrom.homotopy l from rfl, ← Category.assoc]
      refine (congrArg (· ≫ _) (?_ : _ = 𝟙 _)).trans (Category.id_comp _)
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) rfl
      have key : ∀ a c : Fin 2, (if c = 0
          then (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((SimplexCategory.δ (1 : Fin 3)).toOrderHom a)
          else (SimplexCategory.σ (1 : Fin 2)).toOrderHom
            ((SimplexCategory.δ (1 : Fin 3)).toOrderHom a)) = a := by decide
      exact key _ _
  · rw [hb, ← Category.assoc, map_comp_map]
    refine (congrArg (· ≫ _) ((congrArg _ (?_ : _ = 𝟙 _)).trans (SSet.stdSimplex.map_id _))).trans
      (Category.id_comp _)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by decide)))
  · rw [hp, ← Category.assoc, hvert 1 0 1 (by decide)]
    simp only [Category.assoc]
  · rw [hp, ← Category.assoc, map_comp_map]
    refine (congrArg (· ≫ _) ((congrArg _ (?_ : _ = 𝟙 _)).trans (SSet.stdSimplex.map_id _))).trans
      (Category.id_comp _)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by decide)))
  · rw [hb, ← Category.assoc, hvert 0 2 0 (by decide)]
    simp only [Category.assoc]

/-- An edge of arrows that keeps the target is one of the cell over its edge of starts. -/
theorem exists_cell_vertex (l : (Δ[1] : SSet.{u}) ⟶ arrowsFrom F) (t : (Δ[0] : SSet.{u}) ⟶ D)
    (hl : l ≫ arrowsFrom.π F = SSet.stdSimplex.isTerminalObj₀.from _ ≫ t) :
    ∃ y : (Δ[0] : SSet.{u}) ⟶ cells F (l ≫ arrowsFrom.base F),
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ y) ≫
        cell (l ≫ arrowsFrom.base F) ≫ diag F = l := by
  refine ⟨altSlice.lift (fst (Δ[1] : SSet.{u}) Δ[0] ▷ Δ[1] ≫ arrowsFrom.homotopy l) t ?_ ?_, ?_⟩
  · rw [ι₀_comp_assoc, arrowsFrom.ι₀_homotopy]
  · rw [ι₁_comp_assoc, arrowsFrom.ι₁_homotopy, hl, ← Category.assoc]
    exact congrArg (· ≫ t) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Eq.trans (congrArg SSet.yonedaEquiv (?_ : _ = SSet.yonedaEquiv.symm x ≫ l)) ?_
  · refine arrowsFrom.hom_ext ?_ ?_
    · exact (arrowsFrom.mk_base _ _ _).trans (Category.assoc _ _ _).symm
    · refine (arrowsFrom.homotopy_mk _ _ _).trans ?_
      rw [arrowsFrom.homotopy_comp]
      ext e ⟨b, s⟩
      rfl
  · exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))

end FieldTheoryResults.DefectTriple.Squares

end
