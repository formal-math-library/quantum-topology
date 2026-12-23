/-
The arrows of cells over objects.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SquaresExtension

/-!
# The arrows out of one object

The cells over an object include into the arrows out of values of `F` as the arrows that start at
this object.

## Main results

* `FieldTheoryResults.DefectTriple.Squares.cellArrows_π`, `Squares.cellArrows_base`,
  `Squares.cellArrows_injective`.
* `FieldTheoryResults.DefectTriple.Squares.exists_cells_of_base`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.Squares

variable {C D Z : SSet.{u}} {F : C ⟶ D} {σ σ' : (Δ[0] : SSet.{u}) ⟶ C}

theorem cellArrows_π (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    cellArrows F σ ≫ arrowsFrom.π F = altSlice.forget _ := by
  rw [cellArrows, Category.assoc, Category.assoc, diag_π, cell_target, lift_snd_assoc,
    Category.id_comp]

theorem cellArrows_base (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    cellArrows F σ ≫ arrowsFrom.base F = SSet.stdSimplex.isTerminalObj₀.from _ ≫ σ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun c => ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv (arrowsFrom.mk_base _ _ _)).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).trans (congrArg (σ.app d) ?_)
  obtain ⟨⟨k⟩⟩ := d
  exact SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _

theorem cellArrows_injective (σ : (Δ[0] : SSet.{u}) ⟶ C) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((cellArrows F σ).app d) := fun c c' h => by
  have e₁ := ((arrowsFrom.homotopy_mk _ _ _).symm.trans (congrArg arrowsFrom.homotopy
    (SSet.yonedaEquiv.injective (show
      SSet.yonedaEquiv (Square.arrow _) = SSet.yonedaEquiv (Square.arrow _) from h)))).trans
    (arrowsFrom.homotopy_mk _ _ _)
  have e₂ : (altSlice.forget (σ ≫ F)).app d c = (altSlice.forget (σ ≫ F)).app d c' := by
    rw [← cellArrows_π]
    exact congrArg ((arrowsFrom.π F).app d) h
  refine altSlice.obj_ext ?_ (SSet.yonedaEquiv.injective e₂)
  ext e ⟨⟨a, b⟩, t⟩
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app e₁ e)
    ((b, t) : (SSet.stdSimplex.obj d.unop ⊗ Δ[1]).obj e)
  obtain ⟨⟨k⟩⟩ := e
  obtain rfl : a = (SSet.yonedaEquiv.symm ((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      cells F σ ⟶ Δ[0]).app d c)).app _ b :=
    SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
  exact h₂

theorem cellArrows_cancel {c c' : Z ⟶ cells F σ} (h : c ≫ cellArrows F σ = c' ≫ cellArrows F σ) :
    c = c' :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
    cellArrows_injective σ d (ConcreteCategory.congr_hom (NatTrans.congr_app h d) z :)

/-- The object of arrows out of one object is determined by the arrows. -/
theorem eq_of_cellArrows_eq {c : Z ⟶ cells F σ} {c' : Z ⟶ cells F σ'} (z₀ : Z _⦋0⦌)
    (h : c ≫ cellArrows F σ = c' ≫ cellArrows F σ') : σ = σ' := by
  have hb := congrArg (fun f => (SSet.const z₀ : (Δ[0] : SSet.{u}) ⟶ Z) ≫ f ≫ arrowsFrom.base F) h
  simp only [Category.assoc, cellArrows_base] at hb
  rwa [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    Category.id_comp, Category.id_comp] at hb

/-- Arrows that start at one object are arrows of its cells. -/
theorem exists_cells_of_base (z : Z ⟶ arrowsFrom F) (σ : (Δ[0] : SSet.{u}) ⟶ C)
    (hz : z ≫ arrowsFrom.base F = SSet.stdSimplex.isTerminalObj₀.from _ ≫ σ) :
    ∃ c : Z ⟶ cells F σ, c ≫ cellArrows F σ = z := by
  refine ⟨altSlice.lift (snd (Δ[0] : SSet.{u}) Z ▷ Δ[1] ≫ arrowsFrom.homotopy z)
    (z ≫ arrowsFrom.π F) ?_ ?_, ?_⟩
  · rw [ι₀_comp_assoc, arrowsFrom.ι₀_homotopy, hz]
    simp only [← Category.assoc]
    congr 2
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [ι₁_comp_assoc, arrowsFrom.ι₁_homotopy]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Eq.trans (congrArg SSet.yonedaEquiv (?_ : _ = SSet.yonedaEquiv.symm x ≫ z)) ?_
  · refine arrowsFrom.hom_ext ?_ ?_
    · refine (arrowsFrom.mk_base _ _ _).trans (Eq.trans ?_
        (((Category.assoc _ _ _).trans (congrArg (SSet.yonedaEquiv.symm x ≫ ·) hz)).symm))
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ σ) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · refine (arrowsFrom.homotopy_mk _ _ _).trans ?_
      rw [arrowsFrom.homotopy_comp]
      ext e ⟨b, t⟩
      rfl
  · exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))

end FieldTheoryResults.DefectTriple.Squares

end
