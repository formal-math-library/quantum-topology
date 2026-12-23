import Canon.HigherCat.ModelObject
import Canon.Lemmas.CobordismGeneral.Localisation.FamilyComposite
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Existence of evaluations

In a quasicategory there is an evaluation at every object of the source: the arrow that picks
the object composed, in family, with the components at `⟨1⟩`.

## Main results

* `CobordismGeneral.Models.exists_isEvaluation`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet HigherCat HigherCat.InftyNCat

namespace CobordismGeneral.Models

variable {n : ℕ} {C : SSet.{u + 1}} [SSet.Quasicategory C]

/-- In a quasicategory evaluation at any object exists. -/
theorem exists_isEvaluation (L : nerve (InftyNCat.{u} n) ⟶ C) (hM : IsModel L)
    (B : SegalGamma ⥤ InftyNCat.{u} n) (D : SymmMonoidalObject C) (b : (B.obj (1 : ℕ)).obj.Obj) :
    ∃ φ, SymmMonoidalObject.IsEvaluation L hM B D b φ := by
  let A := SymmMonoidalObject.funSpace L hM B D
  let e := (nerve.edgeMk (pick b)).map L
  let g : Δ[1] ⊗ A ⟶ C :=
    SSet.mapSpace.arrows (𝟙 A) ≫ SSet.evalAt C (SegalGamma.vertex (1 : ℕ))
  have hend : ∀ (i : Fin 2) (p : SegalGamma.liftedNerve.{u + 1} ⟶ C),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ SSet.mapSpace.arrows (𝟙 A) =
        SSet.const (SSet.diagramVertex p) →
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ g =
        SSet.const (p.app _ (SegalGamma.vertex (1 : ℕ))) := fun i p h =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (SSet.evalAt_app_diagramVertex p _))))
  obtain ⟨φ, s, h₂, h₀, h₁⟩ := Localisation.exists_family_composite
    (x := imagePoint L) (z := D.underlying) (fst _ _ ≫ SSet.yonedaEquiv.symm e.edge) g
    (by rw [lift_fst_assoc, SSet.const_comp, SSet.Edge.yonedaEquiv_symm_app_zero])
    (by
      rw [lift_fst_assoc, SSet.const_comp, SSet.Edge.yonedaEquiv_symm_app_one]
      refine Eq.trans ?_ (hend 0 (imageDiagram L B)
        (SSet.mapSpace.lift_const_zero_comp_arrows _)).symm
      exact congrArg SSet.const (congrArg (L.app _) (ComposableArrows.ext₀ rfl)))
    (hend 1 D.diagram (SSet.mapSpace.lift_const_one_comp_arrows _))
  exact ⟨φ, s, h₂, h₀, h₁⟩

end CobordismGeneral.Models
