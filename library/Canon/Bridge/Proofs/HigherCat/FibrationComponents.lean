/-
Points of a Kan fibration over a component of its base.
-/
import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Kan fibrations and components

A Kan fibration that hits a component of its base hits every point of this component.

## Main results

* `HigherCat.Bridge.exists_app_eq_of_π₀_mk_eq`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace HigherCat.Bridge

/-- A point in the component of the image of a point of a Kan fibration has a point over it. -/
theorem exists_app_eq_of_π₀_mk_eq {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] [SSet.KanComplex B]
    (x : E _⦋0⦌) (v : B _⦋0⦌) (h : SSet.π₀.mk (p.app _ x) = SSet.π₀.mk v) :
    ∃ x' : E _⦋0⦌, p.app _ x' = v := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have hv : ∀ i : Fin 2, SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫
        (intervalVertex i : Δ[0] ⟶ Δ[1]) := fun i => (SSet.comp_const _ _).symm
  obtain ⟨G, hG, -⟩ := exists_lift_homotopy p 0 (SSet.const x : (Δ[0] : SSet.{u}) ⟶ E)
    (CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (by
      rw [CartesianMonoidalCategory.lift_snd_assoc, hv 0, Category.assoc,
        intervalVertex_zero_comp_edge, SSet.comp_const, SSet.const_comp])
  refine ⟨SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G), ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hG, CartesianMonoidalCategory.lift_snd_assoc, hv 1,
    Category.assoc, intervalVertex_one_comp_edge, SSet.comp_const, SSet.yonedaEquiv_const]

end HigherCat.Bridge
