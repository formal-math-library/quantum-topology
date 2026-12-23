/-
Points of surfaces over units come from the label zero.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LabelLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalSurfaces

/-!
# Points of surfaces over units

A point of the surfaces whose line is a unit lies in the component of the image of a point from
the label zero.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_π₀_mk_eq_surfacesLabel`: the component of such a point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}

/-- **A point of surfaces whose line is a unit comes, up to its component, from the label
zero.** -/
theorem exists_π₀_mk_eq_surfacesLabel (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    (p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌)
    (w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌)
    (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
      ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w) :
    ∃ p₀ : ((surfaces Z 0 (unitPointAt z₀ 0)).obj (op ⦋0⦌)) _⦋0⦌,
      SSet.π₀.mk p = SSet.π₀.mk (((surfacesLabel (SegalGamma.unitHom (1 : ℕ))
        (familyTotalLabel_unit
        (levels Z) (SegalGamma.unitHom (1 : ℕ)) ⦋0⦌ z₀)).app (op ⦋0⦌)).app (op ⦋0⦌) p₀) := by
  obtain ⟨ψ, hψ⟩ := exists_surfaces_label (m := 0) z₀ hZ hZ' ⦋0⦌
    ((SSet.const w : Δ[0] ⟶ _) ≫ (relUnit (familyLineUnit (levels Z) 0)).app (op (lineLevel ⦋0⦌)))
  have h := hψ 1 (SegalGamma.unitHom (1 : ℕ)) (SSet.const p) (congrArg HomotopyClass.mk ?_)
  · refine ⟨ψ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0), ?_⟩
    have h' := congrFun (mapπ₀_eq_of_homotopyClass_mk_eq h)
      (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, const_app_vertex] at h'
    exact h'.symm
  · rw [SSet.const_comp, SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const (hpw.trans ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (relUnit_comp_relHomMap _ _ (familyLineUnit_comp (levels Z) (SegalGamma.unitHom (1 : ℕ))))
        (op (lineLevel ⦋0⦌))) (op ⦋0⦌)) w).symm

end FusionFieldTheory.CosliceTwo
