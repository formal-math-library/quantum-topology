import Canon.Lemmas.AdditionalLemmas.FramedAdjoints
import Canon.Lemmas.AdditionalLemmas.Planar.Adjunction
import Canon.Lemmas.AdditionalLemmas.Planar.Contraction
import Canon.Lemmas.AdditionalLemmas.PlanePullback.PlanarComponent
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Cover

/-!
# The category of framed bordisms has adjoints

A planar function that falls is left adjoint to one that rises. Every framed bordism is the image of
the falling functions under one map from the space of planar functions, and of the rising functions
under another one. So it has adjoints on both sides.

## Main results

* `AdditionalLemmas.hasAdjoints_framedBordisms`: adjoints in the category of framed bordisms.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord NUpleSimplicialSpace
open FurtherTheory.FusionLoops.HigherCat FurtherTheory.FusionLoops.HigherCat.Bridge

namespace AdditionalLemmas

/-- **The category of framed bordisms has adjoints.** -/
theorem hasAdjoints_framedBordisms {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) : HasAdjoints (B.obj (1 : ℕ)) := by
  refine hasAdjoints_of_isFramedBordismCategory hk fun {P} j _ hP m hm hmn f => ?_
  obtain ⟨ω, D, A, hD, hA, h₁, h₂, hω⟩ := exists_planar_adjunction
  obtain ⟨S, hS⟩ := exists_planar_section
  let J : cells m (PBordFr n n) ⟶ P.cells m := Functor.curry.map
    (Functor.whiskerLeft _ (Functor.whiskerLeft (cellIndexFunctor m n).op j))
  have key : ∀ (Θ : planarCells ⟶ cells m (PBordFr n n)) {a b : Fin 5} {D : PlanarSimplex 1 0 0},
      SSet.π₀.mk (edgeOf planarCells ω a b) = SSet.π₀.mk (X := (planarCells _⦋1⦌) _⦋0⦌) D →
      SSet.π₀.mk (((Θ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) D) =
        SSet.π₀.mk (X := (PBordFr n n).obj (op ((cellIndexFunctor m n).obj (⦋1⦌, ⦋0⦌)))) f →
      ∃ ω', AdmitsAdjoints.IsAdjunctionCell (P.cells m) ω' ∧
        SSet.π₀.mk (edgeOf (P.cells m) ω' a b) = SSet.π₀.mk ((j.app _).app (op ⦋0⦌) f) :=
    fun Θ a b D e e' => ⟨_, isAdjunctionCell_of_pinned
      (IsNUpleSegal.isSegalSpace_cells_row hP.1 hmn)
      (IsNUpleSegal.isSegalSpace_cells_column hP.1 hm hmn) hS (Θ ≫ J) hω,
      (congrArg SSet.π₀.mk (edgeOf_map (Θ ≫ J) _ _ _)).trans <|
        (SSet.mapπ₀_mk (((Θ ≫ J).app _).app _) _).symm.trans <|
          (congrArg (SSet.mapπ₀ (((Θ ≫ J).app _).app _)) e).trans <|
            (SSet.mapπ₀_mk (((Θ ≫ J).app _).app _) _).trans <|
              (SSet.mapπ₀_mk (j.app _) _).symm.trans <|
                (congrArg (SSet.mapπ₀ (j.app _)) e').trans (SSet.mapπ₀_mk _ _)⟩
  obtain ⟨Θ, hΘ⟩ := exists_mk_eq_of_isFall (f := f) hm hmn
  obtain ⟨Θ', hΘ'⟩ := exists_mk_eq_of_isRise (f := f) hm hmn
  exact ⟨key Θ h₁ (hΘ _ hD), key Θ' h₂ (hΘ' _ hA)⟩

end AdditionalLemmas
