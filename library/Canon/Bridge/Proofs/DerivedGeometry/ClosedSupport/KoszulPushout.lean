import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.CellPushout
import Canon.Lemmas.DerivedGeometry.ClosedSupport.KoszulCells

/-!
# Koszul algebras are pushouts of dg algebras

For a map `R → R'` of semifree algebras over a `ℚ`-algebra and cycles `f_a` of degree zero, the
square on `R`, `R[e]`, `R'`, `R'[e]` is a pushout square in the infinity-category of dg algebras,
and `R'[e]` a colimit of the span.

* `DerivedGeometry.koszulSquare`: the square.
* `DerivedGeometry.isPushoutSquare_koszulSquare`: it is a pushout square.
* `DerivedGeometry.isColimitCocone_koszulSquare`: the colimit of its span.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory CoherentNerve SSet InfinityCat HomotopicalAlgebra
  CommDGAlgCat
open SSet.modelCategoryQuillen

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R R' : (semifreeAlgebras k).Obj} {r : ℕ}

/-- The Koszul algebra of a semifree algebra, as a semifree algebra. -/
noncomputable abbrev semifreeKoszul (f : Fin r → zeroCycles R.1) : (semifreeAlgebras k).Obj :=
  ⟨koszulAlgebra f, isSemifree_koszulAlgebra R.2 f⟩

variable {f : Fin r → zeroCycles R.1} {f' : Fin r → zeroCycles R'.1} (ψ : R.1 ⟶ R'.1)
  (h : ∀ a, zeroCyclesMap ψ (f a) = f' a)

/-- The square of Koszul algebras commutes in semifree algebras. -/
theorem homOfMap_koszul_comm :
    homOfMap (X := R) (Y := semifreeKoszul f) (koszulIncl f) ≫
        homOfMap (Y := semifreeKoszul f') (koszulMap ψ h) =
      homOfMap ψ ≫ homOfMap (Y := semifreeKoszul f') (koszulIncl f') := by
  rw [← homOfMap_comp, ← homOfMap_comp, koszulIncl_koszulMap]

/-- The square of Koszul algebras. -/
noncomputable def koszulSquare : Fin 2 × Fin 2 ⥤ (semifreeAlgebras k).Obj :=
  squareOf (homOfMap_koszul_comm ψ h)

/-- **The square of Koszul algebras is a pushout square of dg algebras.** -/
theorem isPushoutSquare_koszulSquare :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (strictSquare (koszulSquare ψ h)))
      ((unitSquareTriangle 1 0).map (strictSquare (koszulSquare ψ h))) := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) := fun X Y =>
    kanComplex_mapsUnderForms Y.1 X.2
  refine isPushoutSquare_strictSquare (koszulSquare ψ h) (fun T => ?_) (fun T => ?_)
  · rw [koszulSquare, squareOf_first, squareOf_second, squareOf_third, squareOf_fourth]
    erw [eHomWhiskerRight_homOfMap, eHomWhiskerRight_homOfMap, eHomWhiskerRight_homOfMap,
      eHomWhiskerRight_homOfMap]
    exact isPullback_mapsPrecomp_koszulMap ψ T.1 h
  · rw [koszulSquare, squareOf_first]
    erw [eHomWhiskerRight_homOfMap]
    exact fibration_mapsPrecomp_koszulIncl T.1 f

/-- The square of Koszul algebras shows its last corner as the colimit of the span. -/
theorem isColimitCocone_koszulSquare :
    IsColimitCocone (spanCollapse ≫ strictSquare (koszulSquare ψ h))
      ((strictSquare (koszulSquare ψ h)).app _ (unitSquareVertex 1 1)) :=
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  (isPushoutSquare_iff_isColimitCocone _).1 (isPushoutSquare_koszulSquare ψ h)

end DerivedGeometry
