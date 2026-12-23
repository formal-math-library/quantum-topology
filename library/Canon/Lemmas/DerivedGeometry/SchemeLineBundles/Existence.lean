import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.Converse

/-!
# Line bundles on a scheme and on its derived stack

The invertible sheaves on a quasi-compact separated scheme over a field of characteristic zero give
line bundles on the derived stack of the scheme, with their tensor products, and such a line bundle
is ample exactly if the sheaf is.

## Main results

* `DerivedGeometry.exists_lineBundles`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory AlgebraicGeometry InfinityCat
  InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

open Prestack

/-- **Invertible sheaves on a scheme give line bundles on its derived stack**, with their tensor
products.  The line bundle is ample exactly if the sheaf is. -/
theorem exists_lineBundles {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} (hX : qcsSchemes k X) {Z : Prestack k}
    {η : (schemeOrdinaryPoints k).obj X ⟶ Z.obj} (hη : IsUniversalMapTo IsDerivedStack η) :
    ∃ L : {M : X.left.Modules // M.IsInvertible} → (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      (∀ M, IsLineBundle Z (L M) ∧
        (IsAmpleOnClassicalPoints Z (L M) ↔ StatementNotions.IsAmple M.1)) ∧
      (∀ M N T, Nonempty (Scheme.Modules.tensorObj M.1 N.1 ≅ T.1) →
        InfinityCat.IsTensorOf (qcohProj Z) ![(L M).1, (L N).1] (L T).1) ∧
      ∀ hO, InfinityCat.IsTensorOf (qcohProj Z) ![]
        (L ⟨Scheme.Modules.structureModule X.left, hO⟩).1 := by
  obtain ⟨c⟩ := CocartesianLifts.nonempty (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k))
    fun A {_} f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f
  have : Quasicategory ((schemeOrdinaryPoints k).obj X).left :=
    inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨s, hs₀, hs⟩ := exists_dgPoints_of_discrete (Z := Z) η.left
    (nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X)))
    (Over.w η)
  obtain ⟨Λ, h⟩ := exists_isSheafFunctor c ⟨X, hX⟩ hη s hs₀ hs
  exact ⟨fun M => h.sheaf (Scheme.lineComplex M.1 M.2), fun M => ⟨h.isLineBundle M.2 hη hs,
    h.isAmple hη hs₀ hs M.2, h.isAmpleOnClassicalPoints hη hs₀ hs M.2⟩,
    fun M N T ⟨e⟩ => h.isTensorOf_pair M.2 N.2 T.2 e,
    fun hO => (congrArg (fun x => InfinityCat.IsTensorOf (qcohProj Z) x _)
      (funext fun i => i.elim0)).mp (h.isPowerOf hO 0)⟩

end DerivedGeometry
