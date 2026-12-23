import Canon.Bridge.Proofs.DerivedGeometry.QCohLimits
import Canon.Bridge.Proofs.DerivedGeometry.RanColimitPrestack
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.PreservesLimitsOp

/-!
# Quasi-coherent sheaves on the Ran space as a limit

When `QCoh` carries small limits of the opposite of prestacks to limits of DG categories, the
colimit presentation of the Ran space gives a limit presentation of its category of sheaves.

## Main results

* `DerivedGeometry.Prestack.isColimitCocone_ranCocone_qcohFunctor`
* `DerivedGeometry.Prestack.exists_isColimitCocone_ranCocone_qcohFunctor`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet AlgebraicGeometry InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The simplices of the nerve of the index category of the powers are small. -/
theorem small_nerve_ranIndex (n : SimplexCategoryᵒᵖ) :
    Small.{u + 1} ((nerve RanIndex.{u}).obj n) :=
  have : Small.{u + 1} RanIndex.{u} :=
    inferInstanceAs (Small.{u + 1} (ULift.{u + 2} FiniteSurjections.{u}ᵒᵖ))
  small_of_injective
    (f := fun F : ComposableArrows RanIndex.{u} n.unop.len =>
      (⟨F.obj, fun _ _ g => F.map g⟩ : Σ o : Fin (n.unop.len + 1) → RanIndex.{u},
        ∀ i j : Fin (n.unop.len + 1), (i ⟶ j) → (o i ⟶ o j)))
    (by
      rintro ⟨o, m, _, _⟩ ⟨o', m', _, _⟩ hFF
      obtain ⟨rfl, hm⟩ := Sigma.mk.inj_iff.1 hFF
      obtain rfl : @m = @m' := by
        funext i j g
        exact congrFun (congrFun (congrFun (eq_of_heq hm) i) j) g
      rfl)

/-- **A continuous `QCoh` carries the cocone of the Ran space to a colimit cocone in the opposite
of DG categories.** -/
theorem isColimitCocone_ranCocone_qcohFunctor [Algebra ℚ k]
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    {h : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1})}
    (hlim : InfinityCat.PreservesSmallLimits.{u + 1} (qcohFunctor h)) :
    InfinityCat.IsColimitCocone
      (ranCocone X ≫ opFunctorCompOpFunctorIso.inv.app (prestacks k) ≫
        opFunctor.map (qcohFunctor h))
      ((opFunctorCompOpFunctorIso.inv.app (prestacks k) ≫
        opFunctor.map (qcohFunctor h)).app _ (ranVertex X)) := by
  have : ∀ Y Z : Prestack k, KanComplex (SimplicialCategory.sHom Y Z) := fun Y Z =>
    SSet.kanComplex_overSHom Y.obj Z.obj Z.property
  have hP : Quasicategory (prestacks k) := CoherentNerve.quasicategory_simplicialNerve
  have hC : Quasicategory (DGCatCont k) := CoherentNerve.quasicategory_simplicialNerve
    (C := (CocompleteDGCategory.subcategory k).Obj)
  have hP' : Quasicategory (prestacks k).op := JoyalHorn.quasicategory_op
  have : Quasicategory (opFunctor.obj (prestacks k).op) :=
    JoyalHorn.quasicategory_op (S := (prestacks k).op)
  have : Quasicategory (opFunctor.obj (DGCatCont k)) :=
    JoyalHorn.quasicategory_op (S := DGCatCont k)
  have h₁ := (isColimitCocone_ranCocone X).comp_iso
    (opFunctorCompOpFunctorIso.symm.app (prestacks k))
  have h₂ := (preservesSmallColimits_iff _).1 (preservesSmallColimits_opFunctor_map hlim)
    (nerve RanIndex.{u}) small_nerve_ranIndex _ _ h₁
  simpa using h₂

/-- **`QCoh` of the Ran space is the limit of `QCoh` of the de Rham powers** once dg algebras
model animated algebras. -/
theorem exists_isColimitCocone_ranCocone_qcohFunctor [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    ∃ h : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}),
      InfinityCat.IsColimitCocone
        (ranCocone X ≫ opFunctorCompOpFunctorIso.inv.app (prestacks k) ≫
          opFunctor.map (qcohFunctor h))
        ((opFunctorCompOpFunctorIso.inv.app (prestacks k) ≫
          opFunctor.map (qcohFunctor h)).app _ (ranVertex X)) :=
  let ⟨h, hlim⟩ := exists_preservesSmallLimits_qcohFunctor.{u + 1} hT
  ⟨h, isColimitCocone_ranCocone_qcohFunctor X hlim⟩

end DerivedGeometry.Prestack
