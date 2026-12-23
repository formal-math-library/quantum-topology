/-
Semisimple algebras of a component and of the whole category.
-/
import Canon.DefectTQFT.RightModulePseudofunctor
import Canon.Lemmas.DefectTQFT.Walls.ComponentBiequivalence
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Lift
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Semisimple
import Canon.Lemmas.TensorCat.ComponentFusion

/-!
# Semisimple algebras under the inclusion of a component

* `DefectTQFT.Walls.isSemisimple_rightMod_of_equivalence`: semisimplicity is Morita invariant.
* `DefectTQFT.Walls.isSemisimple_included_iff`: an included algebra is semisimple exactly when
  the algebra of the component is.
* `DefectTQFT.Walls.includedSemisimple`: the inclusion of semisimple algebras, which lies over
  the inclusion of algebras and is an equivalence of bicategories for the component of a simple
  summand of the unit of an indecomposable multifusion category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open TensorCat (componentSubcategory IsSemisimple IsSeparableAlgebra RightMod IsMultifusion)

namespace DefectTQFT.Walls

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory.{v} C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- An isomorphism of module functors is one of their functors. -/
def moduleFunctorIso {M N : LinearModuleCat.{w, v, max u v} k C} {F G : LinearModuleCat.Hom M N}
    (τ : F ≅ G) : F.functor ≅ G.functor where
  hom := τ.hom.1
  inv := τ.inv.1
  hom_inv_id := congrArg Subtype.val τ.hom_inv_id
  inv_hom_id := congrArg Subtype.val τ.inv_hom_id

include k in
/-- Semisimplicity of the category of right modules is Morita invariant. -/
theorem isSemisimple_rightMod_of_equivalence {X Y : AlgebraBicat C}
    (e : Bicategory.Equivalence X Y) [IsSemisimple (RightMod X.toMon.X)] :
    IsSemisimple (RightMod Y.toMon.X) := by
  let F := rightModules C k
  let u := moduleFunctorIso k ((F.mapId X).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv)
  let v := moduleFunctorIso k
    ((F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId Y)
  let E : RightMod X.toMon.X ≌ RightMod Y.toMon.X :=
    CategoryTheory.Equivalence.mk (F.map e.hom).functor (F.map e.inv).functor u v
  exact IsSemisimple.of_isEquivalence E.functor

variable [IsMultifusion k C] [IsAlgClosed k] [CharZero k] {U : C} (R : Retract U (𝟙_ C))

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
include k in
/-- An included algebra is semisimple exactly when the algebra of the component is. -/
theorem isSemisimple_included_iff
    (A : Mon (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    IsSemisimple (RightMod ((componentInclusion R).mapMon.obj A).X) ↔
      IsSemisimple (RightMod A.X) := by
  have := TensorCat.isMultifusion_component k R
  have hmul : μ[((componentInclusion R).mapMon.obj A).X] = μ[A.X].hom := Category.id_comp _
  have hsep : IsSeparableAlgebra ((componentInclusion R).mapMon.obj A).X ↔
      IsSeparableAlgebra A.X := by
    constructor
    · rintro ⟨s, h1, h2, h3⟩
      rw [hmul] at h1 h2 h3
      exact ⟨ObjectProperty.homMk s, ObjectProperty.hom_ext _ h1, ObjectProperty.hom_ext _ h2,
        ObjectProperty.hom_ext _ h3⟩
    · rintro ⟨s, h1, h2, h3⟩
      refine ⟨s.hom, ?_, ?_, ?_⟩ <;> rw [hmul]
      exacts [congrArg (fun f => f.hom) h1, congrArg (fun f => f.hom) h2,
        congrArg (fun f => f.hom) h3]
  constructor <;> intro h
  · exact ModuleMorita.isSemisimple_of_isSeparableAlgebra k
      (hsep.1 (ModuleMorita.isSeparableAlgebra_of_isSemisimple k _))
  · exact ModuleMorita.isSemisimple_of_isSeparableAlgebra k
      (hsep.2 (ModuleMorita.isSeparableAlgebra_of_isSemisimple k _))

variable [HasCoequalizers (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
  [∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- An algebra of the component as a semisimple algebra of the category. -/
noncomputable def includedSemisimpleAlgebra
    (S : SemisimpleAlgebra (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    SemisimpleAlgebra C :=
  ⟨(includedAlgebras R).obj S.toAlgebraBicat, (isSemisimple_included_iff k R _).2 S.isSemisimple⟩

/-- The inclusion of algebras, restricted to semisimple algebras. -/
noncomputable def includedSemisimple :
    Pseudofunctor
      (SemisimpleAlgebraBicat (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
      (SemisimpleAlgebraBicat C) :=
  (liftInduced (includedAlgebras R) SemisimpleAlgebra.toAlgebraBicat).comp
    (reindex (g := (SemisimpleAlgebra.toAlgebraBicat : SemisimpleAlgebra C → AlgebraBicat C))
      (includedSemisimpleAlgebra k R)).toPseudofunctor

/-- The inclusion of semisimple algebras lies over the inclusion of algebras. -/
theorem includedSemisimple_comp_forget :
    (includedSemisimple k R).comp Bicategory.InducedBicategory.forget.toPseudofunctor =
      Bicategory.InducedBicategory.forget.toPseudofunctor.comp (includedAlgebras R) :=
  (comp_reindex_forget
    (g := (SemisimpleAlgebra.toAlgebraBicat : SemisimpleAlgebra C → AlgebraBicat C)) _).trans
    (liftInduced_comp_forget (includedAlgebras R) SemisimpleAlgebra.toAlgebraBicat)

/-- Including semisimple algebras of the component of a simple summand of the unit of an
indecomposable multifusion category is an equivalence of bicategories. -/
theorem isBicategoryEquivalence_includedSemisimple [Simple U]
    (hC : MonoidalCategory.IsIndecomposable C) :
    IsBicategoryEquivalence (includedSemisimple k R) := by
  refine ⟨fun Y => ?_, fun S T => ?_⟩
  · obtain ⟨A, ⟨e⟩⟩ := exists_included_equivalence R k hC Y.toAlgebraBicat
    have := Y.isSemisimple
    have hA : IsSemisimple (RightMod A.toMon.X) :=
      (isSemisimple_included_iff k R A.toMon).1 (isSemisimple_rightMod_of_equivalence k
        (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm))
    exact ⟨⟨A, hA⟩, nonempty_equivalence_induced_iff.2 ⟨e⟩⟩
  · exact comp_mapFunctor_isEquivalence _ _
      (liftInduced_mapFunctor_isEquivalence _ _ (includedAlgebras_mapFunctor_isEquivalence R _ _))
      (reindex_mapFunctor_isEquivalence _ _ _)

end DefectTQFT.Walls
