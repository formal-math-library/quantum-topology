import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.ComplementaryLemmas.StableBridge.LeftAdjoints
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.FurtherNotions.StableExample.DerivedExact
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Adjoint functors of derived infinity-categories

Let `L ⊣ Φ` be functors of abelian categories, `L` exact. The functor of derived infinity-categories
given by `Φ` on fibrant complexes has a left adjoint, which is `L` on derived categories. If the
latter has a left adjoint, so has the functor of infinity-categories.

## Main results

* `ComplementaryLemmas.exists_adjunction_derivedFunctor`
* `ComplementaryLemmas.exists_adjunction_of_mapDerivedCategory`
-/

universe w'' w' w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open InfinityCat.DerivedHo EnrichedDGCategory FurtherNotions.StableExample
  FurtherTheory.DerivedInfinityCategory

noncomputable section

namespace ComplementaryLemmas

/-- A functor `T` for which `T ⋙ Q` is an equivalence has the left adjoint given by `Q`, if `Q` is
bijective on the maps to its values. -/
def adjunctionOfBijective {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z] (T : X ⥤ Y)
    (Q : Y ⥤ Z) [(T ⋙ Q).IsEquivalence]
    (h : ∀ y x, Function.Bijective (Q.map : (y ⟶ T.obj x) → _)) : Q ⋙ (T ⋙ Q).inv ⊣ T :=
  let adj := (T ⋙ Q).asEquivalence.symm.toAdjunction
  Adjunction.mkOfHomEquiv
    { homEquiv := fun y x => (adj.homEquiv (Q.obj y) x).trans (Equiv.ofBijective _ (h y x)).symm
      homEquiv_naturality_left_symm := fun {y' y x} f g => by
        refine (congrArg (adj.homEquiv _ _).symm (Q.map_comp f g)).trans ?_
        exact adj.homEquiv_naturality_left_symm _ _
      homEquiv_naturality_right := fun {y x x'} f g => (h y x').1 (by
        refine ((Equiv.ofBijective _ (h y x')).apply_symm_apply _).trans ?_
        refine (adj.homEquiv_naturality_right f g).trans ?_
        refine (congrArg (· ≫ Q.map (T.map g))
          ((Equiv.ofBijective _ (h y x)).apply_symm_apply _).symm).trans ?_
        exact (Q.map_comp _ _).symm) }

variable {A B : Type u} [Category.{v} A] [Abelian A] [Category.{v} B] [Abelian B] {L : B ⥤ A}
  {Φ : A ⥤ B} [L.Additive] [Φ.Additive]

omit [L.Additive] in
/-- An additive functor carries the edge of a chain map to that of its image. -/
theorem image_chainEdge {a b : ChainComplex A ℤ} (φ : reindexUp A a ⟶ reindexUp A b) :
    (DGNerve.chainEdge φ).image (complexFunctor Φ) =
      DGNerve.chainEdge (a := (Φ.mapHomologicalComplex _).obj a)
        (b := (Φ.mapHomologicalComplex _).obj b) ((Φ.mapHomologicalComplex _).map φ) := by
  refine DerivedRectification.simplex_one_ext (funext fun i => ?_) ?_
  · match i with
    | 0 => rfl
    | 1 => rfl
  · exact heq_of_eq (CochainComplex.HomComplex.Cochain.map_ofHom _ _ φ Φ)

variable [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The functor of derived infinity-categories is the given one on homotopy classes. -/
def derivedFunctorHomotopyIso (adj : L ⊣ Φ) :
    Truncated.mapHomotopyCategory ((truncation 2).map (derivedFunctor adj)) ⋙ toHomotopy B ≅
      toHomotopy A ⋙ Φ.mapHomotopyCategory (ComplexShape.up ℤ) :=
  NatIso.ofComponents (fun a => Iso.refl _) (fun {a b} f => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨φ, hφ⟩ := exists_eq_chainEdge e
    have h₁ := toHomotopy_map e hφ
    have h₂ := toHomotopy_map (e.map (derivedFunctor adj))
      (φ := (Φ.mapHomologicalComplex _).map φ)
      ((congrArg (DGNerve.Simplex.image (complexFunctor Φ)) hφ).trans (image_chainEdge φ))
    refine (Category.comp_id _).trans (Eq.trans h₂ (Eq.trans ?_ (Category.id_comp _).symm))
    exact (congrArg (Φ.mapHomotopyCategory (ComplexShape.up ℤ)).map h₁).symm)

variable [HasDerivedCategory.{w'} A] [HasDerivedCategory.{w''} B]

section Existence

variable [IsGrothendieckAbelian.{w} A]

variable (A) in
/-- The functor to complexes up to homotopy has a left adjoint, fibrant replacement. -/
def toHomotopyAdjunction :
    have : (toHomotopy A ⋙ DerivedCategory.Qh).IsEquivalence := isEquivalence_toDerived.{w', w}
    DerivedCategory.Qh ⋙ (toHomotopy A ⋙ DerivedCategory.Qh).inv ⊣ toHomotopy A :=
  have : (toHomotopy A ⋙ DerivedCategory.Qh).IsEquivalence := isEquivalence_toDerived.{w', w}
  adjunctionOfBijective (toHomotopy A) DerivedCategory.Qh fun K a => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    have := isKInjective_derivedUnderlying x
    exact CochainComplex.IsKInjective.Qh_map_bijective K (complexOf x)

/-- On homotopy categories the functor of derived infinity-categories is right adjoint to the
functor that its exact left adjoint induces on derived categories. -/
def derivedFunctorAdjunction (adj : L ⊣ Φ) :
    have : (toDerived A).IsEquivalence := isEquivalence_toDerived.{w', w}
    toDerived B ⋙ L.mapDerivedCategory ⋙ (toDerived A).inv ⊣
      Truncated.mapHomotopyCategory ((truncation 2).map (derivedFunctor adj)) :=
  have : (toDerived A).IsEquivalence := isEquivalence_toDerived.{w', w}
  (adj.mapHomotopyCategory.comp (toHomotopyAdjunction.{w', w} A)).restrictFullyFaithful
    (.ofFullyFaithful (toHomotopy B)) (.id _)
    (Functor.isoWhiskerLeft (toHomotopy B)
      (Functor.isoWhiskerRight L.mapDerivedCategoryFactorsh.symm (toDerived A).inv))
    (derivedFunctorHomotopyIso adj).symm

end Existence

variable (A) in
/-- The derived infinity-category of an abelian category. -/
abbrev derivedQCat : SSet.QCat :=
  ⟨derivedInfinityCategory A, (isStableCategory_derivedInfinityCategory A).quasicategory⟩

/-- **The functor of derived infinity-categories has a left adjoint**, which is the given exact
functor on derived categories. -/
theorem exists_adjunction_derivedFunctor [IsGrothendieckAbelian.{w} A] (adj : L ⊣ Φ) :
    ∃ P : derivedQCat B ⟶ derivedQCat A,
      Nonempty (InfinityCat.Adjunction P (ObjectProperty.homMk (derivedFunctor adj))) ∧
        Nonempty (HoCat.functor P ⋙ toDerived A ≅ toDerived B ⋙ L.mapDerivedCategory) := by
  have hA := isStableCategory_derivedInfinityCategory A
  have hB := isStableCategory_derivedInfinityCategory B
  have := hA.quasicategory
  have := hB.quasicategory
  have : (toDerived A).IsEquivalence := isEquivalence_toDerived.{w', w}
  let G : derivedQCat A ⟶ derivedQCat B := ObjectProperty.homMk (derivedFunctor adj)
  have adj' : toDerived B ⋙ L.mapDerivedCategory ⋙ (toDerived A).inv ⊣ HoCat.functor G :=
    derivedFunctorAdjunction.{w'', w', w} adj
  have : (Truncated.mapHomotopyCategory ((truncation 2).map G.hom)).IsRightAdjoint :=
    adj'.isRightAdjoint
  obtain ⟨P, ⟨a⟩⟩ := exists_adjunction_of_isRightAdjoint hB hA G (isRightExact_derivedFunctor adj)
  exact ⟨P, ⟨a⟩, ⟨Functor.isoWhiskerRight
    (a.homotopyCategoryAdjunction.leftAdjointUniq adj') (toDerived A) ≪≫
      Functor.isoWhiskerLeft (toDerived B ⋙ L.mapDerivedCategory)
        (toDerived A).asEquivalence.counitIso⟩⟩

/-- A left adjoint of the functor on derived categories gives one of the functor of derived
infinity-categories. -/
theorem exists_adjunction_of_mapDerivedCategory [IsGrothendieckAbelian.{w} A]
    [IsGrothendieckAbelian.{w} B] [L.mapDerivedCategory.IsRightAdjoint]
    {P : derivedQCat B ⟶ derivedQCat A}
    (e : HoCat.functor P ⋙ toDerived A ≅ toDerived B ⋙ L.mapDerivedCategory)
    {G : derivedQCat A ⟶ derivedQCat B} (a : InfinityCat.Adjunction P G) :
    ∃ F : derivedQCat A ⟶ derivedQCat B, Nonempty (InfinityCat.Adjunction F P) := by
  have hA := isStableCategory_derivedInfinityCategory A
  have hB := isStableCategory_derivedInfinityCategory B
  have := hA.quasicategory
  have := hB.quasicategory
  have : (toDerived A).IsEquivalence := isEquivalence_toDerived.{w', w}
  have : (toDerived B).IsEquivalence := isEquivalence_toDerived.{w'', w}
  have : (Truncated.mapHomotopyCategory ((truncation 2).map P.hom)).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso (Functor.isoWhiskerRight e.symm (toDerived A).inv ≪≫
      Functor.isoWhiskerLeft (HoCat.functor P) (toDerived A).asEquivalence.unitIso.symm ≪≫
        Functor.rightUnitor _)
  exact exists_adjunction_of_isRightAdjoint hA hB P fun _ _ _ _ hh => a.isColimitCocone_comp hh

end ComplementaryLemmas
