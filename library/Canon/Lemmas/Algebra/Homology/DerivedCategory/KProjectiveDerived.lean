import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedTriangulated
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# The left adjoint of a derived functor, by K-projective complexes

In an abelian category in which every complex has a K-projective resolution `Qh` has a left
adjoint. For an adjunction `F ⊣ G` of additive functors, neither of them exact, the derived functor
of `F` computed by K-projective complexes is then left adjoint to that of `G` computed by
K-injective ones, so it preserves sums and is triangulated; on projective objects it is `F`.

## Main results

* `DerivedCategory.isRightAdjoint_Qh`: the left adjoint of `Qh`.
* `CategoryTheory.Adjunction.kDerived`: the adjunction of derived functors.
* `DerivedCategory.kProjectiveDerivedSingleIso`: the value on projective objects, naturally.
* `DerivedCategory.nonempty_iso_kProjectiveDerived`: on K-projective resolutions it is `F`.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- If every complex has a K-projective resolution, `Qh` has a left adjoint. -/
theorem isRightAdjoint_Qh
    (h : ∀ K : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (p : P ⟶ K),
      P.IsKProjective ∧ QuasiIso p) :
    (Qh (C := A)).IsRightAdjoint := by
  choose P p hP hp using h
  let e (X : DerivedCategory A) :
      Qh.obj ((HomotopyCategory.quotient A (.up ℤ)).obj (P (Q.objPreimage X))) ≅ X :=
    (quotientCompQhIso A).app _ ≪≫
      (have := hp (Q.objPreimage X); asIso (Q.map (p (Q.objPreimage X)))) ≪≫
      Q.objObjPreimageIso X
  let E (X : DerivedCategory A) (K : HomotopyCategory A (.up ℤ)) :
      ((HomotopyCategory.quotient A (.up ℤ)).obj (P (Q.objPreimage X)) ⟶ K) ≃ (X ⟶ Qh.obj K) :=
    (Equiv.ofBijective _ (have := hP (Q.objPreimage X)
      CochainComplex.IsKProjective.Qh_map_bijective _ K)).trans (e X).homFromEquiv
  exact (Adjunction.adjunctionOfEquivLeft E fun X K K' g f => by simp [E]).isRightAdjoint

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  [(Qh (C := A)).IsRightAdjoint] (F : A ⥤ B) [F.Additive]

/-- The derived functor of `F` computed by K-projective complexes. -/
abbrev kProjectiveDerived : DerivedCategory A ⥤ DerivedCategory B :=
  (Qh (C := A)).leftAdjoint ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh

/-- The counit of the left adjoint of `Qh` is invertible at K-projective complexes. -/
theorem isIso_counit_of_isKProjective (P : CochainComplex A ℤ) [P.IsKProjective] :
    IsIso ((Adjunction.ofIsRightAdjoint (Qh (C := A))).counit.app
      ((HomotopyCategory.quotient A (.up ℤ)).obj P)) := by
  let adj := Adjunction.ofIsRightAdjoint (Qh (C := A))
  refine isIso_of_coyoneda_map_bijective _ fun K => ?_
  have h := (adj.homEquiv _ K).symm.bijective.comp
    (CochainComplex.IsKProjective.Qh_map_bijective P K)
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp h
  exact (adj.homEquiv_counit _ _ _).trans (adj.counit_naturality g)

omit [HasDerivedCategory.{w} A] [(Qh (C := A)).IsRightAdjoint] in
/-- A projective object in degree zero is a K-projective complex. -/
theorem isKProjective_single (P : A) [Projective P] :
    CochainComplex.IsKProjective ((CochainComplex.singleFunctor A 0).obj P) := by
  have : ∀ n, Projective (((CochainComplex.singleFunctor A 0).obj P).X n) := fun n => by
    by_cases hn : n = 0
    · subst hn
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P n hn).projective
  exact CochainComplex.isKProjective_of_projective _ 0

/-- The comparison of the derived functor with `F` on objects in degree zero. -/
def kProjectiveDerivedSingle :
    singleFunctor A 0 ⋙ kProjectiveDerived F ⟶ F ⋙ singleFunctor B 0 :=
  Functor.whiskerRight
    (Functor.whiskerLeft (CochainComplex.singleFunctor A 0 ⋙ HomotopyCategory.quotient A (.up ℤ))
        (Functor.whiskerRight (Adjunction.ofIsRightAdjoint (Qh (C := A))).counit
          (F.mapHomotopyCategory (.up ℤ))) ≫
      Functor.whiskerLeft (CochainComplex.singleFunctor A 0)
          (F.mapHomotopyCategoryFactors (.up ℤ)).hom ≫
        Functor.whiskerRight (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom
          (HomotopyCategory.quotient B (.up ℤ)))
    Qh

/-- On a projective object the derived functor is `F`. -/
theorem isIso_kProjectiveDerivedSingle_app (P : A) [Projective P] :
    IsIso ((kProjectiveDerivedSingle F).app P) := by
  have := isKProjective_single P
  have := isIso_counit_of_isKProjective ((CochainComplex.singleFunctor A 0).obj P)
  have : IsIso ((F.mapHomotopyCategory (.up ℤ)).map
      ((Adjunction.ofIsRightAdjoint (Qh (C := A))).counit.app
        ((CochainComplex.singleFunctor A 0 ⋙ HomotopyCategory.quotient A (.up ℤ)).obj P))) :=
    @Functor.map_isIso _ _ _ _ _ _ (F.mapHomotopyCategory (.up ℤ)) _ this
  exact @Functor.map_isIso _ _ _ _ _ _ Qh _
    (@IsIso.comp_isIso _ _ _ _ _ _ _ this (@IsIso.comp_isIso _ _ _ _ _ _ _
      (Iso.isIso_hom ((F.mapHomotopyCategoryFactors (.up ℤ)).app _))
      (@Functor.map_isIso _ _ _ _ _ _ (HomotopyCategory.quotient B (.up ℤ)) _
        (Iso.isIso_hom
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app P)))))

/-- The value of the derived functor on a projective object. -/
def kProjectiveDerivedSingleIso (P : A) [Projective P] :
    (kProjectiveDerived F).obj ((singleFunctor A 0).obj P) ≅ (singleFunctor B 0).obj (F.obj P) :=
  letI := isIso_kProjectiveDerivedSingle_app F P
  asIso ((kProjectiveDerivedSingle F).app P)

/-- On K-projective resolutions the derived functor is the functor. -/
theorem nonempty_iso_kProjectiveDerived (R : CochainComplex A ℤ ⥤ CochainComplex A ℤ)
    (ε : R ⟶ 𝟭 _) [∀ K, QuasiIso (ε.app K)]
    (hR : ∀ K, (R.obj K).IsKProjective) :
    Nonempty (Q ⋙ kProjectiveDerived F ≅ (R ⋙ F.mapHomologicalComplex (.up ℤ)) ⋙ Q) := by
  let q := HomotopyCategory.quotient A (.up ℤ)
  have : ∀ K, IsIso ((Functor.whiskerRight ε Q).app K) := fun K =>
    inferInstanceAs (IsIso (Q.map (ε.app K)))
  have : IsIso (Functor.whiskerRight ε Q) := NatIso.isIso_of_isIso_app _
  have : IsIso
      (Functor.whiskerLeft (R ⋙ q) (Adjunction.ofIsRightAdjoint (Qh (C := A))).counit) := by
    have : ∀ K, IsIso ((Functor.whiskerLeft (R ⋙ q)
        (Adjunction.ofIsRightAdjoint (Qh (C := A))).counit).app K) := fun K => by
      have := hR K
      exact isIso_counit_of_isKProjective (R.obj K)
    exact NatIso.isIso_of_isIso_app _
  exact ⟨Functor.isoWhiskerRight ((asIso (Functor.whiskerRight ε Q)).symm ≪≫
        Functor.isoWhiskerLeft R (quotientCompQhIso A).symm) _ ≪≫
      Functor.isoWhiskerRight (asIso (Functor.whiskerLeft (R ⋙ q)
        (Adjunction.ofIsRightAdjoint (Qh (C := A))).counit))
        (F.mapHomotopyCategory (.up ℤ) ⋙ Qh) ≪≫
      Functor.isoWhiskerLeft R
        (Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)) Qh ≪≫
          Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) (quotientCompQhIso B))⟩

end DerivedCategory

namespace CategoryTheory.Adjunction

open DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G) [HasDerivedCategory.{w} C]
  [HasDerivedCategory.{w'} D] [(Qh (C := C)).IsRightAdjoint] [(Qh (C := D)).IsLeftAdjoint]

attribute [local instance] kInjectiveDerivedCommShift

/-- The derived functors of an adjunction, on the two sides, are adjoint. -/
def kDerived : kProjectiveDerived F ⊣ kInjectiveDerived G :=
  ((Adjunction.ofIsRightAdjoint (Qh (C := C))).comp (adj.mapHomotopyCategory.comp
    (Adjunction.ofIsLeftAdjoint (Qh (C := D))))).ofNatIsoRight (Functor.associator _ _ _)

/-- The left derived functor of a left adjoint commutes with shifts. -/
@[implicit_reducible]
def derivedCommShift : (kProjectiveDerived F).CommShift ℤ :=
  adj.kDerived.leftAdjointCommShift ℤ

/-- The left derived functor of a left adjoint is triangulated. -/
theorem isTriangulated_derived :
    @Functor.IsTriangulated _ _ _ _ _ _ (kProjectiveDerived F) adj.derivedCommShift
      _ _ _ _ _ _ _ _ := by
  let := adj.derivedCommShift
  have := adj.kDerived.commShift_of_rightAdjoint ℤ
  exact adj.kDerived.isTriangulated_leftAdjoint

end CategoryTheory.Adjunction

end
