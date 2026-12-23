import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Basic
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# The tensor product on derived categories of functors

The derived category of functors from a small category to vector spaces over a field is monoidal:
tensor products of complexes of vector spaces, taken object by object, keep quasi-isomorphisms.
-/

open CategoryTheory Limits MonoidalCategory

universe v u w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable (k : Type w) [Field k]

/-- A functor to complexes, as a complex of functors. -/
def complexes (X : Type w) [SmallCategory X] :
    (X ⥤ CochainComplex (ModuleCat.{w} k) ℤ) ⥤ CochainComplex (X ⥤ ModuleCat.{w} k) ℤ where
  obj F :=
    { X n := F ⋙ HomologicalComplex.eval _ _ n
      d i j := { app x := (F.obj x).d i j
                 naturality _ _ f := ((F.map f).comm i j) }
      shape i j h := by ext x : 2; exact (F.obj x).shape i j h
      d_comp_d' i j l _ _ := by ext x : 2; exact (F.obj x).d_comp_d i j l }
  map α :=
    { f n := Functor.whiskerRight α _
      comm' i j _ := by ext x : 2; exact (α.app x).comm i j }

/-- Complexes of functors are functors to complexes. -/
def complexesEquivalence (X : Type w) [SmallCategory X] :
    CochainComplex (X ⥤ ModuleCat.{w} k) ℤ ≌ (X ⥤ CochainComplex (ModuleCat.{w} k) ℤ) :=
  .mk HomologicalComplex.complexOfFunctorsToFunctorToComplex (complexes k X)
    (NatIso.ofComponents fun K => HomologicalComplex.Hom.isoOfComponents fun n =>
      NatIso.ofComponents fun x => Iso.refl _)
    (NatIso.ofComponents fun F => NatIso.ofComponents fun x =>
      HomologicalComplex.Hom.isoOfComponents fun n => Iso.refl _)

variable {k}

instance (Z : ModuleCat.{w} k) : PreservesColimitsOfSize.{v, u} (tensorLeft Z) :=
  (ihom.adjunction Z).leftAdjoint_preservesColimits

instance (Z : ModuleCat.{w} k) : PreservesColimitsOfSize.{v, u} (tensorRight Z) :=
  preservesColimits_of_natIso (NatIso.ofComponents (fun X => β_ Z X) : tensorLeft Z ≅ tensorRight Z)

section

open HomologicalComplex HomotopyCategory Pretriangulated

/-- A quasi-isomorphism of complexes of vector spaces is a homotopy equivalence. -/
lemma exists_homotopy_of_quasiIso {K L : CochainComplex (ModuleCat.{w} k) ℤ} (f : K ⟶ L)
    (hf : HomologicalComplex.quasiIso _ _ f) : ∃ g : L ⟶ K, Nonempty (Homotopy (f ≫ g) (𝟙 K)) ∧
      Nonempty (Homotopy (g ≫ f) (𝟙 L)) := by
  have := ModuleCat.splitMonoCategory.{w} k
  have hf' := (quotient_map_mem_quasiIso_iff f).2 hf
  rw [quasiIso_eq_trW_subcategoryAcyclic] at hf'
  obtain ⟨⟨Z⟩, a, b, hT, hZ⟩ := hf'
  have : IsIso ((quotient _ (ComplexShape.up ℤ)).map f) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT).1 ((isZero_quotient_obj_iff Z).2
      (CochainComplex.nonempty_homotopy_id_zero
        ((quotient_obj_mem_subcategoryAcyclic_iff_acyclic Z).1 hZ)))
  obtain ⟨g, hg⟩ := (quotient _ _).map_surjective (inv ((quotient _ (ComplexShape.up ℤ)).map f))
  exact ⟨g, ⟨homotopyOfEq _ _ (by simp [hg])⟩, ⟨homotopyOfEq _ _ (by simp [hg])⟩⟩

instance : (HomologicalComplex.quasiIso (ModuleCat.{w} k) (ComplexShape.up ℤ)).IsMonoidal where
  whiskerRight f hf M := by
    obtain ⟨g, ⟨h⟩, ⟨h'⟩⟩ := exists_homotopy_of_quasiIso f hf
    rw [HomologicalComplex.mem_quasiIso_iff]
    let e : HomotopyEquiv (_ ⊗ M) (_ ⊗ M) :=
      { hom := f ▷ M
        inv := g ▷ M
        homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight f g M).symm).trans
          ((mapBifunctorMapHomotopy₁ h (𝟙 M) (curriedTensor _) (ComplexShape.up ℤ)).trans
            (Homotopy.ofEq (id_whiskerRight _ M)))
        homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight g f M).symm).trans
          ((mapBifunctorMapHomotopy₁ h' (𝟙 M) (curriedTensor _) (ComplexShape.up ℤ)).trans
            (Homotopy.ofEq (id_whiskerRight _ M))) }
    exact e.quasiIso_hom
  whiskerLeft M _ _ f hf := by
    obtain ⟨g, ⟨h⟩, ⟨h'⟩⟩ := exists_homotopy_of_quasiIso f hf
    rw [HomologicalComplex.mem_quasiIso_iff]
    let e : HomotopyEquiv (M ⊗ _) (M ⊗ _) :=
      { hom := M ◁ f
        inv := M ◁ g
        homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp M f g).symm).trans
          ((mapBifunctorMapHomotopy₂ (𝟙 M) h (curriedTensor _) (ComplexShape.up ℤ)).trans
            (Homotopy.ofEq (whiskerLeft_id M _)))
        homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp M g f).symm).trans
          ((mapBifunctorMapHomotopy₂ (𝟙 M) h' (curriedTensor _) (ComplexShape.up ℤ)).trans
            (Homotopy.ofEq (whiskerLeft_id M _))) }
    exact e.quasiIso_hom

end

variable (k) (X : Cat.{w, w}) [HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]

/-- Transformations of functors to complexes which are quasi-isomorphisms at every object. -/
def pointwiseQuasiIso : MorphismProperty (X ⥤ CochainComplex (ModuleCat.{w} k) ℤ) :=
  fun _ _ α => ∀ x, HomologicalComplex.quasiIso _ _ (α.app x)

instance : (pointwiseQuasiIso k X).IsMultiplicative where
  id_mem F x := MorphismProperty.id_mem _ (F.obj x)
  comp_mem _ _ h h' x := MorphismProperty.comp_mem _ _ _ (h x) (h' x)

instance : (pointwiseQuasiIso k X).IsMonoidal where
  whiskerLeft F _ _ _ h x := MorphismProperty.IsMonoidal.whiskerLeft (F.obj x) _ (h x)
  whiskerRight _ h F x := MorphismProperty.IsMonoidal.whiskerRight _ (h x) (F.obj x)

/-- The class of a functor to complexes in the derived category. -/
def derivedClass : (X ⥤ CochainComplex (ModuleCat.{w} k) ℤ) ⥤
    DerivedCategory (X ⥤ ModuleCat.{w} k) :=
  complexes k X ⋙ DerivedCategory.Q

instance : (derivedClass k X).IsLocalization (pointwiseQuasiIso k X) :=
  .of_equivalence_source DerivedCategory.Q (HomologicalComplex.quasiIso _ _) _ _
    (complexesEquivalence k X)
    (fun _ _ f hf => MorphismProperty.le_isoClosure _ _ fun x =>
      (HomologicalComplex.quasiIso_iff_evaluation f).1 hf x)
    (fun _ _ _ h => (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      ((HomologicalComplex.quasiIso_iff_evaluation _).2 fun x => h x))
    (Functor.isoWhiskerRight (complexesEquivalence k X).unitIso.symm DerivedCategory.Q ≪≫
      Functor.leftUnitor _)

/-- The derived tensor product: on functors to complexes it is the tensor product at every
object. -/
@[implicit_reducible]
def derivedTensor : MonoidalCategory (DerivedCategory (X ⥤ ModuleCat.{w} k)) :=
  (inferInstance : MonoidalCategory
    (LocalizedMonoidal (derivedClass k X) (pointwiseQuasiIso k X) (Iso.refl _)))

end ComplementaryLemmas.DerivedFunctors
