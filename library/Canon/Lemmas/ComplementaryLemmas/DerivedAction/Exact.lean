/-
Exactness of the action of a monoidal category on a derived category.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.ComplementaryLemmas.DerivedAction

/-!
# Exact actions on derived categories

Let a monoidal abelian category `C` act on an abelian category `A` by exact functors `c ⊙ₗ -`, and
let `- ⊙ₗ a` be exact too.  Then short exact sequences of `C` act on the objects of the derived
category of `A` as distinguished triangles.  If `- ⊙ₗ a` keeps coproducts, so does the action on the
objects of the derived category.

## Main results

* `ComplementaryLemmas.DerivedAction.exists_distinguished`.
* `ComplementaryLemmas.DerivedAction.preservesCoproducts`.
-/

noncomputable section

universe w t

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction Localization DerivedCategory
  Pretriangulated

namespace ComplementaryLemmas.DerivedAction

variable {C A : Type*} [Category* C] [MonoidalCategory C] [Category* A] [Abelian A]
  [HasDerivedCategory.{t} A] [MonoidalLeftAction C A]
  [∀ c : C, ((curriedAction C A).obj c).Additive]
  [∀ c : C, PreservesFiniteLimits ((curriedAction C A).obj c)]
  [∀ c : C, PreservesFiniteColimits ((curriedAction C A).obj c)]

/-- The action of the objects of `C` on an object of the derived category, computed on a complex. -/
def flipObjIso (K : CochainComplex A ℤ) :
    letI := derivedAction C A
    letI := complexAction C A (ComplexShape.up ℤ)
    (curriedAction C (DerivedCategory A)).flip.obj (Q.obj K) ≅
      (curriedAction C (CochainComplex A ℤ)).flip.obj K ⋙ Q :=
  letI := complexAction C A (ComplexShape.up ℤ)
  letI (c : C) : Lifting Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      ((curriedAction C (CochainComplex A ℤ)).obj c ⋙ Q)
      ((curriedAction C A).obj c).mapDerivedCategory :=
    ⟨((curriedAction C A).obj c).mapDerivedCategoryFactors⟩
  LocalizedAction.flipObjIso Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (fun c => ((curriedAction C A).obj c).mapDerivedCategory) K

/-- **The action keeps coproducts of `C`**, on each object of the derived category. -/
theorem preservesCoproducts [IsGrothendieckAbelian.{w} A] (J : Type w)
    [∀ a : A, PreservesColimitsOfShape (Discrete J) ((curriedAction C A).flip.obj a)]
    (X : DerivedCategory A) :
    letI := derivedAction C A
    PreservesColimitsOfShape (Discrete J) ((curriedAction C (DerivedCategory A)).flip.obj X) := by
  let := derivedAction C A
  let := complexAction C A (ComplexShape.up ℤ)
  have : PreservesColimitsOfShape (Discrete J)
      ((curriedAction C (CochainComplex A ℤ)).flip.obj (Q.objPreimage X)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
      inferInstanceAs (PreservesColimitsOfShape (Discrete J)
        ((curriedAction C A).flip.obj ((Q.objPreimage X).X n)))
  exact preservesColimitsOfShape_of_natIso ((flipObjIso (Q.objPreimage X)).symm ≪≫
    (curriedAction C (DerivedCategory A)).flip.mapIso (Q.objObjPreimageIso X))

/-- **Short exact sequences act as distinguished triangles.** -/
theorem exists_distinguished [Preadditive C] [∀ a : A, ((curriedAction C A).flip.obj a).Additive]
    {S : ShortComplex C} (hS : ∀ a : A, (S.map ((curriedAction C A).flip.obj a)).ShortExact)
    (X : DerivedCategory A) :
    letI := derivedAction C A
    ∃ δ : S.X₃ ⊙ₗ X ⟶ (S.X₁ ⊙ₗ X)⟦(1 : ℤ)⟧,
      Triangle.mk (S.f ⊵ₗ X) (S.g ⊵ₗ X) δ ∈ distTriang (DerivedCategory A) := by
  let := derivedAction C A
  let := complexAction C A (ComplexShape.up ℤ)
  let K := Q.objPreimage X
  let G := (curriedAction C (CochainComplex A ℤ)).flip.obj K
  have : G.PreservesZeroMorphisms := ⟨fun c c' => HomologicalComplex.hom_ext _ _ fun i =>
    ((curriedAction C A).flip.obj (K.X i)).map_zero c c'⟩
  have hK : (S.map G).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => hS (K.X i)
  let e : (curriedAction C (DerivedCategory A)).flip.obj X ≅ G ⋙ Q :=
    (curriedAction C (DerivedCategory A)).flip.mapIso (Q.objObjPreimageIso X).symm ≪≫ flipObjIso K
  let T := shiftFunctor (DerivedCategory A) (1 : ℤ)
  have h : T.map (e.inv.app S.X₁) ≫ T.map (e.hom.app S.X₁) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact ⟨e.hom.app S.X₃ ≫ triangleOfSESδ hK ≫ T.map (e.inv.app S.X₁),
    isomorphic_distinguished _ (triangleOfSES_distinguished hK) _
      (Triangle.isoMk _ _ (e.app S.X₁) (e.app S.X₂) (e.app S.X₃) (e.hom.naturality S.f)
        (e.hom.naturality S.g) ((Category.assoc _ _ _).trans (congrArg _
          ((Category.assoc _ _ _).trans ((congrArg _ h).trans (Category.comp_id _))))))⟩

end ComplementaryLemmas.DerivedAction
