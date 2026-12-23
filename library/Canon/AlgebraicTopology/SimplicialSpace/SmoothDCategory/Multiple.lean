import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.CategoryTheory.MorphismProperty.ExternalProducts
import Mathlib.CategoryTheory.Enriched.FunctorCategory
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

universe u v w

namespace CategoryTheory

abbrev SmoothMultisimplicialIndex (ι : Type) : Type :=
  (CartesianSpaceᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ

abbrev SmoothMultisimplicialPresheaf (ι : Type) : Type 1 :=
  SmoothMultisimplicialIndex ι ⥤ SSet.{0}

abbrev discreteCorepr {K : Type} [SmallCategory K] (c : K) : K ⥤ SSet.{0} :=
  coyoneda.obj (op c) ⋙ Functor.const SimplexCategoryᵒᵖ

def partialEvalAt {L Q : Type*} [Category L] [Category Q] (l : L) :
    (L × Q ⥤ SSet.{0}) ⥤ (Q ⥤ SSet.{0}) :=
  (Functor.whiskeringLeft _ _ _).obj (Prod.sectR l Q)

namespace Multisimplex
variable {ι : Type} (S : Set ι) [DecidablePred (· ∈ S)]

abbrev restrict (T : Set ι) : (ι → SimplexCategory) ⥤ (T → SimplexCategory) :=
  Pi.comap (fun _ => SimplexCategory) (Subtype.val : T → ι)

def insert (m : S → SimplexCategory) :
    (↥Sᶜ → SimplexCategory) ⥤ (ι → SimplexCategory) :=
  Functor.pi' fun i => if h : i ∈ S then (Functor.const _).obj (m ⟨i, h⟩)
    else Pi.eval (fun _ => SimplexCategory) ⟨i, h⟩

def glue : (S → SimplexCategory) × (↥Sᶜ → SimplexCategory) ⥤ (ι → SimplexCategory) :=
  Functor.pi' fun i => if h : i ∈ S then Prod.fst _ _ ⋙ Pi.eval (fun _ => SimplexCategory) ⟨i, h⟩
    else Prod.snd _ _ ⋙ Pi.eval (fun _ => SimplexCategory) ⟨i, h⟩

def splitEquiv : (ι → SimplexCategory) ≌ (S → SimplexCategory) × (↥Sᶜ → SimplexCategory) :=
  Equivalence.mk ((restrict S).prod' (restrict Sᶜ)) (glue S)
    (eqToIso (Functor.pi_ext _ _ fun i => by
      change _ = _ ⋙ (if h : i ∈ S then _ else _)
      split <;> rfl))
    (eqToIso (by
      have h1 : glue S ⋙ restrict S = Prod.fst _ _ := Functor.pi_ext _ _ fun s => by
        change (if h : s.1 ∈ S then _ else _) = _
        rw [dif_pos s.2]
      have h2 : glue S ⋙ restrict Sᶜ = Prod.snd _ _ := Functor.pi_ext _ _ fun s => by
        change (if h : s.1 ∈ S then _ else _) = _
        rw [dif_neg s.2]
      change (glue S ⋙ restrict S).prod' (glue S ⋙ restrict Sᶜ) = _
      rw [h1, h2]
      rfl))

variable {A : Type*} [Category A]
def partialEval (m : S → SimplexCategory) :
    (A × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⥤
      (A × (↥Sᶜ → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  (Functor.whiskeringLeft _ _ _).obj ((𝟭 A).prod (insert S m).op)

def splitSite :
    (S → SimplexCategory)ᵒᵖ × (A × (↥Sᶜ → SimplexCategory)ᵒᵖ) ⥤ A × (ι → SimplexCategory)ᵒᵖ :=
  Functor.prod' (Prod.snd _ _ ⋙ Prod.fst _ _)
    (Functor.prod' (Prod.fst _ _) (Prod.snd _ _ ⋙ Prod.snd _ _) ⋙
      (prodOpEquiv (C := S → SimplexCategory) (D := ↥Sᶜ → SimplexCategory)).inverse ⋙
        (splitEquiv S).inverse.op)

theorem partialEval_iso_partialEvalAt (m : S → SimplexCategory) :
    Nonempty (partialEval (A := A) S m ≅
      (Functor.whiskeringLeft _ _ _).obj (splitSite (A := A) S) ⋙ partialEvalAt (op m)) :=
  ⟨show (Functor.whiskeringLeft _ _ _).obj ((𝟭 A).prod (insert S m).op) ≅
      (Functor.whiskeringLeft _ _ _).obj (Prod.sectR (op m) _ ⋙ splitSite (A := A) S) from
    (Functor.whiskeringLeft _ _ _).mapIso (eqToIso (by
      have h : insert S m = Prod.sectR m _ ⋙ glue S := Functor.pi_ext _ _ fun i => by
        change (if h : i ∈ S then _ else _) = _ ⋙ (if h : i ∈ S then _ else _)
        split <;> rfl
      rw [h]
      rfl))⟩

def evalZero :
    (A × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⥤
      (A × (↥Sᶜ → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  partialEval S fun _ => ⦋0⦌

def constAlong :
    (A × (↥Sᶜ → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⥤
      (A × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  (Functor.whiskeringLeft _ _ _).obj ((𝟭 A).prod (restrict Sᶜ).op)

def externalTensor (m : S → SimplexCategory) :
    (A × (↥Sᶜ → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⥤
      (A × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  constAlong S ⋙ tensorLeft (Prod.snd _ _ ⋙ (restrict S).op ⋙ discreteCorepr (op m))

end Multisimplex

namespace SmoothMultisimplicialIndex

def smashAction (ι : Type) :
    SmoothMultisimplicialIndex ι × SmoothMultisimplicialIndex ι ⥤
      SmoothMultisimplicialIndex ι :=
  Functor.prod' (Functor.prod' (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙ Prod.fst _ _)
    (Functor.prod' (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙ Prod.snd _ _)
      (Prod.fst _ _ ⋙ Prod.fst _ _ ⋙ Prod.snd _ _) ⋙ FinPointed.smash))
    (Prod.snd _ _ ⋙ Prod.snd _ _)

def smashPairs (ι : Type) :
    (CartesianSpaceᵒᵖ × (FinPointed × FinPointed)) × (ι → SimplexCategory)ᵒᵖ ⥤
      SmoothMultisimplicialIndex ι :=
  ((𝟭 _).prod FinPointed.smash).prod (𝟭 _)

def diagonalPairs (ι : Type) :
    (CartesianSpaceᵒᵖ × (FinPointed × FinPointed)) × (ι → SimplexCategory)ᵒᵖ ⥤
      SmoothMultisimplicialIndex ι × SmoothMultisimplicialIndex ι :=
  Functor.prod'
    (Functor.prod' (Functor.prod' (Prod.fst _ _ ⋙ Prod.fst _ _)
      (Prod.fst _ _ ⋙ Prod.snd _ _ ⋙ Prod.fst _ _)) (Prod.snd _ _))
    (Functor.prod' (Functor.prod' (Prod.fst _ _ ⋙ Prod.fst _ _)
      (Prod.fst _ _ ⋙ Prod.snd _ _ ⋙ Prod.snd _ _)) (Prod.snd _ _))

end SmoothMultisimplicialIndex

namespace SmoothMultisimplicialPresheaf

def dayTensor (ι : Type) :
    SmoothMultisimplicialPresheaf ι ⥤ SmoothMultisimplicialPresheaf ι ⥤
      SmoothMultisimplicialPresheaf ι :=
  externalProductBifunctorCurried _ _ SSet.{0} ⋙ (Functor.whiskeringRight _ _ _).obj
    (Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
      (SmoothMultisimplicialIndex.diagonalPairs ι) ⋙
      (SmoothMultisimplicialIndex.smashPairs ι).lan)

def dayUnit (ι : Type) : SmoothMultisimplicialPresheaf ι :=
  Prod.fst _ _ ⋙ Prod.snd _ _ ⋙ discreteCorepr (FinPointed.of 1)

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

def internalHom (ι : Type) :
    (SmoothMultisimplicialPresheaf ι)ᵒᵖ ⥤ SmoothMultisimplicialPresheaf ι ⥤
      SmoothMultisimplicialPresheaf ι :=
  Functor.curry.obj (Functor.curry.obj (Functor.prod'
      (Functor.prod' (Prod.fst _ _ ⋙ Prod.fst _ _) (Prod.snd _ _ ⋙
          ((((𝟭 _).prod ((Functor.const FinPointed).obj (FinPointed.of 0))).prod (𝟭 _)).op ⋙
            coyoneda ⋙ (Functor.whiskeringRight _ _ _).obj
              (Functor.const SimplexCategoryᵒᵖ)).rightOp) ⋙
        (prodOpEquiv (C := SmoothMultisimplicialPresheaf ι)
          (D := SmoothMultisimplicialPresheaf ι)).inverse ⋙ (tensor _).op)
      (Functor.prod' (Prod.fst _ _ ⋙ Prod.snd _ _) (Prod.snd _ _) ⋙
        Functor.uncurry.obj ((Functor.whiskeringLeft _ _ _).obj
          (SmoothMultisimplicialIndex.smashAction ι) ⋙ Functor.curry)) ⋙
    Functor.uncurry.obj (eHomFunctor SSet.{0} (SmoothMultisimplicialIndex ι ⥤ SSet.{0}))))

variable (ι : Type)

def deltaLocalizers : MorphismProperty (SmoothMultisimplicialPresheaf ι) :=
  ⨆ k : ι, MorphismProperty.externalProducts
    ((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
    (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op) discreteCorepr
    SimplicialPresheaf.rezkLocalizingMaps

def gammaLocalizers : MorphismProperty (SmoothMultisimplicialPresheaf ι) :=
  MorphismProperty.externalProducts ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _))
    (Prod.fst _ _ ⋙ Prod.snd _ _) discreteCorepr GammaObject.localizingMaps

def cartLocalizers : MorphismProperty (SmoothMultisimplicialPresheaf ι) :=
  MorphismProperty.externalProducts ((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _))
    (Prod.fst _ _ ⋙ Prod.fst _ _) discreteCorepr (MorphismProperty.ofHoms
      fun p : Σ V : CartesianSpace, {S // S ∈ CartesianSpace.goodOpenCover.coverings V} =>
        Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2)

def localizingSet : MorphismProperty (SmoothMultisimplicialPresheaf ι) :=
  deltaLocalizers ι ⊔ gammaLocalizers ι ⊔ cartLocalizers ι

def upleWeakEquivalences : MorphismProperty (SmoothMultisimplicialPresheaf ι) :=
  SimplicialPresheaf.localWeakEquivalences (localizingSet ι)

def upleFibrations : MorphismProperty (SmoothMultisimplicialPresheaf ι) :=
  SimplicialPresheaf.localFibrations (localizingSet ι)

end SmoothMultisimplicialPresheaf
end CategoryTheory
