import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.TriangleSquares
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Presentation

/-!
# Maps of completions labelled by strict cells

Exhaustive strict cells label a completion by their images. A map of completions that extends a map
carrying cells to cells carries labels to labels and their composites to each other.

## Main results

* `StrictCells4.LiesOver.isCarried_labels`: labels go to labels.
* `StrictCells4.LiesOver.carriesComposites_labels`: so do the witnesses of their composites.
-/

universe u

noncomputable section

open CategoryTheory
open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open PrTensor

namespace BraidedDualizability.BrTensModel

variable {k : Type u} [Field k] {S : SubBrTens k}

/-- The witnesses of strict cells are those of the composites of labels. -/
theorem StrictCells4.IsExhaustive.isOneWitness_labels {X : Canon.GammaSpace.{u + 1} 4}
    {K : StrictCells4 S X} {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (hK : K.IsExhaustive) (hX : Canon.IsInjectivelyFibrant X)
    (i : ofGammaSpace X ⋙ underlyingSegal 4 ⟶ A) (hi : ∀ m, IsCompletion (i.app m))
    (hA : IsSymmetricMonoidalComplete A) (C : K.Composites) (P : K.Products)
    (hvect : TensorCat.IsUnitObj A
      (K.globular.labelObj ((completionMap i).app (1 : ℕ)) ⟨BrTensCat.vect k, S.obj_vect⟩))
    (A₁ A₂ A₃ : S.Obj) :
    IsOneWitness (hK.labels hX i hi hA C P hvect) A₁ A₂ A₃
      (C.globular.witnessOne ((completionMap i).app (1 : ℕ))) :=
  C.globular.isExactSpan_one ((completionMap i).app (1 : ℕ)) A₁ A₂ A₃

namespace StrictCells4.LiesOver

variable {X' X : Canon.GammaSpace.{u + 1} 4}
  {A' A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {K' : StrictCells4 S X'}
  {K : StrictCells4 (⊤ : SubBrTens k) X} {θ : X' ⟶ X}

/-- A map of completions carries labels to labels when it extends a map that carries cells to
cells. -/
theorem isCarried_labels (h : K'.LiesOver K ((Functor.curry.map θ).app (Canon.SegalGamma.mk 1)))
    {i' : ofGammaSpace X' ⋙ underlyingSegal 4 ⟶ A'} {i : ofGammaSpace X ⋙ underlyingSegal 4 ⟶ A}
    {F : A' ⟶ A} (hF : i' ≫ F = Functor.whiskerRight (ofGammaMap θ) (underlyingSegal 4) ≫ i)
    (hK' : K'.IsExhaustive) (hX' : Canon.IsInjectivelyFibrant X')
    (hi' : ∀ m, IsCompletion (i'.app m)) (hA' : IsSymmetricMonoidalComplete A')
    (C' : K'.Composites) (P' : K'.Products)
    (hvect' : TensorCat.IsUnitObj A'
      (K'.globular.labelObj ((completionMap i').app (1 : ℕ)) ⟨BrTensCat.vect k, S.obj_vect⟩))
    (hK : K.IsExhaustive) (hX : Canon.IsInjectivelyFibrant X)
    (hi : ∀ m, IsCompletion (i.app m)) (hA : IsSymmetricMonoidalComplete A)
    (C : K.Composites) (P : K.Products)
    (hvect : TensorCat.IsUnitObj A
      (K.globular.labelObj ((completionMap i).app (1 : ℕ))
        ⟨BrTensCat.vect k, (⊤ : SubBrTens k).obj_vect⟩)) :
    (hK'.labels hX' i' hi' hA' C' P' hvect').IsCarried (hK.labels hX i hi hA C P hvect) F :=
  have e := completionMap_app_comp θ hF (1 : ℕ)
  { obj := h.globular.labelObj e
    one := h.globular.labelOne e
    two := h.globular.labelTwo e
    three := h.globular.labelThree e
    four := h.globular.labelFour e }

/-- A map of completions carries the witnesses for composites of labelled 1-morphisms to such
witnesses when it extends a map that carries cells to cells and the triangles of their composites to
each other. -/
theorem carriesComposites_labels
    (h : K'.LiesOver K ((Functor.curry.map θ).app (Canon.SegalGamma.mk 1)))
    {i' : ofGammaSpace X' ⋙ underlyingSegal 4 ⟶ A'} {i : ofGammaSpace X ⋙ underlyingSegal 4 ⟶ A}
    {F : A' ⟶ A} (hF : i' ≫ F = Functor.whiskerRight (ofGammaMap θ) (underlyingSegal 4) ≫ i)
    (hK' : K'.IsExhaustive) (hX' : Canon.IsInjectivelyFibrant X')
    (hi' : ∀ m, IsCompletion (i'.app m)) (hA' : IsSymmetricMonoidalComplete A')
    {C' : K'.Composites} (P' : K'.Products)
    (hvect' : TensorCat.IsUnitObj A'
      (K'.globular.labelObj ((completionMap i').app (1 : ℕ)) ⟨BrTensCat.vect k, S.obj_vect⟩))
    (hK : K.IsExhaustive) (hX : Canon.IsInjectivelyFibrant X)
    (hi : ∀ m, IsCompletion (i.app m)) (hA : IsSymmetricMonoidalComplete A)
    {C : K.Composites} (P : K.Products)
    (hvect : TensorCat.IsUnitObj A
      (K.globular.labelObj ((completionMap i).app (1 : ℕ))
        ⟨BrTensCat.vect k, (⊤ : SubBrTens k).obj_vect⟩))
    (hC : C'.LiesOver C ((Functor.curry.map θ).app (Canon.SegalGamma.mk 1))) :
    CarriesComposites (h.isCarried_labels hF hK' hX' hi' hA' C' P' hvect' hK hX hi hA C P hvect) :=
  fun A₁ A₂ A₃ ↦ ⟨C'.globular.witnessOne ((completionMap i').app (1 : ℕ)),
    C.globular.witnessOne ((completionMap i).app (1 : ℕ)),
    hK'.isOneWitness_labels hX' i' hi' hA' C' P' hvect' A₁ A₂ A₃,
    hK.isOneWitness_labels hX i hi hA C P hvect _ _ _,
    h.globular.witnessOne hC.globular (completionMap_app_comp θ hF (1 : ℕ))⟩

end StrictCells4.LiesOver

end BraidedDualizability.BrTensModel
