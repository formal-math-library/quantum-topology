import Canon.DerivedGeometry.Representation.Tuple
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Factor
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Tensor products are the transports of tuples of complexes of comodules

The operator category of complexes of comodules has strongly cocartesian lifts over pointed
finite sets: the lift of a pointed map sends a tuple to the tensor products over the fibres.

## Main results

* `DerivedGeometry.ComoduleTuple.liftHom`;
* `DerivedGeometry.ComoduleTuple.isStronglyCocartesian_liftHom`;
* `DerivedGeometry.ComoduleTuple.exists_isStronglyCocartesian`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul DerivedGeometry.ComoduleComplex

noncomputable section

namespace DerivedGeometry.ComoduleTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H] {X : ComoduleTuple k H}
  {i : FinPtd.{u + 1}}

/-- The tuple of tensor products over the fibres. -/
abbrev liftObj (X : ComoduleTuple k H) (f : (toFinPtd k H).obj X ⟶ i) : ComoduleTuple k H :=
  ⟨FinPtd.of i.card, fun j => tensor X.obj (fibre f j)⟩

/-- The map to the tensor products over the fibres. -/
def liftHom (X : ComoduleTuple k H) (f : (toFinPtd k H).obj X ⟶ i) : X ⟶ liftObj X f :=
  ⟨{ algHom := 𝟙 _
     indexHom := f
     maps := fun j => tensorMap X.obj (fibre f j) },
    fun j => isEquivariant_tensorMap X.obj (fibre f j)⟩

/-- The map to the tensor products is strongly cocartesian. -/
theorem isStronglyCocartesian_liftHom (f : (toFinPtd k H).obj X ⟶ i) :
    (toFinPtd k H).IsStronglyCocartesian f (liftHom X f) where
  toIsHomLift := IsHomLift.map (toFinPtd k H) (liftHom X f)
  universal_property' {Z} g φ' _ := by
    obtain ⟨⟨a, γ, F⟩, hF⟩ := φ'
    obtain rfl : γ = f ≫ g :=
      (IsHomLift.eq_of_isHomLift (toFinPtd k H) (f ≫ g)
        (⟨⟨a, γ, F⟩, hF⟩ : X ⟶ Z)).symm
    obtain rfl : a = 𝟙 _ := groundAlgebra_hom_ext _ _
    let E := fun j => tensorMap X.obj (fibre f j)
    choose G hG huniq using fun l => existsUnique_comp_tensorMap X.obj
      (ψ := 𝟙 (groundAlgebra k).obj) (isPreimage_fibre f g l) (F l)
    have hGe : ∀ l, IsEquivariant (M := fun j => tensor X.obj (fibre f j)) (G l) := fun l => by
      refine isEquivariant_of_comp_tensorMap X.obj (isPreimage_fibre f g l) (G l) ?_
      intro x e he
      rw [hG l]
      exact hF l x e he
    let χ : liftObj X f ⟶ Z := ⟨⟨𝟙 _, g, G⟩, hGe⟩
    have hχ : (toFinPtd k H).IsHomLift ((toFinPtd k H).map χ) χ := IsHomLift.map (toFinPtd k H) χ
    refine ⟨χ, ⟨hχ, ?_⟩, ?_⟩
    · refine Subtype.ext (ModuleTuple.Hom.ext (groundAlgebra_hom_ext _ _) rfl fun l x => ?_)
      exact congrArg (fun m => m.toFun x) (hG l)
    · rintro ⟨⟨b, δ, G'⟩, hG'⟩ ⟨hlift, hcomp⟩
      obtain rfl : δ = g := (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H) (liftObj X f) Z g
        (⟨⟨b, δ, G'⟩, hG'⟩ : liftObj X f ⟶ Z) hlift).symm
      obtain rfl : b = 𝟙 _ := groundAlgebra_hom_ext _ _
      refine Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun l x => ?_)
      refine congrArg (fun m => m.toFun x) (huniq l (G' l) (MultilinearMap.ext fun y => ?_))
      exact congrArg (fun m : X.toModuleTuple ⟶ Z.toModuleTuple => (m.maps l).toFun y)
        (congrArg Subtype.val hcomp)

/-- Every pointed map out of the positions of a tuple has a strongly cocartesian lift. -/
theorem exists_isStronglyCocartesian (X : ComoduleTuple k H) (f : (toFinPtd k H).obj X ⟶ i) :
    ∃ (Y : ComoduleTuple k H) (φ : X ⟶ Y), (toFinPtd k H).IsStronglyCocartesian f φ :=
  ⟨_, _, isStronglyCocartesian_liftHom f⟩

end DerivedGeometry.ComoduleTuple
