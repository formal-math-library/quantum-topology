/-
The symmetric monoidal category of spin surfaces and spin linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Assoc
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Interchange
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SumCylinder
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SumNatural
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Units
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of spin surfaces

Spin surfaces and equivalence classes of spin linked bordisms form a symmetric monoidal category
under disjoint union.  An isomorphism of spin surfaces gives an isomorphism of the category, and
the structural isomorphisms are of this kind.

## Main definitions

* `BordismB.ExtendedSpinSurface.homMk M`: the morphism of a spin linked bordism.
* `BordismB.ExtendedSpinSurface.ofIso g`: the morphism of an isomorphism of spin surfaces.
* The instances `Category`, `MonoidalCategory` and `SymmetricCategory` of spin surfaces.

## Main results

* `BordismB.ExtendedSpinSurface.homMk_comp_homMk`, `homMk_tensor_homMk`, `id_eq_homMk`.
-/

open CategoryTheory MonoidalCategory
open Canon (SpinLinkedBordism)
open Canon.SpinLinkedBordism (idCylinder)

noncomputable section

namespace BordismB.ExtendedSpinSurface

/-- Equivalence of spin linked bordisms. -/
def bordismSetoid (S T : ExtendedSpinSurface) : Setoid (SpinLinkedBordism S T) where
  r := SpinLinkedBordism.IsEquivalent
  iseqv := ⟨.refl, .symm, .trans⟩

instance category : Category ExtendedSpinSurface where
  Hom S T := Quotient (bordismSetoid S T)
  id S := Quotient.mk _ (idCylinder S)
  comp f g := Quotient.map₂ SpinLinkedBordism.comp
    (fun _ _ h _ _ h' => SpinLinkedBordism.IsEquivalent.comp h h') f g
  id_comp := by rintro S T ⟨M⟩; exact Quotient.sound (SpinLinkedBordism.idCylinder_comp M)
  comp_id := by rintro S T ⟨M⟩; exact Quotient.sound (SpinLinkedBordism.comp_idCylinder M)
  assoc := by
    rintro S T U R ⟨M⟩ ⟨N⟩ ⟨P⟩
    exact Quotient.sound (Canon.SpinLinkedBordism.comp_assoc M N P)

variable {S T U S' T' U' : ExtendedSpinSurface}

/-- The morphism of a spin linked bordism. -/
def homMk (M : SpinLinkedBordism S T) : S ⟶ T :=
  Quotient.mk (bordismSetoid S T) M

theorem homMk_surjective : Function.Surjective (homMk : SpinLinkedBordism S T → (S ⟶ T)) :=
  Quotient.mk_surjective

theorem homMk_eq_iff {M N : SpinLinkedBordism S T} : homMk M = homMk N ↔ M.IsEquivalent N :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem id_eq_homMk (S : ExtendedSpinSurface) : 𝟙 S = homMk (idCylinder S) :=
  rfl

theorem homMk_comp_homMk (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U) :
    homMk M ≫ homMk N = homMk (M.comp N) :=
  rfl

/-- The morphism of an isomorphism of spin surfaces. -/
def ofIso (g : SpinIso S T) : S ⟶ T :=
  homMk ((idCylinder S).postcomp g)

theorem homMk_comp_ofIso (M : SpinLinkedBordism S T) (g : SpinIso T U) :
    homMk M ≫ ofIso g = homMk (M.postcomp g) :=
  Quotient.sound ((SpinLinkedBordism.comp_postcomp M (idCylinder T) g).trans
    ((SpinLinkedBordism.comp_idCylinder M).postcomp g))

theorem ofIso_comp_homMk (g : SpinIso S T) (M : SpinLinkedBordism T U) :
    ofIso g ≫ homMk M = homMk (M.precomp g) :=
  Quotient.sound ((SpinLinkedBordism.comp_precomp (idCylinder S) g M).symm.trans
    (SpinLinkedBordism.idCylinder_comp (M.precomp g)))

@[simp]
theorem ofIso_refl (S : ExtendedSpinSurface) : ofIso (SpinIso.refl S) = 𝟙 S :=
  Quotient.sound (SpinLinkedBordism.postcomp_refl _)

theorem ofIso_comp_ofIso (g : SpinIso S T) (h : SpinIso T U) :
    ofIso g ≫ ofIso h = ofIso (g.trans h) :=
  (homMk_comp_ofIso _ h).trans (Quotient.sound (SpinLinkedBordism.postcomp_postcomp _ g h))

/-- The isomorphism of the category given by an isomorphism of spin surfaces. -/
@[simps]
def isoMk (g : SpinIso S T) : S ≅ T where
  hom := ofIso g
  inv := ofIso g.symm
  hom_inv_id := by rw [ofIso_comp_ofIso, SpinIso.trans_symm, ofIso_refl]
  inv_hom_id := by rw [ofIso_comp_ofIso, SpinIso.symm_trans, ofIso_refl]

/-- The disjoint union of two morphisms. -/
def sumHom (f : S ⟶ T) (g : S' ⟶ T') : S.disjointUnion S' ⟶ T.disjointUnion T' :=
  Quotient.map₂ SpinLinkedBordism.sum
    (fun _ _ h _ _ h' => SpinLinkedBordism.IsEquivalent.sum h h') f g

theorem sumHom_homMk (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T') :
    sumHom (homMk M) (homMk N) = homMk (M.sum N) :=
  rfl

theorem sumHom_id (S T : ExtendedSpinSurface) : sumHom (𝟙 S) (𝟙 T) = 𝟙 (S.disjointUnion T) :=
  Quotient.sound (SpinLinkedBordism.idCylinder_sum S T)

theorem sumHom_comp (f : S ⟶ T) (g : T ⟶ U) (f' : S' ⟶ T') (g' : T' ⟶ U') :
    sumHom (f ≫ g) (f' ≫ g') = sumHom f f' ≫ sumHom g g' := by
  obtain ⟨M, rfl⟩ := homMk_surjective f
  obtain ⟨N, rfl⟩ := homMk_surjective g
  obtain ⟨M', rfl⟩ := homMk_surjective f'
  obtain ⟨N', rfl⟩ := homMk_surjective g'
  exact Quotient.sound (SpinLinkedBordism.sum_comp_sum M N M' N')

theorem sumHom_ofIso (g : SpinIso S T) (h : SpinIso S' T') :
    sumHom (ofIso g) (ofIso h) = ofIso (g.sumCongr h) :=
  Quotient.sound ((SpinLinkedBordism.sum_postcomp _ _ g h).trans
    ((SpinLinkedBordism.idCylinder_sum S S').postcomp _))

theorem sumHom_ofIso_id (g : SpinIso S T) (U : ExtendedSpinSurface) :
    sumHom (ofIso g) (𝟙 U) = ofIso (g.sumCongr (SpinIso.refl U)) := by
  rw [← sumHom_ofIso, ofIso_refl]

theorem sumHom_id_ofIso (S : ExtendedSpinSurface) (g : SpinIso T U) :
    sumHom (𝟙 S) (ofIso g) = ofIso ((SpinIso.refl S).sumCongr g) := by
  rw [← sumHom_ofIso, ofIso_refl]

theorem sumHom_comm (f : S ⟶ T) (g : S' ⟶ T') :
    sumHom f g ≫ ofIso (SpinIso.sumComm T T') = ofIso (SpinIso.sumComm S S') ≫ sumHom g f := by
  obtain ⟨M, rfl⟩ := homMk_surjective f
  obtain ⟨N, rfl⟩ := homMk_surjective g
  rw [sumHom_homMk, sumHom_homMk, homMk_comp_ofIso, ofIso_comp_homMk]
  exact Quotient.sound (SpinLinkedBordism.sum_comm_natural M N)

theorem sumHom_sumEmpty (f : S ⟶ T) :
    sumHom f (𝟙 ExtendedSpinSurface.empty) ≫ ofIso (SpinIso.sumEmpty T) =
      ofIso (SpinIso.sumEmpty S) ≫ f := by
  obtain ⟨M, rfl⟩ := homMk_surjective f
  rw [id_eq_homMk, sumHom_homMk, homMk_comp_ofIso, ofIso_comp_homMk]
  have : IsEmpty (idCylinder ExtendedSpinSurface.empty).bordism.carrier :=
    Prod.isEmpty_left (α := ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier)
  exact Quotient.sound (SpinLinkedBordism.sum_empty_natural M _ rfl)

instance monoidalCategoryStruct : MonoidalCategoryStruct ExtendedSpinSurface where
  tensorObj S T := S.disjointUnion T
  whiskerLeft S _ _ g := sumHom (𝟙 S) g
  whiskerRight f T := sumHom f (𝟙 T)
  tensorHom f g := sumHom f g
  tensorUnit := ExtendedSpinSurface.empty
  associator S T U := isoMk (SpinIso.sumAssoc S T U)
  leftUnitor S := isoMk (SpinIso.emptySum S)
  rightUnitor S := isoMk (SpinIso.sumEmpty S)

instance monoidalCategory : MonoidalCategory ExtendedSpinSurface :=
  .ofTensorHom
    (id_tensorHom_id := sumHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (sumHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f g h => by
      obtain ⟨M, rfl⟩ := homMk_surjective f
      obtain ⟨N, rfl⟩ := homMk_surjective g
      obtain ⟨P, rfl⟩ := homMk_surjective h
      show sumHom (sumHom (homMk M) (homMk N)) (homMk P) ≫ ofIso _ =
        ofIso _ ≫ sumHom (homMk M) (sumHom (homMk N) (homMk P))
      simp only [sumHom_homMk]
      rw [homMk_comp_ofIso, ofIso_comp_homMk]
      exact Quotient.sound (SpinLinkedBordism.sum_assoc_natural M N P))
    (leftUnitor_naturality := fun {S T} f => by
      show sumHom (𝟙 _) f ≫ ofIso (SpinIso.emptySum T) = ofIso (SpinIso.emptySum S) ≫ f
      simp only [SpinIso.emptySum, ← ofIso_comp_ofIso, ← Category.assoc]
      rw [sumHom_comm, Category.assoc, sumHom_sumEmpty, Category.assoc])
    (rightUnitor_naturality := sumHom_sumEmpty)
    (pentagon := fun W X Y Z => by
      show sumHom (ofIso _) (𝟙 Z) ≫ ofIso _ ≫ sumHom (𝟙 W) (ofIso _) = ofIso _ ≫ ofIso _
      simp only [sumHom_ofIso_id, sumHom_id_ofIso, ofIso_comp_ofIso]
      refine congrArg ofIso (SpinIso.ext ?_)
      rintro (((x | x) | x) | x) <;> rfl)
    (triangle := fun X Y => by
      show ofIso _ ≫ sumHom (𝟙 X) (ofIso _) = sumHom (ofIso _) (𝟙 Y)
      simp only [sumHom_ofIso_id, sumHom_id_ofIso, ofIso_comp_ofIso]
      refine congrArg ofIso (SpinIso.ext ?_)
      rintro ((x | x) | x)
      · rfl
      · exact isEmptyElim (α := ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier) x
      · rfl)

theorem homMk_tensor_homMk (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T') :
    homMk M ⊗ₘ homMk N = homMk (M.sum N) :=
  rfl

instance symmetricCategory : SymmetricCategory ExtendedSpinSurface where
  braiding S T := isoMk (SpinIso.sumComm S T)
  braiding_naturality_right S _ _ g := sumHom_comm (𝟙 S) g
  braiding_naturality_left f T := sumHom_comm f (𝟙 T)
  hexagon_forward X Y Z := by
    show ofIso _ ≫ ofIso _ ≫ ofIso _ = sumHom (ofIso _) (𝟙 Z) ≫ ofIso _ ≫ sumHom (𝟙 Y) (ofIso _)
    simp only [sumHom_ofIso_id, sumHom_id_ofIso, ofIso_comp_ofIso]
    refine congrArg ofIso (SpinIso.ext ?_)
    rintro ((x | x) | x) <;> rfl
  hexagon_reverse X Y Z := by
    show ofIso _ ≫ ofIso _ ≫ ofIso _ = sumHom (𝟙 X) (ofIso _) ≫ ofIso _ ≫ sumHom (ofIso _) (𝟙 Y)
    simp only [sumHom_ofIso_id, sumHom_id_ofIso, ofIso_comp_ofIso]
    refine congrArg ofIso (SpinIso.ext ?_)
    rintro (x | x | x) <;> rfl
  symmetry X Y := by
    show ofIso _ ≫ ofIso _ = 𝟙 (X.disjointUnion Y)
    rw [ofIso_comp_ofIso, ← ofIso_refl]
    refine congrArg ofIso (SpinIso.ext ?_)
    rintro (x | x) <;> rfl

end BordismB.ExtendedSpinSurface

end
