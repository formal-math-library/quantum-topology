import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.ReshetikhinTuraev.RightRigid
import Canon.Other.Proofs.Category.Center.Rigid

/-!
# The Drinfeld centre in the two parts of the library

`TensorCat.DrinfeldCenter C` and `Canon.DrinfeldCenter C` are the same category with the same
tensor product and braiding.  Their duals lie over those of `C`, so their Drinfeld morphisms
agree, and so do the twist of the induced pivotal structure and the twist of a ribbon structure
of the other part of the library whose pivotal isomorphisms lie over those of `C`.  The inherited linear
structures are equal.  Hence the Reshetikhin–Turaev invariants may be read in either.

## Main results

* `TensorCat.DrinfeldCenter.isInherited_other`
* `TensorCat.DrinfeldCenter.forget_map_drinfeldMorphism_eq_other`
* `TensorCat.DrinfeldCenter.pivotalTwist_eq_otherTwist`
* `TensorCat.DrinfeldCenter.isInvariant_iff_other`
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

namespace DrinfeldCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The additive and linear structures of the centre of the other part of the library are inherited. -/
theorem isInherited_other (k : Type w) [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] :
    @IsInherited k _ C _ _ _ _ (Canon.DrinfeldCenter.preadditive (C := C))
      (Canon.DrinfeldCenter.linear (C := C)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable [RigidCategory C]

/-- The Drinfeld morphism of the centre of the other part of the library, in `C`. -/
theorem other_drinfeldMorphism_f (X : Canon.DrinfeldCenter C) :
    (Canon.drinfeldMorphism X).f =
      (ρ_ X.1).inv ≫ X.1 ◁ (η_ (Xᘁ : Canon.DrinfeldCenter C) ((Xᘁ)ᘁ : Canon.DrinfeldCenter C)).f ≫
        (α_ X.1 (Xᘁ : Canon.DrinfeldCenter C).1 ((Xᘁ)ᘁ : Canon.DrinfeldCenter C).1).inv ≫
          (X.2.β (Xᘁ : Canon.DrinfeldCenter C).1).hom ▷ ((Xᘁ)ᘁ : Canon.DrinfeldCenter C).1 ≫
            (ε_ X (Xᘁ : Canon.DrinfeldCenter C)).f ▷ ((Xᘁ)ᘁ : Canon.DrinfeldCenter C).1 ≫
              (λ_ ((Xᘁ)ᘁ : Canon.DrinfeldCenter C).1).hom := by
  simp [Canon.drinfeldMorphism]

/-- The Drinfeld morphisms of the two centres lie over the same morphism. -/
theorem forget_map_drinfeldMorphism_eq_other (X : DrinfeldCenter C) :
    (forget C).map (drinfeldMorphism X) =
      (Canon.drinfeldMorphism (C := Canon.DrinfeldCenter C) X).f := by
  unfold drinfeldMorphism
  simp only [Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
    forget_map_associator_inv, forget_map_rightUnitor_inv, forget_map_leftUnitor_hom,
    forget_map_braiding_hom]
  exact (other_drinfeldMorphism_f (C := C) X).symm

variable [PivotalCategoryB C] [Canon.RibbonCategory (Canon.DrinfeldCenter C)]

/-- The twist of the induced pivotal structure of the centre is the twist of every ribbon
structure of the other part of the library whose pivotal isomorphisms lie over those of `C`. -/
theorem pivotalTwist_eq_otherTwist
    (hpiv : ∀ X : Canon.DrinfeldCenter C,
      (Canon.RibbonCategory.pivotalIso X).hom.f = (pivotalIso X.1).hom) :
    letI : PivotalCategoryB (DrinfeldCenter C) := inducedPivotal C
    pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality =
      otherTwist (Canon.DrinfeldCenter C) := by
  let _ : PivotalCategoryB (DrinfeldCenter C) := inducedPivotal C
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  have h : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app X ≫
      drinfeldMorphism X = (pivotalIso X).hom := by
    simp [pivotalTwist]
  have h' : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app X ≫
      drinfeldMorphism X =
      ((otherTwist (Canon.DrinfeldCenter C)).hom.app X : X ⟶ X) ≫ drinfeldMorphism X := by
    rw [h]
    refine hom_ext ((forget_map_pivotalIso_hom X).trans ?_)
    refine (hpiv X).symm.trans ?_
    refine Eq.trans ?_ ((forget C).map_comp (X := X) (Y := X)
      ((otherTwist (Canon.DrinfeldCenter C)).hom.app X) (drinfeldMorphism X)).symm
    rw [forget_map_drinfeldMorphism_eq_other]
    rfl
  exact (cancel_mono (drinfeldMorphism X)).1 h' 

open scoped Manifold

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] (o : Manifold.Orientation I M)

/-- The Reshetikhin–Turaev invariants of the centre, with any inherited linear structure and the
twist of the induced pivotal structure, are those of the centre of the other part of the library with the
twist of a ribbon structure whose pivotal isomorphisms lie over those of `C`. -/
theorem isInvariant_iff_other [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)]
    (h : IsInherited k C)
    (hpiv : ∀ X : Canon.DrinfeldCenter C,
      (Canon.RibbonCategory.pivotalIso X).hom.f = (pivotalIso X.1).hom) (D z : k) :
    letI : PivotalCategoryB (DrinfeldCenter C) := inducedPivotal C
    ReshetikhinTuraev.IsInvariant k
        (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) D M o z ↔
      ReshetikhinTuraev.IsInvariant k (C := Canon.DrinfeldCenter C)
        (otherTwist (Canon.DrinfeldCenter C)) D M o z := by
  rename_i P L
  obtain rfl : P = Canon.DrinfeldCenter.preadditive (C := C) :=
    h.preadditive_eq.trans (isInherited_other (C := C) k).preadditive_eq.symm
  obtain rfl : L = Canon.DrinfeldCenter.linear (C := C) := by
    have key : ∀ (P : Preadditive (DrinfeldCenter C)), P = instPreadditive →
        ∀ L L' : @Linear k _ (DrinfeldCenter C) _ P, @IsInherited k _ C _ _ _ _ P L →
          @IsInherited k _ C _ _ _ _ P L' → L = L' := by
      rintro _ rfl L L' hL hL'
      exact hL.linear_eq.trans hL'.linear_eq.symm
    exact key _ (isInherited_other (C := C) k).preadditive_eq _ _ h (isInherited_other (C := C) k)
  rw [pivotalTwist_eq_otherTwist hpiv]
  exact ReshetikhinTuraev.isInvariant_iff_of_rightRigid (C := Canon.DrinfeldCenter C) k o _ _ _ D z

end DrinfeldCenter

end TensorCat
