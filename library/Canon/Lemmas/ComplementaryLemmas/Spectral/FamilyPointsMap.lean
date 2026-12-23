import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.ExtensionOfScalars

/-!
# Extension of scalars along identities and composites

Maps `F(M) → F'(M)` of algebras over a map of ring spaces give maps on points. These respect
identities and composites.

## Main results

* `ComplementaryLemmas.isIso_familyPointsMap_id`, `ComplementaryLemmas.isIso_familyPointsMap_comp`: a family is
  its own extension of scalars along the identity, and extension of scalars along two maps is the
  one along their composite.
-/

universe u

open CategoryTheory EInfinityRingSpace Opposite
open CommAlgCat (restrictScalars restrictScalarsCompIso)

noncomputable section

namespace ComplementaryLemmas

open Spectral (pi0Hom equiv_pi0Hom)

variable {P : Operad.EInfinityPair.{u}} {A B C : EInfinityRingSpace P} {A₀ : A.Pi0Ring}
  {B₀ : B.Pi0Ring} {C₀ : C.Pi0Ring}

theorem componentsMap_id (x : ZerothHomotopy A.carrier) : componentsMap (𝟙 A) x = x := by
  induction x
  rfl

theorem componentsMap_comp (f : A ⟶ B) (g : B ⟶ C) (x : ZerothHomotopy A.carrier) :
    componentsMap (f ≫ g) x = componentsMap g (componentsMap f x) := by
  induction x
  rfl

theorem Spectral.pi0Hom_id (x : A₀.ring) : pi0Hom (𝟙 A) A₀ A₀ x = x :=
  A₀.equiv.injective ((equiv_pi0Hom _ _ _ _).trans (componentsMap_id _))

theorem Spectral.pi0Hom_comp (f : A ⟶ B) (g : B ⟶ C) (x : A₀.ring) :
    pi0Hom (f ≫ g) A₀ C₀ x = pi0Hom g B₀ C₀ (pi0Hom f A₀ B₀ x) := by
  refine C₀.equiv.injective ((equiv_pi0Hom _ _ _ _).trans ((componentsMap_comp f g _).trans ?_))
  rw [equiv_pi0Hom, equiv_pi0Hom]
  rfl

variable {p : ℕ} [Fact p.Prime] {F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under A}
  {F' : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under B}
  {F'' : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under C}

/-- A `π₀A`-algebra is the same after restriction of scalars along the identity of `A`. -/
def restrictPi0HomId (Y : CommAlgCat.{u} A₀.ring) :
    Y ≅ (restrictScalars (pi0Hom (𝟙 A) A₀ A₀)).obj Y :=
  CommAlgCat.restrictScalarsIdIso.app Y ≪≫ CommAlgCat.restrictScalarsIdIso.app _ ≪≫
    (restrictScalarsCompIso (RingHom.id _) (RingHom.id _) _ fun x =>
      (Spectral.pi0Hom_id x).symm).app Y

theorem restrictPi0HomId_apply (Y : CommAlgCat.{u} A₀.ring) (y : Y) :
    (restrictPi0HomId Y).hom.hom y = y := rfl

theorem familyPointsMap_id_app (Y : CommAlgCat.{u} A₀.ring) :
    (familyPointsMap (𝟙 A) A₀ A₀ (𝟙 F)).app Y =
      ((familyPoints A₀ p).obj (op F)).map (restrictPi0HomId Y).hom := by
  ext M x
  refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
  exact congrArg x.hom (componentsMap_id z)

/-- A `π₀C`-algebra gives the same `π₀A`-algebra in one step and in two. -/
abbrev restrictPi0HomComp (f : A ⟶ B) (g : B ⟶ C) (Y : CommAlgCat.{u} C₀.ring) :
    (restrictScalars (pi0Hom f A₀ B₀)).obj ((restrictScalars (pi0Hom g B₀ C₀)).obj Y) ≅
      (restrictScalars (pi0Hom (f ≫ g) A₀ C₀)).obj Y :=
  (restrictScalarsCompIso _ _ _ fun x => (Spectral.pi0Hom_comp f g x).symm).app Y

theorem familyPointsMap_comp_app (f : A ⟶ B) (g : B ⟶ C) (η : F ⟶ F' ⋙ Under.map f)
    (ξ : F' ⟶ F'' ⋙ Under.map g) (Y : CommAlgCat.{u} C₀.ring) :
    (familyPointsMap (F' := F'') (f ≫ g) A₀ C₀ (η ≫ Functor.whiskerRight ξ (Under.map f))).app Y =
      (familyPointsMap g B₀ C₀ ξ).app Y ≫
        (familyPointsMap f A₀ B₀ η).app ((restrictScalars (pi0Hom g B₀ C₀)).obj Y) ≫
          ((familyPoints A₀ p).obj (op F)).map (restrictPi0HomComp f g Y).hom := by
  ext M x
  refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
  exact congrArg x.hom (componentsMap_comp _ _ z)

theorem isIso_familyPointsMap_id : IsIso (familyPointsMap (𝟙 A) A₀ A₀ (𝟙 F)) := by
  have h : ∀ Y, IsIso ((familyPointsMap (𝟙 A) A₀ A₀ (𝟙 F)).app Y) := fun Y => by
    rw [familyPointsMap_id_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

theorem isIso_familyPointsMap_comp (f : A ⟶ B) (g : B ⟶ C) (η : F ⟶ F' ⋙ Under.map f)
    (ξ : F' ⟶ F'' ⋙ Under.map g) (hη : IsIso (familyPointsMap f A₀ B₀ η))
    (hξ : IsIso (familyPointsMap g B₀ C₀ ξ)) : IsIso (familyPointsMap (F' := F'') (f ≫ g) A₀ C₀
      (η ≫ Functor.whiskerRight ξ (Under.map f))) := by
  have h : ∀ Y, IsIso ((familyPointsMap (F' := F'') (f ≫ g) A₀ C₀
      (η ≫ Functor.whiskerRight ξ (Under.map f))).app Y) := fun Y => by
    rw [familyPointsMap_comp_app (B₀ := B₀)]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end ComplementaryLemmas
