import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.Representable
import Canon.Lemmas.ComplementaryLemmas.HomotopySpaces
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp

/-!
# The functor from the derived category of abelian groups to spaces

The simplicial set of a complex of abelian groups is a Kan complex.  This gives the functor `Ω^∞`
from the derived category of abelian groups to the homotopy category of the infinity-category of
spaces.  The morphisms from a space `X` to `Ω^∞ M` are, naturally in `X` and `M`, the morphisms
from the chains of `X` to `M`.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.spaceKan`, `ComplementaryLemmas.EilenbergMacLane.spaceHom`: the space of
  a complex and the morphism of a morphism of the derived category.
* `ComplementaryLemmas.EilenbergMacLane.omegaInfinity`, `ComplementaryLemmas.EilenbergMacLane.omegaHom`: the
  functor `Ω^∞` on objects and morphisms, with `omegaHom_id` and `omegaHom_comp`.
* `ComplementaryLemmas.EilenbergMacLane.homEquiv`: the description of the morphisms to `Ω^∞ M`.
-/

universe w

open CategoryTheory Limits Simplicial HomotopicalAlgebra InfinityCat
open InfinityCat.SpacesProduct (edgeOfHom homotopyHom_edgeOfHom_comp homotopyHom_eq_id_of_edgeOfHom)
open DerivedGeometry (homotopyHom_edgeOfHom_eq_iff)

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

open SSet.modelCategoryQuillen in
/-- The simplicial set of a complex is a Kan complex. -/
instance kanComplex_space (I : CochainComplex AddCommGrpCat.{0} ℤ) :
    (space.obj I).KanComplex := by
  let A : SimplicialObject AddCommGrpCat.{0} :=
    (SSet.stdSimplex ⋙ chains).op ⋙ preadditiveYoneda.obj I
  let e : (A ⋙ forget AddCommGrpCat : SSet.{0}) ≅ space.obj I :=
    NatIso.ofComponents fun n => Equiv.toIso Equiv.ulift.symm
  have h : SSet.KanComplex (A ⋙ forget AddCommGrpCat : SSet.{0}) :=
    DerivedGeometry.kanComplex_simplicialAddCommGrp A
  have : Fibration e.inv := inferInstance
  exact isFibrant_of_fibration e.inv

/-- The space of a complex. -/
def spaceKan (I : CochainComplex AddCommGrpCat.{0} ℤ) : InfinityCat.Kan.{0} :=
  ⟨space.obj I, kanComplex_space I⟩

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

section Space

variable {I J K : CochainComplex AddCommGrpCat.{0} ℤ} {X Y : InfinityCat.Kan.{0}}

/-- Maps to the space of a complex have the same class exactly when their morphisms of the derived
category are equal. -/
theorem mapClass_eq_iff (f g : X.obj ⟶ space.obj I) :
    mapClass (Y := spaceKan I) f = mapClass (Y := spaceKan I) g ↔ toDerived f = toDerived g :=
  (homotopyHom_edgeOfHom_eq_iff _ _).trans (toDerived_eq_iff f g).symm

/-- The morphism between the spaces of two complexes of a morphism of the derived category. -/
def spaceHom (φ : DerivedCategory.Q.obj I ⟶ DerivedCategory.Q.obj J) :
    homotopyObj (CoherentNerve.vertexOf (spaceKan I)) ⟶
      homotopyObj (CoherentNerve.vertexOf (spaceKan J)) :=
  mapClass (X := spaceKan I) (Y := spaceKan J) (spaceMap φ)

/-- The morphism of a map of complexes is the class of its map of simplicial sets. -/
theorem spaceHom_Q_map (g : I ⟶ J) :
    spaceHom (DerivedCategory.Q.map g) =
      mapClass (X := spaceKan I) (Y := spaceKan J) (space.map g) := by
  refine (mapClass_eq_iff (X := spaceKan I) _ _).2 ?_
  have h := (toDerived_comp_spaceMap (𝟙 (space.obj I)) (DerivedCategory.Q.map g)).trans
    (toDerived_comp_space_map (𝟙 (space.obj I)) g).symm
  rwa [Category.id_comp, Category.id_comp] at h

/-- The morphism of an identity. -/
theorem spaceHom_id (I : CochainComplex AddCommGrpCat.{0} ℤ) :
    spaceHom (𝟙 (DerivedCategory.Q.obj I)) = 𝟙 _ := by
  refine Eq.trans ?_ (homotopyHom_eq_id_of_edgeOfHom (edgeOfHom (𝟙 (spaceKan I))) rfl)
  refine (mapClass_eq_iff (X := spaceKan I) _ _).2 ?_
  have h := toDerived_comp_spaceMap (𝟙 (space.obj I)) (𝟙 (DerivedCategory.Q.obj I))
  rwa [Category.id_comp, Category.comp_id] at h

/-- The morphism of a composite. -/
theorem spaceHom_comp (φ : DerivedCategory.Q.obj I ⟶ DerivedCategory.Q.obj J)
    (ψ : DerivedCategory.Q.obj J ⟶ DerivedCategory.Q.obj K) :
    spaceHom (φ ≫ ψ) = spaceHom φ ≫ spaceHom ψ := by
  refine Eq.trans ?_ (homotopyHom_edgeOfHom_comp _ _).symm
  refine (mapClass_eq_iff (X := spaceKan I) _ _).2 ?_
  have h := toDerived_comp_spaceMap (𝟙 (space.obj I)) (φ ≫ ψ)
  rw [← Category.assoc, ← toDerived_comp_spaceMap, ← toDerived_comp_spaceMap, Category.id_comp,
    Category.id_comp] at h
  exact h

end Space

/-! ### The functor -/

variable {M N P : DerivedCategory AddCommGrpCat.{0}}

/-- A complex that represents an object of the derived category. -/
def representative (M : DerivedCategory AddCommGrpCat.{0}) : CochainComplex AddCommGrpCat.{0} ℤ :=
  DerivedCategory.Q.objPreimage M

/-- The isomorphism of an object with its complex. -/
def representativeIso (M : DerivedCategory AddCommGrpCat.{0}) :
    DerivedCategory.Q.obj (representative M) ≅ M :=
  DerivedCategory.Q.objObjPreimageIso M

/-- The space `Ω^∞ M`. -/
def omegaInfinity (M : DerivedCategory AddCommGrpCat.{0}) : InfinityCat.Kan.{0} :=
  spaceKan (representative M)

/-- The morphism `Ω^∞ φ` of the homotopy category of spaces. -/
def omegaHom (φ : M ⟶ N) :
    homotopyObj (CoherentNerve.vertexOf (omegaInfinity M)) ⟶
      homotopyObj (CoherentNerve.vertexOf (omegaInfinity N)) :=
  spaceHom ((representativeIso M).hom ≫ φ ≫ (representativeIso N).inv)

/-- `Ω^∞` of an identity. -/
theorem omegaHom_id (M : DerivedCategory AddCommGrpCat.{0}) : omegaHom (𝟙 M) = 𝟙 _ := by
  rw [omegaHom, Category.id_comp, Iso.hom_inv_id, spaceHom_id]
  rfl

/-- `Ω^∞` of a composite. -/
theorem omegaHom_comp (φ : M ⟶ N) (ψ : N ⟶ P) :
    omegaHom (φ ≫ ψ) = omegaHom φ ≫ omegaHom ψ := by
  refine Eq.trans (congrArg spaceHom ?_) (spaceHom_comp _ _)
  simp

/-! ### The morphisms to `Ω^∞ M` -/

section HomEquiv

variable {X Y : InfinityCat.Kan.{0}}

/-- A map to the space of `M` of a morphism from the chains of `X` to `M`. -/
def toOmega (φ : DerivedCategory.Q.obj (chains.obj X.obj) ⟶ M) : X.obj ⟶ (omegaInfinity M).obj :=
  (toDerived_surjective (φ ≫ (representativeIso M).inv)).choose

/-- The morphism of the derived category of the map of a morphism. -/
theorem toDerived_toOmega (φ : DerivedCategory.Q.obj (chains.obj X.obj) ⟶ M) :
    toDerived (I := representative M) (toOmega φ) = φ ≫ (representativeIso M).inv :=
  (toDerived_surjective (φ ≫ (representativeIso M).inv)).choose_spec

/-- The morphisms from a space `X` to `Ω^∞ M` are the morphisms from the chains of `X` to `M`. -/
theorem bijective_toOmega :
    Function.Bijective
      fun φ : DerivedCategory.Q.obj (chains.obj X.obj) ⟶ M => mapClass (toOmega φ) := by
  refine ⟨fun φ ψ h => ?_, fun a => ?_⟩
  · have h' := (mapClass_eq_iff (I := representative M) _ _).1 h
    rwa [toDerived_toOmega, toDerived_toOmega, cancel_mono] at h'
  · obtain ⟨f, rfl⟩ := exists_mapClass_eq a
    refine ⟨toDerived (I := representative M) f ≫ (representativeIso M).hom,
      (mapClass_eq_iff (I := representative M) _ _).2 ((toDerived_toOmega _).trans ?_)⟩
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The morphisms from a space `X` to `Ω^∞ M` are the morphisms from the chains of `X` to `M`. -/
def homEquiv (X : InfinityCat.Kan.{0}) (M : DerivedCategory AddCommGrpCat.{0}) :
    (DerivedCategory.Q.obj (chains.obj X.obj) ⟶ M) ≃
      (homotopyObj (CoherentNerve.vertexOf X) ⟶
        homotopyObj (CoherentNerve.vertexOf (omegaInfinity M))) :=
  Equiv.ofBijective _ bijective_toOmega

/-- The description of the morphisms to `Ω^∞ M` is natural in the space. -/
theorem homEquiv_naturality_left (h : X.obj ⟶ Y.obj)
    (φ : DerivedCategory.Q.obj (chains.obj Y.obj) ⟶ M) :
    homEquiv X M (DerivedCategory.Q.map (chains.map h) ≫ φ) = mapClass h ≫ homEquiv Y M φ := by
  refine Eq.trans ?_ (homotopyHom_edgeOfHom_comp _ _).symm
  refine (mapClass_eq_iff (I := representative M) _ _).2 ((toDerived_toOmega _).trans ?_)
  refine Eq.trans ?_ (toDerived_comp (I := representative M) _ _).symm
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (toDerived_toOmega φ).symm)

/-- The description of the morphisms to `Ω^∞ M` is natural in the object `M`. -/
theorem homEquiv_naturality_right (φ : DerivedCategory.Q.obj (chains.obj X.obj) ⟶ M)
    (ψ : M ⟶ N) :
    homEquiv X N (φ ≫ ψ) = homEquiv X M φ ≫ omegaHom ψ := by
  refine Eq.trans ?_ (homotopyHom_edgeOfHom_comp _ _).symm
  refine (mapClass_eq_iff (I := representative N) _ _).2 ((toDerived_toOmega _).trans ?_)
  refine Eq.trans ?_ (toDerived_comp_spaceMap (I := representative M) _ _).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) (toDerived_toOmega φ).symm)
  simp

end HomEquiv

end ComplementaryLemmas.EilenbergMacLane
