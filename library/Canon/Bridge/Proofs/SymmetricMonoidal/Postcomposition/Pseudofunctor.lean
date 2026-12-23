/-
Transformations between evaluations followed by a homomorphism.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Postcomposition.Modification
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Evaluations followed by a homomorphism

Evaluation in a model in `M` followed by a homomorphism `W : M → N` is the restriction of `W`.
A transformation between evaluations is isomorphic to one in normal form, so followed by `W` it is
a transformation with the values of `W` as components, and likewise modifications. This is a
pseudofunctor from the bicategory of models in `M` to that of homomorphisms out of `P.Free` into
`N`.

## Main definitions

* `Canon.SymmetricMonoidalPresentation.Free.postTransformation`: a transformation followed by `W`.
* `Canon.SymmetricMonoidalPresentation.Free.postPseudofunctor`: the pseudofunctor.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

noncomputable section

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  Components SymmetricMonoidalTransformation

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C)

/-- The images of an invertible 2-morphism and of its inverse cancel. -/
theorem map₂_hom_inv_assoc {a b : B} {f g : a ⟶ b} (q : f ≅ g) {r : F.obj a ⟶ F.obj b}
    (x : F.map f ⟶ r) : F.map₂ q.hom ≫ F.map₂ q.inv ≫ x = x := by
  simp [← F.map₂_comp_assoc]

/-- The comparison at a composite is natural along invertible 2-morphisms. -/
theorem map₂_conj_mapComp {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {r : a ⟶ c} (i : f ≅ f')
    (j : g ≅ g') (q : f ≫ g ≅ r) :
    F.map₂ q.hom ≫ (F.map₂ (q.inv ≫ i.hom ▷ g ≫ f' ◁ j.hom) ≫ (F.mapComp f' g').hom) ≫
        F.map₂ i.inv ▷ F.map g' ≫ F.map f ◁ F.map₂ j.inv = (F.mapComp f g).hom := by
  simp [← whisker_exchange_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← F.map₂_comp,
    map₂_hom_inv_assoc]

end

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type u₁} [Bicategory.{w₁, v₁} M]
  [SymmetricMonoidalBicategory M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  [SymmetricMonoidalBicategory N]

/-- An invertible modification with given invertible components from one in one direction. -/
def isoOfApp {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]
    {H K : SymmetricMonoidalHomomorphism B C} {θ θ' : SymmetricMonoidalTransformation H K}
    (app : ∀ a, θ.app a ≅ θ'.app a) (m : SymmetricMonoidalModification θ θ')
    (hm : ∀ a, m.app a = (app a).hom) : θ ≅ θ' :=
  SymmetricMonoidalModification.isoMk app (fun f => by simpa only [hm] using m.naturality f)
    (fun a b => by simpa only [hm] using m.tensorCell_compatible a b)
    (by simpa only [hm] using m.unitCell_compatible)

section

variable {I J : P.Model M}
  (θ : SymmetricMonoidalTransformation (evalHomomorphism I) (evalHomomorphism J))

/-- The values of a transformation between evaluations at the generating objects. -/
abbrev normalApp (x : P.Obj) : I.obj x ⟶ J.obj x :=
  θ.app (⟨.of x⟩ : P.Free)

/-- The squares of a normal form at the generating 1-morphisms. -/
def normalSquares {x y : Word P.Obj} (f : P.Hom x y) :
    (evalComponents (normalApp θ)).SquareAt (ofHom f) :=
  (exists_evalComponents_iso θ).choose f

/-- The squares of a normal form commute with the generating 2-morphisms. -/
theorem isNaturalAtGenerators_normalSquares :
    (evalComponents (normalApp θ)).IsNaturalAtGenerators (fun f => normalSquares θ f) :=
  (exists_evalComponents_iso θ).choose_spec.choose

/-- The normal form of a transformation between evaluations. -/
abbrev normalForm : SymmetricMonoidalTransformation (evalHomomorphism I) (evalHomomorphism J) :=
  (evalComponents (normalApp θ)).transformation (fun f => normalSquares θ f)
    (isNaturalAtGenerators_normalSquares θ)

/-- A transformation between evaluations is isomorphic to its normal form. -/
def normalIso : θ ≅ normalForm θ :=
  (exists_evalComponents_iso θ).choose_spec.choose_spec.some

/-- The component of the isomorphism with the normal form. -/
@[simps]
def normalIsoApp (a : P.Free) : θ.app a ≅ (normalForm θ).app a where
  hom := (normalIso θ).hom.app a
  inv := (normalIso θ).inv.app a
  hom_inv_id := congrArg (fun m : SymmetricMonoidalModification _ _ => m.app a)
    (normalIso θ).hom_inv_id
  inv_hom_id := congrArg (fun m : SymmetricMonoidalModification _ _ => m.app a)
    (normalIso θ).inv_hom_id

variable (W : SymmetricMonoidalHomomorphism M N)

/-- A transformation between evaluations followed by `W`. -/
def postTransformation : SymmetricMonoidalTransformation (restrict I W) (restrict J W) :=
  (postNormal W (isNaturalAtGenerators_normalSquares θ)).copy (φ := fun a => W.map (θ.app a))
    fun a => W.toPseudofunctor.map₂Iso (normalIsoApp θ a).symm

/-- The components of a transformation followed by `W` are its images. -/
theorem postTransformation_app (a : P.Free) :
    (postTransformation θ W).app a = W.map (θ.app a) :=
  rfl

/-- A transformation followed by `W` is isomorphic to its normal form followed by `W`. -/
def postIso : postNormal W (isNaturalAtGenerators_normalSquares θ) ≅ postTransformation θ W :=
  copyIso _ _

end

variable (W : SymmetricMonoidalHomomorphism M N) {I J L : P.Model M}
  {θ θ' : SymmetricMonoidalTransformation (evalHomomorphism I) (evalHomomorphism J)}

/-- A modification followed by `W`. -/
def postModification (m : θ ⟶ θ') : postTransformation θ W ⟶ postTransformation θ' W :=
  (postIso θ W).inv ≫
    postNormalModification W ((normalIso θ).inv ≫ m ≫ (normalIso θ').hom) ≫ (postIso θ' W).hom

/-- The components of a modification followed by `W` are its images. -/
theorem postModification_app (m : θ ⟶ θ') (a : P.Free) :
    (postModification W m).app a = W.map₂ (m.app a) := by
  change W.map₂ ((normalIso θ).hom.app a) ≫
    W.map₂ ((normalIso θ).inv.app a ≫ m.app a ≫ (normalIso θ').hom.app a) ≫
      W.map₂ ((normalIso θ').inv.app a) = _
  rw [← W.map₂_comp, ← W.map₂_comp]
  exact congrArg W.map₂ (by
    erw [Category.assoc, (normalIsoApp θ a).hom_inv_id_assoc, Category.assoc,
      (normalIsoApp θ' a).hom_inv_id, Category.comp_id])

variable (I) in
/-- An identity followed by `W` is isomorphic to an identity. -/
def postId :
    postTransformation (SymmetricMonoidalTransformation.id (evalHomomorphism I)) W ≅
      SymmetricMonoidalTransformation.id (restrict I W) :=
  isoOfApp (fun a => W.mapId (I.evalObj a.word))
    ((postIso _ W).inv ≫ postNormalToId W (normalIso _).inv) fun a => by
      exact map₂_hom_inv_assoc W.toPseudofunctor
        (normalIsoApp (SymmetricMonoidalTransformation.id (evalHomomorphism I)) a)
        (W.mapId (I.evalObj a.word)).hom

variable (θ) (η : SymmetricMonoidalTransformation (evalHomomorphism J) (evalHomomorphism L))

/-- The comparison of the normal form of a composite with the composite of normal forms. -/
abbrev normalCompModification :
    normalForm (θ.comp η) ⟶ (normalForm θ).comp (normalForm η) :=
  (normalIso _).inv ≫
    (SymmetricMonoidalModification.whiskerRight (normalIso θ).hom η :
      θ.comp η ⟶ (normalForm θ).comp η) ≫
    (SymmetricMonoidalModification.whiskerLeft (normalForm θ) (normalIso η).hom :
      (normalForm θ).comp η ⟶ (normalForm θ).comp (normalForm η))

/-- A composite followed by `W` is isomorphic to the composite. -/
def postComp :
    postTransformation (θ.comp η) W ≅ (postTransformation θ W).comp (postTransformation η W) :=
  isoOfApp (fun a => W.mapComp (θ.app a) (η.app a))
    ((postIso _ W).inv ≫ postNormalToComp W (normalCompModification θ η) ≫
      (SymmetricMonoidalModification.whiskerRight (postIso θ W).hom _ :
        (postNormal W _).comp (postNormal W _) ⟶ (postTransformation θ W).comp (postNormal W _)) ≫
      (SymmetricMonoidalModification.whiskerLeft (postTransformation θ W) (postIso η W).hom :
        (postTransformation θ W).comp (postNormal W _) ⟶ _)) fun a => by
      exact map₂_conj_mapComp W.toPseudofunctor (normalIsoApp θ a) (normalIsoApp η a)
        (normalIsoApp (θ.comp η) a)

variable {θ η}

variable (P) in
/-- The bicategory of models in `M`: transformations and modifications between evaluations. -/
abbrev Models (M : Type u₁) [Bicategory.{w₁, v₁} M] [SymmetricMonoidalBicategory M] :=
  InducedBicategory (SymmetricMonoidalHomomorphism P.Free M)
    (fun I : P.Model M => evalHomomorphism I)

variable (P) in
/-- Evaluations followed by `W`, as a pseudofunctor. -/
def postPseudofunctor : Models P M ⥤ᵖ SymmetricMonoidalHomomorphism P.Free N where
  obj I := restrict I W
  map f := postTransformation f.hom W
  map₂ m := postModification W m.hom
  map₂_id f := SymmetricMonoidalModification.ext (funext fun a =>
    (postModification_app W (𝟙 f.hom) a).trans (W.map₂_id _))
  map₂_comp m n := SymmetricMonoidalModification.ext (funext fun a => by
    refine (postModification_app W _ a).trans ((W.map₂_comp _ _).trans ?_)
    exact (congrArg₂ (· ≫ ·) (postModification_app W m.hom a)
      (postModification_app W n.hom a)).symm)
  mapId I := postId W I
  mapComp f g := postComp W f.hom g.hom
  map₂_whisker_left f _ _ m := SymmetricMonoidalModification.ext (funext fun a => by
    refine (postModification_app W _ a).trans ((W.map₂_whisker_left _ _).trans ?_)
    exact (congrArg (fun x => _ ≫ (_ ◁ x) ≫ _) (postModification_app W m.hom a)).symm)
  map₂_whisker_right m g := SymmetricMonoidalModification.ext (funext fun a => by
    refine (postModification_app W _ a).trans ((W.map₂_whisker_right _ _).trans ?_)
    exact (congrArg (fun x => _ ≫ (x ▷ _) ≫ _) (postModification_app W m.hom a)).symm)
  map₂_associator f g h := SymmetricMonoidalModification.ext (funext fun a =>
    (postModification_app W _ a).trans (W.map₂_associator _ _ _))
  map₂_left_unitor f := SymmetricMonoidalModification.ext (funext fun a =>
    (postModification_app W _ a).trans (W.map₂_left_unitor _))
  map₂_right_unitor f := SymmetricMonoidalModification.ext (funext fun a =>
    (postModification_app W _ a).trans (W.map₂_right_unitor _))

end Canon.SymmetricMonoidalPresentation.Free
