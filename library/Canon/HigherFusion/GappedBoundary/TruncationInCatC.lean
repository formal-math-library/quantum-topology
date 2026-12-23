/-
The truncation of a theory in a 3-category of fusion categories as a theory in Cat_C.
-/
import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.InvertibleTheories
import Canon.HigherCat.SymmMonoidalFunctor
import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.HigherFusion.GappedBoundary.Scalars
import Canon.HigherFusion.GappedBoundary.Truncation
import Canon.Lemmas.HigherCat.LiftedLoops
import Canon.Lemmas.HigherCat.LoopingBaseChange

/-!
# The Reshetikhin–Turaev theory associated to a Turaev–Viro theory

The endomorphisms of the unit of `Fus` are the finite semisimple categories, a full
sub-2-category of `Cat_ℂ`. So the restriction of a theory with values in `Fus` to the bordisms of
dimensions one to three is a Reshetikhin–Turaev theory.

## Main definitions

* `HigherFusion.liftedTheory T`: a small theory, one universe up.
* `Supplements.fsCat P`: the 2-category `FSCat` of finite semisimple categories inside a presented
  `Cat_ℂ`.
* `HigherFusion.IsLinearLoopMap T P f`: a functor from the endomorphisms of the unit of `Fus` to a
  presented `Cat_ℂ` is ℂ-linear.
* `HigherFusion.FullyFaithfulLoopMap T`: the identification of the endomorphisms of the unit of
  `Fus` with `FSCat`.
* `HigherFusion.truncationIn T J`: the truncation of a theory `T` with values in `Fus`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CobordismLurie HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

/-- The arguments of the maps of a coherent family out of a small `Γ`-object `F`, lowered from the
next universe: a simplex of `F`, a cell of the walking point and two simplices of standard
simplices. -/
def lowerArgs {n : ℕ} {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {l : Fin n → SimplexCategory}
    {a b : SimplexCategory} {q : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj (liftGamma.{1} F) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{1} n).obj l)).obj d ⊗
          SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b : SSet.{1}).obj q) :
    ((Functor.uncurry.obj F ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj l)).obj d ⊗
        SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b : SSet.{0}).obj q :=
  ((ULift.down.{1, 0} z.1.1, ULift.up (ULift.down z.1.2)),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2.1),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2.2))

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- A small fully extended framed theory `T`, one universe up: the same functor from the lifted
framed bordisms to the lifted target, whose value at each bordism, and at each homotopy that makes
the functor coherent, is the value of `T`. Its values are those of `T`
(`FurtherProofs.TVRT.π₀_mk_strictify_liftedTheory`). Every theory on the lifted bordisms with
values in the lifted target is the lift of exactly one `T` (`HigherFusion.bijective_liftedTheory`).

See more: freed-teleman-gapped-boundary-3d p.6
Convention: stated for every target, the source's case being Fus; the bordisms are the uncompleted Calaque–Scheimbauer spaces; the lift is needed because the categories that label the cells of Cat_ℂ live one universe above the cells of a small 3-category. -/
def liftedTheory (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj) :
    (symmMonoidalFun framedBordThree.{1} (liftGamma.{1} A)).Obj :=
  ⟨fun m σ =>
    { app := fun q => ↾fun z => ULift.up.{1} ((T.1 m σ).app q (lowerArgs z))
      naturality := fun _ _ f => by
        ext z
        exact congrArg ULift.up (NatTrans.naturality_apply (T.1 m σ) f (lowerArgs z)) },
    fun k m θ σ => by
      ext q z
      exact congrArg ULift.up
        (ConcreteCategory.congr_hom (congr_app (T.2 k m θ σ) q) (lowerArgs z))⟩

/-- The truncation at the empty manifold of a small theory, one universe up. -/
abbrev liftedTruncation (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj) :
    (symmMonoidalFun framedBordLoop.{1} (truncationTarget emptyBordBase (liftedTheory T))).Obj :=
  truncation emptyBordBase (liftedTheory T)

end HigherFusion

namespace FurtherNotions

open HigherFusion

/-- The truncation of a theory `T`, one universe up, followed by a functor `f` out of the
endomorphisms of the unit of its target. -/
def truncationAlong {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj)
    {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (f : truncationTarget emptyBordBase (liftedTheory T) ⟶ K) :
    (symmMonoidalFun framedBordLoop.{1} K).Obj :=
  (symmMonoidalFun.postcomp framedBordLoop.{1} f).app (op ⦋0⦌) (liftedTruncation T)

end FurtherNotions

namespace Supplements

open HigherFusion TensorCat

/-- For a labelling of objects by the objects of `Cat_ℂ`, the finite semisimple ones: the objects
equivalent to the label of a finite semisimple abelian category. -/
def fsCatObjects {X : NUpleSimplicialSpace.{1} 2} (obj : CatCObj → X.Obj) : Set X.Obj :=
  {x | ∃ A : CatCObj, IsFiniteAbelian ℂ A ∧ IsSemisimple A ∧ IsEquivalentObj X (obj A) x}

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- The 2-category `FSCat`: the full sub-2-category of a presented `Cat_ℂ` whose objects are the
finite semisimple abelian categories. It has all 1-morphisms and 2-morphisms between its objects,
and a category is one of these, up to equivalence, exactly when it is finite semisimple abelian
(`Supplements.fsCat_full_and_exists_obj_iff`). A functor to `Cat_ℂ` factors through it, in one way
only, exactly when its values are such categories (`Supplements.existsUnique_comp_fsCatι_iff`).
All right exact linear functors between these and all natural transformations are kept.

Convention: an object belongs to `FSCat` when it is equivalent in `Cat_ℂ` to such a category.

See more: freed-teleman-gapped-boundary-3d p.5 -/
def fsCat : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2 :=
  subGamma K (fsCatObjects P.obj) Set.univ

/-- The inclusion of `FSCat` in `Cat_ℂ`. It is full
(`Supplements.isDwyerKanEquivalence_homSpaceMap_fsCatι`), and a functor to `Cat_ℂ` factors through
it, in one way only, exactly when its values are finite semisimple abelian categories
(`Supplements.existsUnique_comp_fsCatι_iff`).

See more: freed-teleman-gapped-boundary-3d p.5 -/
def fsCat.ι : fsCat P ⟶ K :=
  subGamma.ι K _ _

/-- The strict symmetric monoidal functors from `M` to `K` that are equivalences of 2-categories. -/
abbrev StrictEquivalence (M K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) : Type 1 :=
  {f : M ⟶ K // IsDwyerKanEquivalence (f.app (1 : ℕ))}

end Supplements

namespace HigherFusion

open Supplements FurtherNotions

section Numbers

section Ends

universe u

variable {W Y Y' : NUpleSimplicialSpace.{u} 2}

/-- The endomorphisms of the identity of an object `y`. -/
abbrev endId (Y : NUpleSimplicialSpace.{u} 2) (y : Y.Obj) : NUpleSimplicialSpace.{u} 0 :=
  (Y.homSpace y y).homSpace (Y.idHom y) (Y.idHom y)

/-- The map of the endomorphisms of identities. -/
abbrev endIdMap (f : Y ⟶ Y') {y : Y.Obj} {y' : Y'.Obj} (h : objMap f y = y') :
    endId Y y ⟶ endId Y' y' :=
  homSpaceMapOfEq (homSpaceMapOfEq f h h) (objMap_homSpaceMapOfEq_idHom f h)
    (objMap_homSpaceMapOfEq_idHom f h)

/-- The map of the endomorphisms of identities out of a small space. -/
abbrev endIdOfLift {Y : NUpleSimplicialSpace.{0} 2} (φ : Y ⋙ SSet.uliftFunctor.{u} ⟶ Y') {y : Y.Obj}
    {y' : Y'.Obj} (h : objMap φ (ULift.up y) = y') :
    endId Y y ⋙ SSet.uliftFunctor.{u} ⟶ endId Y' y' :=
  homSpaceOfLift (homSpaceOfLift φ h h) (objMap_homSpaceOfLift_idHom φ h)
    (objMap_homSpaceOfLift_idHom φ h)

/-- Endomorphisms `ℓ` and `ℓ'` of identities correspond under the span of `p` and `q`: an
endomorphism of the identity of `w` goes to both, up to a path. -/
def Corresponds (p : W ⟶ Y) (q : W ⟶ Y') {w : W.Obj} {y : Y.Obj} {y' : Y'.Obj} (hp : objMap p w = y)
    (hq : objMap q w = y') (ℓ : (endId Y y).Obj) (ℓ' : (endId Y' y').Obj) : Prop :=
  ∃ L : (endId W w).Obj, IsEquivalentObj _ (objMap (endIdMap p hp) L) ℓ ∧
    IsEquivalentObj _ (objMap (endIdMap q hq) L) ℓ'

/-- The 3-endomorphism `ℓ` of a small space, carried over by `η` and moved along the path `γ`, is
`ℓ'`. -/
def MovesTo {X : NUpleSimplicialSpace.{0} 3} {D : NUpleSimplicialSpace.{u} 3}
    (η : X ⋙ SSet.uliftFunctor.{u} ⟶ D) {v : X.Obj} {e : D.Obj} {γ : (pathUple D).Obj}
    (h₀ : objMap (pathUple.ev D 0) γ = objMap η (ULift.up v)) (h₁ : objMap (pathUple.ev D 1) γ = e)
    (ℓ : (endId (X.homSpace v v) (X.idHom v)).Obj) (ℓ' : (endId (D.homSpace e e) (D.idHom e)).Obj) :
    Prop :=
  Corresponds (homSpaceMapOfEq (pathUple.ev D 0) h₀ h₀) (homSpaceMapOfEq (pathUple.ev D 1) h₁ h₁)
    (objMap_homSpaceMapOfEq_idHom _ h₀) (objMap_homSpaceMapOfEq_idHom _ h₁)
    (objMap (endIdOfLift (homSpaceOfLift η rfl rfl) (objMap_homSpaceOfLift_idHom η rfl))
      (ULift.up ℓ)) ℓ'

end Ends

/-- The endomorphism of a 1-morphism `F` of `Cat_ℂ` that multiplies every value of `F` by the number
`z`. -/
def scalarTwo {A B : CatCObj} (z : ℂ) (F : A ⟶ B) : F ⟶ F where
  app X := z • 𝟙 (F.functor.obj X)
  naturality _ _ _ := by simp

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}

/-- An endomorphism `ℓ` of the identity of an object `x` of a presented `Cat_ℂ` is the number `z`:
along some path from `x` to the label of a category `A` it becomes the label of `z` times the
identity of the identity functor of `A`. At a unit object the endomorphisms of the identity up to
equivalence, with their composition, are the complex numbers, and this says which number one is
(`HigherFusion.CatCPresentation.exists_mulEquiv_isNumber`).

Convention: the path, and the isomorphism of the identity of the label with the label of the identity functor, are any.

See more: freed-teleman-gapped-boundary-3d p.4 -/
def CatCPresentation.IsNumber (P : CatCPresentation K) (z : ℂ) {x : (K.obj (1 : ℕ)).Obj}
    (ℓ : (endId (K.obj (1 : ℕ)) x).Obj) : Prop :=
  ∃ (A : CatCObj) (γ : (pathUple (K.obj (1 : ℕ))).Obj) (h₀ : objMap (pathUple.ev _ 0) γ = x)
    (h₁ : objMap (pathUple.ev _ 1) γ = P.obj A) (ℓ' : (endId (K.obj (1 : ℕ)) (P.obj A)).Obj),
    Corresponds (pathUple.ev _ 0) (pathUple.ev _ 1) h₀ h₁ ℓ ℓ' ∧
      ∃ i : hoCat.mk ((K.obj (1 : ℕ)).idHom (P.obj A)) ≅ hoCat.mk (P.one (𝟙 A)),
        hoCat.homMk ℓ' ≫ i.hom = i.hom ≫ hoCat.homMk (P.two (scalarTwo z (𝟙 A)))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- An endomorphism `ℓ` of the identity of the identity of an object of the model of `Fus` is the
number `z`: in the fully dualizable part, where 3-morphisms are multiplied by numbers, it is `z`
times the identity. At the unit of `Fus` these endomorphisms up to equivalence, with their
composition, are the complex numbers, and this says which number one is
(`HigherFusion.FusEmbedding.exists_mulEquiv_isNumber`).

See more: freed-teleman-gapped-boundary-3d p.5 -/
def FusEmbedding.IsNumber (E : FusEmbedding C) (z : ℂ) {x : (E.model.obj (1 : ℕ)).Obj}
    (ℓ : (endId ((E.model.obj (1 : ℕ)).homSpace x x) ((E.model.obj (1 : ℕ)).idHom x)).Obj) : Prop :=
  E.IsScalar z (hoCat.homMk (objMap (endIdMap (homSpaceMap (E.incl.app (1 : ℕ)) x x)
    (objMap_homSpaceMap_idHom (E.incl.app (1 : ℕ)) x)) ℓ))

/-- A functor `f` from the endomorphisms of the unit `e` of `D` to a presented `Cat_ℂ` is ℂ-linear,
for a map `η` from the model of `Fus`, one universe up, to `D`: an endomorphism of the identity of
the identity of the unit `b` of `Fus` that is the number `z`, carried over by `η` and moved along a
path from `b` to `e`, goes to the number `z` of `Cat_ℂ`. If `η` is an equivalence to a complete
symmetric monoidal `D`, a fully faithful `f` is ℂ-linear once `Cat_ℂ` is labelled anew by an
automorphism of the field `ℂ` (`FurtherProofs.TVRT.exists_isLinearAlong_relabel`).

Convention: linearity is asked at the unit, where the endomorphisms of the identity of the identity are the complex numbers.

See more: freed-teleman-gapped-boundary-3d p.5 -/
def IsLinearAlong {E : FusEmbedding C} {D : SegalGamma ⥤ NUpleSimplicialSpace.{1} (2 + 1)}
    {e : (D.obj (0 : ℕ)).Obj} (η : E.model.obj (1 : ℕ) ⋙ SSet.uliftFunctor.{1} ⟶ D.obj (1 : ℕ))
    (b : (E.model.obj (0 : ℕ)).Obj) (P : CatCPresentation K) (f : loopGamma 1 D e ⟶ K) : Prop :=
  ∃ (γ : (pathUple (D.obj (1 : ℕ))).Obj)
    (h₀ : objMap (pathUple.ev _ 0) γ = objMap η (ULift.up (gammaBase E.model b (1 : ℕ))))
    (h₁ : objMap (pathUple.ev _ 1) γ = gammaBase D e (1 : ℕ)),
    ∀ (z : ℂ) (ℓ : (endId ((E.model.obj (1 : ℕ)).homSpace _ _) ((E.model.obj (1 : ℕ)).idHom _)).Obj)
      (ℓ' : (endId ((D.obj (1 : ℕ)).homSpace _ _) ((D.obj (1 : ℕ)).idHom _)).Obj),
      E.IsNumber z ℓ → MovesTo η h₀ h₁ ℓ ℓ' →
        P.IsNumber z (objMap (endIdMap (Y := (D.obj (1 : ℕ)).homSpace _ _) (f.app (1 : ℕ)) rfl) ℓ')

/-- The object that a theory assigns to the empty manifold: a unit. -/
def emptyValue {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj) : (A.obj (0 : ℕ)).Obj :=
  (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin 3 → SimplexCategory)ᵒᵖ)
    (F := Functor.uncurry.obj (HigherBord.PBordFrGamma 3 3)) (G := Functor.uncurry.obj A)
    (((0 : ℕ), op (zeroIndex 3)) : SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ)
      (ULift.down emptyBordBase.{0})).app (op ⦋0⦌) T

/-- A functor `f` from the endomorphisms of the unit of `Fus` to a presented `Cat_ℂ` is ℂ-linear: it
carries each complex number, as an endomorphism of the identity of the identity of the unit, to the
same number. -/
def IsLinearLoopMap {E : FusEmbedding C}
    (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj) (P : CatCPresentation K)
    (f : truncationTarget emptyBordBase (liftedTheory T) ⟶ K) : Prop :=
  IsLinearAlong (D := symmMonoidalFun.resolution (liftGamma.{1} E.model))
    ((symmMonoidalFun.resolutionUnit (liftGamma.{1} E.model)).app (1 : ℕ)) (emptyValue T) P f

end Numbers

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}

/-- The identification `ΩFus = FSCat` of the endomorphisms of the tensor unit of `Fus` with the
finite semisimple abelian categories: a model of `Cat_ℂ`, and a ℂ-linear symmetric monoidal
equivalence from these endomorphisms to the full sub-2-category `FSCat` of it. An endomorphism `x`
goes to the category of the 1-morphisms from the unit to `x`:
`HigherFusion.FullyFaithfulLoopMap.isEquivalentObj_obj_iff`. Every theory `T` has such an
identification (`Supplements.nonempty_fullyFaithfulLoopMap`).

The endomorphisms are also those of the unit of the fully dualizable part of `C`, of which `Fus` is
a full sub-3-category. Linear means that a complex number, as an endomorphism of the identity of the
identity of the unit, goes to the same number; so the complex conjugate of an identification is not
one. Two identifications take an endomorphism of the unit to linearly equivalent categories
(`HigherFusion.FullyFaithfulLoopMap.exists_linear_equivalence`), so that the truncation of `T`
assigns to a closed 1-manifold the same category for all of them, up to linear equivalence.

Convention: equality is read as equivalence, by a strict functor; ΩFus is the loops of a resolution of the model of Fus, one universe up, at the unit T(∅), and nothing else of T enters; Cat_ℂ is presented as part of the data.

See more: freed-teleman-gapped-boundary-3d p.5
See more: freed-teleman-gapped-boundary-3d p.8 -/
structure FullyFaithfulLoopMap
    (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj) where
  /-- The 2-category that contains the endomorphisms of the unit. -/
  target : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2
  /-- It is `Cat_ℂ`. -/
  catC : CatCPresentation target
  /-- The ℂ-linear equivalence of the endomorphisms of the unit with the finite semisimple
  categories. -/
  linearEquiv : {f : StrictEquivalence (truncationTarget emptyBordBase (liftedTheory T))
    (fsCat catC) // IsLinearLoopMap T catC (f.1 ≫ fsCat.ι catC)}

namespace FullyFaithfulLoopMap

variable {T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj}
  (J : FullyFaithfulLoopMap T)

/-- The equivalence of the endomorphisms of the unit of `Fus` with `FSCat`. -/
abbrev toFSCat :
    StrictEquivalence (truncationTarget emptyBordBase (liftedTheory T)) (fsCat J.catC) :=
  J.linearEquiv.1

/-- The inclusion of the endomorphisms of the unit of `Fus` in `Cat_ℂ`. -/
abbrev toCatC : truncationTarget emptyBordBase (liftedTheory T) ⟶ J.target :=
  J.toFSCat.1 ≫ fsCat.ι J.catC

end FullyFaithfulLoopMap

/-- The Reshetikhin–Turaev theory associated to a theory `T` with values in `Fus`: the truncation of
`T` to the bordisms of dimensions one to three. At each of these it has the value of `T`
(`HigherFusion.exists_evalAt_truncationIn`). The values are endomorphisms of the unit of `Fus`,
which are finite semisimple categories by `J`, and so lie in `Cat_ℂ`; another `J` changes the theory
by an equivalence (`HigherFusion.exists_span_truncationIn`). At the bounding circle the theory has
the Drinfeld centre of the value of `T` at the point
(`FurtherNotions.isPointedCircleValue_truncationIn`).

Convention: `J`, the source's identification of ΩFus with FSCat in Cat_ℂ, is an argument; another one changes the theory by an equivalence of the two models of FSCat. `T` is lifted by one universe and made strict first.

See more: freed-teleman-gapped-boundary-3d p.6 -/
def truncationIn (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj)
    (J : FullyFaithfulLoopMap T) : SymmMonoidalFunctor framedBordLoop.{1} J.target :=
  truncationAlong T J.toCatC

end HigherFusion

end
