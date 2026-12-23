import Canon.AlgebraicGeometry.Morphisms.FunctorOfPoints
import Canon.AlgebraicGeometry.Stack.Representable
import Canon.Lemmas.Manifold.InclusionSite
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# The stack of points of a scheme

A scheme `A` over `S` gives a stack over `S` whose objects over `T` are the maps from `T` to `A`
over `S`, with no morphisms besides the identities. Maps of these stacks are maps of schemes.

## Main definitions

* `ComplementaryLemmas.Galois.pointsStack`: the stack of points.
* `ComplementaryLemmas.Galois.pointsMap`: the map of stacks that belongs to a map of schemes.

## Main results

* `ComplementaryLemmas.Galois.isStack_pointsStack`: it is a stack for the fpqc topology.
* `ComplementaryLemmas.Galois.pointHom_app`: every map of stacks of points is the composition with a map of
  schemes.
* `ComplementaryLemmas.Galois.trans_hom_eq`, `ComplementaryLemmas.Galois.transIso`: two maps of stacks of points
  are isomorphic, in one way, exactly when their maps of schemes are equal.
* `ComplementaryLemmas.Galois.isRepresentableWith_pointsMap`: the map of stacks is representable.
-/

universe u

noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.Galois

variable {S : Scheme.{u}} {A B : Over S}

/-- The stack of points of a scheme `A` over `S`: its objects over `T` are the maps from `T` to `A`
over `S`, and its only morphisms are the identities. -/
def pointsStack (A : Over S) : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  (yoneda.obj A ⋙ typeToCat.{u}).toPseudofunctor'

/-- The stack of points is a stack for the fpqc topology. -/
theorem isStack_pointsStack (A : Over S) :
    (pointsStack A).IsStack (Scheme.fpqcTopology.over S) :=
  Pseudofunctor.isStack_typeToCat_of_isSheaf
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- The point of the stack that belongs to a map. -/
def point {T : LocallyDiscrete (Over S)ᵒᵖ} (x : T.as.unop ⟶ A) : (pointsStack A).obj T := ⟨x⟩

/-- The map that belongs to a point of the stack. -/
def pointHom {T : LocallyDiscrete (Over S)ᵒᵖ} (x : (pointsStack A).obj T) : T.as.unop ⟶ A :=
  Discrete.as (α := T.as.unop ⟶ A) x

/-- Between two points of the stack there is at most one morphism. -/
theorem point_hom_eq {T : LocallyDiscrete (Over S)ᵒᵖ} {x y : (pointsStack A).obj T} (f g : x ⟶ y) :
    f = g := by
  rcases f with ⟨⟨_⟩⟩
  rcases g with ⟨⟨_⟩⟩
  rfl

/-- Two points are isomorphic when their maps are equal. -/
def pointIso {T : LocallyDiscrete (Over S)ᵒᵖ} {x y : (pointsStack A).obj T}
    (h : pointHom x = pointHom y) : x ≅ y :=
  eqToIso (Discrete.ext h)

/-- The maps of two points with a morphism between them are equal. -/
theorem pointHom_eq {T : LocallyDiscrete (Over S)ᵒᵖ} {x y : (pointsStack A).obj T} (f : x ⟶ y) :
    pointHom x = pointHom y :=
  Discrete.eq_of_hom f

/-- There is at most one natural transformation between two functors to a fibre of the stack. -/
theorem catHom₂_eq {C : Cat.{u, u}} {T : LocallyDiscrete (Over S)ᵒᵖ}
    {f g : C ⟶ (pointsStack A).obj T} (a b : f ⟶ g) : a = b :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => point_hom_eq _ _))

/-- Two functors to a fibre of the stack that give the same maps are isomorphic. -/
def catIso {C : Cat.{u, u}} {T : LocallyDiscrete (Over S)ᵒᵖ} {f g : C ⟶ (pointsStack A).obj T}
    (h : ∀ x, pointHom (f.toFunctor.obj x) = pointHom (g.toFunctor.obj x)) : f ≅ g where
  hom := NatTrans.toCatHom₂
    { app := fun x => (pointIso (h x)).hom, naturality := fun _ _ _ => point_hom_eq _ _ }
  inv := NatTrans.toCatHom₂
    { app := fun x => (pointIso (h x)).inv, naturality := fun _ _ _ => point_hom_eq _ _ }
  hom_inv_id := catHom₂_eq _ _
  inv_hom_id := catHom₂_eq _ _

/-- The composition with a map of schemes, on the points over `T`. -/
def pointsApp (p : A ⟶ B) (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (pointsStack A).obj T ⟶ (pointsStack B).obj T :=
  (Discrete.functor (C := (pointsStack B).obj T) fun x : T.as.unop ⟶ A => point (x ≫ p)).toCatHom

/-- The composition with a map of schemes commutes with restriction. -/
def pointsNaturality (p : A ⟶ B) {T T' : LocallyDiscrete (Over S)ᵒᵖ} (h : T ⟶ T') :
    (pointsStack A).map h ≫ pointsApp p T' ≅ pointsApp p T ≫ (pointsStack B).map h :=
  catIso fun x => Category.assoc h.as.unop (pointHom x) p

/-- The map of stacks of points that belongs to a map of schemes over `S`. -/
def pointsMap (p : A ⟶ B) : pointsStack A ⟶ pointsStack B where
  app := pointsApp p
  naturality h := pointsNaturality p h
  naturality_naturality _ := catHom₂_eq _ _
  naturality_id _ := catHom₂_eq _ _
  naturality_comp _ _ := catHom₂_eq _ _

/-- The map of schemes that belongs to a map of stacks of points: its value at the identity. -/
def homOf (f : pointsStack A ⟶ pointsStack B) : A ⟶ B :=
  pointHom ((f.app (.mk (op A))).toFunctor.obj (point (𝟙 A)))

/-- A map of stacks of points is given by the composition with its map of schemes. -/
theorem pointHom_app (f : pointsStack A ⟶ pointsStack B) {T : LocallyDiscrete (Over S)ᵒᵖ}
    (x : (pointsStack A).obj T) :
    pointHom ((f.app T).toFunctor.obj x) = pointHom x ≫ homOf f := by
  obtain ⟨⟨T⟩⟩ := T
  have h := pointHom_eq ((f.naturality (pointHom x).op.toLoc).hom.toNatTrans.app (point (𝟙 A)))
  refine Eq.trans ?_ h
  refine congrArg (fun y => pointHom ((f.app (.mk (op T))).toFunctor.obj y)) ?_
  exact Discrete.ext (Category.comp_id (pointHom x)).symm

/-- The map of schemes of the map of stacks that belongs to `p` is `p`. -/
@[simp]
theorem homOf_pointsMap (p : A ⟶ B) : homOf (pointsMap p) = p :=
  Category.id_comp p

/-- The identity. -/
@[simp]
theorem homOf_id : homOf (𝟙 (pointsStack A)) = 𝟙 A :=
  rfl

/-- Composition. -/
@[simp]
theorem homOf_comp {C : Over S} (f : pointsStack A ⟶ pointsStack B)
    (g : pointsStack B ⟶ pointsStack C) : homOf (f ≫ g) = homOf f ≫ homOf g :=
  pointHom_app g _

/-- Maps of stacks of points with the same map of schemes are isomorphic. -/
def transIso {f g : pointsStack A ⟶ pointsStack B} (h : homOf f = homOf g) : f ≅ g :=
  Pseudofunctor.StrongTrans.isoMk (fun T => catIso fun x => by rw [pointHom_app, pointHom_app, h])
    fun _ => catHom₂_eq _ _

/-- Isomorphic maps of stacks of points have the same map of schemes. -/
theorem homOf_eq {f g : pointsStack A ⟶ pointsStack B} (e : f ⟶ g) : homOf f = homOf g :=
  pointHom_eq ((e.as.app (.mk (op A))).toNatTrans.app (point (𝟙 A)))

/-- There is at most one 2-morphism between two maps of stacks of points. -/
theorem trans_hom_eq {f g : pointsStack A ⟶ pointsStack B} (a b : f ⟶ g) : a = b :=
  Pseudofunctor.StrongTrans.homCategory.ext fun _ => catHom₂_eq _ _

section Representable

variable (p : A ⟶ B)

/-- A family of sets with at most one element each, of which only one is not empty. -/
theorem nonempty_unique_sigma {α : Type*} {β : α → Type*} (a : α) (b : β a)
    (hβ : ∀ a (b b' : β a), b = b') (hα : ∀ a', β a' → a' = a) :
    Nonempty (Unique (Σ a, β a)) := by
  refine ⟨⟨⟨a, b⟩⟩, ?_⟩
  rintro ⟨a', b'⟩
  obtain rfl := hα a' b'
  exact congrArg (Sigma.mk a') (hβ a' b' b)

/-- The map of stacks of points is representable, and has each property of `p` that is stable under
base change. -/
theorem isRepresentableWith_pointsMap {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    (hp : P p.left) : Pseudofunctor.StrongTrans.IsRepresentableWith (pointsMap p) P := by
  intro U _ u
  let V : Over S := Over.mk (pullback.fst (pointHom u).left p.left ≫ U.hom)
  let f : V ⟶ U := Over.homMk (pullback.fst (pointHom u).left p.left)
  let n : V ⟶ A := Over.homMk (pullback.snd (pointHom u).left p.left) (by
    rw [← Over.w p, ← pullback.condition_assoc, Over.w (pointHom u)]
    rfl)
  have hn : n ≫ p = f ≫ pointHom u := Over.OverMorphism.ext pullback.condition.symm
  refine ⟨Over.mk f, point n, pointIso hn, fun T m α => ?_, P.pullback_fst _ _ hp⟩
  have hα : pointHom m ≫ p = T.hom ≫ pointHom u := pointHom_eq α.hom
  have hα' : T.hom.left ≫ (pointHom u).left = (pointHom m).left ≫ p.left :=
    (congrArg (fun f : T.left ⟶ B => f.left) hα).symm
  let h₀ : T.left ⟶ V := Over.homMk (pullback.lift T.hom.left (pointHom m).left hα')
    ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w T.hom))
  have h₁ : h₀ ≫ f = T.hom := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have h₂ : pointHom m = h₀ ≫ n := Over.OverMorphism.ext (pullback.lift_snd _ _ _).symm
  refine nonempty_unique_sigma (Over.homMk h₀ h₁) ⟨pointIso h₂, point_hom_eq _ _⟩
    (fun _ _ _ => Subtype.ext (Iso.ext (point_hom_eq _ _))) fun h' β => ?_
  have h₃ : h'.left ≫ f = T.hom := Over.w h'
  have h₄ : pointHom m = h'.left ≫ n := pointHom_eq β.1.hom
  exact Over.OverMorphism.ext (Over.OverMorphism.ext (pullback.hom_ext
    (congrArg (fun g : T.left ⟶ U => g.left) (h₃.trans h₁.symm))
    (congrArg (fun g : T.left ⟶ A => g.left) (h₄.symm.trans h₂))))

/-- Faithfully flat maps are stable under base change. -/
theorem isStableUnderBaseChange_faithfullyFlat :
    MorphismProperty.IsStableUnderBaseChange (@FaithfullyFlat : MorphismProperty Scheme.{u}) :=
  ⟨fun {_ _ _ _ _ g _ g'} h hg => by
    have hf : Flat g' := MorphismProperty.of_isPullback h hg.toFlat
    have hs : Surjective g' := MorphismProperty.of_isPullback h hg.toSurjective
    exact ⟨⟩⟩

end Representable

end ComplementaryLemmas.Galois
