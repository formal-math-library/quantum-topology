/-
The restriction of a diagram in the Burnside category to a convex family of subsets.
-/
import Canon.Lemmas.Burnside.LaxComp

/-!
# Restriction of a diagram in the Burnside category

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category, and
let `P` be a family of subsets `P c ⊆ F c`. The family is convex when, for composable
morphisms `f` and `g` and elements `a ∈ F f` and `b ∈ F g` with `t(a) = s(b)`, the middle
element `t(a)` lies in `P` as soon as `s(a)` and `t(b)` do. The restriction of `F` to a convex
family is the strictly unitary lax 2-functor with the set `P c` at `c`, whose correspondence
on a morphism `f` consists of the elements of `F f` with source and target in `P`, and whose
structure 2-morphisms are those of `F`.

## Main definitions

* `Burnside.FiniteSet.sub X P`: the finite set of the elements of a subset `P` of `X`.
* `Burnside.Correspondence.restrict A P Q`: the elements of the correspondence `A` with source
  in `P` and target in `Q`.
* `Burnside.IsConvexFamily F P`: the family `P` of subsets is convex.
* `Burnside.restrict F P hP`: the restriction of `F` to the convex family `P`.

## Main results

* `Burnside.restrict_compHom_val`, `Burnside.restrict_castHom_val`: the structure 2-morphisms
  of the restriction are those of `F` on the underlying elements.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory

namespace Burnside

/-- The finite set of the elements of a subset `P` of a finite set `X`. -/
def FiniteSet.sub (X : FiniteSet.{u}) (P : Set X.carrier) : FiniteSet.{u} where
  carrier := {x // x ∈ P}
  finite :=
    have := X.finite
    inferInstance

namespace Correspondence

variable {X Y Z : FiniteSet.{u}}

/-- The restriction of a correspondence `A` from `X` to `Y` to subsets `P ⊆ X` and `Q ⊆ Y`:
the correspondence from `P` to `Q` of the elements of `A` with source in `P` and target in
`Q`. -/
def restrict (A : Correspondence X Y) (P : Set X.carrier) (Q : Set Y.carrier) :
    Correspondence (X.sub P) (Y.sub Q) where
  carrier := {a : A.carrier // A.source a ∈ P ∧ A.target a ∈ Q}
  finite :=
    have := A.finite
    inferInstance
  source a := ⟨A.source a.1, a.2.1⟩
  target a := ⟨A.target a.1, a.2.2⟩

/-- The restriction of the identity correspondence of `X` to a subset `P` is the identity
correspondence of `P`. -/
theorem restrict_id (X : FiniteSet.{u}) (P : Set X.carrier) :
    (Correspondence.id X).restrict P P = Correspondence.id (X.sub P) := by
  have key : ∀ (q : X.carrier → Prop) (_ : q = fun a => a ∈ P) (h₁ : ∀ a, q a → a ∈ P)
      (h₂ : ∀ a, q a → a ∈ P) (fin : Finite {a // q a}),
      (⟨{a // q a}, fin, fun a => ⟨a.1, h₁ a.1 a.2⟩, fun a => ⟨a.1, h₂ a.1 a.2⟩⟩ :
        Correspondence (X.sub P) (X.sub P)) = Correspondence.id (X.sub P) := by
    intro q hq h₁ h₂ fin
    subst hq
    rfl
  exact key (fun a => a ∈ P ∧ a ∈ P) (funext fun a => propext (and_self_iff))
    (fun a h => h.1) (fun a h => h.2) _

/-- The restriction of a correspondence that is an identity correspondence is an identity
correspondence. -/
theorem restrict_eq_id {A : Correspondence X X} (h : A = Correspondence.id X)
    (P : Set X.carrier) : A.restrict P P = Correspondence.id (X.sub P) := by
  subst h
  exact restrict_id X P

/-- The restriction of a morphism of correspondences to the elements with source in `P` and
target in `Q`. -/
def Hom.restrict {A B : Correspondence X Y} (η : Hom A B) (P : Set X.carrier)
    (Q : Set Y.carrier) : Hom (A.restrict P Q) (B.restrict P Q) where
  toEquiv := Equiv.subtypeEquiv η.toEquiv fun a => by rw [η.source_comm, η.target_comm]
  source_comm a := Subtype.ext (η.source_comm a.1)
  target_comm a := Subtype.ext (η.target_comm a.1)

/-- The morphism of correspondences of an equality acts as the cast along the equality of the
underlying sets. -/
theorem eqToHom_toEquiv {A B : Correspondence X Y} (h : A = B) (a : A.carrier) :
    Hom.toEquiv (eqToHom h) a = cast (congrArg Correspondence.carrier h) a := by
  subst h
  rfl

end Correspondence

/-- The cast along an equality of two subtypes of the same type with equal predicates does not
change the underlying element. -/
theorem val_cast_subtype {α : Sort*} {p q : α → Prop} (hpq : p = q)
    (e : {a // p a} = {a // q a}) (x : {a // p a}) : (cast e x).1 = x.1 := by
  subst hpq
  rfl

namespace Correspondence

variable {X : FiniteSet.{u}}

/-- The morphism from the identity correspondence of a subset `P` to the restriction of a
correspondence that is an identity correspondence acts, on the underlying elements, as the
morphism from the identity correspondence. -/
theorem eqToHom_restrict_eq_id_val {A : Correspondence X X} (h : A = Correspondence.id X)
    (P : Set X.carrier) (x : (Correspondence.id (X.sub P)).carrier) :
    (Hom.toEquiv (eqToHom (restrict_eq_id h P).symm) x).1 =
      Hom.toEquiv (eqToHom h.symm) x.1 := by
  subst h
  rw [eqToHom_toEquiv]
  exact val_cast_subtype (funext fun a => propext (and_self_iff).symm) _ x

end Correspondence

variable {C : Type u₁} [Category.{v₁} C]
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u})

/-- A family `P` of subsets `P c ⊆ F c` of the sets of a diagram `F` in the Burnside category
is convex: for composable morphisms `f` and `g` and elements `a ∈ F f` and `b ∈ F g` with
`t(a) = s(b)`, if the source of `a` and the target of `b` lie in `P`, so does the element
`t(a) = s(b)` between them. -/
def IsConvexFamily (P : ∀ c : C, Set (F.obj ⟨c⟩).carrier) : Prop :=
  ∀ ⦃x y z : C⦄ (f : x ⟶ y) (g : y ⟶ z) (a : (F.map f.toLoc).carrier)
    (b : (F.map g.toLoc).carrier), (F.map f.toLoc).target a = (F.map g.toLoc).source b →
    (F.map f.toLoc).source a ∈ P x → (F.map g.toLoc).target b ∈ P z →
    (F.map f.toLoc).target a ∈ P y

variable {F} {P : ∀ c : C, Set (F.obj ⟨c⟩).carrier}

variable (F P) in
/-- The correspondence of a morphism in the restriction of a diagram to a family of subsets:
the elements of the correspondence of `F` with source and target in the family. -/
abbrev restrictMap {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    (F.obj X).sub (P X.as) ⟶ (F.obj Y).sub (P Y.as) :=
  (F.map f).restrict (P X.as) (P Y.as)

/-- The structure 2-morphism of the restriction of a diagram to a convex family: the
restriction of the structure 2-morphism `F g ∘ F f ⟶ F (g ∘ f)` to the pairs of elements
with sources and targets in the family. It is a bijection because the family is convex. -/
def restrictMapComp (hP : IsConvexFamily F P) {X Y Z : LocallyDiscrete C} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    restrictMap F P f ≫ restrictMap F P g ⟶ restrictMap F P (f ≫ g) where
  toEquiv :=
    { toFun := fun p =>
        ⟨(F.mapComp f g).toEquiv ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩,
          ⟨((F.mapComp f g).source_comm _).symm ▸ p.1.2.2.1,
            ((F.mapComp f g).target_comm _).symm ▸ p.1.1.2.2⟩⟩
      invFun := fun c =>
        have hs : (F.map f).source ((F.mapComp f g).toEquiv.symm c.1).1.2 ∈ P X.as := by
          have h := (F.mapComp f g).source_comm ((F.mapComp f g).toEquiv.symm c.1)
          rw [Equiv.apply_symm_apply] at h
          exact h ▸ c.2.1
        have ht : (F.map g).target ((F.mapComp f g).toEquiv.symm c.1).1.1 ∈ P Z.as := by
          have h := (F.mapComp f g).target_comm ((F.mapComp f g).toEquiv.symm c.1)
          rw [Equiv.apply_symm_apply] at h
          exact h ▸ c.2.2
        have hm : (F.map f).target ((F.mapComp f g).toEquiv.symm c.1).1.2 ∈ P Y.as :=
          hP f.as g.as _ _ ((F.mapComp f g).toEquiv.symm c.1).2 hs ht
        ⟨(⟨((F.mapComp f g).toEquiv.symm c.1).1.1,
            ⟨((F.mapComp f g).toEquiv.symm c.1).2 ▸ hm, ht⟩⟩,
          ⟨((F.mapComp f g).toEquiv.symm c.1).1.2, ⟨hs, hm⟩⟩),
          Subtype.ext ((F.mapComp f g).toEquiv.symm c.1).2⟩
      left_inv := fun p => by
        apply Subtype.ext
        have h := (F.mapComp f g).toEquiv.symm_apply_apply
          ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩
        exact Prod.ext (Subtype.ext (congrArg (fun q => q.1.1) h))
          (Subtype.ext (congrArg (fun q => q.1.2) h))
      right_inv := fun c => Subtype.ext ((F.mapComp f g).toEquiv.apply_symm_apply c.1) }
  source_comm p := Subtype.ext ((F.mapComp f g).source_comm _)
  target_comm p := Subtype.ext ((F.mapComp f g).target_comm _)

/-- The data of the restriction of a diagram in the Burnside category to a convex family of
subsets. -/
def restrictCore (hP : IsConvexFamily F P) :
    StrictlyUnitaryLaxFunctorCore (LocallyDiscrete C) FiniteSet.{u} where
  obj X := (F.obj X).sub (P X.as)
  map f := restrictMap F P f
  map_id X := Correspondence.restrict_eq_id (F.map_id X) (P X.as)
  map₂ η := Correspondence.Hom.restrict (F.map₂ η) _ _
  map₂_id f := Correspondence.hom_ext fun a =>
    Subtype.ext (congrArg (fun θ => Correspondence.Hom.toEquiv θ a.1) (F.map₂_id f))
  map₂_comp η θ := Correspondence.hom_ext fun a =>
    Subtype.ext (congrArg (fun θ' => Correspondence.Hom.toEquiv θ' a.1) (F.map₂_comp η θ))
  mapComp f g := restrictMapComp hP f g
  mapComp_naturality_left {_ _ _ f f'} η g := by
    refine Correspondence.hom_ext fun p => Subtype.ext ?_
    exact congrArg (fun θ : F.map f ≫ F.map g ⟶ F.map (f' ≫ g) =>
      Correspondence.Hom.toEquiv θ ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩)
      (F.mapComp_naturality_left η g)
  mapComp_naturality_right {_ _ _} f g g' η := by
    refine Correspondence.hom_ext fun p => Subtype.ext ?_
    exact congrArg (fun θ : F.map f ≫ F.map g ⟶ F.map (f ≫ g') =>
      Correspondence.Hom.toEquiv θ ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩)
      (F.mapComp_naturality_right f η)
  map₂_leftUnitor {a b} f := by
    refine Correspondence.hom_ext fun c => Subtype.ext ?_
    have hF := congrArg (fun θ : F.map f ⟶ F.map (𝟙 a ≫ f) => Correspondence.Hom.toEquiv θ c.1)
      (F.map₂_leftUnitor f)
    refine hF.trans ?_
    have hE : ∀ E : 𝟙 ((F.obj a).sub (P a.as)) ≫ restrictMap F P f =
        restrictMap F P (𝟙 a) ≫ restrictMap F P f,
        eqToHom E = eqToHom (Correspondence.restrict_eq_id (F.map_id a) (P a.as)).symm ▷
          restrictMap F P f :=
      fun _ => (Bicategory.eqToHom_whiskerRight _ _).symm
    rw [hE, F.mapId_eq_eqToHom a]
    refine congrArg (F.mapComp (𝟙 a) f).toEquiv (Subtype.ext (Prod.ext rfl ?_))
    exact (Correspondence.eqToHom_restrict_eq_id_val (F.map_id a) (P a.as)
      ⟨(F.map f).source c.1, c.2.1⟩).symm
  map₂_rightUnitor {a b} f := by
    refine Correspondence.hom_ext fun c => Subtype.ext ?_
    have hF := congrArg (fun θ : F.map f ⟶ F.map (f ≫ 𝟙 b) => Correspondence.Hom.toEquiv θ c.1)
      (F.map₂_rightUnitor f)
    refine hF.trans ?_
    have hE : ∀ E : restrictMap F P f ≫ 𝟙 ((F.obj b).sub (P b.as)) =
        restrictMap F P f ≫ restrictMap F P (𝟙 b),
        eqToHom E = restrictMap F P f ◁
          eqToHom (Correspondence.restrict_eq_id (F.map_id b) (P b.as)).symm :=
      fun _ => (Bicategory.whiskerLeft_eqToHom _ _).symm
    rw [hE, F.mapId_eq_eqToHom b]
    refine congrArg (F.mapComp f (𝟙 b)).toEquiv (Subtype.ext (Prod.ext ?_ rfl))
    exact (Correspondence.eqToHom_restrict_eq_id_val (F.map_id b) (P b.as)
      ⟨(F.map f).target c.1, c.2.2⟩).symm
  map₂_associator f g h := by
    refine Correspondence.hom_ext fun q => Subtype.ext ?_
    exact congrArg (fun θ : (F.map f ≫ F.map g) ≫ F.map h ⟶ F.map (f ≫ g ≫ h) =>
      Correspondence.Hom.toEquiv θ
        ⟨(q.1.1.1, ⟨(q.1.2.1.1.1, q.1.2.1.2.1), congrArg Subtype.val q.1.2.2⟩),
          congrArg Subtype.val q.2⟩)
      (F.map₂_associator f g h)

variable (F P) in
/-- **The restriction of a diagram in the Burnside category to a convex family of subsets**:
the strictly unitary lax 2-functor with the set `P c` at an object `c`, with the elements of
`F f` that have source and target in `P` as the correspondence of a morphism `f`, and with the
structure 2-morphisms of `F`. -/
def restrict (hP : IsConvexFamily F P) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u} :=
  StrictlyUnitaryLaxFunctor.mk' (restrictCore hP)

/-- The 2-morphisms of the restriction of the equalities of morphisms act as those of `F` on
the underlying elements. -/
theorem restrict_castHom_val (hP : IsConvexFamily F P) {x y : C} {f f' : x ⟶ y} (h : f = f')
    (a : ((restrict F P hP).map f.toLoc).carrier) :
    ((castHom (restrict F P hP) h).toEquiv a).1 = (castHom F h).toEquiv a.1 := by
  subst h
  rfl

/-- The structure 2-morphisms of the restriction, for composites that are given up to
equality, act as those of `F` on the underlying pairs of elements. -/
theorem restrict_compHom_val (hP : IsConvexFamily F P) {x y z : C} (f : x ⟶ y) (g : y ⟶ z)
    (fg : x ⟶ z) (h : f ≫ g = fg)
    (p : ((restrict F P hP).map f.toLoc ≫ (restrict F P hP).map g.toLoc).carrier) :
    ((compHom (restrict F P hP) f g fg h).toEquiv p).1 =
      (compHom F f g fg h).toEquiv ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩ := by
  subst h
  rfl

end Burnside
