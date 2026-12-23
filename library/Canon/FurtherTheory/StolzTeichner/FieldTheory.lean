/-
Twisted super Euclidean field theories over a manifold.
-/
import Canon.FurtherTheory.StolzTeichner.Twist
import Canon.Lemmas.FurtherTheory.StolzTeichner.FamilyMaps
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Twisted field theories

For a twist `T` and a manifold `X`, a `T`-twisted field theory over `X` gives a left module over
`T(A)` for each collar `A` with a smooth map to `X`, and lets the bimodule `T(B)` of a bordism `B`
over `X` act from the module of the incoming to that of the outgoing collar.

## Main definitions

* `FurtherTheory.FieldTheory T I X`: the `T`-twisted field theories over `X`, with their groupoid.
* `FurtherTheory.FieldTheory.pullbackFunctor`, `FurtherTheory.FieldTheory.pullback`: the pullback of
  field theories along a smooth map, as a functor and on one field theory.
* `FurtherTheory.FieldTheory.IsConcordant`: the concordance of field theories.
-/

open TopologicalSpace Set
open scoped CategoryTheory Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
  [SecondCountableTopology Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'} [K.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z] {S'' S' S : CSManifold.{u}}

theorem CSManifold.Germ.IsOver.push {M N : CSManifold.{u}} {A : Set M.space} {B : Set N.space}
    {φ : Germ A B} {v' : M.SmoothMap J Y} {v : N.SmoothMap J Y} (h : φ.IsOver v' v)
    (g : C^∞⟮J, Y; I, X⟯) : φ.IsOver (v'.push g) (v.push g) :=
  let ⟨ψ, e, h⟩ := h
  ⟨ψ, e, congrArg (SmoothMap.push · g) h⟩

/-- A collar with its map to `Y` composed with a smooth map `g : Y → X`. -/
def Collar.Over.push (A : Collar.Over J Y S) (g : C^∞⟮J, Y; I, X⟯) : Collar.Over I X S :=
  ⟨A.1, A.2.push g⟩

namespace Bordism.Over

variable {A₀' A₁' : Collar.Over J Y S'} {A₀ A₁ A₂ C₀ C₁ D₀ D₁ : Collar.Over J Y S}

/-- A bordism with its map to `Y` composed with a smooth map `g : Y → X`. -/
def push (B : Over A₀ A₁) (g : C^∞⟮J, Y; I, X⟯) : Over (A₀.push g) (A₁.push g) :=
  ⟨B.toBordism, B.toTarget.push g, B.isOver_incoming.push g, B.isOver_outgoing.push g⟩

/-- A map of bordisms over `Y`, as one over `X`. -/
def Map.push {f : Hom S' S} {B' : Over A₀' A₁'} {B : Over A₀ A₁} (φ : Map f B' B)
    (g : C^∞⟮J, Y; I, X⟯) : Map f (B'.push g) (B.push g) :=
  ⟨φ.toMap, φ.isFibrewise, φ.isOver.push g⟩

/-- A gluing over `Y`, as one over `X`. -/
def Gluing.push {B₁ : Over A₀ A₁} {B₂ : Over A₁ A₂} {B : Over A₀ A₂} (k : Gluing B₁ B₂ B)
    (g : C^∞⟮J, Y; I, X⟯) : Gluing (B₁.push g) (B₂.push g) (B.push g) :=
  ⟨k.first, k.second, k.isGluing, k.isOver_first.push g, k.isOver_second.push g⟩

/-- A disjoint union over `Y`, as one over `X`. -/
def Union.push {B : Over A₀ A₁} {C : Over C₀ C₁} {D : Over D₀ D₁} (w : Union B C D)
    (g : C^∞⟮J, Y; I, X⟯) : Union (B.push g) (C.push g) (D.push g) :=
  ⟨w.left, w.right, w.isUnion, w.isOver_left.push g, w.isOver_right.push g⟩

end Bordism.Over

/-- The pullback of a twist along a smooth map `g`: the maps of collars and bordisms to `Y` are
composed with `g`. As functors of internal categories these are the twists precomposed with the
functor of bordisms that belongs to `g` (`FurtherTheory.Twist.nonempty_pullback_iso_iff`). Pullbacks
compose (`FurtherTheory.Twist.pullback_pullback`), and the field theories twisted by `T` along `g`
are those twisted by the pullback (`FurtherTheory.Twist.exists_equiv_pullback`).

See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: p.10 defines the pullback for field theories; twists are functors on the same bordisms over `X`. -/
def Twist.pullback (T : Twist.{u} I X) (g : C^∞⟮J, Y; I, X⟯) : Twist.{u} J Y where
  obj B := T.obj (B.push g)
  map φ := T.map (φ.push g)
  isPullback_map φ := T.isPullback_map (φ.push g)
  map_id φ := T.map_id (φ.push g)
  map_comp φ ψ χ := T.map_comp (φ.push g) (ψ.push g) (χ.push g)
  map_flip φ := T.map_flip (φ.push g)
  glue k := T.glue (k.push g)
  isTensorOver_glue k r l := T.isTensorOver_glue (k.push g) (r.push g) (l.push g)
  glue_assoc k₁₂ k k₂₃ k' := T.glue_assoc (k₁₂.push g) (k.push g) (k₂₃.push g) (k'.push g)
  map_glue k' k φ₁ φ₂ φ := T.map_glue (k'.push g) (k.push g) (φ₁.push g) (φ₂.push g) (φ.push g)
  one A := T.one (A.push g)
  map_one φ := T.map_one (φ.push g)
  one_glue k := T.one_glue (k.push g)
  glue_one k := T.glue_one (k.push g)
  union w := T.union (w.push g)
  isTensor_union w := T.isTensor_union (w.push g)
  union_comm w w' := T.union_comm (w.push g) (w'.push g)
  union_assoc w₁₂ w w₂₃ w' := T.union_assoc (w₁₂.push g) (w.push g) (w₂₃.push g) (w'.push g)
  map_union w' w φ ψ χ := T.map_union (w'.push g) (w.push g) (φ.push g) (ψ.push g) (χ.push g)
  glue_union k k' l w₁ w₂ w := T.glue_union (k.push g) (k'.push g) (l.push g) (w₁.push g)
    (w₂.push g) (w.push g)
  isFreeOn_one A := T.isFreeOn_one (A.push g)
  one_union w φ := T.one_union (w.push g) (φ.push g)

open ModuleSheaf Bordism.Over

/-- A field theory over the manifold `X` twisted by `T`, a twist over a manifold to which `X` is
mapped by `g`, by default the point: a natural transformation from the constant twist to `T` on the
super Euclidean bordisms over `X`, in families over all supermanifolds, symmetric monoidal and
preserving flips, as the source unravels it.  By
`FurtherTheory.FieldTheory.isEquivalence_fieldTheory` the groupoid of these data is equivalent to
that of the natural transformations of internal functors.  A field theory assigns to a collar over
`X` a family of vector spaces, on which sections of `T(B)`, for a bordism `B` over `X` that starts
at the collar, act with values in the family of the other end.  Gluing corresponds to composition,
so that the algebra of a collar acts on its family and all these actions are maps of bimodules.
Disjoint unions go to tensor products.

See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.54
Convention: the twist may live over any manifold to which `X` is mapped; in the source this map `g` is the identity of `X`. If the twist lives over the point, `g` is by default the constant map. -/
structure FieldTheory (T : Twist.{u} K Z) (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type*) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [SecondCountableTopology X] (g : C^∞⟮I, X; K, Z⟯ := by exact .const ⟨⟩) where
  /-- The family of vector spaces of a collar. -/
  obj : ∀ {S : CSManifold.{u}}, Collar.Over I X S → ModuleSheaf S
  /-- The pullback of sections along a map of collars. -/
  map : ∀ {S' S : CSManifold.{u}} {f : Hom S' S} {A' : Collar.Over I X S'} {A : Collar.Over I X S},
    Map f (refl A') (refl A) → BaseChange f (obj A) (obj A')
  isPullback_map : ∀ {S' S : CSManifold.{u}} {f : Hom S' S} {A' : Collar.Over I X S'}
    {A : Collar.Over I X S} (φ : Map f (refl A') (refl A)), (map φ).IsPullback
  map_id : ∀ {S : CSManifold.{u}} {A : Collar.Over I X S} (φ : Map (.id S) (refl A) (refl A)),
    φ.toMap = .id _ → ∀ U x, (map φ).app U x = x
  map_comp : ∀ {S'' S' S : CSManifold.{u}} {f' : Hom S'' S'} {f : Hom S' S}
    {A'' : Collar.Over I X S''} {A' : Collar.Over I X S'} {A : Collar.Over I X S}
    (φ : Map f (refl A') (refl A)) (ψ : Map f' (refl A'') (refl A'))
    (χ : Map (f.comp f') (refl A'') (refl A)), χ.toMap = φ.toMap.comp ψ.toMap → ∀ U x,
      (map χ).app U x = (map ψ).app _ ((map φ).app U x)
  map_flip : ∀ {S : CSManifold.{u}} {A : Collar.Over I X S} (φ : Map S.flip (refl A) (refl A)),
    φ.toMap = (refl A).flip → ∀ U x, (map φ).app U x = (obj A).parity U x
  /-- The action of the sections of the twist on a bordism. -/
  act : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over I X S} (B : Bordism.Over A₀ A₁),
    Bilinear ((T.pullback g).obj B) (obj A₀) (obj A₁)
  one_act : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S) U x, (act (refl A)).app U
    (((T.pullback g).obj (refl A)).restrict le_top ((T.pullback g).one A)) x = x
  glue_act : ∀ {S : CSManifold.{u}} {A₀ A₁ A₂ : Collar.Over I X S} {B₁ : Bordism.Over A₀ A₁}
    {B₂ : Bordism.Over A₁ A₂} {B : Bordism.Over A₀ A₂} (k : Gluing B₁ B₂ B) U x₂ x₁ e,
      (act B).app U (((T.pullback g).glue k).app U x₂ x₁) e =
        (act B₂).app U x₂ ((act B₁).app U x₁ e)
  map_act : ∀ {S' S : CSManifold.{u}} {f : Hom S' S} {A₀' A₁' : Collar.Over I X S'}
    {A₀ A₁ : Collar.Over I X S} {B' : Bordism.Over A₀' A₁'} {B : Bordism.Over A₀ A₁}
    (φ : Map f B' B) (φ₀ : Map f (refl A₀') (refl A₀)) (φ₁ : Map f (refl A₁') (refl A₁)),
    φ₀.onSource = φ.onSource → φ₁.onSource = φ.onTarget → ∀ U x e,
      (map φ₁).app U ((act B).app U x e) =
        (act B').app _ (((T.pullback g).map φ).app U x) ((map φ₀).app U e)
  /-- The multiplication of sections by disjoint union. -/
  union : ∀ {S : CSManifold.{u}} {A C D : Collar.Over I X S},
    Union (refl A) (refl C) (refl D) → Bilinear (obj A) (obj C) (obj D)
  isTensor_union : ∀ {S : CSManifold.{u}} {A C D : Collar.Over I X S}
    (w : Union (refl A) (refl C) (refl D)), (union w).IsTensor
  union_comm : ∀ {S : CSManifold.{u}} {A C D : Collar.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) (w' : Union (refl C) (refl A) (refl D)),
    w.left = w'.right → w.right = w'.left → ∀ U x y p q, (obj A).HasDegree x p →
    (obj C).HasDegree y q → (union w).app U x y = (-1 : ℤ) ^ (p * q) • (union w').app U y x
  union_assoc : ∀ {S : CSManifold.{u}} {A₁ A₂ A₃ A₁₂ A₂₃ A : Collar.Over I X S}
    (w₁₂ : Union (refl A₁) (refl A₂) (refl A₁₂)) (w : Union (refl A₁₂) (refl A₃) (refl A))
    (w₂₃ : Union (refl A₂) (refl A₃) (refl A₂₃)) (w' : Union (refl A₁) (refl A₂₃) (refl A)),
    w.left.comp w₁₂.left = w'.left → w.left.comp w₁₂.right = w'.right.comp w₂₃.left →
    w.right = w'.right.comp w₂₃.right → ∀ U x y z,
      (union w).app U ((union w₁₂).app U x y) z = (union w').app U x ((union w₂₃).app U y z)
  map_union : ∀ {S' S : CSManifold.{u}} {f : Hom S' S} {A' C' D' : Collar.Over I X S'}
    {A C D : Collar.Over I X S} (w' : Union (refl A') (refl C') (refl D'))
    (w : Union (refl A) (refl C) (refl D)) (φ : Map f (refl A') (refl A))
    (ψ : Map f (refl C') (refl C)) (χ : Map f (refl D') (refl D)),
    χ.toMap.comp w'.left = w.left.comp φ.toMap → χ.toMap.comp w'.right = w.right.comp ψ.toMap →
    ∀ U x y, (map χ).app U ((union w).app U x y) =
      (union w').app _ ((map φ).app U x) ((map ψ).app U y)
  act_union : ∀ {S : CSManifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : Collar.Over I X S}
    {B : Bordism.Over A₀ A₁} {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁} (w : Union B C D)
    (w₀ : Union (refl A₀) (refl C₀) (refl D₀)) (w₁ : Union (refl A₁) (refl C₁) (refl D₁)),
    w₀.left.onSource = w.left.onSource → w₀.right.onSource = w.right.onSource →
    w₁.left.onSource = w.left.onTarget → w₁.right.onSource = w.right.onTarget →
    ∀ U x y e e' p q, ((T.pullback g).obj C).HasDegree y p → (obj A₀).HasDegree e q →
      (act D).app U (((T.pullback g).union w).app U x y) ((union w₀).app U e e') =
        (-1 : ℤ) ^ (p * q) • (union w₁).app U ((act B).app U x e) ((act C).app U y e')
  /-- The unit section of a collar with empty core. -/
  unit : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S), IsEmpty A.1.core.space → (obj A).sections ⊤
  isFreeOn_unit : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S) (h : IsEmpty A.1.core.space),
    (obj A).IsFreeOn (unit A h)
  map_unit : ∀ {S' S : CSManifold.{u}} {f : Hom S' S} {A' : Collar.Over I X S'}
    {A : Collar.Over I X S} (φ : Map f (refl A') (refl A)) (h' : IsEmpty A'.1.core.space)
    (h : IsEmpty A.1.core.space), (map φ).app ⊤ (unit A h) = unit A' h'
  unit_union : ∀ {S : CSManifold.{u}} {A C D : Collar.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) (h : IsEmpty A.1.core.space)
    (φ : Map (.id S) (refl C) (refl D)), φ.toMap = w.right → ∀ U x,
      (map φ).app U ((union w).app U ((obj A).restrict le_top (unit A h)) x) = x

namespace FieldTheory

variable {T : Twist.{u} K Z} {g : C^∞⟮I, X; K, Z⟯}

/-- An isomorphism of field theories: isomorphisms of the families of all collars that commute with
the maps of collars, the actions of the twist, the products and the units. Those between the field
theories of two natural transformations are the isomorphisms of these
(`FurtherTheory.FieldTheory.Iso.existsUnique_toFieldTheory_eq`), and every field theory is
isomorphic to that of a natural transformation
(`FurtherTheory.FieldTheory.isEquivalence_fieldTheory`).

See more: stolz-teichner-supersymmetric-field-theories p.55 -/
structure Iso (Φ Ψ : FieldTheory T I X g) where
  /-- The isomorphism at each collar. -/
  hom : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S),
    ModuleSheaf.Hom (.id S) (Φ.obj A) (Ψ.obj A)
  /-- Its inverse. -/
  inv : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S),
    ModuleSheaf.Hom (.id S) (Ψ.obj A) (Φ.obj A)
  inv_hom : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S) U (x : (Φ.obj A).sections U),
    (inv A).app U ((hom A).app U x) = x
  hom_inv : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S) U (x : (Ψ.obj A).sections U),
    (hom A).app U ((inv A).app U x) = x
  hom_map : ∀ {S' S : CSManifold.{u}} {f : Hom S' S} {A' : Collar.Over I X S'}
    {A : Collar.Over I X S} (φ : Map f (refl A') (refl A)) U x,
      (hom A').app _ ((Φ.map φ).app U x) = (Ψ.map φ).app U ((hom A).app U x)
  hom_act : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over I X S} (B : Bordism.Over A₀ A₁)
    U x e, (hom A₁).app U ((Φ.act B).app U x e) = (Ψ.act B).app U x ((hom A₀).app U e)
  hom_union : ∀ {S : CSManifold.{u}} {A C D : Collar.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) U x y, (hom D).app U ((Φ.union w).app U x y) =
      (Ψ.union w).app U ((hom A).app U x) ((hom C).app U y)
  hom_unit : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S) (h : IsEmpty A.1.core.space),
    (hom A).app ⊤ (Φ.unit A h) = Ψ.unit A h

/-- The groupoid of field theories: a category whose morphisms are the isomorphisms. -/
instance : CategoryTheory.Category (FieldTheory T I X g) where
  Hom := Iso
  id _ :=
    { hom := fun _ => .id _
      inv := fun _ => .id _
      inv_hom := fun _ _ _ => rfl
      hom_inv := fun _ _ _ => rfl
      hom_map := fun _ _ _ => rfl
      hom_act := fun _ _ _ _ => rfl
      hom_union := fun _ _ _ _ => rfl
      hom_unit := fun _ _ => rfl }
  comp e e' :=
    { hom := fun A => (e'.hom A).comp (e.hom A)
      inv := fun A => (e.inv A).comp (e'.inv A)
      inv_hom := fun A U x => (congrArg _ (e'.inv_hom A U _)).trans (e.inv_hom A U x)
      hom_inv := fun A U x => (congrArg _ (e.hom_inv A U _)).trans (e'.hom_inv A U x)
      hom_map := fun φ U x => (congrArg _ (e.hom_map φ U x)).trans (e'.hom_map φ U _)
      hom_act := fun B U x y => (congrArg _ (e.hom_act B U x y)).trans (e'.hom_act B U x _)
      hom_union := fun w U x y => (congrArg _ (e.hom_union w U x y)).trans (e'.hom_union w U _ _)
      hom_unit := fun A h => (congrArg _ (e.hom_unit A h)).trans (e'.hom_unit A h) }

/-- The pullback along a smooth map `h` as a functor between the groupoids of field theories: the
maps of collars and bordisms to `Y` are composed with `h`, in a field theory as in an
isomorphism. On objects it is, up to isomorphism, the composition of a field theory with the functor
from the bordisms over `Y` to those over `X` that `h` induces
(`FurtherTheory.FieldTheory.nonempty_pullback_iso_iff`).

See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: the dimension is `2|1` alone, in the source it is any `d|δ`; the field theories may be twisted, those of the source at this place are not; a theory twisted by `T` along `g` is taken to one twisted by `T` along the composite of `h` and `g`; the morphisms of field theories are their isomorphisms. -/
def pullbackFunctor (h : C^∞⟮J, Y; I, X⟯) : FieldTheory T I X g ⥤ FieldTheory T J Y (g.comp h) where
  obj Φ :=
    { obj := fun A => Φ.obj (A.push h)
      map := fun φ => Φ.map (φ.push h)
      isPullback_map := fun φ => Φ.isPullback_map (φ.push h)
      map_id := fun φ => Φ.map_id (φ.push h)
      map_comp := fun φ ψ χ => Φ.map_comp (φ.push h) (ψ.push h) (χ.push h)
      map_flip := fun φ => Φ.map_flip (φ.push h)
      act := fun B => Φ.act (B.push h)
      one_act := fun A => Φ.one_act (A.push h)
      glue_act := fun k => Φ.glue_act (k.push h)
      map_act := fun φ φ₀ φ₁ => Φ.map_act (φ.push h) (φ₀.push h) (φ₁.push h)
      union := fun w => Φ.union (w.push h)
      isTensor_union := fun w => Φ.isTensor_union (w.push h)
      union_comm := fun w w' => Φ.union_comm (w.push h) (w'.push h)
      union_assoc := fun w₁₂ w w₂₃ w' =>
        Φ.union_assoc (w₁₂.push h) (w.push h) (w₂₃.push h) (w'.push h)
      map_union := fun w' w φ ψ χ =>
        Φ.map_union (w'.push h) (w.push h) (φ.push h) (ψ.push h) (χ.push h)
      act_union := fun w w₀ w₁ => Φ.act_union (w.push h) (w₀.push h) (w₁.push h)
      unit := fun A => Φ.unit (A.push h)
      isFreeOn_unit := fun A => Φ.isFreeOn_unit (A.push h)
      map_unit := fun φ => Φ.map_unit (φ.push h)
      unit_union := fun w hA φ => Φ.unit_union (w.push h) hA (φ.push h) }
  map e :=
    { hom := fun A => e.hom (A.push h)
      inv := fun A => e.inv (A.push h)
      inv_hom := fun A => e.inv_hom (A.push h)
      hom_inv := fun A => e.hom_inv (A.push h)
      hom_map := fun φ => e.hom_map (φ.push h)
      hom_act := fun B => e.hom_act (B.push h)
      hom_union := fun w => e.hom_union (w.push h)
      hom_unit := fun A => e.hom_unit (A.push h) }

/-- The pullback of a field theory along a smooth map `h`: the maps of collars and bordisms to `Y`
are composed with `h`.  This is the value on objects of the functor `pullbackFunctor`.  As a natural
transformation it is the field theory precomposed with the functor of bordisms that belongs to `h`
(`FurtherTheory.FieldTheory.nonempty_pullback_iso_iff`).

See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: this is the functor of the source on field theories alone; isomorphisms of field theories are pulled back by restricting them to the objects over `Y`, which is what `pullbackFunctor` does. -/
def pullback (Φ : FieldTheory T I X g) (h : C^∞⟮J, Y; I, X⟯) : FieldTheory T J Y (g.comp h) :=
  (pullbackFunctor h).obj Φ

section Concordance

variable (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
  (U : Opens ℝ)

/-- The inclusion of the part of the cylinder `X × ℝ` over an open set `U` of `ℝ`. -/
def bandInclusion : C^∞⟮I.prod 𝓘(ℝ), X × U; I.prod 𝓘(ℝ), X × ℝ⟯ :=
  ⟨fun p => (p.1, p.2), contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)⟩

/-- The projection of the part of the cylinder over an open set `U` of `ℝ`. -/
def bandProjection : C^∞⟮I.prod 𝓘(ℝ), X × U; I, X⟯ :=
  ⟨Prod.fst, contMDiff_fst⟩

end Concordance

/-- Two field theories over `X` are concordant if a field theory over `X × ℝ` restricts to theories
isomorphic to their pullbacks along the projections over `X × (1, ∞)` and `X × (-∞, -1)`.
Equivalently, a field theory over `X × ℝ` restricts to theories isomorphic to them at two times
(`FurtherTheory.FieldTheory.isConcordant_iff_exists_slices`).

See more: stolz-teichner-supersymmetric-field-theories p.10 -/
def IsConcordant {T : Twist.{u} 𝓘(ℝ, Unit) Unit} (Φ Ψ : FieldTheory T I X) : Prop :=
  ∃ Θ : FieldTheory T (I.prod 𝓘(ℝ)) (X × ℝ),
    Nonempty (Iso (Θ.pullback (bandInclusion I X ⟨Ioi 1, isOpen_Ioi⟩))
      (Φ.pullback (bandProjection I X ⟨Ioi 1, isOpen_Ioi⟩))) ∧
    Nonempty (Iso (Θ.pullback (bandInclusion I X ⟨Iio (-1), isOpen_Iio⟩))
      (Ψ.pullback (bandProjection I X ⟨Iio (-1), isOpen_Iio⟩)))

end FieldTheory

end FurtherTheory
