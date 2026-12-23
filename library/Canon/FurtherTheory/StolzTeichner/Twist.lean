/-
Twists of super Euclidean field theories.
-/
import Canon.FurtherTheory.StolzTeichner.Bordism
import Canon.FurtherTheory.StolzTeichner.ModuleSheaf
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermOver

/-!
# Twists

The bordism category over a manifold `X` consists of the collars and bordisms with a smooth map to
`X`.  A twist over `X` is a functor from it to topological algebras and their bimodules, in families
and compatible with disjoint unions.  It is given by the bimodules `T(B)` of the bordisms; the
algebra of a collar is the bimodule of its identity bordism.

## Main definitions

* `FurtherTheory.Collar.Over I X S`, `FurtherTheory.Bordism.Over A₀ A₁`: collars and bordisms with a
  map to `X`, with their maps, gluings and disjoint unions.
* `FurtherTheory.Twist I X`: twists on the super Euclidean bordism category over `X`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {S'' S' S : CSManifold.{u}}

variable (I X) in
/-- The collars over `S` with a smooth map to the manifold `X`. -/
def Collar.Over (S : CSManifold.{u}) : Type _ :=
  Σ Y : Collar S, Y.total.SmoothMap I X

/-- A bordism over `X` between collars over `X`: a bordism with a smooth map of its surface to the
manifold `X` that restricts to the maps of the collars near their cores.

See more: stolz-teichner-supersymmetric-field-theories p.33
Convention: the maps to `X` are compared near the cores of the collars only; on smaller neighbourhoods of the cores, which give an isomorphic bordism, they agree everywhere. -/
structure Bordism.Over (A₀ A₁ : Collar.Over I X S) extends Bordism A₀.1 A₁.1 where
  /-- The map to `X`. -/
  toTarget : surface.total.SmoothMap I X
  isOver_incoming : toBordism.incoming.IsOver A₀.2 toTarget
  isOver_outgoing : toBordism.outgoing.IsOver A₁.2 toTarget

namespace Bordism.Over

variable {A₀' A₁' : Collar.Over I X S'} {A₀ A₁ A₂ C₀ C₁ D₀ D₁ : Collar.Over I X S}

/-- A map of bordisms over `X`: a map of bordisms over a morphism `f` of parameter spaces that is
bijective on the fibres of the cores and compatible with the maps to `X`.

See more: stolz-teichner-supersymmetric-field-theories p.33
See more: stolz-teichner-supersymmetric-field-theories p.21
Convention: over one parameter space bordisms and their maps form a groupoid, as on p.21; so a map over a morphism of parameter spaces has to be bijective on the fibres, which makes its source a pullback of its target. -/
structure Map (f : Hom S' S) (B' : Over A₀' A₁') (B : Over A₀ A₁) extends
    Bordism.Map f B'.toBordism B.toBordism where
  isFibrewise : toMap.IsFibrewise
  isOver : onSurface.IsOver B'.toTarget B.toTarget

/-- The identity bordism of a collar over `X`. -/
def refl (A : Collar.Over I X S) : Over A A :=
  ⟨.refl A.1, A.2, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- A way to glue a bordism over `X` from two others, given by the maps of their surfaces.

See more: stolz-teichner-supersymmetric-field-theories p.22
Convention: two bordisms have a composite, which is unique up to exactly one isomorphism but depends on the neighbourhoods that are glued; so gluing is a relation between three bordisms. -/
structure Gluing (B₁ : Over A₀ A₁) (B₂ : Over A₁ A₂) (B : Over A₀ A₂) where
  /-- The map of the first bordism. -/
  first : Germ B₁.core B.core
  /-- The map of the second bordism. -/
  second : Germ B₂.core B.core
  isGluing : IsGluing first second
  isOver_first : first.IsOver B₁.toTarget B.toTarget
  isOver_second : second.IsOver B₂.toTarget B.toTarget

/-- A way to see a bordism over `X` as the disjoint union of two others.

See more: stolz-teichner-supersymmetric-field-theories p.22 -/
structure Union (B : Over A₀ A₁) (C : Over C₀ C₁) (D : Over D₀ D₁) where
  /-- The map of the first bordism. -/
  left : Bordism.Map (.id S) B.toBordism D.toBordism
  /-- The map of the second bordism. -/
  right : Bordism.Map (.id S) C.toBordism D.toBordism
  isUnion : left.IsUnion right
  isOver_left : left.onSurface.IsOver B.toTarget D.toTarget
  isOver_right : right.onSurface.IsOver C.toTarget D.toTarget

end Bordism.Over

namespace ModuleSheaf

variable {S : CSManifold.{u}}

/-- A section is homogeneous of degree `p` modulo two. -/
def HasDegree (V : ModuleSheaf S) {U : Opens S.space} (x : V.sections U) (p : ℕ) : Prop :=
  V.parity U x = (-1 : ℤ) ^ p • x

/-- A family is free on the global section `e`: the multiples of `e` identify the functions on every
open set with the sections. -/
def IsFreeOn (V : ModuleSheaf S) (e : V.sections ⊤) : Prop :=
  ∀ U, @IsHomeomorph _ _ (S.functionsTopology U) _ fun a : S.functions U =>
    a • V.restrict (le_top : U ≤ ⊤) e

/-- For a right action `r` of a family of algebras `A` on `V` and a left action `l` on `V'`, the
bilinear map `m` makes `W` the completed tensor product of `V` and `V'` over `A`: it is universal
among the bilinear maps for which `A` may be moved from one argument to the other.

See more: stolz-teichner-supersymmetric-field-theories p.52 -/
def Bilinear.IsTensorOver {A V V' W : ModuleSheaf S} (m : Bilinear V V' W) (r : Bilinear V A V)
    (l : Bilinear A V' V') : Prop :=
  (∀ U x a y, m.app U (r.app U x a) y = m.app U x (l.app U a y)) ∧
    ∀ (W' : ModuleSheaf S) (b : Bilinear V V' W'),
      (∀ U x a y, b.app U (r.app U x a) y = b.app U x (l.app U a y)) →
        ∃! L : Hom (.id S) W W', ∀ U x y, L.app U (m.app U x y) = b.app U x y

end ModuleSheaf

open ModuleSheaf Bordism.Over

variable (I X) in
/-- A twist over the manifold `X`: a functor from the super Euclidean bordism category over `X` to
topological algebras and bimodules, in families over all supermanifolds, symmetric monoidal and
preserving flips.  It assigns to a bordism a family of vector spaces, which is pulled back along
maps of bordisms.  Gluing multiplies sections: this makes the family of the identity bordism of a
collar an algebra, with the unit `one`, which acts on the families of the bordisms that start or end
at the collar, and the family of a glued bordism is the tensor product over the algebra of the
collar in the middle.  Disjoint unions go to tensor products, homogeneous sections that pass each
other changing the sign.

See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.52
Convention: maps of bordisms over `X` are bijective on the fibres of the cores, so that the families of vector spaces are pulled back along all of them. -/
structure Twist where
  /-- The family of vector spaces of a bordism. -/
  obj : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over I X S}, Bordism.Over A₀ A₁ → ModuleSheaf S
  /-- The pullback of sections along a map of bordisms. -/
  map : ∀ {S' S : CSManifold.{u}} {f : Hom S' S} {A₀' A₁' : Collar.Over I X S'}
    {A₀ A₁ : Collar.Over I X S} {B' : Bordism.Over A₀' A₁'} {B : Bordism.Over A₀ A₁},
      Map f B' B → BaseChange f (obj B) (obj B')
  isPullback_map : ∀ {S' S : CSManifold.{u}} {f : Hom S' S} {A₀' A₁' : Collar.Over I X S'}
    {A₀ A₁ : Collar.Over I X S} {B' : Bordism.Over A₀' A₁'} {B : Bordism.Over A₀ A₁}
    (φ : Map f B' B), (map φ).IsPullback
  map_id : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over I X S} {B : Bordism.Over A₀ A₁}
    (φ : Map (.id S) B B), φ.toMap = .id _ → ∀ U x, (map φ).app U x = x
  map_comp : ∀ {S'' S' S : CSManifold.{u}} {g : Hom S'' S'} {f : Hom S' S}
    {A₀'' A₁'' : Collar.Over I X S''} {A₀' A₁' : Collar.Over I X S'} {A₀ A₁ : Collar.Over I X S}
    {B'' : Bordism.Over A₀'' A₁''} {B' : Bordism.Over A₀' A₁'} {B : Bordism.Over A₀ A₁}
    (φ : Map f B' B) (ψ : Map g B'' B') (χ : Map (f.comp g) B'' B),
    χ.toMap = φ.toMap.comp ψ.toMap → ∀ U x, (map χ).app U x = (map ψ).app _ ((map φ).app U x)
  map_flip : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over I X S} {B : Bordism.Over A₀ A₁}
    (φ : Map S.flip B B), φ.toMap = B.flip → ∀ U x, (map φ).app U x = (obj B).parity U x
  /-- The multiplication of sections by gluing. -/
  glue : ∀ {S : CSManifold.{u}} {A₀ A₁ A₂ : Collar.Over I X S} {B₁ : Bordism.Over A₀ A₁}
    {B₂ : Bordism.Over A₁ A₂} {B : Bordism.Over A₀ A₂},
      Gluing B₁ B₂ B → Bilinear (obj B₂) (obj B₁) (obj B)
  isTensorOver_glue : ∀ {S : CSManifold.{u}} {A₀ A₁ A₂ : Collar.Over I X S}
    {B₁ : Bordism.Over A₀ A₁} {B₂ : Bordism.Over A₁ A₂} {B : Bordism.Over A₀ A₂}
    (g : Gluing B₁ B₂ B) (r : Gluing (refl A₁) B₂ B₂) (l : Gluing B₁ (refl A₁) B₁),
    r.second = .id _ → l.first = .id _ → (glue g).IsTensorOver (glue r) (glue l)
  glue_assoc : ∀ {S : CSManifold.{u}} {A₀ A₁ A₂ A₃ : Collar.Over I X S} {B₁ : Bordism.Over A₀ A₁}
    {B₂ : Bordism.Over A₁ A₂} {B₃ : Bordism.Over A₂ A₃} {B₁₂ : Bordism.Over A₀ A₂}
    {B₂₃ : Bordism.Over A₁ A₃} {B : Bordism.Over A₀ A₃} (g₁₂ : Gluing B₁ B₂ B₁₂)
    (g : Gluing B₁₂ B₃ B) (g₂₃ : Gluing B₂ B₃ B₂₃) (g' : Gluing B₁ B₂₃ B),
    g.first.comp g₁₂.first = g'.first → g.first.comp g₁₂.second = g'.second.comp g₂₃.first →
    g.second = g'.second.comp g₂₃.second → ∀ U x y z,
      (glue g).app U z ((glue g₁₂).app U y x) = (glue g').app U ((glue g₂₃).app U z y) x
  map_glue : ∀ {S' S : CSManifold.{u}} {f : Hom S' S} {A₀' A₁' A₂' : Collar.Over I X S'}
    {A₀ A₁ A₂ : Collar.Over I X S} {B₁' : Bordism.Over A₀' A₁'} {B₂' : Bordism.Over A₁' A₂'}
    {B' : Bordism.Over A₀' A₂'} {B₁ : Bordism.Over A₀ A₁} {B₂ : Bordism.Over A₁ A₂}
    {B : Bordism.Over A₀ A₂} (g' : Gluing B₁' B₂' B') (g : Gluing B₁ B₂ B) (φ₁ : Map f B₁' B₁)
    (φ₂ : Map f B₂' B₂) (φ : Map f B' B), φ.onSurface.comp g'.first = g.first.comp φ₁.onSurface →
    φ.onSurface.comp g'.second = g.second.comp φ₂.onSurface → ∀ U x y,
      (map φ).app U ((glue g).app U x y) = (glue g').app _ ((map φ₂).app U x) ((map φ₁).app U y)
  /-- The unit of the algebra of a collar. -/
  one : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S), (obj (refl A)).sections ⊤
  map_one : ∀ {S' S : CSManifold.{u}} {f : Hom S' S} {A' : Collar.Over I X S'}
    {A : Collar.Over I X S} (φ : Map f (refl A') (refl A)), (map φ).app ⊤ (one A) = one A'
  one_glue : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over I X S} {B : Bordism.Over A₀ A₁}
    (g : Gluing B (refl A₁) B), g.first = .id _ → ∀ U x,
      (glue g).app U ((obj (refl A₁)).restrict le_top (one A₁)) x = x
  glue_one : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over I X S} {B : Bordism.Over A₀ A₁}
    (g : Gluing (refl A₀) B B), g.second = .id _ → ∀ U x,
      (glue g).app U x ((obj (refl A₀)).restrict le_top (one A₀)) = x
  /-- The multiplication of sections by disjoint union. -/
  union : ∀ {S : CSManifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : Collar.Over I X S} {B : Bordism.Over A₀ A₁}
    {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁},
      Union B C D → Bilinear (obj B) (obj C) (obj D)
  isTensor_union : ∀ {S : CSManifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : Collar.Over I X S}
    {B : Bordism.Over A₀ A₁} {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁} (w : Union B C D),
      (union w).IsTensor
  union_comm : ∀ {S : CSManifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : Collar.Over I X S}
    {B : Bordism.Over A₀ A₁} {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁} (w : Union B C D)
    (w' : Union C B D), w.left = w'.right → w.right = w'.left → ∀ U x y p q,
      (obj B).HasDegree x p → (obj C).HasDegree y q →
        (union w).app U x y = (-1 : ℤ) ^ (p * q) • (union w').app U y x
  union_assoc : ∀ {S : CSManifold.{u}} {A₁ C₁ A₂ C₂ A₃ C₃ A₁₂ C₁₂ A₂₃ C₂₃ A C : Collar.Over I X S}
    {B₁ : Bordism.Over A₁ C₁} {B₂ : Bordism.Over A₂ C₂} {B₃ : Bordism.Over A₃ C₃}
    {B₁₂ : Bordism.Over A₁₂ C₁₂} {B₂₃ : Bordism.Over A₂₃ C₂₃} {B : Bordism.Over A C}
    (w₁₂ : Union B₁ B₂ B₁₂) (w : Union B₁₂ B₃ B) (w₂₃ : Union B₂ B₃ B₂₃) (w' : Union B₁ B₂₃ B),
    w.left.comp w₁₂.left = w'.left → w.left.comp w₁₂.right = w'.right.comp w₂₃.left →
    w.right = w'.right.comp w₂₃.right → ∀ U x y z,
      (union w).app U ((union w₁₂).app U x y) z = (union w').app U x ((union w₂₃).app U y z)
  map_union : ∀ {S' S : CSManifold.{u}} {f : Hom S' S}
    {A₀' A₁' C₀' C₁' D₀' D₁' : Collar.Over I X S'} {A₀ A₁ C₀ C₁ D₀ D₁ : Collar.Over I X S}
    {B' : Bordism.Over A₀' A₁'} {C' : Bordism.Over C₀' C₁'} {D' : Bordism.Over D₀' D₁'}
    {B : Bordism.Over A₀ A₁} {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁}
    (w' : Union B' C' D') (w : Union B C D) (φ : Map f B' B) (ψ : Map f C' C) (χ : Map f D' D),
    χ.toMap.comp w'.left = w.left.comp φ.toMap → χ.toMap.comp w'.right = w.right.comp ψ.toMap →
    ∀ U x y, (map χ).app U ((union w).app U x y) =
      (union w').app _ ((map φ).app U x) ((map ψ).app U y)
  glue_union : ∀ {S : CSManifold.{u}} {A₀ A₁ A₂ C₀ C₁ C₂ D₀ D₁ D₂ : Collar.Over I X S}
    {B₁ : Bordism.Over A₀ A₁} {B₂ : Bordism.Over A₁ A₂} {B : Bordism.Over A₀ A₂}
    {C₁' : Bordism.Over C₀ C₁} {C₂' : Bordism.Over C₁ C₂} {C : Bordism.Over C₀ C₂}
    {D₁' : Bordism.Over D₀ D₁} {D₂' : Bordism.Over D₁ D₂} {D : Bordism.Over D₀ D₂}
    (g : Gluing B₁ B₂ B) (g' : Gluing C₁' C₂' C) (k : Gluing D₁' D₂' D) (w₁ : Union B₁ C₁' D₁')
    (w₂ : Union B₂ C₂' D₂') (w : Union B C D),
    w.left.onSurface.comp g.first = k.first.comp w₁.left.onSurface →
    w.left.onSurface.comp g.second = k.second.comp w₂.left.onSurface →
    w.right.onSurface.comp g'.first = k.first.comp w₁.right.onSurface →
    w.right.onSurface.comp g'.second = k.second.comp w₂.right.onSurface → ∀ U x₁ y₁ x₂ y₂ p q,
      (obj B₁).HasDegree x₁ p → (obj C₂').HasDegree y₂ q →
        (glue k).app U ((union w₂).app U x₂ y₂) ((union w₁).app U x₁ y₁) = (-1 : ℤ) ^ (p * q) •
          (union w).app U ((glue g).app U x₂ x₁) ((glue g').app U y₂ y₁)
  isFreeOn_one : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S), IsEmpty A.1.core.space →
    (obj (refl A)).IsFreeOn (one A)
  one_union : ∀ {S : CSManifold.{u}} {A A₀ A₁ C₀ C₁ : Collar.Over I X S} {B : Bordism.Over A₀ A₁}
    {C : Bordism.Over C₀ C₁} (w : Union (refl A) B C) (φ : Map (.id S) B C),
    IsEmpty A.1.core.space → φ.toMap = w.right → ∀ U x,
      (map φ).app U ((union w).app U ((obj (refl A)).restrict le_top (one A)) x) = x

end FurtherTheory
