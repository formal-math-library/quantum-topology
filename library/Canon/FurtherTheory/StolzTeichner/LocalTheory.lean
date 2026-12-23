import Canon.FurtherTheory.StolzTeichner.SmoothDoubleCategory

/-!
# Local field theories

A local field theory of dimension `2|1` over a manifold `X` is a functor on the double category of
super Euclidean bordisms over `X`. Like other field theories it is twisted: its degree `n` says by
which twist. Stolz and Teichner leave open what the values of local theories are and how the twists
of degree `n` are extended to bordisms with corners. Both are therefore data here.

## Main definitions

* `FurtherTheory.TwistFamily`: targets of local field theories with a family of twists.
* `FurtherTheory.TwistedTheory`: twisted field theories on any category of bordisms, with their
  groupoid.
* `FurtherTheory.LocalTheory`, `FurtherTheory.ClosedTheory`: the local field theories over a
  manifold, and those on closed bordisms only, to which local ones restrict.
-/

open CategoryTheory Opposite Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- A smooth manifold without boundary, of finite dimension, Hausdorff and second countable. -/
structure TargetManifold : Type 1 where
  /-- The vector space of the model. -/
  E : Type
  [normedAddCommGroup : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  /-- The space on which the manifold is modelled. -/
  H : Type
  [topologicalSpaceModel : TopologicalSpace H]
  /-- The model. -/
  I : ModelWithCorners ℝ E H
  [boundaryless : I.Boundaryless]
  /-- The points. -/
  X : Type
  [topologicalSpace : TopologicalSpace X]
  [chartedSpace : ChartedSpace H X]
  [isManifold : IsManifold I ∞ X]
  [t2Space : T2Space X]
  [secondCountableTopology : SecondCountableTopology X]

namespace TargetManifold

attribute [instance] normedAddCommGroup normedSpace finiteDimensional topologicalSpaceModel
  boundaryless topologicalSpace chartedSpace isManifold t2Space secondCountableTopology

/-- The smooth maps between two manifolds. -/
abbrev Map (Y X : TargetManifold) : Type :=
  C^∞⟮Y.I, Y.X; X.I, X.X⟯

/-- The point. -/
def point : TargetManifold where
  E := Unit
  H := Unit
  I := 𝓘(ℝ, Unit)
  X := Unit

/-- The map to the point. -/
def toPoint (X : TargetManifold) : Map X point :=
  .const ()

/-- The part of the cylinder `X × ℝ` over an open set of `ℝ`. -/
def band (X : TargetManifold) (U : Opens ℝ) : TargetManifold where
  E := X.E × ℝ
  H := ModelProd X.H ℝ
  I := X.I.prod 𝓘(ℝ)
  X := X.X × U

/-- The cylinder `X × ℝ`. -/
def cylinder (X : TargetManifold) : TargetManifold where
  E := X.E × ℝ
  H := ModelProd X.H ℝ
  I := X.I.prod 𝓘(ℝ)
  X := X.X × ℝ

/-- The inclusion of a part of the cylinder. -/
def bandInclusion (X : TargetManifold) (U : Opens ℝ) : Map (X.band U) X.cylinder :=
  FieldTheory.bandInclusion X.I X.X U

/-- The projection of a part of the cylinder to the manifold. -/
def bandProjection (X : TargetManifold) (U : Opens ℝ) : Map (X.band U) X :=
  FieldTheory.bandProjection X.I X.X U

theorem flip_comp_self (M : CSManifold.{0}) : M.flip.comp M.flip = .id M :=
  CSManifold.Hom.ext_onGlobal fun a => by
    rw [CSManifold.Hom.onGlobal_comp]
    have h : ∀ a, M.flip.onGlobal a = (M.functions ⊤).parity a := fun a => M.restrict_refl _ _
    rw [h, h, (M.functions ⊤).parity_parity]
    exact (M.restrict_refl _ _).symm

theorem germ_flip_comp_self {M : CSManifold.{0}} (A : Set M.space) :
    (CSManifold.Germ.flip A).comp (.flip A) = .id A := by
  refine Quot.sound ⟨⊤, fun x _ => CSManifold.LocalHom.mem_domain_comp.2 ⟨trivial, trivial⟩,
    le_top, fun _ _ => trivial, ?_⟩
  refine (CSManifold.LocalHom.comp_map_comp_lift (.ofHom M.flip) (.ofHom M.flip) (M.incl ⊤)
    (fun x => CSManifold.LocalHom.mem_domain_comp.2 ⟨trivial, trivial⟩) (fun _ => trivial)
    fun _ => trivial).trans ?_
  have e : ∀ {L : CSManifold.{0}} (f : CSManifold.Hom L M) (h : ∀ t, f t ∈ (⊤ : Opens M.space)),
      (CSManifold.LocalHom.ofHom M.flip).map.comp (f.lift h) = M.flip.comp f := fun f h =>
    congrArg M.flip.comp (CSManifold.incl_comp_lift f h)
  refine (e _ _).trans ((congrArg M.flip.comp (e _ _)).trans ?_)
  refine (congrArg (CSManifold.Hom.comp · (M.incl ⊤)) (flip_comp_self M)).trans ?_
  exact (CSManifold.incl_comp_inclusion le_top).symm

/-- The super Euclidean bordisms with corners over a manifold. -/
def bordisms (X : TargetManifold) : ShapedCategory where
  carrier := LocalBordism.{0} X.I X.X
  toShape := LocalBordism.toShape X.I X.X
  flip := LocalBordism.flip
  map_flip _ := rfl
  flip_flip _ := LocalBordism.Hom.ext (Prod.ext (flip_comp_self _) rfl)
    (germ_flip_comp_self _)
  flip_comp φ := LocalBordism.Hom.ext
    (Prod.ext (CSManifold.comp_flip (BordismShape.onParam φ.base))
      ((Category.id_comp φ.base.2).trans (Category.comp_id φ.base.2).symm))
    (CSManifold.Germ.comp_flip φ.germ)

/-- The functor between the bordisms that belongs to a smooth map. -/
def push {Y X : TargetManifold} (g : Map Y X) : Y.bordisms.Functor X.bordisms where
  toFunctor := LocalBordism.push g
  comp_toShape := rfl
  map_flip _ := rfl

/-- The bordisms over a manifold that are closed in the first direction, as a full subcategory. -/
def ClosedBordism (X : TargetManifold) : Type 1 :=
  {B : LocalBordism.{0} X.I X.X // B.IsClosed}

instance (X : TargetManifold) : Category.{0} (ClosedBordism X) where
  Hom B B' := B.1 ⟶ B'.1
  id B := 𝟙 B.1
  comp f g := CategoryStruct.comp (obj := LocalBordism.{0} X.I X.X) f g
  id_comp f := Category.id_comp (obj := LocalBordism.{0} X.I X.X) f
  comp_id f := Category.comp_id (obj := LocalBordism.{0} X.I X.X) f
  assoc f g h := Category.assoc (obj := LocalBordism.{0} X.I X.X) f g h

/-- The bordisms that are closed in the first direction. -/
def closedBordisms (X : TargetManifold) : ShapedCategory where
  carrier := ClosedBordism X
  toShape :=
    { obj := fun B => B.1.shape
      map := fun f => LocalBordism.Hom.base f }
  flip B := B.1.flip
  map_flip _ := rfl
  flip_flip B := X.bordisms.flip_flip B.1
  flip_comp f := X.bordisms.flip_comp f

/-- The inclusion of the closed bordisms. -/
def inclusion (X : TargetManifold) : X.closedBordisms.Functor X.bordisms where
  obj B := B.1
  map f := f
  comp_toShape := rfl
  map_flip _ := rfl

/-- The functor between the closed bordisms that belongs to a smooth map. -/
def pushClosed {Y X : TargetManifold} (g : Map Y X) :
    Y.closedBordisms.Functor X.closedBordisms where
  obj B := ⟨(LocalBordism.push g).obj B.1, B.2⟩
  map f := (LocalBordism.push g).map f
  comp_toShape := rfl
  map_flip _ := rfl

/-- The inclusion of the marked closed bordisms. -/
def inclusionMarked (X : TargetManifold) : X.closedBordisms.marked.Functor X.bordisms.marked where
  obj x := ⟨x.1.1, x.2⟩
  map f := ⟨f.1, f.2⟩
  comp_toShape := rfl
  map_flip _ := rfl

end TargetManifold

/-- The composite of two functors over the shapes. -/
def ShapedCategory.Functor.comp {A B C : ShapedCategory} (F : A.Functor B) (G : B.Functor C) :
    A.Functor C where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  comp_toShape := (congrArg (F.toFunctor ⋙ ·) G.comp_toShape).trans F.comp_toShape
  map_flip x := (congrArg G.map (F.map_flip x)).trans (G.map_flip _)

theorem isHomLift_id_comp {C B : Type*} [Category C] [Category B] (p : C ⥤ B) {s : B} {x y z : C}
    {f : x ⟶ y} {g : y ⟶ z} (hf : p.IsHomLift (𝟙 s) f) (hg : p.IsHomLift (𝟙 s) g) :
    p.IsHomLift (𝟙 s) (f ≫ g) := by
  have h : p.IsHomLift (𝟙 s ≫ 𝟙 s) (f ≫ g) := inferInstance
  rwa [Category.id_comp] at h

/-- An isomorphism of functors over the shapes: one over the identities of all shapes. -/
structure ShapedCategory.Functor.Iso {A B : ShapedCategory} (F G : A.Functor B) extends
    F.toFunctor ≅ G.toFunctor where
  isHomLift : ∀ x, B.toShape.IsHomLift (𝟙 (A.toShape.obj x)) (hom.app x)

/-- The functor `T` is constant, its values being units: for each object `x` there is an arrow,
natural in `x`, from `T(x)` to an object without labels. -/
structure ShapedCategory.Functor.IsUnit {A B : ShapedCategory} (T : A.Functor B) where
  /-- The object without labels. -/
  empty : A.carrier → B.carrier
  /-- The arrow. -/
  toEmpty : ∀ x, T.obj x ⟶ empty x
  isHomLift : ∀ x, B.toShape.IsHomLift ((A.toShape.obj x).labels.map
    (FinPointed.ofPartial (m := 0) (n := (A.toShape.obj x).size) Fin.elim0).op) (toEmpty x)
  exists_empty : ∀ {x y : A.carrier} (f : x ⟶ y), ∃ g : empty x ⟶ empty y,
    T.map f ≫ toEmpty y = toEmpty x ≫ g

/-- A target for local field theories with any family of twists `Tⁿ`, for integers `n`, and their
products. That these are the twists by which degrees are defined is no part of it, but is asked for
in `FurtherTheory.LocalPowers`.

A twisted theory is a map from the constant functor to the twist, which need not be invertible. The
double category `cover` stands for such maps from the unit of the target to its objects, so that a
twisted theory is a lift of the twist to it. It is further data, as the target is known up to
invertible maps only. -/
structure TwistFamily where
  /-- The target. -/
  target : SmoothDoubleCategory
  /-- The maps from the unit of the target to its objects. -/
  cover : SmoothDoubleCategory
  /-- The target of such a map. -/
  proj : cover.toShapedCategory.Functor target.toShapedCategory
  /-- The twist of degree `n`. -/
  twist : ℤ → TargetManifold.point.bordisms.Functor target.toShapedCategory
  /-- The twist of degree `0` is constant. -/
  isUnit : (twist 0).IsUnit
  /-- The product of the twists of degrees `m` and `n`. -/
  product : ℤ → ℤ → TargetManifold.point.bordisms.Functor target.toShapedCategory
  /-- It is their tensor product. -/
  tensor : ∀ m n, (twist m).Tensor (twist n) (product m n)

/-- A field theory twisted by `T` on a category `A` of bordisms with a functor `G` to the bordisms
over the point: a functor on `A` that lifts the twist.

See more: stolz-teichner-supersymmetric-field-theories p.53 -/
structure TwistedTheory (D : TwistFamily) {A : ShapedCategory}
    (G : A.Functor TargetManifold.point.bordisms)
    (T : TargetManifold.point.bordisms.Functor D.target.toShapedCategory) where
  /-- The functor. -/
  functor : A.Functor D.cover.toShapedCategory
  /-- The isomorphism of its composite with the projection and the twist. -/
  iso : (functor.comp D.proj).Iso (G.comp T)

namespace TwistedTheory

variable {D : TwistFamily} {A A' : ShapedCategory}
  {G : A.Functor TargetManifold.point.bordisms}
  {T T' : TargetManifold.point.bordisms.Functor D.target.toShapedCategory}

/-- An isomorphism of twisted field theories: a natural transformation over the identities of the
shapes, which is therefore invertible, compatible with the twist. -/
@[ext]
structure Hom (Φ Ψ : TwistedTheory D G T) where
  /-- The natural transformation. -/
  app : Φ.functor.toFunctor ⟶ Ψ.functor.toFunctor
  isHomLift : ∀ B, D.cover.toShape.IsHomLift (𝟙 (A.toShape.obj B)) (app.app B)
  w : ∀ B, D.proj.map (app.app B) ≫ Ψ.iso.hom.app B = Φ.iso.hom.app B

/-- The groupoid of twisted field theories. -/
instance : Category (TwistedTheory D G T) where
  Hom := Hom
  id Φ :=
    { app := 𝟙 _
      isHomLift := fun B => by
        have h := congrArg (fun F : A.carrier ⥤ BordismShape.{0} => F.obj B) Φ.functor.comp_toShape
        exact IsHomLift.id h
      w := fun B => by
        refine (congrArg (· ≫ Φ.iso.hom.app B) (D.proj.map_id (Φ.functor.obj B))).trans ?_
        exact Category.id_comp _ }
  comp {_ _ Θ} f g :=
    { app := f.app ≫ g.app
      isHomLift := fun B => isHomLift_id_comp _ (f.isHomLift B) (g.isHomLift B)
      w := fun B => by
        refine (congrArg (· ≫ Θ.iso.hom.app B)
          (D.proj.map_comp (f.app.app B) (g.app.app B))).trans ?_
        exact (Category.assoc _ _ _).trans ((congrArg _ (g.w B)).trans (f.w B)) }
  id_comp f := Hom.ext (Category.id_comp f.app)
  comp_id f := Hom.ext (Category.comp_id f.app)
  assoc f g h := Hom.ext (Category.assoc f.app g.app h.app)

/-- The composite of twisted field theories with a functor of bordisms. -/
def precomp (D : TwistFamily) (G : A.Functor TargetManifold.point.bordisms)
    (T : TargetManifold.point.bordisms.Functor D.target.toShapedCategory) (F : A'.Functor A) :
    TwistedTheory D G T ⥤ TwistedTheory D (F.comp G) T where
  obj Φ :=
    { functor := F.comp Φ.functor
      iso :=
        { toIso := Functor.isoWhiskerLeft F.toFunctor Φ.iso.toIso
          isHomLift := fun B => by
            have h := congrArg (fun F : A'.carrier ⥤ BordismShape.{0} => F.obj B) F.comp_toShape
            exact h ▸ Φ.iso.isHomLift (F.obj B) } }
  map f :=
    { app := Functor.whiskerLeft F.toFunctor f.app
      isHomLift := fun B => by
        have h := congrArg (fun F : A'.carrier ⥤ BordismShape.{0} => F.obj B) F.comp_toShape
        exact h ▸ f.isHomLift (F.obj B)
      w := fun B => f.w (F.obj B) }

/-- The theory that an isomorphism of twists makes of another one. -/
def transport (Φ : TwistedTheory D G T) (e : T.Iso T') : TwistedTheory D G T' where
  functor := Φ.functor
  iso :=
    { toIso := Φ.iso.toIso ≪≫ Functor.isoWhiskerLeft G.toFunctor e.toIso
      isHomLift := fun B => by
        have h := congrArg (fun F : A.carrier ⥤ BordismShape.{0} => F.obj B) G.comp_toShape
        exact isHomLift_id_comp _ (Φ.iso.isHomLift B) (h ▸ e.isHomLift (G.obj B)) }

/-- The theory `Θ`, twisted by `Tᵐ ⊗ Tⁿ`, is the product of the theories `Φ` and `Ψ` of degrees `m`
and `n`.

See more: stolz-teichner-supersymmetric-field-theories p.53 -/
def IsProduct {m n : ℤ} (Φ : TwistedTheory D G (D.twist m)) (Ψ : TwistedTheory D G (D.twist n))
    (Θ : TwistedTheory D G (D.product m n)) : Prop :=
  ∃ (t : Φ.functor.Tensor Ψ.functor Θ.functor) (e : ∀ B : A.carrier,
    D.proj.obj (t.pair B) ⟶ (D.tensor m n).pair (G.obj B)), ∀ B,
      D.proj.map (t.fst B) ≫ e B = Φ.iso.hom.app B ≫ (D.tensor m n).fst _ ∧
      D.proj.map (t.snd B) ≫ e B = Ψ.iso.hom.app B ≫ (D.tensor m n).snd _ ∧
      D.proj.map (t.mul B) ≫ e B = Θ.iso.hom.app B ≫ (D.tensor m n).mul _

end TwistedTheory

/-- A local field theory over the manifold `X` twisted by `T`: one on all super Euclidean bordisms
with corners over `X`.

See more: stolz-teichner-supersymmetric-field-theories p.12 -/
abbrev LocalTheory (D : TwistFamily)
    (T : TargetManifold.point.bordisms.Functor D.target.toShapedCategory) (X : TargetManifold) :=
  TwistedTheory D (TargetManifold.push X.toPoint) T

/-- A field theory over the manifold `X` on the closed bordisms only. -/
abbrev ClosedTheory (D : TwistFamily)
    (T : TargetManifold.point.bordisms.Functor D.target.toShapedCategory) (X : TargetManifold) :=
  TwistedTheory D (X.inclusion.comp (TargetManifold.push X.toPoint)) T

/-- The pullback of field theories on closed bordisms along a smooth map. -/
def ClosedTheory.pullback (D : TwistFamily)
    (T : TargetManifold.point.bordisms.Functor D.target.toShapedCategory) {X Y : TargetManifold}
    (g : Y.Map X) : ClosedTheory D T X ⥤ ClosedTheory D T Y :=
  TwistedTheory.precomp D (X.inclusion.comp (TargetManifold.push X.toPoint)) T
    (TargetManifold.pushClosed g)

/-- The restriction of local field theories to the closed bordisms. -/
def LocalTheory.restrict (D : TwistFamily)
    (T : TargetManifold.point.bordisms.Functor D.target.toShapedCategory) (X : TargetManifold) :
    LocalTheory D T X ⥤ ClosedTheory D T X :=
  TwistedTheory.precomp D (TargetManifold.push X.toPoint) T X.inclusion

/-- The pullback of local field theories along a smooth map. -/
def LocalTheory.pullback (D : TwistFamily)
    (T : TargetManifold.point.bordisms.Functor D.target.toShapedCategory) {X Y : TargetManifold}
    (g : Y.Map X) : LocalTheory D T X ⥤ LocalTheory D T Y :=
  TwistedTheory.precomp D (TargetManifold.push X.toPoint) T (TargetManifold.push g)

/-- An equivalence between two local field theories over `X`, which are its ends: a theory on the
marked bordisms over `X`. -/
abbrev LocalEquivalence (D : TwistFamily)
    (T : TargetManifold.point.bordisms.Functor D.target.toShapedCategory) (X : TargetManifold) :=
  TwistedTheory D (X.bordisms.forget.comp (TargetManifold.push X.toPoint)) T

/-- The same on closed bordisms. -/
abbrev ClosedEquivalence (D : TwistFamily)
    (T : TargetManifold.point.bordisms.Functor D.target.toShapedCategory) (X : TargetManifold) :=
  TwistedTheory D (X.closedBordisms.forget.comp
    (X.inclusion.comp (TargetManifold.push X.toPoint))) T

section

variable (D : TwistFamily) (T : TargetManifold.point.bordisms.Functor D.target.toShapedCategory)
  (X : TargetManifold)

/-- The two ends of an equivalence. -/
def LocalEquivalence.atEnd (b : Bool) : LocalEquivalence D T X ⥤ LocalTheory D T X :=
  TwistedTheory.precomp D (X.bordisms.forget.comp (TargetManifold.push X.toPoint)) T
    (X.bordisms.atEnd b)

/-- The restriction of an equivalence to the closed bordisms. -/
def LocalEquivalence.restrict : LocalEquivalence D T X ⥤ ClosedEquivalence D T X :=
  TwistedTheory.precomp D (X.bordisms.forget.comp (TargetManifold.push X.toPoint)) T
    X.inclusionMarked

/-- The two ends of an equivalence on closed bordisms. -/
def ClosedEquivalence.atEnd (b : Bool) : ClosedEquivalence D T X ⥤ ClosedTheory D T X :=
  TwistedTheory.precomp D (X.closedBordisms.forget.comp
    (X.inclusion.comp (TargetManifold.push X.toPoint))) T (X.closedBordisms.atEnd b)

/-- The identical equivalence of a theory on closed bordisms. -/
def ClosedEquivalence.refl : ClosedTheory D T X ⥤ ClosedEquivalence D T X :=
  TwistedTheory.precomp D (X.inclusion.comp (TargetManifold.push X.toPoint)) T
    X.closedBordisms.forget

end

end FurtherTheory
