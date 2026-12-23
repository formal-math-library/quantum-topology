import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.FurtherTheory.StolzTeichner.FieldTheory

/-!
# Super Euclidean bordisms with corners

In a local field theory bordisms can be cut in two directions. A bordism of this kind is a family
of super Euclidean surfaces with two chains of straight cuts, and with labels that distribute its
components. Between the cuts lie surfaces with corners. For each manifold `X` the bordisms with a
map to `X` form a category over the category of shapes: a shape consists of the parameter space,
the numbers of cuts and the number of labels.

## Main definitions

* `FurtherTheory.BordismShape`: the shapes.
* `FurtherTheory.LocalBordism I X`: the bordisms over `X`, with their category and the functor
  `FurtherTheory.LocalBordism.toShape` to the shapes.
* `FurtherTheory.LocalBordism.push`: the functor that belongs to a smooth map `Y → X`.
-/

open CategoryTheory TopologicalSpace Set Opposite
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

/-- The category of supermanifolds with complex functions. -/
instance CSManifold.category : Category CSManifold.{u} where
  Hom M N := CSManifold.Hom M N
  id M := .id M
  comp f g := CSManifold.Hom.comp g f

/-- The shape of a bordism that can be cut in two directions: the parameter space `S`, the ordinals
`[k]` and `[m]` for `k + 1` cuts in the first and `m + 1` cuts in the second direction, and the set
`⟨l⟩` of labels. -/
abbrev BordismShape : Type (u + 1) :=
  CSManifold.{u} × SimplexCategory × SimplexCategory × FinPointedᵒᵖ

namespace BordismShape

/-- The number of labels. -/
abbrev size (s : BordismShape.{u}) : ℕ :=
  s.2.2.2.unop

/-- The cuts of the first and of the second direction. -/
abbrev Cut (s : BordismShape.{u}) : Type :=
  Fin (s.2.1.len + 1) ⊕ Fin (s.2.2.1.len + 1)

/-- The morphism of parameter spaces. -/
abbrev onParam {s' s : BordismShape.{u}} (φ : s' ⟶ s) : CSManifold.Hom s'.1 s.1 :=
  φ.1

/-- The map of the cuts. -/
def onCut {s' s : BordismShape.{u}} (φ : s' ⟶ s) : s'.Cut → s.Cut :=
  Sum.map φ.2.1.toOrderHom φ.2.2.1.toOrderHom

/-- The flip of the parameter space, as a morphism of shapes. -/
def flip (s : BordismShape.{u}) : s ⟶ s :=
  (s.1.flip, 𝟙 _, 𝟙 _, 𝟙 _)

/-- The shapes that differ from `s` in the number of cuts of the first direction only. -/
def first (s : BordismShape.{u}) : SimplexCategory ⥤ BordismShape.{u} where
  obj n := (s.1, n, s.2.2)
  map f := (𝟙 _, f, 𝟙 _)

/-- The shapes that differ from `s` in the number of cuts of the second direction only. -/
def second (s : BordismShape.{u}) : SimplexCategory ⥤ BordismShape.{u} where
  obj n := (s.1, s.2.1, n, s.2.2.2)
  map f := (𝟙 _, 𝟙 _, f, 𝟙 _)

/-- The shapes that differ from `s` in the labels only. -/
def labels (s : BordismShape.{u}) : FinPointedᵒᵖ ⥤ BordismShape.{u} where
  obj n := (s.1, s.2.1, s.2.2.1, n)
  map f := (𝟙 _, 𝟙 _, 𝟙 _, f)

/-- The position of a point of a surface with cuts: on which side of each cut it is, or that it is
on the cut, and its label. Points without label do not count. -/
abbrev Position (s : BordismShape.{u}) : Type :=
  (s.Cut → SignType) × Option (Fin s.size)

namespace Position

variable {s'' s' s : BordismShape.{u}}

/-- The position with respect to another choice of cuts and labels. -/
def map (φ : s' ⟶ s) (p : s.Position) : s'.Position :=
  (fun i => p.1 (onCut φ i), φ.2.2.2.unop.hom.toFun p.2)

theorem map_id (p : s.Position) : p.map (𝟙 s) = p :=
  Prod.ext (funext fun i => by cases i <;> rfl) rfl

theorem map_flip (p : s.Position) : p.map s.flip = p :=
  Prod.ext (funext fun i => by cases i <;> rfl) rfl

/-- The cuts of each direction are ordered: what lies below a cut lies below the later ones. -/
def IsOrdered (p : s.Position) : Prop :=
  (Antitone fun i => p.1 (.inl i)) ∧ Antitone fun i => p.1 (.inr i)

theorem IsOrdered.map {p : s.Position} (hp : p.IsOrdered) (φ : s' ⟶ s) : (p.map φ).IsOrdered :=
  ⟨hp.1.comp_monotone φ.2.1.toOrderHom.monotone, hp.2.comp_monotone φ.2.2.1.toOrderHom.monotone⟩

/-- The point has a label and lies between the outer cuts of both directions or on them. -/
def IsInner (p : s.Position) : Prop :=
  (0 ≤ p.1 (.inl 0) ∧ p.1 (.inl (Fin.last _)) ≤ 0) ∧
    (0 ≤ p.1 (.inr 0) ∧ p.1 (.inr (Fin.last _)) ≤ 0) ∧ p.2 ≠ none

theorem IsInner.of_map {p : s.Position} (hp : p.IsOrdered) {φ : s' ⟶ s} (h : (p.map φ).IsInner) :
    p.IsInner :=
  ⟨⟨h.1.1.trans (hp.1 (Fin.zero_le _)), (hp.1 (Fin.le_last _)).trans h.1.2⟩,
    ⟨h.2.1.1.trans (hp.2 (Fin.zero_le _)), (hp.2 (Fin.le_last _)).trans h.2.1.2⟩,
    fun e => h.2.2 ((congrArg φ.2.2.2.unop.hom.toFun e).trans φ.2.2.2.unop.hom.map_point)⟩

end Position

end BordismShape

/-- A chart of a family of super Euclidean surfaces, which need not belong to the given atlas.

See more: stolz-teichner-supersymmetric-field-theories p.27 -/
def EuclideanFamily.IsChart {S : CSManifold.{u}} (Y : EuclideanFamily S) (c : PlaneChart Y.total) :
    Prop :=
  c.IsOpenEmbedding Y.proj ∧
    ∀ c' ∈ Y.atlas, ∀ y ∈ c'.domain, y ∈ c.domain → PlaneChart.IsometricAt Y.proj c' c y

/-- A straight cut of a family of super Euclidean surfaces. It is given by the signs `σ` of the
points, which are zero on the cut, and by the morphisms to the family that have values in the cut.
In suitable charts near its points the cut is the part `𝔼^{1|1}` of the plane where `z = z̄`, and
the signs are those of the imaginary part of `z`.

See more: stolz-teichner-supersymmetric-field-theories p.32, stolz-teichner-supersymmetric-field-theories p.46 -/
structure EuclideanFamily.IsStraightCut {S : CSManifold.{u}} (Y : EuclideanFamily S)
    (σ : Y.total.space → SignType)
    (onCut : ∀ {T : CSManifold.{u}}, CSManifold.Hom T Y.total → Prop) : Prop where
  eventually_eq : ∀ y, σ y ≠ 0 → ∀ᶠ x in 𝓝 y, σ x = σ y
  exists_chart : ∀ y, σ y = 0 → ∃ c, Y.IsChart c ∧ y ∈ c.domain ∧
    (∀ x ∈ c.domain, ∃ w, Y.total.HasValue c.coords.z x w ∧ σ x = SignType.sign w.im) ∧
    ∀ {T : CSManifold.{u}} (f : CSManifold.Hom T Y.total), (∀ t, f t ∈ c.domain) →
      (onCut f ↔ (c.coords.pullback f).z = (c.coords.pullback f).zbar)
  eq_zero : ∀ {T : CSManifold.{u}} (f : CSManifold.Hom T Y.total), onCut f → ∀ t, σ (f t) = 0
  comp : ∀ {T T' : CSManifold.{u}} (f : CSManifold.Hom T Y.total) (g : CSManifold.Hom T' T),
    onCut f → onCut (f.comp g)
  of_locally : ∀ {T : CSManifold.{u}} (f : CSManifold.Hom T Y.total),
    (∀ t, ∃ U : Opens T.space, t ∈ U ∧ onCut (f.comp (T.incl U))) → onCut f

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type*) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
  [SecondCountableTopology Y]

/-- A family of super Euclidean surfaces with a smooth map to `X`, a position for each point and,
for each cut, the morphisms to the family that have values in it. -/
structure CutSurface where
  /-- The shape. -/
  shape : BordismShape.{u}
  /-- The surfaces. -/
  surface : EuclideanFamily shape.1
  /-- The map to `X`. -/
  toTarget : surface.total.SmoothMap I X
  /-- The positions of the points. -/
  position : surface.total.space → shape.Position
  /-- The morphisms with values in a cut. -/
  onCut : shape.Cut → ∀ {T : CSManifold.{u}}, CSManifold.Hom T surface.total → Prop

variable {I X} in
/-- The core: the points with a label between the outer cuts. -/
def CutSurface.core (B : CutSurface.{u} I X) : Set B.surface.total.space :=
  {y | (B.position y).IsInner}

/-- A bordism over `X` that can be cut in two directions: a family of super Euclidean surfaces over
a supermanifold `S` with a smooth map to `X`, with chains of straight cuts in two directions and
with labels on its components. Cuts of different directions cross at their common points, so that
the pieces between the cuts are surfaces with corners. The core, which is what lies between the
outer cuts, is proper over `S`.

The pieces have dimension `2|1`, their edges `1|1` and their corners `0|1`, which are the dimensions
of the 2-morphisms, morphisms and objects in the source. If no cut of the first direction meets the
surfaces, the pieces are its non-local bordisms.

See more: stolz-teichner-supersymmetric-field-theories p.12, stolz-teichner-supersymmetric-field-theories p.32
Convention: the source says of which dimensions the objects and morphisms are and that all have Euclidean structures, but has no definition of the 2-category; the arrangement by grids of cuts and labels is ours, after Grady and Pavlov, whose cuts need not be straight; as the edges have Euclidean structures of their own, the pieces form a double category. -/
structure LocalBordism extends CutSurface.{u} I X where
  isOrdered : ∀ y, (position y).IsOrdered
  isLocallyConstant : IsLocallyConstant fun y => (position y).2
  isStraightCut : ∀ i, surface.IsStraightCut (fun y => (position y).1 i) (onCut i)
  exists_quadrant : ∀ i j y, (position y).1 (.inl i) = 0 → (position y).1 (.inr j) = 0 →
    ∀ σ σ', ∀ N ∈ 𝓝 y, ∃ x ∈ N, surface.proj x = surface.proj y ∧
      (position x).1 (.inl i) = σ ∧ (position x).1 (.inr j) = σ'
  isProperMap_core : IsProperMap fun y : toCutSurface.core => surface.proj y.1

namespace LocalBordism

variable {I X}

/-- The local morphism `κ` between two surfaces with cuts is compatible with the cuts and labels,
for a map `φ` of their shapes. -/
structure Respects {B' B : CutSurface.{u} I X} (φ : B'.shape ⟶ B.shape)
    (κ : LocalHom B'.surface.total B.surface.total) : Prop where
  position_eq : ∀ x : κ.domain, B'.position x.1 = (B.position (κ.map x)).map φ
  onCut : ∀ i {T : CSManifold.{u}} (f : CSManifold.Hom T B'.surface.total)
    (h : ∀ t, f t ∈ κ.domain), B'.onCut i f →
      B.onCut (BordismShape.onCut φ i) (κ.map.comp (f.lift h))

/-- A map of bordisms: a map of shapes and the germ, along the core, of an isometry over the map of
parameter spaces, compatible with the maps to `X`, the cuts and the labels. On the fibres it maps
the core bijectively to the part of the other core that the map of shapes singles out.

See more: stolz-teichner-supersymmetric-field-theories p.33 -/
@[ext]
structure Hom (B' B : LocalBordism.{u} I X) where
  /-- The map of shapes. -/
  base : B'.shape ⟶ B.shape
  /-- The germ of the isometry. -/
  germ : Germ B'.core B.core
  isIsometric : EuclideanFamily.IsIsometricGerm (BordismShape.onParam base) B'.surface B.surface
    germ
  isOver : germ.IsOver B'.toTarget B.toTarget
  exists_respects : ∃ κ, germ = Quot.mk _ κ ∧ Respects base κ.1
  bijOn : ∀ s, BijOn germ.toFun {x | B'.surface.proj x.1 = s}
    {y | B.surface.proj y.1 = BordismShape.onParam base s ∧ ((B.position y.1).map base).IsInner}

variable {B'' B' B : LocalBordism.{u} I X}

theorem Hom.position_eq (φ : Hom B' B) (x : B'.core) :
    B'.position x.1 = (B.position (φ.germ.toFun x).1).map φ.base := by
  obtain ⟨κ, e, h⟩ := φ.exists_respects
  rw [e]
  exact h.position_eq ⟨x.1, κ.2.1 x.2⟩

theorem respects_id (B : LocalBordism.{u} I X) :
    Respects (𝟙 B.shape) (.ofHom (.id B.surface.total)) where
  position_eq _ := (BordismShape.Position.map_id _).symm
  onCut i T f h hf := by
    have e : (LocalHom.ofHom (CSManifold.Hom.id B.surface.total)).map.comp (f.lift h) = f :=
      incl_comp_lift f h
    rw [e]
    cases i <;> exact hf

/-- The identity. -/
def Hom.id (B : LocalBordism.{u} I X) : Hom B B where
  base := 𝟙 _
  germ := .id _
  isIsometric := ⟨_, rfl, B.surface.isIsometry_id⟩
  isOver := Germ.isOver_id _ _
  exists_respects := ⟨_, rfl, B.respects_id⟩
  bijOn _ := ⟨fun x hx => ⟨hx, x.2⟩, fun _ _ _ _ e => Subtype.ext (congrArg (fun y => y.1) e),
    fun y hy => ⟨y, hy.1, rfl⟩⟩

/-- The composite of two maps. -/
def Hom.comp (φ : Hom B'' B') (ψ : Hom B' B) : Hom B'' B where
  base := φ.base ≫ ψ.base
  germ := ψ.germ.comp φ.germ
  isIsometric := ψ.isIsometric.comp φ.isIsometric
  isOver := ψ.isOver.comp φ.isOver
  exists_respects := by
    obtain ⟨κ, e, h⟩ := φ.exists_respects
    obtain ⟨χ, e', h'⟩ := ψ.exists_respects
    refine ⟨_, congrArg₂ Germ.comp e' e, fun x => ?_, fun i T f hf hi => ?_⟩
    · obtain ⟨hx, hx'⟩ := LocalHom.mem_domain_comp.1 x.2
      refine (h.position_eq ⟨x.1, hx⟩).trans ((congrArg (BordismShape.Position.map φ.base)
        (h'.position_eq ⟨_, hx'⟩)).trans ?_)
      refine Prod.ext (funext fun i => ?_) rfl
      cases i <;> rfl
    · have h₁ : ∀ t, f t ∈ κ.1.domain := fun t => (LocalHom.mem_domain_comp.1 (hf t)).1
      have h₂ : ∀ t, κ.1.map.comp (f.lift h₁) t ∈ χ.1.domain := fun t =>
        (LocalHom.mem_domain_comp.1 (hf t)).2
      have := h'.onCut _ _ h₂ (h.onCut i f h₁ hi)
      rw [← LocalHom.comp_map_comp_lift χ.1 κ.1 f hf h₁ h₂] at this
      cases i <;> exact this
  bijOn s := by
    rw [show (ψ.germ.comp φ.germ).toFun = ψ.germ.toFun ∘ φ.germ.toFun from
      funext (Germ.toFun_comp _ _)]
    have hm : ∀ p : B.shape.Position, p.map (φ.base ≫ ψ.base) = (p.map ψ.base).map φ.base :=
      fun p => Prod.ext (funext fun i => by cases i <;> rfl) rfl
    refine BijOn.comp ?_ (φ.bijOn s)
    have h := ψ.bijOn (BordismShape.onParam φ.base s)
    refine ⟨fun y hy => ⟨(h.mapsTo hy.1).1, ?_⟩, h.injOn.mono fun y hy => hy.1, fun y hy => ?_⟩
    · have := hy.2
      rwa [ψ.position_eq y, ← hm] at this
    · have hy' := hy.2
      rw [hm] at hy'
      obtain ⟨x, hx, rfl⟩ := h.surjOn ⟨hy.1, hy'.of_map ((B.isOrdered _).map _)⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rw [ψ.position_eq x]
      exact hy'

/-- The category of the bordisms over `X` that can be cut in two directions. -/
instance : Category (LocalBordism.{u} I X) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp φ := Hom.ext (Category.id_comp φ.base) (Germ.comp_id φ.germ)
  comp_id φ := Hom.ext (Category.comp_id φ.base) (Germ.id_comp φ.germ)
  assoc φ ψ χ := Hom.ext (Category.assoc φ.base ψ.base χ.base)
    (Germ.comp_assoc χ.germ ψ.germ φ.germ).symm

variable (I X) in
/-- The shape, as a functor. -/
def toShape : LocalBordism.{u} I X ⥤ BordismShape.{u} where
  obj B := B.shape
  map φ := φ.base

/-- The flip of a bordism, which changes the sign of odd functions.

See more: stolz-teichner-supersymmetric-field-theories p.46 -/
def flip (B : LocalBordism.{u} I X) : B ⟶ B where
  base := B.shape.flip
  germ := .flip _
  isIsometric := ⟨_, rfl, B.surface.flip.isIsometry⟩
  isOver := Germ.isOver_flip _ _
  exists_respects := ⟨_, rfl, fun _ => (BordismShape.Position.map_flip _).symm, fun i T f h hf => by
    have e : (LocalHom.ofHom B.surface.total.flip).map.comp (f.lift h) =
        B.surface.total.flip.comp f := congrArg B.surface.total.flip.comp (incl_comp_lift f h)
    rw [e, ← CSManifold.comp_flip]
    have := (B.isStraightCut i).comp f T.flip hf
    cases i <;> exact this⟩
  bijOn _ := ⟨fun x hx => ⟨hx, x.2⟩, fun _ _ _ _ e => Subtype.ext (congrArg (fun y => y.1) e),
    fun y hy => ⟨y, hy.1, rfl⟩⟩

/-- A bordism is closed in the first direction if no point lies on a cut of this direction and all
lie between the outer ones: so its pieces are surfaces between closed curves. -/
def IsClosed (B : LocalBordism.{u} I X) : Prop :=
  ∀ y, (∀ i, (B.position y).1 (.inl i) ≠ 0) ∧ (B.position y).1 (.inl 0) = 1 ∧
    (B.position y).1 (.inl (Fin.last _)) = -1

/-- The functor between the categories of bordisms that belongs to a smooth map `g : Y → X`: the
maps to `Y` are composed with `g`. -/
def push (g : C^∞⟮J, Y; I, X⟯) : LocalBordism.{u} J Y ⥤ LocalBordism.{u} I X where
  obj B :=
    { shape := B.shape
      surface := B.surface
      toTarget := B.toTarget.push g
      position := B.position
      onCut := B.onCut
      isOrdered := B.isOrdered
      isLocallyConstant := B.isLocallyConstant
      isStraightCut := B.isStraightCut
      exists_quadrant := B.exists_quadrant
      isProperMap_core := B.isProperMap_core }
  map φ := ⟨φ.base, φ.germ, φ.isIsometric, φ.isOver.push g,
    φ.exists_respects.imp fun _ h => ⟨h.1, h.2.position_eq, h.2.onCut⟩, φ.bijOn⟩

end LocalBordism

end FurtherTheory
