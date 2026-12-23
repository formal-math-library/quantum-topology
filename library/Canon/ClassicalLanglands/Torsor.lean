import Canon.CategoryTheory.Monoidal.Cartesian.RightAction
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Torsors under a group scheme over a scheme over the base

Let `G` be a group object in schemes over `B` and let `Y` be a scheme over `B`.  A `G`-torsor on
`Y` is a faithfully flat, locally finitely presented `P → Y` with an action of `G` on the right
that preserves the fibres and makes `P × G → P ×_Y P`, `(p, g) ↦ (p, p g)`, an isomorphism.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor G Y`, a category with the equivariant maps over `Y`.
* `AlgebraicGeometry.SchemeTorsor.pullback`: the inverse image of a torsor.
* `AlgebraicGeometry.SchemeTorsor.isoPullback`: a cartesian equivariant square exhibits an inverse
  image.
* `AlgebraicGeometry.SchemeTorsor.trivial`: the trivial torsor `Y × G`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace CategoryTheory

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- An action on `T`-points that is unital and associative is a right action. -/
def GrpObj.RightAction.ofPoints {G X : C} [GrpObj G] (act : X ⊗ G ⟶ X)
    (act_one : ∀ {T : C} (x : T ⟶ X), lift x 1 ≫ act = x)
    (act_mul : ∀ {T : C} (x : T ⟶ X) (g h : T ⟶ G),
      lift x (g * h) ≫ act = lift (lift x g ≫ act) h ≫ act) :
    GrpObj.RightAction G X where
  act := act
  assoc := by
    have h := act_mul (fst (X ⊗ G) G ≫ fst X G) (fst (X ⊗ G) G ≫ snd X G) (snd (X ⊗ G) G)
    have e₁ : act ▷ G =
        lift (lift (fst (X ⊗ G) G ≫ fst X G) (fst (X ⊗ G) G ≫ snd X G) ≫ act)
          (snd (X ⊗ G) G) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [← comp_lift]
      · simp
    have e₂ : (α_ X G G).hom ≫ X ◁ μ[G] =
        lift (fst (X ⊗ G) G ≫ fst X G) ((fst (X ⊗ G) G ≫ snd X G) * snd (X ⊗ G) G) := by
      rw [CategoryTheory.Hom.mul_def]
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [e₁, ← h, ← Category.assoc (α_ X G G).hom, e₂]
  unit := by
    refine Eq.trans ?_ (act_one (𝟙 X))
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [CategoryTheory.Hom.one_def]

/-- The unit acts trivially on points. -/
theorem GrpObj.RightAction.act_one_point {G X : C} [GrpObj G] (a : GrpObj.RightAction G X) {T : C}
    (x : T ⟶ X) : lift x 1 ≫ a.act = x := by
  refine Eq.trans ?_ ((congrArg (x ≫ ·) a.unit).trans (Category.comp_id x))
  rw [← Category.assoc (ρ_ X).inv, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [CategoryTheory.Hom.one_def]

/-- Acting on points is associative. -/
theorem GrpObj.RightAction.act_mul {G X : C} [GrpObj G] (a : GrpObj.RightAction G X) {T : C}
    (x : T ⟶ X) (g h : T ⟶ G) : lift x (g * h) ≫ a.act = lift (lift x g ≫ a.act) h ≫ a.act := by
  have e := lift (lift x g) h ≫= a.assoc
  rw [lift_whiskerRight_assoc] at e
  rw [e, ← Category.assoc (lift (lift x g) h), lift_lift_associator_hom,
    lift_whiskerLeft_assoc, CategoryTheory.Hom.mul_def]

/-- Multiplying a map by a fixed object gives a pullback square over the first projections. -/
theorem isPullback_map_fst {P Q : C} (g : P ⟶ Q) (G : C) :
    IsPullback (lift (fst P G ≫ g) (snd P G)) (fst P G) (fst Q G) g :=
  ⟨⟨lift_fst _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.snd (s.fst ≫ snd Q G))
    (fun s => CartesianMonoidalCategory.hom_ext _ _ (by simp [s.condition]) (by simp))
    (fun s => by simp)
    (fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₂)
      (by simp [← h₁]))⟩⟩

end CategoryTheory

namespace AlgebraicGeometry

variable {B : Scheme.{u}} (G : Over B) [GrpObj G]

/-- A **torsor** under the group scheme `G` over `B` on the scheme `Y` over `B`: a scheme `P` over
`Y` with an action of `G` on the right that preserves the map `π : P → Y`, such that `π` is
faithfully flat and locally of finite presentation and the square of the two maps
`(p, g) ↦ p` and `(p, g) ↦ p g` from `P × G` to `P` over `Y` is cartesian, that is,
`P × G → P ×_Y P` is an isomorphism.

Original citation: Poonen (2017), Rational points on varieties, p.193.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Definition 2.6.1;
Stacks Project, Tag 0497; Edixhoven, van der Geer, Moonen, Abelian Varieties;
zhu-intro-affine-grassmannians p.6
Convention: right action; torsors are schemes, for the fppf topology, meant for `G` flat and locally finitely presented over the base (as of finite type over a field): there this is being fppf-locally `Y × G` with its action. For other `G`, outside the domain, the same conditions on `proj` are the default. -/
structure SchemeTorsor (Y : Over B) where
  /-- The total space. -/
  tot : Over B
  /-- The projection to the base of the torsor. -/
  proj : tot ⟶ Y
  /-- The action of the group on the right. -/
  action : GrpObj.RightAction G tot
  /-- The action preserves the fibres. -/
  act_proj : action.act ≫ proj = fst tot G ≫ proj
  /-- The action is simply transitive on the fibres. -/
  isPullback : IsPullback action.act (fst tot G) proj proj
  /-- The projection is flat. -/
  flat : Flat proj.left
  /-- The projection is surjective. -/
  surjective : Surjective proj.left
  /-- The projection is locally of finite presentation. -/
  locallyOfFinitePresentation : LocallyOfFinitePresentation proj.left

namespace SchemeTorsor

variable {G} {Y Y' Y'' : Over B}

/-- The action map `P × G → P`. -/
abbrev act (P : SchemeTorsor G Y) : P.tot ⊗ G ⟶ P.tot :=
  P.action.act

/-- A map of torsors on `Y`: an equivariant map over `Y`. -/
@[ext]
structure Hom (P Q : SchemeTorsor G Y) where
  /-- The map of total spaces. -/
  hom : P.tot ⟶ Q.tot
  hom_proj : hom ≫ Q.proj = P.proj := by cat_disch
  act_hom : P.act ≫ hom = lift (fst P.tot G ≫ hom) (snd P.tot G) ≫ Q.act := by cat_disch

attribute [reassoc (attr := simp)] Hom.hom_proj

/-- The identity is equivariant. -/
theorem id_act (P : SchemeTorsor G Y) :
    P.act ≫ 𝟙 P.tot = lift (fst P.tot G ≫ 𝟙 P.tot) (snd P.tot G) ≫ P.act := by
  simp

/-- A composite of equivariant maps is equivariant. -/
theorem comp_act {P Q R : SchemeTorsor G Y} (f : Hom P Q) (g : Hom Q R) :
    P.act ≫ f.hom ≫ g.hom = lift (fst P.tot G ≫ f.hom ≫ g.hom) (snd P.tot G) ≫ R.act := by
  rw [reassoc_of% f.act_hom, g.act_hom, comp_lift_assoc]
  simp

instance : Category (SchemeTorsor G Y) where
  Hom := Hom
  id P := { hom := 𝟙 _, act_hom := id_act P }
  comp f g :=
    { hom := f.hom ≫ g.hom
      hom_proj := by simp
      act_hom := comp_act f g }
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

@[simp]
theorem id_hom (P : SchemeTorsor G Y) : (𝟙 P : P ⟶ P).hom = 𝟙 P.tot :=
  rfl

@[simp]
theorem comp_hom {P Q R : SchemeTorsor G Y} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

@[ext]
theorem hom_ext {P Q : SchemeTorsor G Y} {f g : P ⟶ Q} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The inverse of an equivariant isomorphism of the total spaces is equivariant. -/
theorem iso_inv_act {P Q : SchemeTorsor G Y} (e : P.tot ≅ Q.tot)
    (ha : P.act ≫ e.hom = lift (fst P.tot G ≫ e.hom) (snd P.tot G) ≫ Q.act) :
    Q.act ≫ e.inv = lift (fst Q.tot G ≫ e.inv) (snd Q.tot G) ≫ P.act := by
  have h := lift (fst Q.tot G ≫ e.inv) (snd Q.tot G) ≫= ha
  simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, lift_fst_snd, Category.id_comp] at h
  rw [← h]
  simp

/-- An equivariant isomorphism of the total spaces over `Y` is an isomorphism of torsors. -/
@[simps]
def isoMk {P Q : SchemeTorsor G Y} (e : P.tot ≅ Q.tot) (hp : e.hom ≫ Q.proj = P.proj)
    (ha : P.act ≫ e.hom = lift (fst P.tot G ≫ e.hom) (snd P.tot G) ≫ Q.act) : P ≅ Q where
  hom := ⟨e.hom, hp, ha⟩
  inv := ⟨e.inv, by simp [← hp], iso_inv_act e ha⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

section Pullback

variable (P : SchemeTorsor G Y) (f : Y' ⟶ Y)

/-- The action on the inverse image: `(p, y) g = (p g, y)`. -/
def pullbackAction : GrpObj.RightAction G (Limits.pullback P.proj f) :=
  .ofPoints (Limits.pullback.lift (lift (fst _ _ ≫ pullback.fst _ _) (snd _ _) ≫ P.act)
      (fst _ _ ≫ pullback.snd _ _) (by simp [P.act_proj, pullback.condition]))
    (fun x => by
      apply Limits.pullback.hom_ext <;>
        simp [comp_lift_assoc, pullback.lift_fst, pullback.lift_snd, P.action.act_one_point])
    (fun x g h => by
      apply Limits.pullback.hom_ext <;>
        simp [comp_lift_assoc, pullback.lift_fst, pullback.lift_snd, P.action.act_mul])

/-- The action on the inverse image is simply transitive on the fibres. -/
theorem isPullback_pullbackAction :
    IsPullback (P.pullbackAction f).act (fst (Limits.pullback P.proj f) G)
      (Limits.pullback.snd P.proj f) (Limits.pullback.snd P.proj f) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback P.proj f)
  change IsPullback (pullback.lift _ _ _ ≫ _) _ _ _
  rw [pullback.lift_fst, ← pullback.condition]
  exact (isPullback_map_fst (Limits.pullback.fst P.proj f) G).paste_horiz P.isPullback

/-- The projection of the inverse image is flat. -/
theorem flat_pullbackSnd : Flat (Limits.pullback.snd P.proj f).left :=
  MorphismProperty.of_isPullback ((IsPullback.of_hasPullback P.proj f).map (Over.forget B)) P.flat

/-- The projection of the inverse image is surjective. -/
theorem surjective_pullbackSnd : Surjective (Limits.pullback.snd P.proj f).left :=
  MorphismProperty.of_isPullback ((IsPullback.of_hasPullback P.proj f).map (Over.forget B))
    P.surjective

/-- The **inverse image** `f^* P = P ×_Y Y'` of a torsor along `f : Y' → Y`, with the action of
`G` on the first factor: the unique one for which the square over `f` is cartesian and
equivariant (`SchemeTorsor.isoPullback`). -/
def pullback : SchemeTorsor G Y' :=
  { tot := Limits.pullback P.proj f
    proj := Limits.pullback.snd _ _
    action := P.pullbackAction f
    act_proj := pullback.lift_snd _ _ _
    isPullback := P.isPullback_pullbackAction f
    flat := P.flat_pullbackSnd f
    surjective := P.surjective_pullbackSnd f
    locallyOfFinitePresentation := MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback P.proj f).map (Over.forget B))
        P.locallyOfFinitePresentation }

/-- The projection `f^* P → P`. -/
def pullbackFst : (P.pullback f).tot ⟶ P.tot :=
  Limits.pullback.fst _ _

@[reassoc]
theorem pullbackFst_proj : P.pullbackFst f ≫ P.proj = (P.pullback f).proj ≫ f :=
  pullback.condition

theorem isPullback_pullbackFst :
    IsPullback (P.pullbackFst f) (P.pullback f).proj P.proj f :=
  IsPullback.of_hasPullback P.proj f

@[reassoc]
theorem act_pullbackFst :
    (P.pullback f).act ≫ P.pullbackFst f =
      lift (fst _ _ ≫ P.pullbackFst f) (snd _ _) ≫ P.act :=
  pullback.lift_fst _ _ _

variable {P f}

/-- An equivariant cartesian square over `f` exhibits its source as the inverse image. -/
def isoPullback {Q : SchemeTorsor G Y'} (q : Q.tot ⟶ P.tot) (hq : IsPullback q Q.proj P.proj f)
    (ha : Q.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act) : Q ≅ P.pullback f :=
  isoMk (hq.isoIsPullback P.tot Y' (P.isPullback_pullbackFst f))
    (hq.isoIsPullback_hom_snd P.tot Y' (P.isPullback_pullbackFst f)) (by
      apply (P.isPullback_pullbackFst f).hom_ext
      · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, ha, Category.assoc,
          act_pullbackFst, comp_lift_assoc]
        simp
      · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd, Category.assoc,
          (P.pullback f).act_proj]
        simp [Q.act_proj])

theorem isoPullback_hom_fst {Q : SchemeTorsor G Y'} (q : Q.tot ⟶ P.tot)
    (hq : IsPullback q Q.proj P.proj f)
    (ha : Q.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act) :
    (isoPullback q hq ha).hom.hom ≫ P.pullbackFst f = q :=
  hq.isoIsPullback_hom_fst P.tot Y' _

variable (f) in
/-- The map that a map of torsors induces on inverse images is equivariant. -/
theorem act_comp_pullbackLift {Q : SchemeTorsor G Y} (φ : P ⟶ Q)
    (w : (P.pullbackFst f ≫ φ.hom) ≫ Q.proj = (P.pullback f).proj ≫ f) :
    (P.pullback f).act ≫
        (Q.isPullback_pullbackFst f).lift (P.pullbackFst f ≫ φ.hom) (P.pullback f).proj w =
      lift (fst _ _ ≫ (Q.isPullback_pullbackFst f).lift (P.pullbackFst f ≫ φ.hom)
        (P.pullback f).proj w) (snd _ _) ≫ (Q.pullback f).act := by
  apply (Q.isPullback_pullbackFst f).hom_ext
  · rw [Category.assoc, IsPullback.lift_fst, Category.assoc, act_pullbackFst,
      act_pullbackFst_assoc, φ.act_hom, comp_lift_assoc, comp_lift_assoc]
    simp
  · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, (Q.pullback f).act_proj]
    simp [(P.pullback f).act_proj]

variable (f) in
/-- The inverse image of a map of torsors. -/
def pullbackMap {Q : SchemeTorsor G Y} (φ : P ⟶ Q) : P.pullback f ⟶ Q.pullback f where
  hom := (Q.isPullback_pullbackFst f).lift (P.pullbackFst f ≫ φ.hom) (P.pullback f).proj
    (by rw [Category.assoc, Hom.hom_proj, pullbackFst_proj])
  hom_proj := IsPullback.lift_snd _ _ _ _
  act_hom := act_comp_pullbackLift f φ _

@[reassoc]
theorem pullbackMap_fst {Q : SchemeTorsor G Y} (φ : P ⟶ Q) :
    (pullbackMap f φ).hom ≫ Q.pullbackFst f = P.pullbackFst f ≫ φ.hom :=
  IsPullback.lift_fst _ _ _ _

variable (f) in
/-- The inverse image, as a functor. -/
def pullbackFunctor : SchemeTorsor G Y ⥤ SchemeTorsor G Y' where
  obj P := P.pullback f
  map φ := pullbackMap f φ
  map_id P := Hom.ext ((P.isPullback_pullbackFst f).hom_ext
    (by simp [pullbackMap_fst]) (by simp))
  map_comp {P Q R} φ ψ := Hom.ext ((R.isPullback_pullbackFst f).hom_ext
    (by simp [pullbackMap_fst, pullbackMap_fst_assoc]) (by simp))

end Pullback

section Trivial

variable (G) (Y)

/-- Right multiplication on `Y × G`. -/
def trivialAction : GrpObj.RightAction G (Y ⊗ G) :=
  .ofPoints (lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _))
    (fun x => by
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul])
    (fun x g h => by
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc])

/-- Right multiplication is simply transitive on the fibres of `Y × G → Y`. -/
theorem isPullback_trivialAction :
    IsPullback (trivialAction G Y).act (fst (Y ⊗ G) G) (fst Y G) (fst Y G) :=
  have act_eq : (trivialAction G Y).act =
      lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) := rfl
  ⟨⟨lift_fst _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift s.snd ((s.snd ≫ snd Y G)⁻¹ * (s.fst ≫ snd Y G)))
    (fun s => CartesianMonoidalCategory.hom_ext _ _
      (by simpa [act_eq] using s.condition.symm)
      (by simp [act_eq, MonObj.comp_mul]))
    (fun s => by simp)
    (fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₂) (by
      simp [act_eq, MonObj.comp_mul, ← h₁, ← h₂]))⟩⟩

omit [GrpObj G] in
/-- The projection `Y × G → Y` is flat when `G` is flat over the base. -/
theorem flat_trivialProj [Flat G.hom] : Flat (fst Y G).left := by
  rw [Over.fst_left]; infer_instance

/-- The projection `Y × G → Y` has the unit section, so it is surjective. -/
theorem surjective_trivialProj : Surjective (fst Y G).left := by
  have : Surjective ((lift (𝟙 Y) (toUnit Y ≫ η[G])).left ≫ (fst Y G).left) := by
    rw [← Over.comp_left, lift_fst]
    exact inferInstanceAs (Surjective (𝟙 Y.left))
  exact Surjective.of_comp (lift (𝟙 Y) (toUnit Y ≫ η[G])).left _

/-- The **trivial torsor** `Y × G → Y`, on which `G` multiplies the second factor on the right.

See more: zhu-intro-affine-grassmannians p.7 -/
def trivial [Flat G.hom] [LocallyOfFinitePresentation G.hom] : SchemeTorsor G Y :=
  { tot := Y ⊗ G
    proj := fst Y G
    action := trivialAction G Y
    act_proj := lift_fst _ _
    isPullback := isPullback_trivialAction G Y
    flat := flat_trivialProj G Y
    surjective := surjective_trivialProj G Y
    locallyOfFinitePresentation := by rw [Over.fst_left]; infer_instance }

end Trivial

end SchemeTorsor

end AlgebraicGeometry
