/-
The spaces of surfaces with circles and the maps of walls between them.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Value.Cylinder
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The spaces of surfaces with circles

The value of the cylinder over circles is an idempotent of the space of every state of them.  Its
image does not depend on the state up to a canonical isomorphism, and the values of walls restrict
to maps between the images, which compose along gluings.

## Main definitions and results

* `FieldTheoryResults.RTDefect.CircleSurface θ`: surfaces with tame circles.
* `FieldTheoryResults.RTDefect.circleSpace`, `FieldTheoryResults.RTDefect.wallMap`: the spaces and the maps.
* `FieldTheoryResults.RTDefect.IsWallValue.wallMap_comp`, `FieldTheoryResults.RTDefect.IsWallValue.wallMap_congr`,
  `FieldTheoryResults.RTDefect.IsWallValue.wallMap_product`: they compose, see only the walls up to
  homeomorphism, and products give identities.
-/

open Set Function CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

variable (θ) in
/-- An extended surface with tame topological circles. -/
structure CircleSurface where
  /-- The surface. -/
  surface : BordismB.ExtendedSurface
  /-- The circles. -/
  pattern : WallPattern θ surface.surface.carrier
  /-- The circles are tame. -/
  isTameOn : pattern.IsTameOn 2 univ

variable (θ) in
/-- Every surface with tame circles has a state. -/
abbrev HasStates : Prop :=
  ∀ X : CircleSurface θ, Nonempty (CircleMarks X.pattern)

variable {Z : RTTheory k θ D} (val : WallValues Z)

/-- The endomorphism of a state given by the cylinder over its circles. -/
def stateProj {S : BordismB.ExtendedSurface} {W : WallPattern θ S.surface.carrier}
    (a : CircleMarks W) : Z.obj (a.model.marked true) ⟶ Z.obj (a.model.marked true) :=
  val (idCylinder S) (productPattern W) a a

variable (hne : HasStates θ)

/-- The space of a surface with circles: the image of the cylinder in a chosen state. -/
def circleSpace (X : CircleSurface θ) : ModuleCat.{v} k :=
  ModuleCat.of k (LinearMap.range (stateProj val (hne X).some).hom)

/-- The inclusion of the space into its chosen state. -/
def chosenInclusion (X : CircleSurface θ) :
    circleSpace val hne X ⟶ Z.obj ((hne X).some.model.marked true) :=
  ModuleCat.ofHom (LinearMap.range (stateProj val (hne X).some).hom).subtype

/-- The projection of the chosen state onto the space. -/
def chosenRetraction (X : CircleSurface θ) :
    Z.obj ((hne X).some.model.marked true) ⟶ circleSpace val hne X :=
  ModuleCat.ofHom (stateProj val (hne X).some).hom.rangeRestrict

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The projection followed by the inclusion is the endomorphism of the chosen state. -/
@[reassoc]
theorem chosenRetraction_chosenInclusion (X : CircleSurface θ) :
    chosenRetraction val hne X ≫ chosenInclusion val hne X = stateProj val (hne X).some :=
  rfl

/-- The inclusion of the space into any state. -/
def stateInclusion {X : CircleSurface θ} (a : CircleMarks X.pattern) :
    circleSpace val hne X ⟶ Z.obj (a.model.marked true) :=
  chosenInclusion val hne X ≫ val (idCylinder X.surface) (productPattern X.pattern) (hne X).some a

/-- The projection of any state onto the space. -/
def stateRetraction {X : CircleSurface θ} (a : CircleMarks X.pattern) :
    Z.obj (a.model.marked true) ⟶ circleSpace val hne X :=
  val (idCylinder X.surface) (productPattern X.pattern) a (hne X).some ≫
    chosenRetraction val hne X

/-- The map of walls between the spaces of the circles on the ends. -/
def wallMap {X Y : CircleSurface θ} (V : ExtendedBordismB X.surface Y.surface)
    (W : WallPattern θ V.toBordismB.carrier) : circleSpace val hne X ⟶ circleSpace val hne Y :=
  chosenInclusion val hne X ≫ val V W (hne X).some (hne Y).some ≫ chosenRetraction val hne Y

variable {val}

namespace IsWallValue

variable (h : IsWallValue Z val)
include h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cylinder composes with itself through any state. -/
@[reassoc]
theorem cylinder_comp_cylinder (X : CircleSurface θ) (a b c : CircleMarks X.pattern) :
    val (idCylinder X.surface) (productPattern X.pattern) a b ≫
        val (idCylinder X.surface) (productPattern X.pattern) b c =
      val (idCylinder X.surface) (productPattern X.pattern) a c :=
  h.cylinder_comp_val (idCylinder X.surface) (productPattern X.pattern)
    (isWallBordism_productPattern X.isTameOn) X.isTameOn a b c

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The inclusion followed by the projection is the identity of the space. -/
@[reassoc (attr := simp)]
theorem chosenInclusion_chosenRetraction (X : CircleSurface θ) :
    chosenInclusion val hne X ≫ chosenRetraction val hne X = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
  obtain ⟨y, hy⟩ := x.2
  have hidem := congrArg (fun f => f.hom y)
    (h.cylinder_comp_cylinder X (hne X).some (hne X).some (hne X).some)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hidem
  change (stateProj val (hne X).some).hom x.1 = x.1
  rw [← hy]
  exact hidem

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The inclusion into the chosen state absorbs its endomorphism. -/
@[reassoc (attr := simp)]
theorem chosenInclusion_stateProj (X : CircleSurface θ) :
    chosenInclusion val hne X ≫ stateProj val (hne X).some = chosenInclusion val hne X := by
  rw [← chosenRetraction_chosenInclusion val hne, h.chosenInclusion_chosenRetraction_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The space is a retract of every state. -/
@[reassoc (attr := simp)]
theorem stateInclusion_stateRetraction {X : CircleSurface θ} (a : CircleMarks X.pattern) :
    stateInclusion val hne a ≫ stateRetraction val hne a = 𝟙 _ := by
  simp only [stateInclusion, stateRetraction, Category.assoc, h.cylinder_comp_cylinder_assoc]
  change chosenInclusion val hne X ≫ stateProj val (hne X).some ≫ chosenRetraction val hne X = _
  rw [h.chosenInclusion_stateProj_assoc, h.chosenInclusion_chosenRetraction]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The space splits the endomorphism of every state. -/
@[reassoc (attr := simp)]
theorem stateRetraction_stateInclusion {X : CircleSurface θ} (a : CircleMarks X.pattern) :
    stateRetraction val hne a ≫ stateInclusion val hne a = stateProj val a := by
  simp only [stateInclusion, stateRetraction, Category.assoc, chosenRetraction_chosenInclusion_assoc]
  simp only [stateProj, h.cylinder_comp_cylinder]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The inclusion into any state absorbs its endomorphism. -/
@[reassoc]
theorem stateInclusion_stateProj {X : CircleSurface θ} (a : CircleMarks X.pattern) :
    stateInclusion val hne a ≫ stateProj val a = stateInclusion val hne a := by
  rw [← h.stateRetraction_stateInclusion hne a, h.stateInclusion_stateRetraction_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The projection from any state absorbs its endomorphism. -/
@[reassoc]
theorem stateProj_stateRetraction {X : CircleSurface θ} (a : CircleMarks X.pattern) :
    stateProj val a ≫ stateRetraction val hne a = stateRetraction val hne a := by
  rw [← h.stateRetraction_stateInclusion hne a, Category.assoc,
    h.stateInclusion_stateRetraction, Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cylinder between two states carries one inclusion to the other. -/
@[reassoc]
theorem stateInclusion_cylinder {X : CircleSurface θ} (a b : CircleMarks X.pattern) :
    stateInclusion val hne a ≫ val (idCylinder X.surface) (productPattern X.pattern) a b =
      stateInclusion val hne b := by
  simp only [stateInclusion, Category.assoc, h.cylinder_comp_cylinder]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The projection from one state followed by the inclusion into another is the cylinder between
them. -/
@[reassoc]
theorem stateRetraction_comp_stateInclusion {X : CircleSurface θ} (a b : CircleMarks X.pattern) :
    stateRetraction val hne a ≫ stateInclusion val hne b =
      val (idCylinder X.surface) (productPattern X.pattern) a b := by
  rw [← h.stateInclusion_cylinder hne a b, h.stateRetraction_stateInclusion_assoc hne]
  exact h.cylinder_comp_cylinder X a a b

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Maps into a space are equal when they are after the inclusion into a state. -/
theorem eq_of_stateInclusion {X : CircleSurface θ} (a : CircleMarks X.pattern) {M : ModuleCat.{v} k}
    {f g : M ⟶ circleSpace val hne X}
    (e : f ≫ stateInclusion val hne a = g ≫ stateInclusion val hne a) : f = g := by
  have e' := congrArg (· ≫ stateRetraction val hne a) e
  simp only [Category.assoc] at e'
  rwa [h.stateInclusion_stateRetraction, Category.comp_id, Category.comp_id] at e'

variable {X Y U : CircleSurface θ}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The map of walls is the value between any two states. -/
theorem wallMap_eq (V : ExtendedBordismB X.surface Y.surface)
    (W : WallPattern θ V.toBordismB.carrier)
    (hW : IsWallBordism V.toBordismB W X.pattern Y.pattern)
    (a : CircleMarks X.pattern) (b : CircleMarks Y.pattern) :
    wallMap val hne V W = stateInclusion val hne a ≫ val V W a b ≫ stateRetraction val hne b := by
  simp only [wallMap, stateInclusion, stateRetraction, Category.assoc]
  rw [← Category.assoc (val (idCylinder X.surface) _ _ _) (val V W a b),
    h.cylinder_comp_val V W hW X.isTameOn, ← Category.assoc (val V W _ b),
    h.val_comp_cylinder V W hW Y.isTameOn]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The map of walls restricts the value between any two states. -/
@[reassoc]
theorem wallMap_stateInclusion (V : ExtendedBordismB X.surface Y.surface)
    (W : WallPattern θ V.toBordismB.carrier)
    (hW : IsWallBordism V.toBordismB W X.pattern Y.pattern)
    (a : CircleMarks X.pattern) (b : CircleMarks Y.pattern) :
    wallMap val hne V W ≫ stateInclusion val hne b = stateInclusion val hne a ≫ val V W a b := by
  rw [h.wallMap_eq hne V W hW a b, Category.assoc, Category.assoc,
    h.stateRetraction_stateInclusion]
  exact congrArg (stateInclusion val hne a ≫ ·) (h.val_comp_cylinder V W hW Y.isTameOn a b b)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Maps of walls compose along gluings. -/
theorem wallMap_comp (V : ExtendedBordismB X.surface Y.surface)
    (V' : ExtendedBordismB Y.surface U.surface) (T : ExtendedBordismB X.surface U.surface)
    (W : WallPattern θ V.toBordismB.carrier) (W' : WallPattern θ V'.toBordismB.carrier)
    (W'' : WallPattern θ T.toBordismB.carrier) {j₁ : V.toBordismB.carrier → T.toBordismB.carrier}
    {j₂ : V'.toBordismB.carrier → T.toBordismB.carrier}
    (hW : IsWallBordism V.toBordismB W X.pattern Y.pattern)
    (hW' : IsWallBordism V'.toBordismB W' Y.pattern U.pattern)
    (hW'' : IsWallBordism T.toBordismB W'' X.pattern U.pattern)
    (hg : V.IsGluing V' T j₁ j₂) (h₁ : W.IsCarried j₁ W'') (h₂ : W'.IsCarried j₂ W'') :
    wallMap val hne T W'' = wallMap val hne V W ≫ wallMap val hne V' W' := by
  have e : wallMap val hne V W ≫ wallMap val hne V' W' ≫ stateInclusion val hne (hne U).some =
      wallMap val hne T W'' ≫ stateInclusion val hne (hne U).some := by
    rw [h.wallMap_stateInclusion hne V' W' hW' (hne Y).some,
      h.wallMap_stateInclusion_assoc hne V W hW (hne X).some,
      h.wallMap_stateInclusion hne T W'' hW'' (hne X).some,
      h.map_comp V V' T W W' W'' hW hW' hW'' hg h₁ h₂]
  have e' := congrArg (· ≫ stateRetraction val hne (hne U).some) e
  simp only [Category.assoc] at e'
  rw [h.stateInclusion_stateRetraction, Category.comp_id, Category.comp_id] at e'
  exact e'.symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Homeomorphic walls of one weight have one map. -/
theorem wallMap_congr (V V' : ExtendedBordismB X.surface Y.surface)
    (W : WallPattern θ V.toBordismB.carrier) (W' : WallPattern θ V'.toBordismB.carrier)
    (e : V.toBordismB.carrier ≃ₜ V'.toBordismB.carrier)
    (hW : IsWallBordism V.toBordismB W X.pattern Y.pattern)
    (hW' : IsWallBordism V'.toBordismB W' X.pattern Y.pattern)
    (he : IsOrientedRelEnds e) (hc : W.IsCarried e W') (hw : V.weight = V'.weight) :
    wallMap val hne V W = wallMap val hne V' W' := by
  simp only [wallMap, h.map_congr V V' W W' e hW hW' he hc hw]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The product cylinder gives the identity. -/
theorem wallMap_product (X : CircleSurface θ) :
    wallMap val hne (idCylinder X.surface) (productPattern X.pattern) = 𝟙 _ := by
  change chosenInclusion val hne X ≫ stateProj val (hne X).some ≫ chosenRetraction val hne X = _
  rw [h.chosenInclusion_stateProj_assoc, h.chosenInclusion_chosenRetraction]

end IsWallValue

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The spaces are finite-dimensional when those of the theory are. -/
theorem finite_circleSpace (X : CircleSurface θ)
    [Module.Finite k (Z.obj ((hne X).some.model.marked true))] :
    Module.Finite k (circleSpace val hne X) :=
  Module.Finite.range (stateProj val (hne X).some).hom

end FieldTheoryResults.RTDefect

end
