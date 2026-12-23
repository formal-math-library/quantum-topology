import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.GroupTheory.EckmannHilton

/-!
# Localizations in which every object is a loop object are preadditive

Let `W` be a class of morphisms of a category `C`, and `Q : C ⥤ C[W⁻¹]` the localization.  A
*loop structure* for `W` consists of

* binary products and a terminal object of `C` that remain so in `C[W⁻¹]`;
* for every object `Z` a "loop object" `ΩZ`, functorial in `Z`, with a multiplication
  `ΩZ × ΩZ ⟶ ΩZ`, natural in `Z`, a unit and an inversion, which satisfy the axioms of a group
  object after `Q` is applied;
* for every object `Y` a "suspension" `ΣY`, functorial in `Y`, with a natural morphism
  `Y ⟶ Ω(ΣY)` that belongs to `W`.

Then every object of `C[W⁻¹]` is isomorphic to the image of a loop object, the sets of morphisms
of `C[W⁻¹]` become groups, the groups are commutative by the Eckmann–Hilton argument, and
composition is additive in both variables: `C[W⁻¹]` is preadditive.

## Main definitions

* `CategoryTheory.MorphismProperty.LoopStructure W`: a loop structure for `W`.
* `CategoryTheory.MorphismProperty.LoopStructure.homAdd`: the sum of two morphisms of `C[W⁻¹]`
  into the image of an object of `C`.
* `CategoryTheory.MorphismProperty.LoopStructure.preadditive`: the structure of preadditive
  category on `C[W⁻¹]`.
-/

universe v u

open CategoryTheory Limits

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

/-- A loop structure for a class `W` of morphisms of a category `C`: binary products and a
terminal object that remain so in the localization `C[W⁻¹]`, loop objects `ΩZ` which are group
objects after localization, and suspensions `ΣY` with natural morphisms `Y ⟶ Ω(ΣY)` in `W`. -/
structure LoopStructure where
  /-- The product of two objects. -/
  prod : C → C → C
  /-- The first projection. -/
  fst (X Y : C) : prod X Y ⟶ X
  /-- The second projection. -/
  snd (X Y : C) : prod X Y ⟶ Y
  /-- The morphism into a product with given components. -/
  lift {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) : A ⟶ prod X Y
  lift_fst {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) : lift f g ≫ fst X Y = f
  lift_snd {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) : lift f g ≫ snd X Y = g
  /-- The image of a product is a product in the localization. -/
  isLimit (X Y : C) : IsLimit (BinaryFan.mk (W.Q.map (fst X Y)) (W.Q.map (snd X Y)))
  /-- The terminal object. -/
  point : C
  /-- The morphism to the terminal object. -/
  toPoint (X : C) : X ⟶ point
  /-- The image of the terminal object is terminal in the localization. -/
  isTerminal : IsTerminal (W.Q.obj point)
  /-- The loop object `ΩZ`. -/
  loop : C → C
  /-- The morphism `ΩZ ⟶ ΩZ'` induced by a morphism `Z ⟶ Z'`. -/
  loopMap {Z Z' : C} (j : Z ⟶ Z') : loop Z ⟶ loop Z'
  /-- The suspension `ΣY`. -/
  susp : C → C
  /-- The morphism `ΣY ⟶ ΣY'` induced by a morphism `Y ⟶ Y'`. -/
  suspMap {Y Y' : C} (j : Y ⟶ Y') : susp Y ⟶ susp Y'
  /-- The morphism `Y ⟶ Ω(ΣY)`. -/
  unit (Y : C) : Y ⟶ loop (susp Y)
  unit_mem (Y : C) : W (unit Y)
  unit_naturality {Y Y' : C} (j : Y ⟶ Y') : unit Y ≫ loopMap (suspMap j) = j ≫ unit Y'
  /-- The multiplication `ΩZ × ΩZ ⟶ ΩZ`. -/
  mul (Z : C) : prod (loop Z) (loop Z) ⟶ loop Z
  mul_loopMap {Z Z' : C} (j : Z ⟶ Z') :
    mul Z ≫ loopMap j = lift (fst _ _ ≫ loopMap j) (snd _ _ ≫ loopMap j) ≫ mul Z'
  /-- The unit `* ⟶ ΩZ` of the multiplication. -/
  one (Z : C) : point ⟶ loop Z
  /-- The inversion `ΩZ ⟶ ΩZ`. -/
  inv (Z : C) : loop Z ⟶ loop Z
  map_mul_one (Z : C) :
    W.Q.map (lift (𝟙 (loop Z)) (toPoint (loop Z) ≫ one Z) ≫ mul Z) = W.Q.map (𝟙 (loop Z))
  map_mul_inv (Z : C) :
    W.Q.map (lift (𝟙 (loop Z)) (inv Z) ≫ mul Z) = W.Q.map (toPoint (loop Z) ≫ one Z)
  map_mul_assoc (Z : C) :
    W.Q.map (lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ mul Z)
        (snd (prod (loop Z) (loop Z)) (loop Z)) ≫ mul Z) =
      W.Q.map (lift (fst _ _ ≫ fst _ _)
        (lift (fst _ _ ≫ snd _ _) (snd (prod (loop Z) (loop Z)) (loop Z)) ≫ mul Z) ≫ mul Z)

namespace LoopStructure

variable {W} (S : W.LoopStructure) {A A' : W.Localization} {X Y B : C}

/-- The morphism of the localization into the image of a product with given components. -/
noncomputable def pair (f : A ⟶ W.Q.obj X) (g : A ⟶ W.Q.obj Y) : A ⟶ W.Q.obj (S.prod X Y) :=
  (S.isLimit X Y).lift (BinaryFan.mk f g)

/-- The first component of the morphism into a product. -/
@[reassoc (attr := simp)]
theorem pair_fst (f : A ⟶ W.Q.obj X) (g : A ⟶ W.Q.obj Y) :
    S.pair f g ≫ W.Q.map (S.fst X Y) = f :=
  (S.isLimit X Y).fac (BinaryFan.mk f g) ⟨WalkingPair.left⟩

/-- The second component of the morphism into a product. -/
@[reassoc (attr := simp)]
theorem pair_snd (f : A ⟶ W.Q.obj X) (g : A ⟶ W.Q.obj Y) :
    S.pair f g ≫ W.Q.map (S.snd X Y) = g :=
  (S.isLimit X Y).fac (BinaryFan.mk f g) ⟨WalkingPair.right⟩

/-- A morphism of the localization into the image of a product is determined by its two
components. -/
theorem pair_ext {v w : A ⟶ W.Q.obj (S.prod X Y)}
    (h₁ : v ≫ W.Q.map (S.fst X Y) = w ≫ W.Q.map (S.fst X Y))
    (h₂ : v ≫ W.Q.map (S.snd X Y) = w ≫ W.Q.map (S.snd X Y)) : v = w :=
  BinaryFan.IsLimit.hom_ext (S.isLimit X Y) h₁ h₂

/-- Composition with a morphism into a product is computed on the components. -/
theorem comp_pair (v : A' ⟶ A) (f : A ⟶ W.Q.obj X) (g : A ⟶ W.Q.obj Y) :
    v ≫ S.pair f g = S.pair (v ≫ f) (v ≫ g) :=
  S.pair_ext (by simp) (by simp)

/-- A morphism followed by the image of a morphism into a product has the evident components. -/
theorem comp_map_lift (v : A ⟶ W.Q.obj B) (a : B ⟶ X) (b : B ⟶ Y) :
    v ≫ W.Q.map (S.lift a b) = S.pair (v ≫ W.Q.map a) (v ≫ W.Q.map b) :=
  S.pair_ext
    (by rw [Category.assoc, ← Functor.map_comp, S.lift_fst, S.pair_fst])
    (by rw [Category.assoc, ← Functor.map_comp, S.lift_snd, S.pair_snd])

variable (Z : C)

/-- The sum of two morphisms of the localization into the image of a loop object: the pair of
the two followed by the multiplication. -/
noncomputable def loopAdd (f g : A ⟶ W.Q.obj (S.loop Z)) : A ⟶ W.Q.obj (S.loop Z) :=
  S.pair f g ≫ W.Q.map (S.mul Z)

variable (A) in
/-- The zero morphism of the localization into the image of a loop object: it factors through
the image of the terminal object. -/
noncomputable def loopZero : A ⟶ W.Q.obj (S.loop Z) :=
  S.isTerminal.from A ≫ W.Q.map (S.one Z)

/-- The sum of two morphisms that factor through a common morphism `v` and morphisms `a` and
`b` of `C` factors through `v` and the product of `a` and `b`. -/
theorem loopAdd_comp_map (v : A ⟶ W.Q.obj B) (a b : B ⟶ S.loop Z) :
    S.loopAdd Z (v ≫ W.Q.map a) (v ≫ W.Q.map b) = v ≫ W.Q.map (S.lift a b ≫ S.mul Z) := by
  rw [loopAdd, ← comp_map_lift, Category.assoc, ← Functor.map_comp]

/-- Composition on the source side distributes over the sum. -/
theorem comp_loopAdd (v : A' ⟶ A) (f g : A ⟶ W.Q.obj (S.loop Z)) :
    v ≫ S.loopAdd Z f g = S.loopAdd Z (v ≫ f) (v ≫ g) := by
  rw [loopAdd, ← Category.assoc, comp_pair, loopAdd]

/-- A morphism followed by the image of a morphism through the terminal object and the unit is
the zero morphism. -/
theorem comp_map_toPoint_one (v : A ⟶ W.Q.obj B) :
    v ≫ W.Q.map (S.toPoint B ≫ S.one Z) = S.loopZero A Z := by
  rw [Functor.map_comp, ← Category.assoc, loopZero]
  exact congrArg (· ≫ W.Q.map (S.one Z)) (S.isTerminal.hom_ext _ _)

/-- Composition on the source side preserves the zero morphism. -/
theorem comp_loopZero (v : A' ⟶ A) : v ≫ S.loopZero A Z = S.loopZero A' Z := by
  rw [loopZero, ← Category.assoc, loopZero]
  exact congrArg (· ≫ W.Q.map (S.one Z)) (S.isTerminal.hom_ext _ _)

/-- The zero morphism is a right unit for the sum. -/
theorem loopAdd_zero (f : A ⟶ W.Q.obj (S.loop Z)) : S.loopAdd Z f (S.loopZero A Z) = f := by
  have h := S.loopAdd_comp_map Z f (𝟙 (S.loop Z)) (S.toPoint (S.loop Z) ≫ S.one Z)
  rw [CategoryTheory.Functor.map_id, Category.comp_id, comp_map_toPoint_one] at h
  rw [h, S.map_mul_one, CategoryTheory.Functor.map_id, Category.comp_id]

/-- A morphism followed by the image of the inversion is a right inverse for the sum. -/
theorem loopAdd_neg (f : A ⟶ W.Q.obj (S.loop Z)) :
    S.loopAdd Z f (f ≫ W.Q.map (S.inv Z)) = S.loopZero A Z := by
  have h := S.loopAdd_comp_map Z f (𝟙 (S.loop Z)) (S.inv Z)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  rw [h, S.map_mul_inv, comp_map_toPoint_one]

/-- The sum is associative. -/
theorem loopAdd_assoc (f g h : A ⟶ W.Q.obj (S.loop Z)) :
    S.loopAdd Z (S.loopAdd Z f g) h = S.loopAdd Z f (S.loopAdd Z g h) := by
  let v : A ⟶ W.Q.obj (S.prod (S.prod (S.loop Z) (S.loop Z)) (S.loop Z)) :=
    S.pair (S.pair f g) h
  have hf : v ≫ W.Q.map (S.fst _ _ ≫ S.fst _ _) = f := by
    rw [Functor.map_comp, pair_fst_assoc, pair_fst]
  have hg : v ≫ W.Q.map (S.fst _ _ ≫ S.snd _ _) = g := by
    rw [Functor.map_comp, pair_fst_assoc, pair_snd]
  have hh : v ≫ W.Q.map (S.snd _ _) = h := S.pair_snd _ _
  have e₁ : S.loopAdd Z (S.loopAdd Z f g) h = v ≫ W.Q.map
      (S.lift (S.lift (S.fst _ _ ≫ S.fst _ _) (S.fst _ _ ≫ S.snd _ _) ≫ S.mul Z)
        (S.snd (S.prod (S.loop Z) (S.loop Z)) (S.loop Z)) ≫ S.mul Z) := by
    rw [← loopAdd_comp_map, ← loopAdd_comp_map, hf, hg, hh]
  have e₂ : S.loopAdd Z f (S.loopAdd Z g h) = v ≫ W.Q.map
      (S.lift (S.fst _ _ ≫ S.fst _ _)
        (S.lift (S.fst _ _ ≫ S.snd _ _) (S.snd _ _) ≫ S.mul Z) ≫ S.mul Z) := by
    rw [← loopAdd_comp_map, ← loopAdd_comp_map, hf, hg, hh]
  rw [e₁, e₂, S.map_mul_assoc]

/-- The image of a morphism of loop objects induced by a morphism of `C` is additive. -/
theorem loopAdd_comp_map_loopMap {Z' : C} (j : Z ⟶ Z') (f g : A ⟶ W.Q.obj (S.loop Z)) :
    S.loopAdd Z f g ≫ W.Q.map (S.loopMap j) =
      S.loopAdd Z' (f ≫ W.Q.map (S.loopMap j)) (g ≫ W.Q.map (S.loopMap j)) := by
  rw [loopAdd, Category.assoc, ← Functor.map_comp, S.mul_loopMap, ← loopAdd_comp_map,
    Functor.map_comp, Functor.map_comp, pair_fst_assoc, pair_snd_assoc]

variable (Y)

/-- The image in the localization of the morphism `Y ⟶ Ω(ΣY)` is an isomorphism. -/
instance isIso_map_unit : IsIso (W.Q.map (S.unit Y)) :=
  W.Q_inverts _ (S.unit_mem Y)

/-- The sum of two morphisms of the localization into the image of an object `Y`: the sum of the
two morphisms into the image of the loop object `Ω(ΣY)`, which is isomorphic to that of `Y`. -/
noncomputable def homAdd (f g : A ⟶ W.Q.obj Y) : A ⟶ W.Q.obj Y :=
  S.loopAdd (S.susp Y) (f ≫ W.Q.map (S.unit Y)) (g ≫ W.Q.map (S.unit Y)) ≫
    CategoryTheory.inv (W.Q.map (S.unit Y))

variable (A) in
/-- The zero morphism of the localization into the image of an object `Y`. -/
noncomputable def homZero : A ⟶ W.Q.obj Y :=
  S.loopZero A (S.susp Y) ≫ CategoryTheory.inv (W.Q.map (S.unit Y))

/-- The opposite of a morphism of the localization into the image of an object `Y`, given by the
inversion of `Ω(ΣY)`. -/
noncomputable def homNeg (f : A ⟶ W.Q.obj Y) : A ⟶ W.Q.obj Y :=
  (f ≫ W.Q.map (S.unit Y)) ≫ W.Q.map (S.inv (S.susp Y)) ≫
    CategoryTheory.inv (W.Q.map (S.unit Y))

/-- The sum of two morphisms, seen in the image of the loop object. -/
theorem homAdd_comp_map_unit (f g : A ⟶ W.Q.obj Y) :
    S.homAdd Y f g ≫ W.Q.map (S.unit Y) =
      S.loopAdd (S.susp Y) (f ≫ W.Q.map (S.unit Y)) (g ≫ W.Q.map (S.unit Y)) := by
  rw [homAdd, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The zero morphism, seen in the image of the loop object. -/
theorem homZero_comp_map_unit :
    S.homZero A Y ≫ W.Q.map (S.unit Y) = S.loopZero A (S.susp Y) := by
  rw [homZero, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The opposite of a morphism, seen in the image of the loop object. -/
theorem homNeg_comp_map_unit (f : A ⟶ W.Q.obj Y) :
    S.homNeg Y f ≫ W.Q.map (S.unit Y) =
      (f ≫ W.Q.map (S.unit Y)) ≫ W.Q.map (S.inv (S.susp Y)) := by
  simp only [homNeg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The sum of morphisms of the localization is associative. -/
theorem homAdd_assoc (f g h : A ⟶ W.Q.obj Y) :
    S.homAdd Y (S.homAdd Y f g) h = S.homAdd Y f (S.homAdd Y g h) := by
  rw [← cancel_mono (W.Q.map (S.unit Y))]
  simp only [homAdd_comp_map_unit, loopAdd_assoc]

/-- The zero morphism is a right unit for the sum of morphisms of the localization. -/
theorem homAdd_zero (f : A ⟶ W.Q.obj Y) : S.homAdd Y f (S.homZero A Y) = f := by
  rw [← cancel_mono (W.Q.map (S.unit Y))]
  simp only [homAdd_comp_map_unit, homZero_comp_map_unit, loopAdd_zero]

/-- The opposite of a morphism of the localization is a right inverse for the sum. -/
theorem homAdd_neg (f : A ⟶ W.Q.obj Y) : S.homAdd Y f (S.homNeg Y f) = S.homZero A Y := by
  rw [← cancel_mono (W.Q.map (S.unit Y)), homAdd_comp_map_unit, homNeg_comp_map_unit,
    loopAdd_neg, homZero_comp_map_unit]

/-- Composition on the source side distributes over the sum of morphisms of the localization. -/
theorem comp_homAdd (v : A' ⟶ A) (f g : A ⟶ W.Q.obj Y) :
    v ≫ S.homAdd Y f g = S.homAdd Y (v ≫ f) (v ≫ g) := by
  rw [homAdd, homAdd, ← Category.assoc, comp_loopAdd, Category.assoc, Category.assoc]

variable {Y} in
/-- Composition with the image of a morphism of `C` distributes over the sum of morphisms of the
localization. -/
theorem homAdd_comp_map {Y' : C} (j : Y ⟶ Y') (f g : A ⟶ W.Q.obj Y) :
    S.homAdd Y f g ≫ W.Q.map j = S.homAdd Y' (f ≫ W.Q.map j) (g ≫ W.Q.map j) := by
  have nat : W.Q.map j ≫ W.Q.map (S.unit Y') =
      W.Q.map (S.unit Y) ≫ W.Q.map (S.loopMap (S.suspMap j)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, S.unit_naturality]
  rw [← cancel_mono (W.Q.map (S.unit Y')), homAdd_comp_map_unit, Category.assoc,
    Category.assoc, Category.assoc, nat, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    homAdd_comp_map_unit, loopAdd_comp_map_loopMap]

/-- The group of morphisms of the localization into the image of a loop object, under the sum
given by the multiplication. -/
noncomputable abbrev loopAddGroup (A : W.Localization) (Z : C) :
    AddGroup (A ⟶ W.Q.obj (S.loop Z)) :=
  @AddGroup.ofRightAxioms _ ⟨S.loopAdd Z⟩ ⟨fun f => f ≫ W.Q.map (S.inv Z)⟩
    ⟨S.loopZero A Z⟩ (S.loopAdd_assoc Z) (S.loopAdd_zero Z) (S.loopAdd_neg Z)

/-- The zero morphism is a left unit for the sum of morphisms into a loop object. -/
theorem zero_loopAdd (f : A ⟶ W.Q.obj (S.loop Z)) : S.loopAdd Z (S.loopZero A Z) f = f :=
  letI := S.loopAddGroup A Z
  zero_add f

/-- The group of morphisms of the localization into the image of an object. -/
noncomputable abbrev homAddGroup (A : W.Localization) (Y : C) : AddGroup (A ⟶ W.Q.obj Y) :=
  @AddGroup.ofRightAxioms _ ⟨S.homAdd Y⟩ ⟨S.homNeg Y⟩ ⟨S.homZero A Y⟩ (S.homAdd_assoc Y)
    (S.homAdd_zero Y) (S.homAdd_neg Y)

/-- The zero morphism is a left unit for the sum of morphisms of the localization. -/
theorem zero_homAdd (f : A ⟶ W.Q.obj Y) : S.homAdd Y (S.homZero A Y) f = f :=
  letI := S.homAddGroup A Y
  zero_add f

/-- The sum of morphisms into the image of a product is computed on the components. -/
theorem homAdd_pair (a a' : A ⟶ W.Q.obj X) (b b' : A ⟶ W.Q.obj Y) :
    S.homAdd (S.prod X Y) (S.pair a b) (S.pair a' b') =
      S.pair (S.homAdd X a a') (S.homAdd Y b b') :=
  S.pair_ext (by rw [homAdd_comp_map, pair_fst, pair_fst, pair_fst])
    (by rw [homAdd_comp_map, pair_snd, pair_snd, pair_snd])

/-- The two sums of morphisms into the image of a loop object, the one of a general object and
the one given by the multiplication, distribute over each other. -/
theorem homAdd_loopAdd (a b c d : A ⟶ W.Q.obj (S.loop Z)) :
    S.homAdd (S.loop Z) (S.loopAdd Z a b) (S.loopAdd Z c d) =
      S.loopAdd Z (S.homAdd (S.loop Z) a c) (S.homAdd (S.loop Z) b d) := by
  rw [loopAdd, loopAdd, ← homAdd_comp_map, homAdd_pair, loopAdd]

/-- The sum of morphisms into the image of a loop object is commutative. -/
theorem loopAdd_comm (f g : A ⟶ W.Q.obj (S.loop Z)) : S.loopAdd Z f g = S.loopAdd Z g f :=
  (EckmannHilton.mul_comm (m₁ := S.homAdd (S.loop Z)) (m₂ := S.loopAdd Z)
    (EckmannHilton.IsUnital.mk
      { left_id := S.zero_homAdd (S.loop Z), right_id := S.homAdd_zero (S.loop Z) })
    (EckmannHilton.IsUnital.mk { left_id := S.zero_loopAdd Z, right_id := S.loopAdd_zero Z })
    (S.homAdd_loopAdd Z)).comm f g

/-- On the morphisms into the image of a loop object, the sum of morphisms of the localization
is the sum given by the multiplication. -/
theorem homAdd_eq_loopAdd (f g : A ⟶ W.Q.obj (S.loop Z)) :
    S.homAdd (S.loop Z) f g = S.loopAdd Z f g :=
  congrFun (congrFun (EckmannHilton.mul (m₁ := S.homAdd (S.loop Z)) (m₂ := S.loopAdd Z)
    (EckmannHilton.IsUnital.mk
      { left_id := S.zero_homAdd (S.loop Z), right_id := S.homAdd_zero (S.loop Z) })
    (EckmannHilton.IsUnital.mk { left_id := S.zero_loopAdd Z, right_id := S.loopAdd_zero Z })
    (S.homAdd_loopAdd Z)) f) g

/-- On the morphisms into the image of a loop object, the zero morphism of the localization is
the one that factors through the terminal object and the unit. -/
theorem homZero_eq_loopZero : S.homZero A (S.loop Z) = S.loopZero A Z :=
  EckmannHilton.one (m₁ := S.homAdd (S.loop Z)) (m₂ := S.loopAdd Z)
    (EckmannHilton.IsUnital.mk
      { left_id := S.zero_homAdd (S.loop Z), right_id := S.homAdd_zero (S.loop Z) })
    (EckmannHilton.IsUnital.mk { left_id := S.zero_loopAdd Z, right_id := S.loopAdd_zero Z })
    (S.homAdd_loopAdd Z)

/-- The sum of morphisms of the localization is commutative. -/
theorem homAdd_comm (f g : A ⟶ W.Q.obj Y) : S.homAdd Y f g = S.homAdd Y g f := by
  rw [homAdd, homAdd, loopAdd_comm]

/-- The morphisms of the localization such that composition with them distributes over the sum
of morphisms. -/
def additive : MorphismProperty W.Localization := fun B B' φ =>
  ∀ (A : W.Localization) (f g : A ⟶ B),
    S.homAdd ((Localization.Construction.objEquiv W).symm B) f g ≫ φ =
      S.homAdd ((Localization.Construction.objEquiv W).symm B') (f ≫ φ) (g ≫ φ)

/-- Composition with any morphism of the localization distributes over the sum of morphisms:
this holds for the images of morphisms of `C` and for the inverses of isomorphisms with this
property, which generate the morphisms of the localization. -/
theorem additive_eq_top : S.additive = ⊤ := by
  have : S.additive.IsStableUnderComposition := ⟨fun {B₁ B₂ B₃} φ ψ hφ hψ A f g =>
    (Category.assoc (S.homAdd ((Localization.Construction.objEquiv W).symm B₁) f g) φ ψ).symm.trans
      ((congrArg (· ≫ ψ) (hφ A f g)).trans ((hψ A (f ≫ φ) (g ≫ φ)).trans
        (congrArg₂ (S.homAdd ((Localization.Construction.objEquiv W).symm B₃))
          (Category.assoc f φ ψ) (Category.assoc g φ ψ))))⟩
  refine Localization.Construction.morphismProperty_eq_top' _
    (fun Y Y' j A f g => S.homAdd_comp_map j f g) ?_
  intro B B' e he A f g
  have h₁ (k : A ⟶ B') : (k ≫ e.inv) ≫ e.hom = k :=
    (Category.assoc k e.inv e.hom).trans
      ((congrArg (k ≫ ·) e.inv_hom_id).trans (Category.comp_id k))
  exact (cancel_mono e.hom).1
    ((h₁ (S.homAdd ((Localization.Construction.objEquiv W).symm B') f g)).trans
      ((congrArg₂ (S.homAdd ((Localization.Construction.objEquiv W).symm B')) (h₁ f)
        (h₁ g)).symm.trans (he A (f ≫ e.inv) (g ≫ e.inv)).symm))

/-- Composition on the target side distributes over the sum of morphisms of the localization. -/
theorem homAdd_comp {B B' : W.Localization} (φ : B ⟶ B') (f g : A ⟶ B) :
    S.homAdd ((Localization.Construction.objEquiv W).symm B) f g ≫ φ =
      S.homAdd ((Localization.Construction.objEquiv W).symm B') (f ≫ φ) (g ≫ φ) := by
  have h : S.additive φ := by rw [additive_eq_top]; trivial
  exact h A f g

/-- The commutative group of morphisms of the localization into the image of an object. -/
noncomputable abbrev homAddCommGroup (A : W.Localization) (Y : C) :
    AddCommGroup (A ⟶ W.Q.obj Y) :=
  { S.homAddGroup A Y with add_comm := S.homAdd_comm Y }

/-- The structure of preadditive category on the localization given by a loop structure. -/
noncomputable abbrev preadditive : Preadditive W.Localization where
  homGroup A B := S.homAddCommGroup A ((Localization.Construction.objEquiv W).symm B)
  add_comp _ _ _ f g φ := S.homAdd_comp φ f g
  comp_add _ _ B v f g := S.comp_homAdd ((Localization.Construction.objEquiv W).symm B) v f g

end LoopStructure

end CategoryTheory.MorphismProperty
