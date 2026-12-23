/-
The category of framed tangles of dimension one.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Interchange
import Canon.FurtherTheorems.NormalTangle.Duals

/-!
# The category of framed curves

The framed `1`-tangles in `k + 2` dimensions are the morphisms of a category.  Its objects are rows
of points with signs, and its morphisms are isotopy classes of tangles.  A composite consists of one
tangle below another, a tensor product of one tangle to the left of another, and the adjoint of a
morphism is its mirror image.

## Main definitions

* `Supplements.TangleClass k a b`: the isotopy classes of framed tangles between two rows.
* `Supplements.TangleCategory k`: the category of framed `1`-tangles in `k + 2` dimensions.
* `FurtherTheorems.TangleModel C`: the category with duals of framed `1`-tangles, up to isomorphism, as
  `C`.
-/

open Set CategoryTheory MonoidalCategory FurtherTheorems FurtherTheorems.FramedCurves

universe v u

noncomputable section

namespace Supplements

variable {k : ℕ} {a b c d e f : List Bool}

/-- The isotopy classes of framed `1`-tangles in `k + 2` dimensions from the points with signs `a`
to those with signs `b`. -/
def TangleClass (k : ℕ) (a b : List Bool) : Type :=
  Quotient (⟨IsIsotopic, isIsotopic_refl, .symm, .trans⟩ : Setoid (FramedCurves k a b))

namespace TangleClass

/-- The isotopy class of a framed tangle. -/
def classOf (M : FramedCurves k a b) : TangleClass k a b := Quotient.mk _ M

theorem classOf_eq_iff {M N : FramedCurves k a b} : classOf M = classOf N ↔ M.IsIsotopic N :=
  Quotient.eq

theorem exists_classOf (x : TangleClass k a b) : ∃ M, classOf M = x := Quotient.exists_rep x

/-- The vertical lines over a row form exactly one class. -/
theorem existsUnique_vertical (k : ℕ) (a : List Bool) :
    ∃! x : TangleClass k a a, ∃ U, classOf U = x ∧ U.framing.IsUpright univ := by
  obtain ⟨U, hU⟩ := exists_isUpright k a
  refine ⟨classOf U, ⟨U, rfl, hU⟩, ?_⟩
  rintro _ ⟨V, rfl, hV⟩
  exact classOf_eq_iff.2 (isIsotopic_of_isUpright hV hU)

/-- The class of vertical lines. -/
def vertical (k : ℕ) (a : List Bool) : TangleClass k a a := (existsUnique_vertical k a).choose

theorem classOf_of_isUpright {U : FramedCurves k a a} (h : U.framing.IsUpright univ) :
    classOf U = vertical k a :=
  ((existsUnique_vertical k a).choose_eq_iff.2 ⟨U, rfl, h⟩).symm

/-- The tangles that consist of one in `x` and, above it, one in `y` lie in exactly one class. -/
theorem existsUnique_stack (x : TangleClass k a b) (y : TangleClass k b c) :
    ∃! z : TangleClass k a c, ∃ L M N,
      classOf L = z ∧ classOf M = x ∧ classOf N = y ∧ L.IsStack M N := by
  obtain ⟨M, rfl⟩ := exists_classOf x
  obtain ⟨N, rfl⟩ := exists_classOf y
  obtain ⟨L, M', N', hM, hN, h⟩ := exists_isStack M N
  refine ⟨classOf L, ⟨L, M', N', rfl, classOf_eq_iff.2 hM.symm, classOf_eq_iff.2 hN.symm, h⟩, ?_⟩
  rintro _ ⟨L₁, M₁, N₁, rfl, hM₁, hN₁, h₁⟩
  exact classOf_eq_iff.2
    (h₁.isIsotopic h ((classOf_eq_iff.1 hM₁).trans hM) ((classOf_eq_iff.1 hN₁).trans hN))

/-- The class of the tangles that consist of one in `x` and, above it, one in `y`. -/
def stack (x : TangleClass k a b) (y : TangleClass k b c) : TangleClass k a c :=
  (existsUnique_stack x y).choose

theorem stack_classOf {L : FramedCurves k a c} {M : FramedCurves k a b} {N : FramedCurves k b c}
    (h : L.IsStack M N) : stack (classOf M) (classOf N) = classOf L :=
  (existsUnique_stack _ _).choose_eq_iff.2 ⟨L, M, N, rfl, rfl, rfl, h⟩

theorem vertical_stack (x : TangleClass k a b) : stack (vertical k a) x = x := by
  obtain ⟨M, rfl⟩ := exists_classOf x
  obtain ⟨M', U, -, hM, hU, -, h, -⟩ := exists_isStack_isUpright M
  rw [classOf_eq_iff.2 hM, ← classOf_of_isUpright hU, stack_classOf h]

theorem stack_vertical (x : TangleClass k a b) : stack x (vertical k b) = x := by
  obtain ⟨M, rfl⟩ := exists_classOf x
  obtain ⟨M', -, U, hM, -, hU, -, h⟩ := exists_isStack_isUpright M
  rw [classOf_eq_iff.2 hM, ← classOf_of_isUpright hU, stack_classOf h]

theorem stack_assoc (x : TangleClass k a b) (y : TangleClass k b c) (z : TangleClass k c d) :
    stack (stack x y) z = stack x (stack y z) := by
  obtain ⟨M, rfl⟩ := exists_classOf x
  obtain ⟨N, rfl⟩ := exists_classOf y
  obtain ⟨P, rfl⟩ := exists_classOf z
  obtain ⟨M', N', P', L, L', X, hM, hN, hP, h1, h2, h3, h4⟩ := exists_isStack_isStack M N P
  rw [classOf_eq_iff.2 hM, classOf_eq_iff.2 hN, classOf_eq_iff.2 hP, stack_classOf h1,
    stack_classOf h2, stack_classOf h3, stack_classOf h4]

/-- The tangles that consist of one in `x` on the left and one in `y` on the right lie in exactly
one class. -/
theorem existsUnique_beside (x : TangleClass k a b) (y : TangleClass k c d) :
    ∃! z : TangleClass k (a ++ c) (b ++ d), ∃ L M N,
      classOf L = z ∧ classOf M = x ∧ classOf N = y ∧ L.IsBeside M N := by
  obtain ⟨M, rfl⟩ := exists_classOf x
  obtain ⟨N, rfl⟩ := exists_classOf y
  obtain ⟨L, M', N', hM, hN, h⟩ := exists_isBeside M N
  refine ⟨classOf L, ⟨L, M', N', rfl, classOf_eq_iff.2 hM.symm, classOf_eq_iff.2 hN.symm, h⟩, ?_⟩
  rintro _ ⟨L₁, M₁, N₁, rfl, hM₁, hN₁, h₁⟩
  exact classOf_eq_iff.2
    (h₁.isIsotopic h ((classOf_eq_iff.1 hM₁).trans hM) ((classOf_eq_iff.1 hN₁).trans hN))

/-- The class of the tangles that consist of one in `x` on the left and one in `y` on the right. -/
def beside (x : TangleClass k a b) (y : TangleClass k c d) : TangleClass k (a ++ c) (b ++ d) :=
  (existsUnique_beside x y).choose

theorem beside_classOf {L : FramedCurves k (a ++ c) (b ++ d)} {M : FramedCurves k a b}
    {N : FramedCurves k c d} (h : L.IsBeside M N) : beside (classOf M) (classOf N) = classOf L :=
  (existsUnique_beside _ _).choose_eq_iff.2 ⟨L, M, N, rfl, rfl, rfl, h⟩

theorem vertical_beside (a c : List Bool) :
    beside (vertical k a) (vertical k c) = vertical k (a ++ c) := by
  obtain ⟨U, V, L, hU, hV, hL, h⟩ := FramedCurves.exists_isBeside_isUpright k a c
  rw [← classOf_of_isUpright hU, ← classOf_of_isUpright hV, beside_classOf h,
    classOf_of_isUpright hL]

theorem stack_beside (x : TangleClass k a b) (x' : TangleClass k b c) (y : TangleClass k d e)
    (y' : TangleClass k e f) :
    stack (beside x y) (beside x' y') = beside (stack x x') (stack y y') := by
  obtain ⟨M, rfl⟩ := exists_classOf x
  obtain ⟨N, rfl⟩ := exists_classOf y
  obtain ⟨M', rfl⟩ := exists_classOf x'
  obtain ⟨N', rfl⟩ := exists_classOf y'
  obtain ⟨M₁, M₂, N₁, N₂, P, Q, L₁, L₂, X, hM₁, hM₂, hN₁, hN₂, hP, hQ, h1, h2, h3, h4⟩ :=
    FramedCurves.exists_interchange M M' N N'
  rw [classOf_eq_iff.2 hM₁, classOf_eq_iff.2 hM₂, classOf_eq_iff.2 hN₁, classOf_eq_iff.2 hN₂,
    stack_classOf hP, stack_classOf hQ, beside_classOf h1, beside_classOf h2, beside_classOf h3,
    stack_classOf h4]

/-- The mirror images of the tangles in `x` lie in exactly one class. -/
theorem existsUnique_mirror (x : TangleClass k a b) :
    ∃! y : TangleClass k b a, ∃ M N, classOf M = y ∧ classOf N = x ∧ M.IsMirror N := by
  obtain ⟨N, rfl⟩ := exists_classOf x
  obtain ⟨M, h⟩ := exists_isMirror N
  refine ⟨classOf M, ⟨M, N, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨M₁, N₁, rfl, hN₁, h₁⟩
  exact classOf_eq_iff.2 (h₁.isIsotopic h (classOf_eq_iff.1 hN₁))

/-- The class of the mirror images of the tangles in `x`. -/
def mirror (x : TangleClass k a b) : TangleClass k b a := (existsUnique_mirror x).choose

theorem mirror_classOf {M : FramedCurves k b a} {N : FramedCurves k a b} (h : M.IsMirror N) :
    mirror (classOf N) = classOf M :=
  (existsUnique_mirror _).choose_eq_iff.2 ⟨M, N, rfl, rfl, h⟩

theorem mirror_vertical (a : List Bool) : mirror (vertical k a) = vertical k a := by
  obtain ⟨U, hU⟩ := exists_isUpright k a
  obtain ⟨V, hV⟩ := exists_isMirror U
  rw [← classOf_of_isUpright hU, mirror_classOf hV, classOf_of_isUpright (hV.isUpright hU),
    classOf_of_isUpright hU]

theorem mirror_stack (x : TangleClass k a b) (y : TangleClass k b c) :
    mirror (stack x y) = stack (mirror y) (mirror x) := by
  obtain ⟨-, L, M, N, -, rfl, rfl, h⟩ := (existsUnique_stack x y).exists
  obtain ⟨L', hL⟩ := exists_isMirror L
  obtain ⟨M', hM⟩ := exists_isMirror M
  obtain ⟨N', hN⟩ := exists_isMirror N
  rw [stack_classOf h, mirror_classOf hL, mirror_classOf hM, mirror_classOf hN,
    stack_classOf (h.mirror hL hM hN)]

theorem mirror_mirror (x : TangleClass k a b) : mirror (mirror x) = x := by
  obtain ⟨M, rfl⟩ := exists_classOf x
  obtain ⟨N, hN⟩ := exists_isMirror M
  rw [mirror_classOf hN, mirror_classOf hN.symm]

end TangleClass

open TangleClass

/-- The category of framed `1`-tangles in `k + 2` dimensions.  Its objects are rows of points with
signs. -/
def TangleCategory (_k : ℕ) : Type := List Bool

namespace TangleCategory

/-- The row of points with the signs `a`, from left to right. -/
abbrev ofSigns (k : ℕ) (a : List Bool) : TangleCategory k := a

/-- The signs of the points of a row, from left to right. -/
abbrev signs (X : TangleCategory k) : List Bool := X

/-- Morphisms are isotopy classes of framed tangles, and the first factor of a composite lies below
the second. -/
instance category : Category (TangleCategory k) where
  Hom X Y := TangleClass k X.signs Y.signs
  id X := vertical k X.signs
  comp x y := stack x y
  id_comp := vertical_stack
  comp_id := stack_vertical
  assoc := stack_assoc

variable {X Y Z W : TangleCategory k}

/-- Tangles with the same curves and bases have the same class. -/
theorem classOf_comp_eqToHom {M : FramedCurves k X.signs Y.signs}
    {N : FramedCurves k Z.signs W.signs} (h : M.framing.EqOn N.framing univ) (hX : X = Z)
    (hY : Y = W) : (classOf M ≫ eqToHom hY : X ⟶ W) = eqToHom hX ≫ classOf N := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact congrArg classOf (eq_of_carrier_eq (Set.ext fun x => (h x trivial).1) (h · trivial |>.2))

/-- The first factor of a tensor product stands on the left of the second. -/
instance : MonoidalCategoryStruct (TangleCategory k) where
  tensorObj X Y := ofSigns k (X.signs ++ Y.signs)
  tensorHom x y := beside x y
  whiskerLeft X _ _ y := beside (vertical k X.signs) y
  whiskerRight x Y := beside x (vertical k Y.signs)
  tensorUnit := ofSigns k []
  associator X Y Z := eqToIso (List.append_assoc X.signs Y.signs Z.signs)
  leftUnitor X := eqToIso (List.nil_append X.signs)
  rightUnitor X := eqToIso (List.append_nil X.signs)

theorem classOf_tensorHom {L : FramedCurves k (X ⊗ Z).signs (Y ⊗ W).signs}
    {M : FramedCurves k X.signs Y.signs} {N : FramedCurves k Z.signs W.signs}
    (h : L.IsBeside M N) : (classOf M ⊗ₘ classOf N : X ⊗ Z ⟶ Y ⊗ W) = classOf L :=
  beside_classOf h

theorem tensor_assoc (X Y Z : TangleCategory k) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
  List.append_assoc X.signs Y.signs Z.signs

theorem unit_tensor (X : TangleCategory k) : 𝟙_ _ ⊗ X = X := List.nil_append X.signs

theorem tensor_unit (X : TangleCategory k) : X ⊗ 𝟙_ _ = X := List.append_nil X.signs

theorem associator_hom (X Y Z : TangleCategory k) :
    (α_ X Y Z).hom = eqToHom (tensor_assoc X Y Z) := rfl

theorem leftUnitor_hom (X : TangleCategory k) : (λ_ X).hom = eqToHom (unit_tensor X) := rfl

theorem rightUnitor_hom (X : TangleCategory k) : (ρ_ X).hom = eqToHom (tensor_unit X) := rfl

theorem eqToHom_tensorHom_eqToHom (h : X = Y) (h' : Z = W) :
    eqToHom h ⊗ₘ eqToHom h' = eqToHom (congrArg₂ (· ⊗ ·) h h') := by
  subst h h'
  exact vertical_beside X.signs Z.signs

theorem associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : TangleCategory k} (x₁ : X₁ ⟶ Y₁) (x₂ : X₂ ⟶ Y₂)
    (x₃ : X₃ ⟶ Y₃) :
    ((x₁ ⊗ₘ x₂) ⊗ₘ x₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (x₁ ⊗ₘ x₂ ⊗ₘ x₃) := by
  obtain ⟨M, rfl⟩ := exists_classOf x₁
  obtain ⟨N, rfl⟩ := exists_classOf x₂
  obtain ⟨P, rfl⟩ := exists_classOf x₃
  obtain ⟨M', N', P', L, L', X, X', hM, hN, hP, h1, h2, h3, h4, h5⟩ :=
    FramedCurves.exists_isBeside_isBeside M N P
  rw [classOf_eq_iff.2 hM, classOf_eq_iff.2 hN, classOf_eq_iff.2 hP, classOf_tensorHom h1,
    classOf_tensorHom h2, classOf_tensorHom h3, classOf_tensorHom h4]
  exact classOf_comp_eqToHom h5 (tensor_assoc ..) (tensor_assoc ..)

theorem leftUnitor_naturality (x : X ⟶ Y) :
    (𝟙 (𝟙_ (TangleCategory k)) ⊗ₘ x) ≫ (λ_ Y).hom = (λ_ X).hom ≫ x := by
  obtain ⟨M, rfl⟩ := exists_classOf x
  obtain ⟨U, L, -, hU, h, -, h', -⟩ := FramedCurves.exists_isBeside_nil M
  rw [← show classOf U = 𝟙 (𝟙_ (TangleCategory k)) from classOf_of_isUpright hU,
    classOf_tensorHom h]
  exact classOf_comp_eqToHom h' (unit_tensor _) (unit_tensor _)

theorem rightUnitor_naturality (x : X ⟶ Y) :
    (x ⊗ₘ 𝟙 (𝟙_ (TangleCategory k))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ x := by
  obtain ⟨M, rfl⟩ := exists_classOf x
  obtain ⟨U, -, R, hU, -, h, -, h'⟩ := FramedCurves.exists_isBeside_nil M
  rw [← show classOf U = 𝟙 (𝟙_ (TangleCategory k)) from classOf_of_isUpright hU,
    classOf_tensorHom h]
  exact classOf_comp_eqToHom h' (tensor_unit _) (tensor_unit _)

theorem pentagon (W X Y Z : TangleCategory k) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  rw [← eqToHom_refl Z rfl, ← eqToHom_refl W rfl]
  simp only [associator_hom, eqToHom_tensorHom_eqToHom, eqToHom_trans]

theorem triangle (X Y : TangleCategory k) :
    (α_ X (𝟙_ _) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y := by
  rw [← eqToHom_refl X rfl, ← eqToHom_refl Y rfl]
  simp only [associator_hom, leftUnitor_hom, rightUnitor_hom, eqToHom_tensorHom_eqToHom,
    eqToHom_trans]

instance monoidal : MonoidalCategory (TangleCategory k) := .ofTensorHom
  (id_tensorHom_id := fun X Y => vertical_beside X.signs Y.signs)
  (id_tensorHom := fun _ _ _ _ => rfl)
  (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun x y x' y' => stack_beside x x' y y')
  (associator_naturality := associator_naturality)
  (leftUnitor_naturality := leftUnitor_naturality)
  (rightUnitor_naturality := rightUnitor_naturality)
  (pentagon := pentagon)
  (triangle := triangle)

/-- The adjoint of a morphism is its mirror image. -/
instance dagger : DaggerCategory (TangleCategory k) where
  dagger x := mirror x
  dagger_id X := mirror_vertical X.signs
  dagger_comp x y := mirror_stack x y
  dagger_dagger x := mirror_mirror x

end TangleCategory

end Supplements

namespace FurtherTheorems

open Supplements TangleClass TangleCategory Functor.LaxMonoidal

variable {k : ℕ}

/-- The category with duals of framed `1`-tangles in `k + 2` dimensions, given up to isomorphism, as
`C`.  It exists for every `k`, and any two are equivalent by a functor that keeps all tangles:
`FurtherTheorems.TangleModel.exists_model_and_equivalence`.  Its objects are rows of points with signs
and its morphisms are the isotopy classes of framed tangles: the functor to `TangleCategory k` is
bijective on objects and on morphisms and strictly monoidal.  So composition is vertical
juxtaposition, the tensor product horizontal juxtaposition, and the adjoint of a morphism is its
mirror image.  The dual of a row of points is its mirror image, the unit of the duality of a single
point is a cup, and the braiding of two single points is a crossing.  For several points the laws of
`C` determine the braiding, and the unit up to an isomorphism of the dual.  The twist comes from the
two.

Convention: The case n = 1, up to isomorphism; neither existence nor freeness is claimed. Objects are rows of points, not isotopy classes. Units of duals are arcs, braidings crossings (Figures 8, 26, 30), the left strand deeper, which is open there. Laws fix other braidings, and other units up to isomorphism. In full: C is the category with duals of framed tangles up to isomorphism; its existence and freeness are no part of this. For more points the laws of C fix braidings, and units up to isomorphism.

See more: baez-dolan-higher-dimensional-algebra-tqft p.24
See more: baez-dolan-higher-dimensional-algebra-tqft p.25 -/
structure TangleModel (C : CategoryWithDuals.{v, u} k) where
  /-- The signs of the points that make up an object, from left to right. -/
  signs : C ≃ List Bool
  /-- The functor that takes every morphism to the class of its tangles. -/
  tangles : C ⥤ TangleCategory k
  tangles_obj (X : C) : tangles.obj X = ofSigns k (signs X)
  full : tangles.Full
  faithful : tangles.Faithful
  monoidal : tangles.Monoidal
  isStrict (X Y : C) : (∃ h, ε tangles = eqToHom h) ∧ ∃ h, μ tangles X Y = eqToHom h
  tangles_dagger {X Y : C} (f : X ⟶ Y) : tangles.map f† = (tangles.map f)†
  signs_dual (X : C) : signs (ᘁX) = ((signs X).map (!·)).reverse
  tangles_coevaluation (X : C) (hX : (signs X).length = 1) :
    ∃ M, tangles.map (η_ (ᘁX) X) = classOf M ∧ M.IsCup
  tangles_braiding (hk : 0 < k) (X Y : C) (hX : (signs X).length = 1)
    (hY : (signs Y).length = 1) : let _ := C.braidedCategory hk
    ∃ M, tangles.map (β_ X Y).hom = classOf M ∧ M.IsCrossing

end FurtherTheorems
