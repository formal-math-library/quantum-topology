import Canon.CategoryTheory.Monoidal.Spherical.TraceIdeal
import Canon.Lemmas.CategoryTheory.TwistedLine
import Canon.QT.Witnesses.CategoryTheory.Monoidal.Spherical.TraceIdeal.MatrixModel
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-!
# Tests for ideals of monoidal categories and traces on ideals of pivotal categories

Examples are taken in the category of types, in the discrete monoidal category of a free
monoid, in the category of matrices over `ℚ` and in the lines graded by a group with the
pivotal structure of a character.
-/

namespace TraceIdealChecks

open CategoryTheory MonoidalCategory PivotalCategory ObjectProperty

section PartialTrace

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- The left partial trace over `X` of an endomorphism of `X`, read as an endomorphism of
`X ⊗ 𝟙`, is its left trace. -/
theorem leftPartialTrace_eq_leftTrace {X : C} (f : X ⟶ X) :
    leftPartialTrace X ((ρ_ X).hom ≫ f ≫ (ρ_ X).inv) = leftTrace f := by
  simp only [leftPartialTrace, leftTrace]
  monoidal

/-- The right partial trace over `X` of an endomorphism of `X`, read as an endomorphism of
`𝟙 ⊗ X`, is its right trace. -/
theorem rightPartialTrace_eq_rightTrace {X : C} (f : X ⟶ X) :
    rightPartialTrace X ((λ_ X).hom ≫ f ≫ (λ_ X).inv) = rightTrace f := by
  simp only [rightPartialTrace, rightTrace]
  monoidal

end PartialTrace

section IdealLaws

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Every object of a monoidal category belongs to the class of all objects, which is an
ideal. -/
instance top_isIdeal : (⊤ : ObjectProperty C).IsIdeal where
  of_retract _ _ := trivial
  tensor_left_mem _ _ := trivial
  tensor_right_mem _ _ := trivial

/-- A left ideal is replete: it contains every object isomorphic to one of its objects. -/
theorem isLeftIdeal_mem_of_iso {I : ObjectProperty C} [I.IsLeftIdeal] {X Y : C} (e : X ≅ Y)
    (hX : I X) : I Y :=
  I.prop_of_iso e hX

/-- In a braided category every left ideal is an ideal. -/
theorem isIdeal_of_isLeftIdeal_of_braided [BraidedCategory C] (I : ObjectProperty C)
    [I.IsLeftIdeal] : I.IsIdeal where
  tensor_right_mem Y hX := I.prop_of_iso (β_ Y _) (IsLeftIdeal.tensor_left_mem Y hX)

variable [LeftRigidCategory C]

/-- A left ideal of a pivotal category is closed under biduality. -/
theorem isLeftIdeal_leftDual_leftDual_mem [PivotalCategory C] {I : ObjectProperty C}
    [I.IsLeftIdeal] {X : C} (hX : I X) : I (ᘁ(ᘁX)) :=
  I.prop_of_iso (pivot X) hX

/-- An ideal is closed under duality: the left dual `ᘁX` is a retract of `ᘁX ⊗ (X ⊗ ᘁX)`. -/
theorem isIdeal_leftDual_mem {I : ObjectProperty C} [I.IsIdeal] {X : C} (hX : I X) :
    I (ᘁX) := by
  refine I.prop_of_retract (Y := (ᘁX) ⊗ (X ⊗ (ᘁX)))
    { i := (λ_ (ᘁX)).inv ≫ η_ (ᘁX) X ▷ (ᘁX) ≫ (α_ _ _ _).hom
      r := (ᘁX) ◁ ε_ (ᘁX) X ≫ (ρ_ _).hom
      retract := ?_ } (IsLeftIdeal.tensor_left_mem _ (IsRightIdeal.tensor_right_mem _ hX))
  have h := ExactPairing.evaluation_coevaluation (ᘁX) X
  simp only [Category.assoc]
  rw [reassoc_of% h]
  simp

/-- The duals of a left ideal form a right ideal: if `I` is a left ideal, the class of the
objects `Y` whose left dual lies in `I` is a right ideal. -/
theorem isRightIdeal_leftDual_of_isLeftIdeal (I : ObjectProperty C) [I.IsLeftIdeal] :
    IsRightIdeal (fun Y : C => I (ᘁY)) where
  of_retract {U Y} r hY :=
    I.prop_of_retract (X := (ᘁU)) (Y := (ᘁY))
      { i := leftAdjointMate r.r
        r := leftAdjointMate r.i
        retract := by rw [← comp_leftAdjointMate, r.retract, leftAdjointMate_id] } hY
  tensor_right_mem {Y} Z hY :=
    I.prop_of_iso (leftDualTensorIso Y Z).symm (IsLeftIdeal.tensor_left_mem (ᘁZ) hY)

/-- The duals of a right ideal form a left ideal: if `I` is a right ideal, the class of the
objects `Y` whose left dual lies in `I` is a left ideal. -/
theorem isLeftIdeal_leftDual_of_isRightIdeal (I : ObjectProperty C) [I.IsRightIdeal] :
    IsLeftIdeal (fun Y : C => I (ᘁY)) where
  of_retract {U Y} r hY :=
    I.prop_of_retract (X := (ᘁU)) (Y := (ᘁY))
      { i := leftAdjointMate r.r
        r := leftAdjointMate r.i
        retract := by rw [← comp_leftAdjointMate, r.retract, leftAdjointMate_id] } hY
  tensor_left_mem {Y} Z hY :=
    I.prop_of_iso (leftDualTensorIso Z Y).symm (IsRightIdeal.tensor_right_mem (ᘁZ) hY)

/-- A left ideal that contains an object exactly when it contains its left dual is an
ideal. -/
theorem isIdeal_of_isLeftIdeal_of_leftDual_mem_iff (I : ObjectProperty C) [I.IsLeftIdeal]
    (h : ∀ X : C, I (ᘁX) ↔ I X) : I.IsIdeal := by
  have e : (fun Y : C => I (ᘁY)) = I := funext fun X => propext (h X)
  have hR := isRightIdeal_leftDual_of_isLeftIdeal I
  rw [e] at hR
  exact { tensor_right_mem := fun Y hX => hR.tensor_right_mem Y hX }

/-- An ideal of a pivotal category contains an object exactly when it contains its left
dual. -/
theorem isIdeal_leftDual_mem_iff [PivotalCategory C] (I : ObjectProperty C) [I.IsIdeal]
    (X : C) : I (ᘁX) ↔ I X :=
  ⟨fun h => I.prop_of_iso (pivot X).symm (isIdeal_leftDual_mem h), isIdeal_leftDual_mem⟩

end IdealLaws

section Types

universe u

/-- The empty types, as a class of objects of the cartesian monoidal category of types. -/
def emptyTypes : ObjectProperty (Type u) := fun X => IsEmpty X

/-- The empty types form an ideal of the category of types. -/
theorem emptyTypes_isIdeal : emptyTypes.{u}.IsIdeal where
  of_retract r hX := ⟨fun x => (hX : IsEmpty _).false (r.i x)⟩
  tensor_left_mem _ hX := ⟨fun p => (hX : IsEmpty _).false (p : _ × _).2⟩
  tensor_right_mem _ hX := ⟨fun p => (hX : IsEmpty _).false (p : _ × _).1⟩

/-- The empty types form a left ideal of the category of types. -/
theorem emptyTypes_isLeftIdeal : emptyTypes.{u}.IsLeftIdeal :=
  emptyTypes_isIdeal.toIsLeftIdeal

/-- The empty types form a right ideal of the category of types. -/
theorem emptyTypes_isRightIdeal : emptyTypes.{u}.IsRightIdeal :=
  emptyTypes_isIdeal.toIsRightIdeal

/-- The ideal of the empty types contains the empty type and not the one-point type. -/
theorem emptyTypes_pEmpty_and_not_pUnit :
    emptyTypes.{u} PEmpty ∧ ¬ emptyTypes.{u} PUnit :=
  ⟨(inferInstance : IsEmpty PEmpty), fun h => (h : IsEmpty PUnit).false PUnit.unit⟩

/-- The nonempty types are closed under retraction, but they are not a left ideal of the
category of types: the product of the empty type with a point is empty. -/
theorem nonemptyTypes_not_isLeftIdeal :
    (∀ {U X : Type u}, Retract U X → Nonempty X → Nonempty U) ∧
      ¬ IsLeftIdeal (C := Type u) (fun X => Nonempty X) := by
  refine ⟨fun r ⟨x⟩ => ⟨r.r x⟩, fun h => ?_⟩
  obtain ⟨p⟩ := h.tensor_left_mem (X := PUnit) PEmpty ⟨PUnit.unit⟩
  exact (p : PEmpty × PUnit).1.elim

/-- The types that are empty or infinite are closed under multiplication on the left, but
they are not a left ideal of the category of types: a point is a retract of the natural
numbers. -/
theorem emptyOrInfinite_not_isLeftIdeal :
    (∀ (X Y : Type u), (IsEmpty X ∨ Infinite X) → (IsEmpty (Y ⊗ X) ∨ Infinite (Y ⊗ X))) ∧
      ¬ IsLeftIdeal (C := Type u) (fun X => IsEmpty X ∨ Infinite X) := by
  refine ⟨fun X Y hX => ?_, fun h => ?_⟩
  · change IsEmpty (Y × X) ∨ Infinite (Y × X)
    rcases hX with hX | hX
    · exact Or.inl inferInstance
    · rcases isEmpty_or_nonempty Y with hY | hY
      · exact Or.inl inferInstance
      · exact Or.inr (infinite_prod.2 (Or.inr ⟨hY, hX⟩))
  · let r : Retract (PUnit.{u + 1}) (ULift.{u} ℕ) :=
      { i := TypeCat.ofHom fun _ => ULift.up 0
        r := TypeCat.ofHom fun _ => PUnit.unit
        retract := rfl }
    rcases h.of_retract r (Or.inr inferInstance) with h1 | h1
    · exact h1.false PUnit.unit
    · exact not_finite PUnit

end Types

section FreeMonoid

/-- The words in the letters `true`, `false` that end in the letter `true`, as a class of
objects of the discrete monoidal category of the free monoid on two letters. -/
def endsInTrue : ObjectProperty (Discrete (FreeMonoid Bool)) :=
  fun X => ∃ u : FreeMonoid Bool, X.as = u * FreeMonoid.of true

/-- In a discrete category a retract of an object is that object. -/
theorem eq_of_retract_discrete {M : Type} {U X : Discrete M} (r : Retract U X) : U = X :=
  Discrete.ext (Discrete.eq_of_hom r.i)

/-- The words ending in `true` form a left ideal of the free monoid on two letters: a word
stays in the class when letters are put before it. -/
theorem endsInTrue_isLeftIdeal : endsInTrue.IsLeftIdeal where
  of_retract r hX := by rw [eq_of_retract_discrete r]; exact hX
  tensor_left_mem Y := by
    rintro ⟨u, hu⟩
    exact ⟨Y.as * u, by rw [mul_assoc, ← hu]; rfl⟩

/-- The words ending in `true` do not form a right ideal: the word `true false` ends in
`false`. -/
theorem endsInTrue_not_isRightIdeal : ¬ endsInTrue.IsRightIdeal := by
  intro h
  obtain ⟨u, hu⟩ := h.tensor_right_mem (X := ⟨FreeMonoid.of true⟩) ⟨FreeMonoid.of false⟩
    ⟨1, (one_mul _).symm⟩
  have h1 : (FreeMonoid.of true * FreeMonoid.of false : FreeMonoid Bool) =
      u * FreeMonoid.of true := hu
  have h2 := congrArg (fun w => (FreeMonoid.toList w).getLast?) h1
  simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at h2

/-- A left ideal need not be an ideal: the words ending in `true`. -/
theorem endsInTrue_not_isIdeal : ¬ endsInTrue.IsIdeal :=
  fun h => endsInTrue_not_isRightIdeal h.toIsRightIdeal

end FreeMonoid

section Traces

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C] {k : Type w} [CommRing k] [Preadditive C] [Linear k C]

/-- A left trace takes the same value at the identities of isomorphic objects. -/
theorem leftTrace_id_eq_of_iso {I : ObjectProperty C} [I.IsLeftIdeal]
    (t : LeftTraceOnIdeal k I) {U V : C} (hU : I U) (hV : I V) (e : U ≅ V) :
    t.trace V hV (𝟙 V) = t.trace U hU (𝟙 U) := by
  simpa using t.trace_comp_comm hU hV e.hom e.inv

/-- A left trace takes the same value at an endomorphism and at its double dual. -/
theorem leftTrace_leftAdjointMate_leftAdjointMate {I : ObjectProperty C} [I.IsLeftIdeal]
    (t : LeftTraceOnIdeal k I) {X : C} (hX : I X) (hXX : I (ᘁ(ᘁX))) (f : X ⟶ X) :
    t.trace (ᘁ(ᘁX)) hXX (leftAdjointMate (leftAdjointMate f)) = t.trace X hX f := by
  have h1 : leftAdjointMate (leftAdjointMate f) = (pivot X).inv ≫ f ≫ (pivot X).hom := by
    rw [pivot_naturality, Iso.inv_hom_id_assoc]
  rw [h1]
  simpa using t.trace_comp_comm hX hXX (pivot X).hom ((pivot X).inv ≫ f)

/-- A trace on an ideal is compatible with the partial traces on both sides at once:
`t_{Y ⊗ (X ⊗ Z)}(f) = t_X(tr_r^Z(tr_l^Y(f)))`. -/
theorem trace_tensor_tensor {I : ObjectProperty C} [I.IsIdeal] (t : TraceOnIdeal k I)
    {X : C} (hX : I X) (Y Z : C) (f : Y ⊗ (X ⊗ Z) ⟶ Y ⊗ (X ⊗ Z)) :
    t.trace (Y ⊗ (X ⊗ Z)) (IsLeftIdeal.tensor_left_mem Y (IsRightIdeal.tensor_right_mem Z hX)) f
      = t.trace X hX (rightPartialTrace Z (leftPartialTrace Y f)) :=
  (t.trace_tensor_left (IsRightIdeal.tensor_right_mem Z hX) Y f).trans
    (t.trace_tensor_right hX Z (leftPartialTrace Y f))

/-- A left trace on a left ideal that contains the unit object is determined by its form on
the unit object: `t_X(f) = t_𝟙(tr_l(f))`. -/
theorem leftTraceOnIdeal_trace_eq {I : ObjectProperty C} [I.IsLeftIdeal]
    (t : LeftTraceOnIdeal k I) (h1 : I (𝟙_ C)) {X : C} (hX : I X) (f : X ⟶ X) :
    t.trace X hX f = t.trace (𝟙_ C) h1 (leftTrace f) := by
  have h := t.trace_comp_comm hX (IsLeftIdeal.tensor_left_mem X h1) (f ≫ (ρ_ X).inv) (ρ_ X).hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  rw [← h, t.trace_tensor_left h1 X, leftPartialTrace_eq_leftTrace]

/-- Where the endomorphisms of the unit object are the multiples of its identity, as in a
pivotal `k`-category, a left trace on a left ideal that contains the unit object is a multiple
of the left trace of the category: if `tr_l(f) = c id_𝟙` then `t_X(f) = c t_𝟙(id_𝟙)`. -/
theorem leftTraceOnIdeal_trace_eq_mul {I : ObjectProperty C} [I.IsLeftIdeal]
    (t : LeftTraceOnIdeal k I) (h1 : I (𝟙_ C)) {X : C} (hX : I X) (f : X ⟶ X) (c : k)
    (hc : leftTrace f = c • 𝟙 (𝟙_ C)) :
    t.trace X hX f = c * t.trace (𝟙_ C) h1 (𝟙 (𝟙_ C)) := by
  rw [leftTraceOnIdeal_trace_eq t h1 hX f, hc, map_smul, smul_eq_mul]

/-- A right trace on a right ideal that contains the unit object is determined by its form on
the unit object: `t_X(f) = t_𝟙(tr_r(f))`. -/
theorem rightTraceOnIdeal_trace_eq {I : ObjectProperty C} [I.IsRightIdeal]
    (t : RightTraceOnIdeal k I) (h1 : I (𝟙_ C)) {X : C} (hX : I X) (f : X ⟶ X) :
    t.trace X hX f = t.trace (𝟙_ C) h1 (rightTrace f) := by
  have h := t.trace_comp_comm hX (IsRightIdeal.tensor_right_mem X h1) (f ≫ (λ_ X).inv) (λ_ X).hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  rw [← h, t.trace_tensor_right h1 X, rightPartialTrace_eq_rightTrace]

/-- A trace on an ideal that contains the unit object does not tell the left trace of an
endomorphism from its right trace. -/
theorem traceOnIdeal_trace_leftTrace_eq {I : ObjectProperty C} [I.IsIdeal]
    (t : TraceOnIdeal k I) (h1 : I (𝟙_ C)) {X : C} (hX : I X) (f : X ⟶ X) :
    t.trace (𝟙_ C) h1 (leftTrace f) = t.trace (𝟙_ C) h1 (rightTrace f) :=
  (leftTraceOnIdeal_trace_eq t.toLeftTraceOnIdeal h1 hX f).symm.trans
    (rightTraceOnIdeal_trace_eq t.toRightTraceOnIdeal h1 hX f)

end Traces

section Matrix

open QT.Witnesses.CategoryTheory.Monoidal.Spherical.TraceIdeal.MatrixModel

/-- In the category of matrices over `ℚ` the left partial trace contracts the first index. -/
theorem leftPartialTrace_matrix (Y : MatObj) {X Z : MatObj} (f : Y ⊗ X ⟶ Y ⊗ Z)
    (z : Z.carrier) (x : X.carrier) :
    MatHom.mat (leftPartialTrace Y f) z x = ∑ y : Y.carrier, MatHom.mat f (y, z) (y, x) :=
  mat_leftPartialTrace Y f z x

/-- In the category of matrices over `ℚ` the right partial trace contracts the second
index. -/
theorem rightPartialTrace_matrix (Y : MatObj) {X Z : MatObj} (g : X ⊗ Y ⟶ Z ⊗ Y)
    (z : Z.carrier) (x : X.carrier) :
    MatHom.mat (rightPartialTrace Y g) z x = ∑ y : Y.carrier, MatHom.mat g (z, y) (x, y) :=
  mat_rightPartialTrace Y g z x

/-- The ordinary trace of matrices is a trace on the ideal of all objects of the category of
matrices over `ℚ`. -/
theorem exists_traceOnIdeal_matrixTrace :
    ∃ t : TraceOnIdeal ℚ (⊤ : ObjectProperty MatObj),
      ∀ (X : MatObj) (f : X ⟶ X), t.trace X trivial f = Matrix.trace (MatHom.mat f) :=
  ⟨matTrace, fun _ _ => rfl⟩

/-- The trace of the identity of an object of the category of matrices is its dimension; it
is `2` for the plane. -/
theorem matTrace_id_eq_card (X : MatObj) :
    matTrace.trace X trivial (𝟙 X) = Fintype.card X.carrier ∧
      matTrace.trace plane trivial (𝟙 plane) = 2 :=
  ⟨matTrace_id X, matTrace_id_fin_two⟩

/-- The left trace of an endomorphism in the category of matrices is the trace of its
matrix. -/
theorem leftTrace_matrix {X : MatObj} (f : X ⟶ X) :
    leftTrace f = Matrix.trace (MatHom.mat f) • 𝟙 (𝟙_ MatObj) := by
  rw [← leftPartialTrace_eq_leftTrace]
  apply MatHom.ext'
  ext u u'
  rw [mat_leftPartialTrace]
  have hR : (Matrix.trace (MatHom.mat f) • 𝟙 (𝟙_ MatObj) : 𝟙_ MatObj ⟶ 𝟙_ MatObj).mat u u' =
      Matrix.trace (MatHom.mat f) := by
    cases u
    cases u'
    exact mul_one _
  rw [hR]
  simp [Matrix.mul_apply, mat_rightUnitor_hom_apply', mat_rightUnitor_inv_apply', Matrix.trace]

/-- Every left trace on the ideal of all objects of the category of matrices is a multiple of
the ordinary trace: the factor is its value at the identity of the unit object. -/
theorem leftTraceOnIdeal_matrix_eq (t : LeftTraceOnIdeal ℚ (⊤ : ObjectProperty MatObj))
    (X : MatObj) (f : X ⟶ X) :
    t.trace X trivial f =
      Matrix.trace (MatHom.mat f) * t.trace (𝟙_ MatObj) trivial (𝟙 (𝟙_ MatObj)) := by
  rw [leftTraceOnIdeal_trace_eq t trivial trivial f, leftTrace_matrix, map_smul, smul_eq_mul]

/-- The sum of all entries of a matrix is a linear form on each space of endomorphisms of the
category of matrices, but these forms are not a left trace on the ideal of all objects: they
are not cyclic. -/
theorem not_exists_leftTraceOnIdeal_entrySum :
    ¬ ∃ t : LeftTraceOnIdeal ℚ (⊤ : ObjectProperty MatObj),
      ∀ (X : MatObj) (f : X ⟶ X), t.trace X trivial f = ∑ i, ∑ j, MatHom.mat f i j := by
  rintro ⟨t, ht⟩
  have e := t.trace_comp_comm (U := plane) (V := plane) trivial trivial
    (⟨!![0, 1; 0, 0]⟩ : MatHom plane plane) (⟨!![1, 0; 0, 0]⟩ : MatHom plane plane)
  rw [ht, ht] at e
  simp [Fin.sum_univ_two, Matrix.mul_apply] at e

end Matrix

section Lines

open TwistedLine

variable {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}

/-- In the lines with the pivotal structure of the character `χ`, the left partial trace over
the line of degree `g` multiplies the scalar by `χ g`. -/
theorem scalar_leftPartialTrace (Y : TwistedLine k G χ) {X Z : TwistedLine k G χ}
    (f : Y ⊗ X ⟶ Y ⊗ Z) : scalar (leftPartialTrace Y f) = scalar f * χ Y.deg := by
  simp [leftPartialTrace]

/-- In the lines with the pivotal structure of the character `χ`, the right partial trace
over the line of degree `g` divides the scalar by `χ g`. -/
theorem scalar_rightPartialTrace (Y : TwistedLine k G χ) {X Z : TwistedLine k G χ}
    (g : X ⊗ Y ⟶ Z ⊗ Y) : scalar (rightPartialTrace Y g) = ↑(χ Y.deg)⁻¹ * scalar g := by
  simp [rightPartialTrace]

/-- The left traces of the endomorphisms are a left trace on the ideal of all lines: the form
of the line of degree `g` is `f ↦ χ(g) f`. -/
def lineLeftTrace (χ : G →* kˣ) :
    LeftTraceOnIdeal k (⊤ : ObjectProperty (TwistedLine k G χ)) :=
  ⟨fun X _ => (χ X.deg : k) • scalarₗ X X, fun {X} _ Y f => by
    simp only [LinearMap.smul_apply, scalarₗ_apply, smul_eq_mul, scalar_leftPartialTrace,
      deg_tensorObj, map_mul, Units.val_mul]
    ring, fun {U V} _ _ g h => by
    simp only [LinearMap.smul_apply, scalarₗ_apply, smul_eq_mul, scalar_comp]
    by_cases e : U.deg = V.deg
    · rw [e]; ring
    · rw [scalar_eq_zero g e]; ring⟩

/-- The right traces of the endomorphisms are a right trace on the ideal of all lines: the
form of the line of degree `g` is `f ↦ χ(g)⁻¹ f`. -/
def lineRightTrace (χ : G →* kˣ) :
    RightTraceOnIdeal k (⊤ : ObjectProperty (TwistedLine k G χ)) :=
  ⟨fun X _ => (↑(χ X.deg)⁻¹ : k) • scalarₗ X X, fun {X} _ Z f => by
    simp only [LinearMap.smul_apply, scalarₗ_apply, smul_eq_mul, scalar_rightPartialTrace,
      deg_tensorObj, map_mul, mul_inv_rev, Units.val_mul]
    ring, fun {U V} _ _ g h => by
    simp only [LinearMap.smul_apply, scalarₗ_apply, smul_eq_mul, scalar_comp]
    by_cases e : U.deg = V.deg
    · rw [e]; ring
    · rw [scalar_eq_zero g e]; ring⟩

/-- If the character `χ` takes the values `1` and `-1` only, the forms `f ↦ χ(g) f` are a
trace on the ideal of all lines. -/
def lineTrace (χ : G →* kˣ) (hχ : ∀ g, χ g * χ g = 1) :
    TraceOnIdeal k (⊤ : ObjectProperty (TwistedLine k G χ)) where
  toLeftTraceOnIdeal := lineLeftTrace χ
  trace_tensor_right {X} _ Z f := by
    have h : (↑(χ Z.deg)⁻¹ : k) = χ Z.deg := by
      rw [inv_eq_of_mul_eq_one_right (hχ Z.deg)]
    change (χ (X ⊗ Z).deg : k) • scalarₗ (X ⊗ Z) (X ⊗ Z) f =
      (χ X.deg : k) • scalarₗ X X (rightPartialTrace Z f)
    simp only [scalarₗ_apply, smul_eq_mul, scalar_rightPartialTrace, deg_tensorObj, map_mul,
      Units.val_mul, h]
    ring

/-- The lines graded by the nonzero rationals, with the pivotal isomorphism of the line of
degree `q` the scalar `q`: the character is the identity. This category is not spherical. -/
abbrev UnitLine : Type := TwistedLine ℚ ℚˣ (MonoidHom.id ℚˣ)

/-- The line of degree `2`. -/
def two : UnitLine := ⟨Units.mk0 2 two_ne_zero⟩

/-- In the lines graded by the nonzero rationals, the left trace of the identity of the line
of degree `2` is `2` and its right trace is `1 / 2`. -/
theorem leftTrace_two_and_rightTrace_two :
    leftTrace (𝟙 two) = (2 : ℚ) • 𝟙 (𝟙_ UnitLine) ∧
      rightTrace (𝟙 two) = (2⁻¹ : ℚ) • 𝟙 (𝟙_ UnitLine) := by
  constructor <;> apply TwistedLine.hom_ext <;> simp [scalar_leftTrace, scalar_rightTrace, two]

/-- In the lines graded by the nonzero rationals, the forms `f ↦ q f` on the lines of degree
`q`, which are the left traces, are a left trace on the ideal of all lines. -/
theorem exists_leftTraceOnIdeal_unitLine :
    ∃ t : LeftTraceOnIdeal ℚ (⊤ : ObjectProperty UnitLine),
      ∀ (X : UnitLine) (f : X ⟶ X), t.trace X trivial f = (X.deg : ℚ) * scalar f :=
  ⟨lineLeftTrace _, fun _ _ => rfl⟩

/-- In the lines graded by the nonzero rationals, the forms `f ↦ q f` on the lines of degree
`q` are not a right trace on the ideal of all lines: they are cyclic, but not compatible with
the right partial traces. -/
theorem not_exists_rightTraceOnIdeal_unitLine :
    ¬ ∃ t : RightTraceOnIdeal ℚ (⊤ : ObjectProperty UnitLine),
      ∀ (X : UnitLine) (f : X ⟶ X), t.trace X trivial f = (X.deg : ℚ) * scalar f := by
  rintro ⟨t, ht⟩
  have h := rightTraceOnIdeal_trace_eq t trivial (X := two) trivial (𝟙 two)
  rw [ht, ht, scalar_rightTrace] at h
  norm_num [two] at h

/-- In the lines graded by the nonzero rationals, the scalars of the endomorphisms, which
forget the pivotal structure, are not a left trace on the ideal of all lines. -/
theorem not_exists_leftTraceOnIdeal_scalar :
    ¬ ∃ t : LeftTraceOnIdeal ℚ (⊤ : ObjectProperty UnitLine),
      ∀ (X : UnitLine) (f : X ⟶ X), t.trace X trivial f = scalar f := by
  rintro ⟨t, ht⟩
  have h := leftTraceOnIdeal_trace_eq t trivial (X := two) trivial (𝟙 two)
  rw [ht, ht, scalar_leftTrace] at h
  norm_num [two] at h

/-- In the lines graded by the nonzero rationals every left trace on the ideal of all lines is
a multiple of the family of the left traces: its form on the line of degree `q` is
`f ↦ q f t_𝟙(id_𝟙)`. -/
theorem leftTraceOnIdeal_unitLine_eq (t : LeftTraceOnIdeal ℚ (⊤ : ObjectProperty UnitLine))
    (X : UnitLine) (f : X ⟶ X) :
    t.trace X trivial f =
      (X.deg : ℚ) * scalar f * t.trace (𝟙_ UnitLine) trivial (𝟙 (𝟙_ UnitLine)) := by
  have hf : leftTrace f = ((X.deg : ℚ) * scalar f) • 𝟙 (𝟙_ UnitLine) :=
    TwistedLine.hom_ext (by simp [scalar_leftTrace, mul_comm])
  rw [leftTraceOnIdeal_trace_eq_mul t trivial trivial f _ hf]

/-- In the lines graded by the nonzero rationals, which are not spherical, the only trace on
the ideal of all lines is zero. -/
theorem traceOnIdeal_unitLine_eq_zero (t : TraceOnIdeal ℚ (⊤ : ObjectProperty UnitLine))
    (X : UnitLine) (f : X ⟶ X) : t.trace X trivial f = 0 := by
  have h := traceOnIdeal_trace_leftTrace_eq t trivial (X := two) trivial (𝟙 two)
  rw [leftTrace_two_and_rightTrace_two.1, leftTrace_two_and_rightTrace_two.2, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul] at h
  have h0 : t.trace (𝟙_ UnitLine) trivial (𝟙 (𝟙_ UnitLine)) = 0 := by linarith
  have hf : leftTrace f = scalar (leftTrace f) • 𝟙 (𝟙_ UnitLine) :=
    TwistedLine.hom_ext (by simp)
  rw [leftTraceOnIdeal_trace_eq t.toLeftTraceOnIdeal trivial trivial f, hf, map_smul, h0,
    smul_zero]

/-- In the lines graded by the nonzero rationals the right trace underlying a trace on the
ideal of all lines is zero as well: no nonzero right trace is at the same time a left trace. -/
theorem traceOnIdeal_unitLine_toRightTraceOnIdeal_eq_zero
    (t : TraceOnIdeal ℚ (⊤ : ObjectProperty UnitLine)) (X : UnitLine) (f : X ⟶ X) :
    t.toRightTraceOnIdeal.trace X trivial f = 0 :=
  traceOnIdeal_unitLine_eq_zero t X f

/-- The sign character of the group of units of the integers, with values in the rationals. -/
def signChar : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ : ℤ →* ℚ)

/-- The super lines: the lines graded by the signs, the pivotal isomorphism of the odd line
being `-1`. -/
abbrev SuperLine : Type := TwistedLine ℚ ℤˣ signChar

/-- On the super lines the forms `f ↦ ± f`, with the sign of the degree, are a trace on the
ideal of all lines (the supertrace); its value at the identity of the odd line is `-1`. -/
theorem exists_traceOnIdeal_superLine :
    ∃ t : TraceOnIdeal ℚ (⊤ : ObjectProperty SuperLine),
      (∀ (X : SuperLine) (f : X ⟶ X), t.trace X trivial f = ((X.deg : ℤ) : ℚ) * scalar f) ∧
        t.trace ⟨-1⟩ trivial (𝟙 _) = -1 := by
  refine ⟨lineTrace signChar fun g => ?_, fun _ _ => rfl, ?_⟩
  · rw [← map_mul, Int.units_mul_self, map_one]
  · change ((((-1 : ℤˣ) : ℤ) : ℚ)) * 1 = -1
    norm_num

end Lines

end TraceIdealChecks
