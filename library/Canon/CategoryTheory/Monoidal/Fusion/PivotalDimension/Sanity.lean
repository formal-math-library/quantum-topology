import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension
import Canon.CategoryTheory.Monoidal.Rigid.QuantumTrace
import Canon.TensorCat.Nondegenerate
import Canon.TensorCat.Pivotal
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.TensorCat.PointedRescaled
import Canon.Lemmas.TensorCat.VecTrace

/-!
# Tests for the left and right quantum traces

* The two traces differ in general: in the pointed category of `ℤ/3` over `ℤ/7`, with the
  objects of opposite degree made left duals through pairings rescaled by the character
  `g ↦ 2 ^ g`, the right trace of a morphism from the object of degree `1` to its double dual
  is four times its left trace.
* In a rigid monoidal category, the setting of the source, the two traces are the composites
  of a coevaluation, the morphism tensored with the identity of the dual, and an evaluation.
  The traces ask only for the two duals they use.
* The unit object: both traces of an endomorphism of the unit object are that endomorphism.
* Proposition 4.7.3 of Etingof, Gelaki, Nikshych and Ostrik, *Tensor categories*: the left
  trace of `a` is the right trace of the mate of `a`, and conversely; the traces are additive
  and linear, and additive over a decomposition of the object into summands; the left trace of
  a morphism that the comparison of double duals turns into a tensor product is the product of
  the traces, where the trace of the second factor is a scalar; `Tr(c ≫ a) = Tr(a ≫ c**)`.
* In a braided category, with the left duals that the braiding makes of the right duals, the
  right trace is the left trace.
* Finite-dimensional vector spaces: the traces of an endomorphism followed by the canonical
  map to the double dual are the trace of linear algebra; values on the rational plane; a
  nonzero morphism of trace zero.
* The pointed category of an abelian group with a bicharacter: the traces of a morphism are
  its scalar.
* The other carriers of the left trace in the library are the same morphism, and the right
  trace of a morphism `X** ⟶ X` is the right quantum trace of the library's nondegenerate
  braided categories; the dimension of an object for a pivotal structure is a left trace.
-/

namespace CategoryTheory.PivotalDimensionSanity

open MonoidalCategory

universe w v u

section Rescaled

/-- The two traces differ in general, and each runs through its own duals. In the pointed
category of `ℤ/3` over `ℤ/7` let the object of degree `-g` be a left dual of the object of
degree `g` through the pairing rescaled by the character `g ↦ 2 ^ g`: coevaluation `2 ^ g`,
evaluation `2 ^ (-g)`; the right duals keep the pairings of scalar `1`. For a morphism `a` from
the object of degree `1` to the object of degree `-(-1)`, its double dual on either side, the
left trace is the scalar of `a`, as the right duals give it, and the right trace through the
rescaled left duals is `2 ⬝ 2 = 4` times the scalar of `a`: the coevaluation of the object of
degree `1` and the evaluation of the object of degree `-1` each give a factor `2`. -/
theorem scalar_quantumTrace_rescaled
    (a : (⟨1⟩ : TensorCat.Pointed TensorCat.Pointed.bicharThree) ⟶
      (⟨-(-1)⟩ : TensorCat.Pointed TensorCat.Pointed.bicharThree)) :
    TensorCat.Pointed.scalar (leftQuantumTrace a) = TensorCat.Pointed.scalar a ∧
      TensorCat.Pointed.scalar (@rightQuantumTrace _ _ _ _
        (TensorCat.Pointed.hasLeftDualThree _) (TensorCat.Pointed.hasLeftDualThree _) a) =
        4 * TensorCat.Pointed.scalar a := by
  constructor
  · unfold leftQuantumTrace
    rw [TensorCat.Pointed.scalar_comp, TensorCat.Pointed.scalar_comp,
      TensorCat.Pointed.scalar_coevaluation, TensorCat.Pointed.scalar_evaluation,
      TensorCat.Pointed.scalar_whiskerRight, one_mul, mul_one]
  · unfold rightQuantumTrace
    rw [TensorCat.Pointed.scalar_comp, TensorCat.Pointed.scalar_comp,
      TensorCat.Pointed.scalar_whiskerLeft,
      TensorCat.Pointed.scalar_coevaluation_hasLeftDualThree,
      TensorCat.Pointed.scalar_evaluation_hasLeftDualThree]
    generalize TensorCat.Pointed.scalar a = s
    revert s
    decide

attribute [local instance high] TensorCat.Pointed.hasLeftDualThree

/-- The value of the two traces on the morphism of scalar `1` from the object of degree `1` of
the pointed category of `ℤ/3` over `ℤ/7` to its double dual, the rescaled left duals being the
left duals in scope: the left trace, which reads the right duals alone, is `1`, and the right
trace, which reads the left duals alone, is `4`. A left trace that ran through the left duals
would be `4`, and a right trace that ran through the right duals would be `1`. -/
theorem scalar_quantumTrace_rescaled_one :
    TensorCat.Pointed.scalar (leftQuantumTrace
        (TensorCat.Pointed.ofScalar 1 (by decide) :
          (⟨1⟩ : TensorCat.Pointed TensorCat.Pointed.bicharThree) ⟶ ⟨-(-1)⟩)) = 1 ∧
      TensorCat.Pointed.scalar (rightQuantumTrace
        (TensorCat.Pointed.ofScalar 1 (by decide) :
          (⟨1⟩ : TensorCat.Pointed TensorCat.Pointed.bicharThree) ⟶ ⟨-(-1)⟩)) = 4 := by
  decide

end Rescaled

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In a rigid monoidal category both traces are defined for every object, and they are the
composites of the source: a coevaluation, then `a ⊗ 𝟙` or `𝟙 ⊗ a`, then an evaluation. -/
theorem quantumTraces_of_rigid [RigidCategory C] {V : C} (a : V ⟶ (Vᘁ)ᘁ) (a' : V ⟶ ᘁ(ᘁV)) :
    leftQuantumTrace a = η_ V Vᘁ ≫ (a ⊗ₘ 𝟙 Vᘁ) ≫ ε_ Vᘁ (Vᘁ)ᘁ ∧
      rightQuantumTrace a' = η_ (ᘁV) V ≫ (𝟙 (ᘁV) ⊗ₘ a') ≫ ε_ (ᘁ(ᘁV)) (ᘁV) := by
  constructor
  · rw [tensorHom_id]
    rfl
  · rw [id_tensorHom]
    rfl

/-- The left trace of an endomorphism of the unit object, which is its own dual, is that
endomorphism. -/
theorem leftQuantumTrace_unit (a : 𝟙_ C ⟶ 𝟙_ C) :
    @leftQuantumTrace C _ _ (𝟙_ C) hasRightDualUnit (hasRightDualUnit (C := C)) a = a := by
  change (ρ_ (𝟙_ C)).inv ≫ a ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = a
  rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The right trace of an endomorphism of the unit object is that endomorphism. -/
theorem rightQuantumTrace_unit (a : 𝟙_ C ⟶ 𝟙_ C) :
    @rightQuantumTrace C _ _ (𝟙_ C) hasLeftDualUnit (hasLeftDualUnit (C := C)) a = a := by
  change (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ a ≫ (ρ_ (𝟙_ C)).hom = a
  rw [← unitors_equal, ← unitors_inv_equal, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Proposition 4.7.3 (1) of the source: the left trace of `a : V ⟶ V**` is the right trace of
its mate `a* : V*** ⟶ V*`, the object `V***` having the left duals `V**` and `V*`. -/
theorem leftQuantumTrace_eq_rightQuantumTrace_rightAdjointMate {V : C} [HasRightDual V]
    [HasRightDual Vᘁ] [HasRightDual (Vᘁ)ᘁ] (a : V ⟶ (Vᘁ)ᘁ) :
    leftQuantumTrace a =
      @rightQuantumTrace C _ _ ((Vᘁ)ᘁ)ᘁ hasLeftDualRightDual (hasLeftDualRightDual (X := Vᘁ))
        (aᘁ) := by
  change η_ V Vᘁ ≫ a ▷ Vᘁ ≫ ε_ Vᘁ (Vᘁ)ᘁ = η_ ((Vᘁ)ᘁ) ((Vᘁ)ᘁ)ᘁ ≫ (Vᘁ)ᘁ ◁ aᘁ ≫ ε_ Vᘁ (Vᘁ)ᘁ
  rw [← Category.assoc, ← Category.assoc, coevaluation_comp_rightAdjointMate]

/-- The mirror statement: the right trace of `a : V ⟶ **V` is the left trace of its mate
`*a : ***V ⟶ *V`, the object `***V` having the right duals `**V` and `*V`. -/
theorem rightQuantumTrace_eq_leftQuantumTrace_leftAdjointMate {V : C} [HasLeftDual V]
    [HasLeftDual (ᘁV)] [HasLeftDual (ᘁ(ᘁV))] (a : V ⟶ ᘁ(ᘁV)) :
    rightQuantumTrace a =
      @leftQuantumTrace C _ _ (ᘁ(ᘁ(ᘁV))) hasRightDualLeftDual (hasRightDualLeftDual (X := ᘁV))
        (ᘁa) := by
  change η_ (ᘁV) V ≫ (ᘁV) ◁ a ≫ ε_ (ᘁ(ᘁV)) (ᘁV) =
    η_ (ᘁ(ᘁ(ᘁV))) (ᘁ(ᘁV)) ≫ (ᘁa) ▷ (ᘁ(ᘁV)) ≫ ε_ (ᘁ(ᘁV)) (ᘁV)
  rw [← Category.assoc, ← Category.assoc, coevaluation_comp_leftAdjointMate]

/-- Proposition 4.7.3 (4) of the source, for the left trace: `Tr_L(c ≫ a) = Tr_L(a ≫ c**)`
for `c : V ⟶ W` and `a : W ⟶ V**`. -/
theorem leftQuantumTrace_comp {V W : C} [HasRightDual V] [HasRightDual Vᘁ] [HasRightDual W]
    [HasRightDual Wᘁ] (c : V ⟶ W) (a : W ⟶ (Vᘁ)ᘁ) :
    leftQuantumTrace (c ≫ a) = leftQuantumTrace (a ≫ (cᘁ)ᘁ) := by
  unfold leftQuantumTrace
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation (cᘁ), ← whisker_exchange_assoc,
    ← coevaluation_comp_rightAdjointMate_assoc]

/-- Proposition 4.7.3 (4) of the source, for the right trace: `Tr_R(c ≫ a) = Tr_R(a ≫ **c)`
for `c : V ⟶ W` and `a : W ⟶ **V`. -/
theorem rightQuantumTrace_comp {V W : C} [HasLeftDual V] [HasLeftDual (ᘁV)] [HasLeftDual W]
    [HasLeftDual (ᘁW)] (c : V ⟶ W) (a : W ⟶ ᘁ(ᘁV)) :
    rightQuantumTrace (c ≫ a) = rightQuantumTrace (a ≫ ᘁ(ᘁc)) := by
  unfold rightQuantumTrace
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, leftAdjointMate_comp_evaluation (ᘁc), whisker_exchange_assoc,
    ← coevaluation_comp_leftAdjointMate_assoc]

/-- In a braided category, where a right dual is a left dual through the braiding, the right
trace of a morphism `V ⟶ V**` is its left trace. -/
theorem rightQuantumTrace_eq_leftQuantumTrace_of_braided [BraidedCategory C] {V : C}
    [HasRightDual V] [HasRightDual Vᘁ] (a : V ⟶ (Vᘁ)ᘁ) :
    @rightQuantumTrace C _ _ V BraidedCategory.hasLeftDualOfHasRightDual
        (BraidedCategory.hasLeftDualOfHasRightDual (X := Vᘁ)) a = leftQuantumTrace a := by
  change (η_ V Vᘁ ≫ (β_ Vᘁ V).inv) ≫ Vᘁ ◁ a ≫ (β_ Vᘁ (Vᘁ)ᘁ).hom ≫ ε_ Vᘁ (Vᘁ)ᘁ =
    η_ V Vᘁ ≫ a ▷ Vᘁ ≫ ε_ Vᘁ (Vᘁ)ᘁ
  rw [Category.assoc, ← BraidedCategory.braiding_inv_naturality_left_assoc,
    Iso.inv_hom_id_assoc]

/-- The left trace is the quantum trace `CategoryTheory.quantumTrace` of the library. -/
theorem leftQuantumTrace_eq_quantumTrace {V : C} [HasRightDual V] [HasRightDual Vᘁ]
    (a : V ⟶ (Vᘁ)ᘁ) : leftQuantumTrace a = quantumTrace a :=
  rfl

/-- In a right rigid category the left trace is the quantum trace `quantumTraceB` of the
library's pivotal categories. -/
theorem leftQuantumTrace_eq_quantumTraceB [RightRigidCategory C] {V : C} (a : V ⟶ (Vᘁ)ᘁ) :
    leftQuantumTrace a = quantumTraceB a :=
  rfl

/-- The dimension of an object for a pivotal structure, an endomorphism of the unit object, is
the left trace of the isomorphism of the object with its double dual. -/
theorem dim_eq_leftQuantumTrace [RightRigidCategory C] (φ : PivotalStructure C) (X : C) :
    φ.dim X = leftQuantumTrace (φ.iso X).hom :=
  rfl

/-- In a right rigid category, where `X**` has the left duals `X*` and `X`, the right trace of
a morphism `X** ⟶ X` is the right quantum trace `TensorCat.rightQuantumTrace` of the library's
nondegenerate braided categories. -/
theorem rightQuantumTrace_eq_tensorCat_rightQuantumTrace [RightRigidCategory C] {X : C}
    (a : (Xᘁ)ᘁ ⟶ X) :
    @rightQuantumTrace C _ _ ((Xᘁ)ᘁ) hasLeftDualRightDual (hasLeftDualRightDual (X := X)) a =
      TensorCat.rightQuantumTrace a :=
  rfl

end General

section Additive

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The left trace of the zero morphism is zero. -/
theorem leftQuantumTrace_zero {V : C} [HasRightDual V] [HasRightDual Vᘁ] :
    leftQuantumTrace (0 : V ⟶ (Vᘁ)ᘁ) = 0 := by
  unfold leftQuantumTrace
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

/-- The left trace is additive. -/
theorem leftQuantumTrace_add {V : C} [HasRightDual V] [HasRightDual Vᘁ] (a b : V ⟶ (Vᘁ)ᘁ) :
    leftQuantumTrace (a + b) = leftQuantumTrace a + leftQuantumTrace b := by
  unfold leftQuantumTrace
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

/-- The right trace of the zero morphism is zero. -/
theorem rightQuantumTrace_zero {V : C} [HasLeftDual V] [HasLeftDual (ᘁV)] :
    rightQuantumTrace (0 : V ⟶ ᘁ(ᘁV)) = 0 := by
  unfold rightQuantumTrace
  rw [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

/-- The right trace is additive. -/
theorem rightQuantumTrace_add {V : C} [HasLeftDual V] [HasLeftDual (ᘁV)] (a b : V ⟶ ᘁ(ᘁV)) :
    rightQuantumTrace (a + b) = rightQuantumTrace a + rightQuantumTrace b := by
  unfold rightQuantumTrace
  rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The left trace of a finite sum is the sum of the left traces. -/
theorem leftQuantumTrace_sum {ι : Type*} (s : Finset ι) {V : C} [HasRightDual V]
    [HasRightDual Vᘁ] (a : ι → (V ⟶ (Vᘁ)ᘁ)) :
    leftQuantumTrace (∑ i ∈ s, a i) = ∑ i ∈ s, leftQuantumTrace (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, leftQuantumTrace_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, leftQuantumTrace_add, ih]

/-- Proposition 4.7.3 (2) of the source, for a decomposition into finitely many summands: if
the morphisms `incl i : W i ⟶ V` and `proj i : V ⟶ W i` satisfy `∑ i, proj i ≫ incl i = 𝟙 V`,
the left trace of `a : V ⟶ V**` is the sum of the left traces of its parts
`incl i ≫ a ≫ (proj i)** : W i ⟶ (W i)**`. -/
theorem leftQuantumTrace_eq_sum {ι : Type*} [Fintype ι] {V : C} [HasRightDual V]
    [HasRightDual Vᘁ] (W : ι → C) [∀ i, HasRightDual (W i)] [∀ i, HasRightDual (W i)ᘁ]
    (incl : ∀ i, W i ⟶ V) (proj : ∀ i, V ⟶ W i) (h : ∑ i, proj i ≫ incl i = 𝟙 V)
    (a : V ⟶ (Vᘁ)ᘁ) :
    leftQuantumTrace a = ∑ i, leftQuantumTrace (incl i ≫ a ≫ ((proj i)ᘁ)ᘁ) := by
  have h1 : a = ∑ i, proj i ≫ incl i ≫ a := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, h, Category.id_comp]
  conv_lhs => rw [h1]
  rw [leftQuantumTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leftQuantumTrace_comp, Category.assoc]

end Additive

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The left trace is linear over the ground field. -/
theorem leftQuantumTrace_smul {V : C} [HasRightDual V] [HasRightDual Vᘁ] (r : k)
    (a : V ⟶ (Vᘁ)ᘁ) : leftQuantumTrace (r • a) = r • leftQuantumTrace a := by
  unfold leftQuantumTrace
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The right trace is linear over the ground field. -/
theorem rightQuantumTrace_smul {V : C} [HasLeftDual V] [HasLeftDual (ᘁV)] (r : k)
    (a : V ⟶ ᘁ(ᘁV)) : rightQuantumTrace (r • a) = r • rightQuantumTrace a := by
  unfold rightQuantumTrace
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- Proposition 4.7.3 (3) of the source, where the trace of the second factor is a scalar, as
in a tensor category: if the comparison `(X ⊗ Y)** ⟶ X** ⊗ Y**` of double duals turns
`c : X ⊗ Y ⟶ (X ⊗ Y)**` into `a ⊗ b`, and the left trace of `b` is the scalar `r`, the left
trace of `c` is `r` times the left trace of `a`. -/
theorem leftQuantumTrace_tensor [RightRigidCategory C] {X Y : C} (a : X ⟶ (Xᘁ)ᘁ)
    (b : Y ⟶ (Yᘁ)ᘁ) (c : X ⊗ Y ⟶ ((X ⊗ Y)ᘁ)ᘁ)
    (h : c ≫ (rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom = a ⊗ₘ b) (r : k)
    (hb : leftQuantumTrace b = r • 𝟙 (𝟙_ C)) :
    leftQuantumTrace c = r • leftQuantumTrace a := by
  have h1 := Pivotal.RigidDuals.loop_tensor a b c h
  change leftQuantumTrace c = η_ X Xᘁ ≫ (a ≫ (ρ_ ((Xᘁ)ᘁ)).inv ≫
    (Xᘁ)ᘁ ◁ leftQuantumTrace b ≫ (ρ_ ((Xᘁ)ᘁ)).hom) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ at h1
  rw [h1, hb, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id, Linear.comp_smul,
    Category.comp_id, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  rfl

end Linear

section Dimension

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- The dimension with values in the ground field, defined when the endomorphisms of the unit
object are the scalars, is the scalar of the dimension with values in the endomorphisms of the
unit object. -/
theorem algebraMap_dimension [IsAbsolutelySimple k (𝟙_ C)] [RightRigidCategory C]
    (φ : PivotalStructure C) (X : C) :
    algebraMap k (End (𝟙_ C)) (φ.dimension k X) = φ.dim X :=
  Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := k) (X := 𝟙_ C)
    (leftQuantumTrace (φ.iso X).hom))

end Dimension

section VectorSpaces

open TensorCat

variable (K : Type u) [Field K]

/-- In finite-dimensional vector spaces the left trace of an endomorphism `f` followed by the
canonical isomorphism `V ≅ V**` is the trace of `f`, as a scalar endomorphism of the ground
field. -/
theorem leftQuantumTrace_vec (V : FGModuleCat.{u} K) (f : V ⟶ V) :
    leftQuantumTrace (f ≫ (fgModuleCatDoubleDualIso K V).hom) =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
  fgModuleCat_loop_right K V f

/-- In finite-dimensional vector spaces, with the left duals that the flip of the tensor
factors makes of the duals, the right trace of an endomorphism `f` followed by the canonical
isomorphism `V ≅ V**` is the trace of `f`. -/
theorem rightQuantumTrace_vec (V : FGModuleCat.{u} K) (f : V ⟶ V) :
    @rightQuantumTrace (FGModuleCat.{u} K) _ _ V BraidedCategory.hasLeftDualOfHasRightDual
        (BraidedCategory.hasLeftDualOfHasRightDual (X := (Vᘁ : FGModuleCat.{u} K)))
        (f ≫ (fgModuleCatDoubleDualIso K V).hom) =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
  (rightQuantumTrace_eq_leftQuantumTrace_of_braided _).trans (leftQuantumTrace_vec K V f)

/-- The left trace of the canonical isomorphism `V ≅ V**` is the dimension of `V`. -/
theorem leftQuantumTrace_doubleDualIso (V : FGModuleCat.{u} K) :
    leftQuantumTrace (fgModuleCatDoubleDualIso K V).hom =
      (Module.finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  have h := leftQuantumTrace_vec K V (𝟙 V)
  rw [Category.id_comp, FGModuleCat.hom_hom_id, LinearMap.trace_id] at h
  exact h

end VectorSpaces

section Plane

open TensorCat

/-- The rational plane. -/
abbrev plane : FGModuleCat.{0} ℚ :=
  FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The endomorphism of the rational plane given by a matrix. -/
noncomputable abbrev ofMatrix (M : Matrix (Fin 2) (Fin 2) ℚ) : plane ⟶ plane :=
  FGModuleCat.ofHom (Matrix.toLin' M)

/-- The left trace of the endomorphism of the rational plane given by a matrix, followed by
the canonical isomorphism to the double dual, is the trace of the matrix. -/
theorem leftQuantumTrace_ofMatrix (M : Matrix (Fin 2) (Fin 2) ℚ) :
    leftQuantumTrace (ofMatrix M ≫ (fgModuleCatDoubleDualIso ℚ plane).hom) =
      M.trace • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  rw [leftQuantumTrace_vec]
  congr 1
  exact Matrix.trace_toLin'_eq M

/-- The left trace of the matrix with rows `(1, 2)` and `(3, 4)` is `5`. -/
theorem leftQuantumTrace_ofMatrix_five :
    leftQuantumTrace (ofMatrix !![1, 2; 3, 4] ≫ (fgModuleCatDoubleDualIso ℚ plane).hom) =
      (5 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  rw [leftQuantumTrace_ofMatrix, Matrix.trace_fin_two]
  norm_num

/-- The left trace of the canonical isomorphism of the rational plane with its double dual is
`2`, the dimension of the plane. -/
theorem leftQuantumTrace_plane :
    leftQuantumTrace (fgModuleCatDoubleDualIso ℚ plane).hom =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  rw [leftQuantumTrace_doubleDualIso]
  change ((Module.finrank ℚ (Fin 2 → ℚ) : ℕ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = _
  rw [Module.finrank_fin_fun]
  norm_num

/-- The right trace of the matrix with rows `(1, 2)` and `(3, 4)` is `5` as well. -/
theorem rightQuantumTrace_ofMatrix_five :
    @rightQuantumTrace (FGModuleCat.{0} ℚ) _ _ plane BraidedCategory.hasLeftDualOfHasRightDual
        (BraidedCategory.hasLeftDualOfHasRightDual (X := (planeᘁ : FGModuleCat.{0} ℚ)))
        (ofMatrix !![1, 2; 3, 4] ≫ (fgModuleCatDoubleDualIso ℚ plane).hom) =
      (5 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) :=
  (rightQuantumTrace_eq_leftQuantumTrace_of_braided _).trans leftQuantumTrace_ofMatrix_five

/-- The trace does not detect zero: the nilpotent matrix with rows `(0, 1)` and `(0, 0)` gives
a nonzero morphism from the rational plane to its double dual whose left trace is zero. -/
theorem exists_ne_zero_leftQuantumTrace_eq_zero :
    ∃ a : plane ⟶ ((planeᘁ : FGModuleCat.{0} ℚ)ᘁ : FGModuleCat.{0} ℚ),
      a ≠ 0 ∧ leftQuantumTrace a = 0 := by
  refine ⟨ofMatrix !![0, 1; 0, 0] ≫ (fgModuleCatDoubleDualIso ℚ plane).hom, fun h => ?_, ?_⟩
  · have h1 : ofMatrix !![0, 1; 0, 0] = 0 := by
      rw [← cancel_mono (fgModuleCatDoubleDualIso ℚ plane).hom, h, Limits.zero_comp]
    have h2 := congrArg (fun g : plane ⟶ plane => g.hom.hom (fun _ => 1) 0) h1
    change Matrix.toLin' !![(0 : ℚ), 1; 0, 0] (fun _ => 1) 0 = 0 at h2
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2
  · rw [leftQuantumTrace_ofMatrix, Matrix.trace_fin_two]
    simp

end Plane

section Pointed

open TensorCat

variable {G : Type} {R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In the pointed category of an abelian group with a bicharacter, where a morphism is a
scalar, the left trace of a morphism from an object to its double dual is its scalar. -/
theorem scalar_leftQuantumTrace (x : Pointed b)
    (a : x ⟶ ((xᘁ : Pointed b)ᘁ : Pointed b)) :
    Pointed.scalar (leftQuantumTrace a) = Pointed.scalar a := by
  unfold leftQuantumTrace
  rw [Pointed.scalar_comp, Pointed.scalar_comp, Pointed.scalar_coevaluation,
    Pointed.scalar_evaluation, Pointed.scalar_whiskerRight, one_mul, mul_one]

/-- In the pointed category, with the left duals that the braiding makes of the right duals,
the right trace of a morphism from an object to its double dual is its scalar: the two
braidings that enter cancel. -/
theorem scalar_rightQuantumTrace (x : Pointed b)
    (a : x ⟶ ((xᘁ : Pointed b)ᘁ : Pointed b)) :
    Pointed.scalar (@rightQuantumTrace (Pointed b) _ _ x
      BraidedCategory.hasLeftDualOfHasRightDual
      (BraidedCategory.hasLeftDualOfHasRightDual (X := (xᘁ : Pointed b))) a) =
      Pointed.scalar a := by
  rw [rightQuantumTrace_eq_leftQuantumTrace_of_braided, scalar_leftQuantumTrace]

end Pointed

end CategoryTheory.PivotalDimensionSanity
