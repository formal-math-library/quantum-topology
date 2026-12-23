import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Other.Proofs.Category.QuantumDimension
import Canon.Other.Proofs.Lemmas.StateSum.SimpleFamily

/-!
# Finite semisimple spherical categories in the two parts of the library

The traces, trace pairings and complete families of simple objects of an additive spherical
category, for a pivotal structure of the other part of the library with the same pivotal isomorphisms.

## Main results

* `CategoryTheory.IsAdditiveSpherical.toOther`,
  `CategoryTheory.IsFiniteSemisimpleSpherical.toOther`:
  the hypotheses of the other part of the library follow from ours.
* `StateSum.endScalar_catTrace_eq_sphericalTrace`: the two traces agree.
* `CategoryTheory.isCompleteSimpleFamily_other_iff`: complete families are splitting families.
-/

universe w v u

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Canon.PivotalCategory C]

namespace CategoryTheory

/-- With the same pivotal isomorphisms the trace of the other part of the library is the right trace. -/
theorem PivotalCategoryB.other_catTrace_eq_rightTrace
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
    {X : C} (f : X ⟶ X) : Canon.catTrace f = PivotalCategoryB.rightTrace f := by
  unfold Canon.catTrace Canon.leftQuantumTrace PivotalCategoryB.rightTrace
  rw [hp]

/-- With the same pivotal isomorphisms the right trace of the other part of the library is the left trace. -/
theorem PivotalCategoryB.other_rightCatTrace_eq_leftTrace
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
    {X : C} (f : X ⟶ X) : Canon.rightCatTrace f = PivotalCategoryB.leftTrace f := by
  unfold Canon.rightCatTrace Canon.rightQuantumTrace PivotalCategoryB.leftTrace
  rw [hp]

/-- In a spherical category the trace of the other part of the library is the left trace. -/
theorem PivotalCategoryB.other_catTrace_eq_leftTrace [IsSpherical C]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
    {X : C} (f : X ⟶ X) : Canon.catTrace f = PivotalCategoryB.leftTrace f := by
  rw [other_catTrace_eq_rightTrace hp, IsSpherical.leftTrace_eq_rightTrace]

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An additive spherical category of this library is one of the other part of the library. -/
theorem IsAdditiveSpherical.toOther [hC : IsAdditiveSpherical k C]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X) :
    Canon.IsAdditiveSpherical k C where
  trace_eq f := by
    rw [PivotalCategoryB.other_catTrace_eq_leftTrace hp,
      PivotalCategoryB.other_rightCatTrace_eq_leftTrace hp]
  finiteDimensional := IsAdditiveSpherical.finite_hom
  unit_bijective := by
    have h : ⇑(algebraMap k (End (𝟙_ C))) = fun c : k => c • 𝟙 (𝟙_ C) :=
      funext fun c => Algebra.algebraMap_eq_smul_one c
    rw [← h]
    exact hC.algebraMap_bijective

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Canon.PivotalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A splitting family is a complete family of simple objects in the other part of the library. -/
theorem IsSplittingFamily.toOtherComplete {ι : Type*} [DecidableEq ι] {S : ι → C}
    (h : IsSplittingFamily k S) : Canon.IsCompleteSimpleFamily k S where
  id_ne_zero := h.id_ne_zero
  not_iso i j hij := ⟨fun e => hij (h.2.1 i j ⟨e⟩)⟩
  composition_bijective X Y := by
    convert h.2.2 X Y using 2
    unfold compositionSum
    congr!

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Canon.PivotalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A complete family of simple objects of the other part of the library is a splitting family. -/
theorem IsSplittingFamily.of_otherComplete {ι : Type*} [DecidableEq ι] {S : ι → C}
    (h : Canon.IsCompleteSimpleFamily k S) : IsSplittingFamily k S :=
  ⟨fun i => ⟨⟨𝟙 (S i), 0, h.id_ne_zero i⟩⟩,
    fun i j ⟨e⟩ => by_contra fun hij => (h.not_iso i j hij).elim e,
    fun X Y => by
      convert h.composition_bijective X Y using 2
      unfold compositionSum
      congr!⟩

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Canon.PivotalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The two notions of a complete family of simple objects agree. -/
theorem isCompleteSimpleFamily_other_iff {ι : Type*} [DecidableEq ι] {S : ι → C} :
    Canon.IsCompleteSimpleFamily k S ↔ IsSplittingFamily k S :=
  ⟨IsSplittingFamily.of_otherComplete, IsSplittingFamily.toOtherComplete⟩

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Canon.PivotalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The members of a complete family of the other part of the library are simple objects. -/
theorem isSimpleObject_of_otherComplete {ι : Type*} [DecidableEq ι] {S : ι → C}
    (h : Canon.IsCompleteSimpleFamily k S) (i : ι) : IsSimpleObject k (S i) :=
  (IsSplittingFamily.of_otherComplete h).isSimpleObject i

/-- A finite semisimple spherical category of this library is one of the other part of the library. -/
theorem IsFiniteSemisimpleSpherical.toOther [IsAdditiveSpherical k C]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
    (hC : IsFiniteSemisimpleSpherical k C) : Canon.IsFiniteSemisimpleSpherical k C where
  toIsAdditiveSpherical := IsAdditiveSpherical.toOther hp
  nondegenerate := fun X Y f hf => (hC.1.2.1 X Y).1 f fun g => by
    rw [PivotalCategoryB.leftTrace_comp_comm, ← PivotalCategoryB.other_catTrace_eq_leftTrace hp]
    exact hf g
  exists_completeSimpleFamily := by
    classical
    obtain ⟨J, hJ⟩ := hC.1.2.2
    have : Finite J := hC.finite (fun a => hJ.isSimpleObject a) hJ.2.1
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
    exact ⟨n, _, (hC.1.isSplittingFamily (S := fun i => ((e.symm i : J) : C))
      (fun i => hJ.isSimpleObject _) (fun i j h => e.symm.injective (hJ.2.1 _ _ h))
      (fun X hX => (hJ.exists_iso hX).elim fun a ha => ⟨e a, by simpa using ha⟩)).toOtherComplete⟩

/-- A finite semisimple spherical category of the other part of the library, additive spherical in this
library, is finite semisimple spherical here. -/
theorem IsFiniteSemisimpleSpherical.of_other [IsAdditiveSpherical k C]
    [hC : Canon.IsFiniteSemisimpleSpherical k C]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X) :
    IsFiniteSemisimpleSpherical k C := by
  obtain ⟨n, S, hS⟩ := hC.exists_completeSimpleFamily
  have hsp := IsSplittingFamily.of_otherComplete hS
  refine ⟨⟨inferInstance, fun X Y => ⟨fun f hf => hC.nondegenerate f fun g => ?_,
    fun g hg => hC.nondegenerate g fun f => ?_⟩, Set.range S, ?_⟩, ?_⟩
  · rw [PivotalCategoryB.other_catTrace_eq_leftTrace hp, PivotalCategoryB.leftTrace_comp_comm]
    exact hf g
  · rw [PivotalCategoryB.other_catTrace_eq_leftTrace hp]
    exact hg f
  · have h := hsp.of_complete (S' := fun a : Set.range S => (a : C))
      (fun a => by obtain ⟨_, i, rfl⟩ := a; exact hsp.isSimpleObject i)
      (fun a b h => by
        obtain ⟨_, i, rfl⟩ := a
        obtain ⟨_, j, rfl⟩ := b
        exact Subtype.ext (congrArg S (hsp.2.1 i j h)))
      (fun X hX => (hsp.exists_iso hX).elim fun i hi => ⟨⟨S i, i, rfl⟩, hi⟩)
    exact h
  · refine (Set.finite_range fun i => Quotient.mk (isIsomorphicSetoid C) (S i)).subset ?_
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨i, ⟨e⟩⟩ := hsp.exists_iso hX
    exact ⟨i, Quotient.sound ⟨e.symm⟩⟩

/-- The dimension of the category is the dimension of any complete family of the other
part of the library. -/
theorem IsAdditiveSpherical.categoryDim_eq_other [IsAdditiveSpherical k C]
    [Canon.HasScalarEnd_o k (𝟙_ C)]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → C}
    (hS : Canon.IsCompleteSimpleFamily k S) :
    IsAdditiveSpherical.categoryDim k C = ∑ i, Canon.qdim k (S i) ^ 2 := by
  have hsp := IsSplittingFamily.of_otherComplete hS
  rw [IsAdditiveSpherical.categoryDim_eq_finsum (S := S) hsp.isSimpleObject hsp.2.1
    (fun X hX => hsp.exists_iso hX), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  refine (Canon.endScalar_eq_iff.2 ?_).symm
  rw [show Canon.catDim (S i) = Canon.catTrace (𝟙 (S i)) by
      rw [Canon.catTrace, Category.id_comp]; rfl,
    PivotalCategoryB.other_catTrace_eq_leftTrace hp, ← StateSum.sphericalTrace_id,
    StateSum.sphericalTrace_smul_id]

end CategoryTheory

namespace StateSum

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C]

/-- The scalar of the trace of the other part of the library is the trace of the spherical category. -/
theorem endScalar_catTrace_eq_sphericalTrace [Canon.HasScalarEnd_o k (𝟙_ C)]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
    {X : C} (f : X ⟶ X) :
    Canon.endScalar k (Canon.catTrace f) = sphericalTrace k X f := by
  refine Canon.endScalar_eq_iff.2 ?_
  rw [PivotalCategoryB.other_catTrace_eq_leftTrace hp]
  exact (sphericalTrace_smul_id k f).symm

/-- The dimension of the other part of the library is the trace of the identity. -/
theorem qdim_eq_sphericalTrace [Canon.HasScalarEnd_o k (𝟙_ C)]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X) (X : C) :
    Canon.qdim k X = sphericalTrace k X (𝟙 X) := by
  rw [← endScalar_catTrace_eq_sphericalTrace hp]
  unfold Canon.qdim Canon.catDim Canon.catTrace
  rw [Category.id_comp]

end StateSum
