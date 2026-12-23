import Canon.Bridge.Proofs.StateSum.Category
import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Other.Proofs.Category.SphericalDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# Spherical fusion categories in the two parts of the library

A spherical fusion category whose simple objects have only the scalars as endomorphisms is a
finite semisimple spherical category, and its dimension is the spherical dimension of the other
part of the library; over an algebraically closed field it is the global dimension.

## Main results

* `TensorCat.isFiniteSemisimpleSpherical_of_isFusion`
* `TensorCat.categoryDim_eq_otherSphericalDim`
* `TensorCat.categoryDim_eq_otherGlobalDim`
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [CategoryTheory.IsSpherical C] [IsFusion k C]

/-- A spherical fusion category with split simple objects is a finite semisimple spherical
category. -/
theorem isFiniteSemisimpleSpherical_of_isFusion
    (hsplit : ∀ X : C, Simple X → IsSimpleObject k X) :
    haveI := CategoryTheory.IsAdditiveSpherical.of_isFusion k (C := C)
    CategoryTheory.IsFiniteSemisimpleSpherical k C := by
  classical
  have hA := CategoryTheory.IsAdditiveSpherical.of_isFusion k (C := C)
  let _ := PivotalCategoryB.toOther C
  have hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X :=
    fun _ => rfl
  have := CategoryTheory.IsSpherical.toOther (C := C)
  have := IsFusion.toOtherFusionCategory k C
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (hsplit s.rep inferInstance)
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have hS := CategoryTheory.IsSplittingFamily.of_otherComplete
    (Canon.isCompleteSimpleFamily_rep k (C := C))
  refine ⟨⟨hA, fun X Y => ⟨fun f hf => ?_, fun g hg => ?_⟩,
    Set.range fun s : Canon.SimpleClass C => s.rep, ?_⟩, ?_⟩
  · refine Canon.isNondegenerateSpherical_of_isFusionCategory k f fun g => ?_
    rw [PivotalCategoryB.other_catTrace_eq_leftTrace hp, ← PivotalCategoryB.leftTrace_comp_comm]
    exact hf g
  · refine Canon.isNondegenerateSpherical_of_isFusionCategory k g fun f => ?_
    rw [PivotalCategoryB.other_catTrace_eq_leftTrace hp]
    exact hg f
  · refine hS.of_complete (fun a => ?_) (fun a b h => ?_) fun X hX => ?_
    · obtain ⟨_, s, rfl⟩ := a
      exact hS.isSimpleObject s
    · obtain ⟨_, s, rfl⟩ := a
      obtain ⟨_, t, rfl⟩ := b
      obtain rfl := hS.2.1 s t h
      rfl
    · obtain ⟨s, hs⟩ := hS.exists_iso hX
      exact ⟨⟨s.rep, s, rfl⟩, hs⟩
  · refine Set.Finite.subset (Set.finite_range fun s : Canon.SimpleClass C =>
      (Quotient.mk (isIsomorphicSetoid C) s.rep)) ?_
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨s, ⟨e⟩⟩ := hS.exists_iso hX
    exact ⟨s, Quotient.sound ⟨e.symm⟩⟩

/-- The dimension of a spherical fusion category with split simple objects is the spherical
dimension of the other part of the library. -/
theorem categoryDim_eq_otherSphericalDim (hsplit : ∀ X : C, Simple X → IsSimpleObject k X)
    [Canon.HasScalarEnd_o k (𝟙_ C)] [Finite (Canon.SimpleClass C)] :
    letI := PivotalCategoryB.toOther C
    haveI := CategoryTheory.IsSpherical.toOther (C := C)
    haveI := CategoryTheory.IsAdditiveSpherical.of_isFusion k (C := C)
    CategoryTheory.IsAdditiveSpherical.categoryDim k C = Canon.sphericalDim k C := by
  classical
  let _ := PivotalCategoryB.toOther C
  have := CategoryTheory.IsSpherical.toOther (C := C)
  have hA := CategoryTheory.IsAdditiveSpherical.of_isFusion k (C := C)
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have := IsFusion.toOtherFusionCategory k C
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (hsplit s.rep inferInstance)
  have hS := CategoryTheory.IsSplittingFamily.of_otherComplete
    (Canon.isCompleteSimpleFamily_rep k (C := C))
  rw [CategoryTheory.IsAdditiveSpherical.categoryDim_eq_finsum hS.isSimpleObject hS.2.1
    fun X hX => hS.exists_iso hX, finsum_eq_sum_of_fintype, Canon.sphericalDim]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => ?_
  rw [PivotalCategoryB.qdim_toOther]

/-- Over an algebraically closed field the dimension of a spherical fusion category is the
global dimension of the other part of the library. -/
theorem categoryDim_eq_otherGlobalDim [IsAlgClosed k] :
    haveI := IsFusion.toOtherFusionCategory k C
    haveI := CategoryTheory.IsAdditiveSpherical.of_isFusion k (C := C)
    CategoryTheory.IsAdditiveSpherical.categoryDim k C = Canon.globalDim k C := by
  have := IsFusion.toOtherFusionCategory k C
  let _ := PivotalCategoryB.toOther C
  have := CategoryTheory.IsSpherical.toOther (C := C)
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  rw [categoryDim_eq_otherSphericalDim k fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple k X).2 hX]
  exact Canon.sphericalDim_eq_globalDim

end TensorCat
