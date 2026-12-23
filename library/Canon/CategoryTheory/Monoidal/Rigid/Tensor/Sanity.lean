import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.Lemmas.TensorCat.DegenerateMonoidal
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.SignRep
import Canon.TensorCat.FiniteTensorCategory
import Canon.TensorCat.TC.Cells.Sanity

/-!
# Tests for finite tensor categories

* Link with the classes of `Canon.TensorCat.Basic`: a linear abelian category is finite in the
  sense of `CategoryTheory.IsFiniteAbelian` exactly when it is finite in the sense of
  `TensorCat.IsFiniteAbelian`, and a finite tensor category is a finite abelian linear monoidal
  category that is rigid; it then underlies a `TensorCat.FinTensorCat`, and its tensor product
  is right exact in each variable.
* Every object has a left dual and a right dual, with their exact pairings; the endomorphisms
  of the unit object are finite dimensional.
* Examples: finite-dimensional vector spaces; in characteristic two, the representations of
  the group of order two, which are not semisimple; pairs of vector spaces, whose unit is not
  simple, as nothing is asked of the unit.
* Non-examples: all vector spaces (morphism spaces of infinite dimension); the representations
  of the group of sequences of signs (rigid, but with infinitely many simple objects); the
  representations of the monoid `{0, 1}` (finite, but not rigid).
-/

namespace CategoryTheory.IsFiniteTensorCategory

universe w v u

open MonoidalCategory

section Link

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]

/-- A linear abelian category is finite in the sense of `CategoryTheory.IsFiniteAbelian` exactly
when it is finite in the sense of `TensorCat.IsFiniteAbelian`: objects of finite length are the
Artinian and Noetherian ones, and a finite set of objects containing every simple object up to
isomorphism can be cut down to a finite list of simple objects. -/
theorem isFiniteAbelian_iff : IsFiniteAbelian k C ↔ TensorCat.IsFiniteAbelian k C := by
  classical
  constructor
  · intro h
    obtain ⟨S, hS⟩ := h.exists_finset_simple
    exact
      { abelian := ⟨inferInstance, rfl⟩
        finite_hom := h.finiteDimensional_hom
        hasFiniteLength := fun X =>
          (TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).mpr
            ⟨(h.isFiniteLengthObject X).1, (h.isFiniteLengthObject X).2⟩
        enoughProjectives := h.enoughProjectives
        finite_simples := by
          refine ⟨(S.filter fun Y => Simple Y).card,
            fun i => (((S.filter fun Y => Simple Y).equivFin).symm i).1, fun i => ?_,
            fun X hX => ?_⟩
          · exact (Finset.mem_filter.mp (((S.filter fun Y => Simple Y).equivFin).symm i).2).2
          · obtain ⟨Y, hY, ⟨e⟩⟩ := hS X hX
            have hY' : Y ∈ S.filter fun Y => Simple Y :=
              Finset.mem_filter.mpr ⟨hY, Simple.of_iso e.symm⟩
            refine ⟨(S.filter fun Y => Simple Y).equivFin ⟨Y, hY'⟩, ⟨?_⟩⟩
            simpa only [Equiv.symm_apply_apply] using e }
  · intro h
    obtain ⟨n, S, -, hS⟩ := h.finite_simples
    exact
      { finiteDimensional_hom := h.finite_hom
        isFiniteLengthObject := fun X =>
          ⟨((TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).mp
              (h.hasFiniteLength X)).1,
            ((TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).mp
              (h.hasFiniteLength X)).2⟩
        enoughProjectives := h.enoughProjectives
        exists_finset_simple := ⟨Finset.univ.image S, fun X hX => by
          obtain ⟨i, hi⟩ := hS X hX
          exact ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩⟩ }

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A finite tensor category is a finite abelian linear monoidal category that is rigid, in the
terms of `Canon.TensorCat.Basic`. -/
theorem iff_isFiniteAbelian_and_rigid :
    IsFiniteTensorCategory k C ↔
      TensorCat.IsFiniteAbelian k C ∧ Nonempty (RigidCategory C) := by
  constructor
  · intro h
    exact ⟨(isFiniteAbelian_iff k C).mp h.toIsFiniteAbelian,
      ⟨{ rightDual := fun X => (h.nonempty_hasRightDual X).some
         leftDual := fun X => (h.nonempty_hasLeftDual X).some }⟩⟩
  · rintro ⟨h, ⟨r⟩⟩
    exact
      { toIsFiniteAbelian := (isFiniteAbelian_iff k C).mpr h
        nonempty_hasLeftDual := fun X => ⟨inferInstance⟩
        nonempty_hasRightDual := fun X => ⟨inferInstance⟩ }

end Link

section Properties

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Every object `X` of a finite tensor category has a left dual `Y` and a right dual `Z`, with
their evaluation and coevaluation maps. -/
theorem exists_exactPairing [h : IsFiniteTensorCategory k C] (X : C) :
    (∃ Y : C, Nonempty (ExactPairing Y X)) ∧ ∃ Z : C, Nonempty (ExactPairing X Z) := by
  obtain ⟨l⟩ := h.nonempty_hasLeftDual X
  obtain ⟨r⟩ := h.nonempty_hasRightDual X
  exact ⟨⟨ᘁX, ⟨inferInstance⟩⟩, ⟨Xᘁ, ⟨inferInstance⟩⟩⟩

/-- The endomorphisms of the unit object of a finite tensor category are finite dimensional. -/
theorem finiteDimensional_end_unit [h : IsFiniteTensorCategory k C] :
    FiniteDimensional k (End (𝟙_ C)) :=
  h.finiteDimensional_hom _ _

/-- A finite tensor category is a multitensor category in the sense of
`Canon.TensorCat.Basic`. -/
theorem isMultitensor [h : IsFiniteTensorCategory k C] : TensorCat.IsMultitensor k C where
  toIsLocallyFinite :=
    ((iff_isFiniteAbelian_and_rigid k C).mp h).1.toIsLocallyFinite
  rigid := ((iff_isFiniteAbelian_and_rigid k C).mp h).2
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance

variable (C) in
/-- On a linear abelian monoidal category with a bilinear tensor product, the finite tensor
categories are those of `TensorCat.IsFiniteTensorCategory`. -/
theorem iff_tensorCat_isFiniteTensorCategory :
    IsFiniteTensorCategory k C ↔ TensorCat.IsFiniteTensorCategory k C :=
  ⟨fun h => ⟨isMultitensor k, ((iff_isFiniteAbelian_and_rigid k C).1 h).1⟩,
    fun h => (iff_isFiniteAbelian_and_rigid k C).2 ⟨h.2, h.1.rigid⟩⟩

/-- A finite tensor category as a `TensorCat.FinTensorCat`, with the same objects. -/
def toFinTensorCat [h : IsFiniteTensorCategory k C] : TensorCat.FinTensorCat.{w, v, u} k :=
  TensorCat.FinTensorCat.ofIsMultitensor C (isMultitensor k)
    ((iff_isFiniteAbelian_and_rigid k C).mp h).1

/-- The `TensorCat.FinTensorCat` of a finite tensor category has the same objects. -/
theorem toFinTensorCat_carrier [IsFiniteTensorCategory k C] :
    (toFinTensorCat k (C := C)).carrier = C :=
  rfl

/-- In a finite tensor category the tensor product with an object, on either side, preserves
finite colimits: it is right exact. -/
theorem preservesFiniteColimits_tensor [IsFiniteTensorCategory k C] (X : C) :
    Limits.PreservesFiniteColimits (tensorLeft X) ∧
      Limits.PreservesFiniteColimits (tensorRight X) :=
  ⟨(toFinTensorCat k (C := C)).preservesFiniteColimits_tensorLeft X,
    (toFinTensorCat k (C := C)).preservesFiniteColimits_tensorRight X⟩

end Properties

section Examples

/-- Finite-dimensional vector spaces over a field form a finite tensor category. -/
theorem fgModuleCat (k : Type w) [Field k] : IsFiniteTensorCategory k (FGModuleCat.{w} k) :=
  (iff_isFiniteAbelian_and_rigid k _).mpr
    ⟨TensorCat.fgModuleCat_isFiniteAbelian, TensorCat.fgModuleCat_nonempty_rigidCategory⟩

/-- Over a field of characteristic two the finite-dimensional representations of the group of
order two form a finite tensor category, which is not semisimple. -/
theorem repCyclicTwo (k : Type w) [Field k] [CharP k 2] :
    IsFiniteTensorCategory k (FDRep k (Multiplicative (ZMod 2))) ∧
      ¬ TensorCat.IsSemisimple (FDRep k (Multiplicative (ZMod 2))) :=
  ⟨(iff_isFiniteAbelian_and_rigid k _).mpr
    ⟨(TensorCat.FinTensorCat.repCyclicTwo k).isFiniteAbelian,
      TensorCat.fdRep_nonempty_rigidCategory k _⟩,
    TensorCat.FinTensorCat.not_isSemisimple_repCyclicTwo k⟩

open Limits in
/-- As in the source the unit of a finite tensor category need not be simple, nor have only the
scalars as endomorphisms: pairs of finite-dimensional vector spaces, with the tensor product taken
entry by entry, form a finite tensor category with the unit `(k, k)`. -/
theorem pairFGModuleCat (k : Type w) [Field k] :
    haveI := TensorCat.functorCategory_monoidalPreadditive (C := FGModuleCat.{w} k)
      (Discrete WalkingPair)
    haveI := TensorCat.functorCategory_monoidalLinear (C := FGModuleCat.{w} k) k
      (Discrete WalkingPair)
    IsFiniteTensorCategory k (Discrete WalkingPair ⥤ FGModuleCat.{w} k) ∧
      ¬ Simple (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{w} k)) ∧
      ¬ Function.Surjective
        (algebraMap k (End (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{w} k)))) := by
  have := TensorCat.functorCategory_monoidalPreadditive (C := FGModuleCat.{w} k)
    (Discrete WalkingPair)
  have := TensorCat.functorCategory_monoidalLinear (C := FGModuleCat.{w} k) k
    (Discrete WalkingPair)
  exact ⟨(iff_isFiniteAbelian_and_rigid k _).2
    ⟨{ abelian := ⟨inferInstance, rfl⟩
       finite_hom := TensorCat.pairFGModuleCat_finite_hom
       hasFiniteLength := TensorCat.pairFGModuleCat_induction_simple_extension
         TensorCat.HasFiniteLength.zero TensorCat.HasFiniteLength.step
       enoughProjectives := TensorCat.pairFGModuleCat_enoughProjectives
       finite_simples := TensorCat.pairFGModuleCat_finite_simples },
      TensorCat.pairFGModuleCat_nonempty_rigidCategory⟩,
    TensorCat.pairFGModuleCat_not_simple_unit,
    TensorCat.pairFGModuleCat_unit_end_not_surjective⟩

/-- All vector spaces over a field do not form a finite tensor category: the morphisms from the
line to a space of infinite dimension are not a finite-dimensional space. -/
theorem not_moduleCat (k : Type w) [Field k] : ¬ IsFiniteTensorCategory k (ModuleCat.{w} k) :=
  fun h => TensorCat.FinTensorCat.not_isFiniteAbelian_moduleCat k
    ((iff_isFiniteAbelian_and_rigid k _).mp h).1

/-- Rigidity does not suffice: over a field of characteristic other than two, the
finite-dimensional representations of the group of sequences of signs are a rigid abelian
linear monoidal category with infinitely many simple objects, and not a finite tensor
category. -/
theorem not_fdRep_signs (K : Type) [Field K] (h2 : ringChar K ≠ 2) :
    ¬ IsFiniteTensorCategory K (FDRep K (ℕ → ℤˣ)) :=
  fun h => TensorCat.fdRep_signs_not_finite_simples K (Ring.two_ne_zero h2)
    ((iff_isFiniteAbelian_and_rigid K _).mp h).1.finite_simples

/-- Finiteness does not suffice: the finite-dimensional representations of the multiplicative
monoid `{0, 1}` are a finite abelian linear monoidal category that is not rigid, and not a
finite tensor category. -/
theorem not_fdRep_zmod_two (K : Type) [Field K] :
    TensorCat.IsFiniteAbelian K (FDRep K (ZMod 2)) ∧
      ¬ IsFiniteTensorCategory K (FDRep K (ZMod 2)) :=
  ⟨TensorCat.fdRep_zmod_two_isFiniteAbelian K, fun h =>
    TensorCat.fdRep_zmod_two_not_rigid K ((iff_isFiniteAbelian_and_rigid K _).mp h).2⟩

end Examples

end CategoryTheory.IsFiniteTensorCategory
