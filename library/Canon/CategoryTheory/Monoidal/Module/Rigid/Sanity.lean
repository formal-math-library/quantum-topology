/-
Tests for rigidity of tensor categories of compactly generated presentable categories.
-/
import Canon.CategoryTheory.Monoidal.Module.Rigid
import Canon.Lemmas.CategoryTheory.Monoidal.ModuleTensorCategory
import Canon.Lemmas.CoendAlgebra.Compact
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepPresentable
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.PrTensor.CpRigidTensorCategory
import Canon.PrTensor.CpRigidTensorCategory.Sanity
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests of rigidity

The locally finite representations of a quantum group, at any parameter `q`, are a rigid tensor
category in `Pr_c`, and its objects with a dual are the finite-dimensional ones. The modules over a Noetherian commutative algebra `R` over a field `k`, with the tensor product
over `R`, are a tensor category in `Pr_c`: rigid for `R = k`, where an infinite dimensional space
still has no dual, and not rigid for `R = k[X]`, whose compact module `k[X] ⧸ (X)` has no dual.
A rigid tensor category with enough compact projectives is cp-rigid and the polynomial ring
shows that the converse fails.
-/

namespace CategoryTheory.LFPCat.RigidTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Properties

variable {k : Type w} [CommRing k] (A : LFPCat.{w, v, u} k) [MonoidalCategory A]
  [LFPCat.IsTensorCategory A]

/-- In Mathlib's terms: `A` is rigid when each compact object has a right dual and a left dual. -/
theorem isRigid_iff : LFPCat.IsRigid A ↔ ∀ X : A, IsFinitelyPresentable.{v} X →
    Nonempty (HasRightDual X) ∧ Nonempty (HasLeftDual X) :=
  ⟨fun h X hX => ⟨(h X hX).1.elim fun Y hY => hY.elim fun p => ⟨{ rightDual := Y, exact := p }⟩,
      (h X hX).2.elim fun Z hZ => hZ.elim fun p => ⟨{ leftDual := Z, exact := p }⟩⟩,
    fun h X hX => ⟨(h X hX).1.elim fun d => ⟨_, ⟨d.exact⟩⟩,
      (h X hX).2.elim fun d => ⟨_, ⟨d.exact⟩⟩⟩⟩

/-- In a rigid tensor category the compact objects are exactly the objects with a right dual,
and also exactly the objects with both duals. -/
theorem isFinitelyPresentable_iff_hasDual (h : LFPCat.IsRigid A) (X : A) :
    (IsFinitelyPresentable.{v} X ↔ Nonempty (HasRightDual X)) ∧
      (IsFinitelyPresentable.{v} X ↔ Nonempty (HasRightDual X) ∧ Nonempty (HasLeftDual X)) := by
  have hunit := LFPCat.IsTensorCategory.isFinitelyPresentable_tensorUnit (A := A)
  have hR : ∀ Y : A, PreservesColimitsOfSize.{v, v} (tensorRight Y) := fun Y =>
    ((inferInstance : Pr.IsTensorCategory k A.toPr).isBilinearCocontinuous_tensor.2 Y).2.2
  have key : Nonempty (HasRightDual X) → IsFinitelyPresentable.{v} X := fun ⟨_⟩ =>
    CategoryTheory.isFinitelyPresentable_of_hasRightDual X hunit hR
  have h' := (isRigid_iff A).1 h X
  exact ⟨⟨fun hX => (h' hX).1, key⟩, ⟨h', fun hX => key hX.1⟩⟩

/-- In a rigid tensor category tensoring with a compact object, on either side, has adjoints on
both sides. -/
theorem isLeftAdjoint_and_isRightAdjoint_tensor (h : LFPCat.IsRigid A) (X : A)
    (hX : IsFinitelyPresentable.{v} X) :
    ((tensorLeft X).IsLeftAdjoint ∧ (tensorLeft X).IsRightAdjoint) ∧
      (tensorRight X).IsLeftAdjoint ∧ (tensorRight X).IsRightAdjoint := by
  obtain ⟨⟨Y, ⟨p⟩⟩, Z, ⟨q⟩⟩ := h X hX
  exact ⟨⟨(tensorLeftAdjunction Z X).isLeftAdjoint, (tensorLeftAdjunction X Y).isRightAdjoint⟩,
    (tensorRightAdjunction X Y).isLeftAdjoint, (tensorRightAdjunction Z X).isRightAdjoint⟩

/-- Rigidity of a braided tensor category is rigidity of its tensor category, and then one-sided
duals of the compact objects are enough. -/
theorem isRigid_iff_hasRightDual_of_braided [BraidedCategory A] :
    LFPCat.IsRigid A ↔ ∀ X : A, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X) :=
  (isRigid_iff A).trans ⟨fun h X hX => (h X hX).1, fun h X hX =>
    ⟨h X hX, (h X hX).elim fun _ => ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩⟩⟩

end Properties

section Representations

open QuantumGroup FurtherNotions.ModuliAlgebra

variable {I Λ : Type u} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (G : ReductiveDatum I Λ) (k : Type u) [Field k] (q : kˣ)

/-- The locally finite representations of a quantum group, possibly at a root of unity, form a
rigid tensor category in `Pr_c`. -/
theorem isRigid_quantumGroup :
    @LFPCat.IsRigid k _ (repCat G k q) inferInstance (isTensorCategory_repCat G k q) :=
  isRigid_repCat G k q

/-- A locally finite representation of a quantum group has a right dual when it is
finite-dimensional, and only then. -/
theorem nonempty_hasRightDual_iff_finite (X : LocallyFiniteLusztigRep G k q) :
    Nonempty (HasRightDual X) ↔ Module.Finite k X.obj.V :=
  ((@isFinitelyPresentable_iff_hasDual k _ (repCat G k q) _ (isTensorCategory_repCat G k q)
    (isRigid_repCat G k q) X).1.symm).trans (isFinitelyPresentable_iff_finite X)

end Representations

section Modules

variable (k : Type u) [Field k]

/-- Vector spaces form a rigid tensor category in `Pr_c`: the compact ones are the finite
dimensional ones, and these have duals. -/
theorem isRigid_vect :
    @LFPCat.IsRigid k _ (ofAlgebra k k) inferInstance (isTensorCategory_ofAlgebra k k) := by
  refine (@isRigid_iff k _ (ofAlgebra k k) _ (isTensorCategory_ofAlgebra k k)).2 fun X hX => ?_
  have := (PrTensorLemmas.isFinitelyPresentable_iff_finite (X : ModuleCat.{u} k)).1 hX
  exact ⟨PrTensorLemmas.nonempty_hasRightDual_of_finite k X,
    PrTensorLemmas.nonempty_hasLeftDual_of_finite k X⟩

/-- In the rigid tensor category of vector spaces an object that is not compact has no dual:
the space of finitely supported sequences. -/
theorem isRigid_vect_and_isEmpty_hasDual_finsupp :
    @LFPCat.IsRigid k _ (ofAlgebra k k) inferInstance (isTensorCategory_ofAlgebra k k) ∧
      IsEmpty (HasRightDual (ModuleCat.of k (ℕ →₀ k))) ∧
      IsEmpty (HasLeftDual (ModuleCat.of k (ℕ →₀ k))) :=
  ⟨isRigid_vect k, (PrTensor.moduleCat_isCpRigidTensorCategory_and_isEmpty_hasDual_finsupp k).2⟩

/-- Modules over `k[X]` form a cp-rigid tensor category that is not rigid: being rigid is
strictly stronger. -/
theorem not_isRigid_polynomial :
    PrTensor.IsCpRigidTensorCategory k (ModuleCat.{u} (Polynomial k)) ∧
      ¬ @LFPCat.IsRigid k _ (ofAlgebra k (Polynomial k)) inferInstance
        (isTensorCategory_ofAlgebra k (Polynomial k)) := by
  obtain ⟨h, hX, hr, -⟩ :=
    PrTensor.polynomial_isCpRigidTensorCategory_and_isEmpty_hasDual_quotient k
  exact ⟨h, fun hrig => (hrig _ hX).1.elim fun Y hY =>
    hY.elim fun p => hr.false { rightDual := Y, exact := p }⟩

/-- A rigid tensor category over a field with enough compact projectives is cp-rigid. -/
theorem isCpRigidTensorCategory_of_isRigid (A : LFPCat.{u, u, u + 1} k)
    [MonoidalCategory A] [LFPCat.IsTensorCategory A] (h : LFPCat.IsRigid A)
    (hA : PrTensor.IsTensorCategory k A) (hp : PrTensor.HasEnoughCompactProjectives k A) :
    PrTensor.IsCpRigidTensorCategory k A :=
  ⟨hA, hp, fun c hc => ((isRigid_iff A).1 h c
    (PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k c hc)).symm⟩

end Modules

end CategoryTheory.LFPCat.RigidTests
