import Canon.CategoryTheory.Presentable.TensorCategory
import Canon.CategoryTheory.Monoidal.Module.Opposite.Sanity
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Tests for tensor categories in `Pr^c`

The property `CategoryTheory.LFPCat.IsEOneAlgebra` is the class
`CategoryTheory.LFPCat.IsTensorCategory` of the library, which is stated through the underlying
tensor category in `Pr`.

Rational vector spaces with their tensor product are a tensor category in `Pr^c`.  Two monoidal
categories fail, each by one kind of clause.  The sequences of rational vector spaces with the
termwise tensor product: their tensor product is additive, linear and cocontinuous in each
variable and sends two compact objects to a compact object, but their unit is not compact.  The
rational vector spaces with the direct sum as monoidal product: the unit is compact and the
product of two compact objects is compact, but the product is not additive in either variable.
Compactness is asked of `X ⊗ Y` for two compact objects only: in vector spaces the line is
compact and its tensor product with a space of infinite dimension is not.

In a tensor category in `Pr^c` tensoring with a compact object, on either side, is a 1-morphism
of `Pr^c`, and the category with the reversed tensor product is again a tensor category in
`Pr^c`.
-/

namespace CategoryTheory

namespace EOneAlgebraSanity

open MonoidalCategory Limits

universe w v u

section General

variable {k : Type w} [CommRing k] (A : LFPCat.{w, v, u} k) [MonoidalCategory A]

/-- Link. A monoidal structure makes `A` a tensor category in `Pr^c` exactly when `A` is a
tensor category in `Pr^c` in the sense of the class `LFPCat.IsTensorCategory` of the library. -/
theorem isEOneAlgebra_iff_isTensorCategory :
    LFPCat.IsEOneAlgebra A ↔ LFPCat.IsTensorCategory A := by
  constructor
  · intro h
    exact
      { isBilinearCocontinuous_tensor :=
          ⟨fun X => ⟨h.additive_tensorLeft X, h.linear_tensorLeft X,
            h.preservesColimits_tensorLeft X⟩,
            fun Y => ⟨h.additive_tensorRight Y, h.linear_tensorRight Y,
              h.preservesColimits_tensorRight Y⟩⟩
        isFinitelyPresentable_tensorUnit := h.isFinitelyPresentable_tensorUnit
        isFinitelyPresentable_tensorObj := h.isFinitelyPresentable_tensorObj }
  · intro h
    obtain ⟨hl, hr⟩ := Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A.toPr)
    exact
      { additive_tensorLeft := fun X => (hl X).fst
        linear_tensorLeft := fun X => (hl X).snd.1
        preservesColimits_tensorLeft := fun X => (hl X).snd.2
        additive_tensorRight := fun Y => (hr Y).fst
        linear_tensorRight := fun Y => (hr Y).snd.1
        preservesColimits_tensorRight := fun Y => (hr Y).snd.2
        isFinitelyPresentable_tensorObj := h.isFinitelyPresentable_tensorObj
        isFinitelyPresentable_tensorUnit := h.isFinitelyPresentable_tensorUnit }

variable [LFPCat.IsEOneAlgebra A]

/-- Property. In a tensor category in `Pr^c`, tensoring on the left with a compact object is a
1-morphism of `Pr^c`: a cocontinuous linear functor that preserves compact objects. -/
theorem exists_hom_tensorLeft {X : A} (hX : IsFinitelyPresentable.{v} X) :
    ∃ F : A ⟶ A, ∀ Y, F.functor.obj Y = X ⊗ Y := by
  have := LFPCat.IsEOneAlgebra.additive_tensorLeft X
  have := LFPCat.IsEOneAlgebra.linear_tensorLeft X
  have := LFPCat.IsEOneAlgebra.preservesColimits_tensorLeft X
  exact ⟨{ functor := tensorLeft X
           isCompact := fun _ hY => LFPCat.IsEOneAlgebra.isFinitelyPresentable_tensorObj hX hY },
    fun _ => rfl⟩

/-- Property. In a tensor category in `Pr^c`, tensoring on the right with a compact object is a
1-morphism of `Pr^c`. -/
theorem exists_hom_tensorRight {Y : A} (hY : IsFinitelyPresentable.{v} Y) :
    ∃ F : A ⟶ A, ∀ X, F.functor.obj X = X ⊗ Y := by
  have := LFPCat.IsEOneAlgebra.additive_tensorRight Y
  have := LFPCat.IsEOneAlgebra.linear_tensorRight Y
  have := LFPCat.IsEOneAlgebra.preservesColimits_tensorRight Y
  exact ⟨{ functor := tensorRight Y
           isCompact := fun _ hX => LFPCat.IsEOneAlgebra.isFinitelyPresentable_tensorObj hX hY },
    fun _ => rfl⟩

/-- Property. The tensor product of a tensor category in `Pr^c` is bilinear on morphisms: the
monoidal structure is preadditive and `k`-linear in the sense of Mathlib's `MonoidalPreadditive`
and `MonoidalLinear`. -/
theorem exists_monoidalLinear : ∃ _ : MonoidalPreadditive A, MonoidalLinear k A := by
  have hl := fun X : A => LFPCat.IsEOneAlgebra.additive_tensorLeft X
  have hr := fun Y : A => LFPCat.IsEOneAlgebra.additive_tensorRight Y
  have hl' := fun X : A => LFPCat.IsEOneAlgebra.linear_tensorLeft (k := k) X
  have hr' := fun Y : A => LFPCat.IsEOneAlgebra.linear_tensorRight (k := k) Y
  have h : MonoidalPreadditive A :=
    { whiskerLeft_zero := fun {X Y Z} => (tensorLeft X).map_zero Y Z
      zero_whiskerRight := fun {X Y Z} => (tensorRight X).map_zero Y Z
      whiskerLeft_add := fun {X Y Z} f g => (tensorLeft X).map_add
      add_whiskerRight := fun {X Y Z} f g => (tensorRight X).map_add }
  exact ⟨h, { whiskerLeft_smul := fun X {Y Z} r f => (tensorLeft X).map_smul r f
              smul_whiskerRight := fun r {Y Z} f X => (tensorRight X).map_smul r f }⟩

/-- Property. The object `𝟙 ⊗ 𝟙` is compact. -/
theorem isFinitelyPresentable_unit_tensor_unit : IsFinitelyPresentable.{v} (𝟙_ A ⊗ 𝟙_ A) :=
  LFPCat.IsEOneAlgebra.isFinitelyPresentable_tensorObj
    (LFPCat.IsEOneAlgebra.isFinitelyPresentable_tensorUnit (A := A))
    (LFPCat.IsEOneAlgebra.isFinitelyPresentable_tensorUnit (A := A))

end General

section Examples

open OppositeVectPrep CountableProductVect

/-- Example. The rational vector spaces, with their tensor product, are a tensor category in
`Pr^c`. -/
theorem isEOneAlgebra_vect : LFPCat.IsEOneAlgebra vectLFP :=
  (isEOneAlgebra_iff_isTensorCategory vectLFP).2 inferInstance

/-- Property. Compactness is asked of the tensor product of two compact objects only: in the
tensor category of rational vector spaces the line `ℚ` is compact and `ℚ ⊗ ℚ^(ℕ)` is not. -/
theorem exists_isEOneAlgebra_not_isFinitelyPresentable :
    ∃ (A : LFPCat.{0, 0, 1} ℚ) (_ : MonoidalCategory A) (_ : LFPCat.IsEOneAlgebra A) (X Y : A),
      IsFinitelyPresentable.{0} X ∧ ¬ IsFinitelyPresentable.{0} (X ⊗ Y) :=
  ⟨vectLFP, inferInstance, isEOneAlgebra_vect, ModuleCat.of ℚ ℚ, ModuleCat.of ℚ (ℕ →₀ ℚ),
    isFinitelyPresentable_self, not_isFinitelyPresentable_unit_tensor_finsupp⟩

/-- Non-example. The sequences `(V₀, V₁, …)` of rational vector spaces with the termwise tensor
product are not a tensor category in `Pr^c`: the unit, the constant sequence `(ℚ, ℚ, …)`, is not
compact. -/
theorem not_isEOneAlgebra_countableProductVect : ¬ LFPCat.IsEOneAlgebra lfpCat := fun h =>
  not_isFinitelyPresentable_tensorUnit h.isFinitelyPresentable_tensorUnit

/-- Property. The compactness of the unit is the only clause that fails for the sequences of
rational vector spaces: their tensor product is additive, linear and cocontinuous in each
variable and sends two compact objects to a compact object. -/
theorem countableProductVect_tensor :
    (∀ X : lfpCat, (tensorLeft X).Additive ∧ (tensorLeft X).Linear ℚ ∧
        PreservesColimitsOfSize.{0, 0} (tensorLeft X)) ∧
      (∀ Y : lfpCat, (tensorRight Y).Additive ∧ (tensorRight Y).Linear ℚ ∧
        PreservesColimitsOfSize.{0, 0} (tensorRight Y)) ∧
      ∀ X Y : lfpCat, IsFinitelyPresentable.{0} X → IsFinitelyPresentable.{0} Y →
        IsFinitelyPresentable.{0} (X ⊗ Y) :=
  ⟨fun X => ⟨additive_tensorLeft X, linear_tensorLeft X, preservesColimits_tensorLeft X⟩,
    fun Y => ⟨additive_tensorRight Y, linear_tensorRight Y, preservesColimits_tensorRight Y⟩,
    fun _ _ hX hY => isFinitelyPresentable_tensorObj hX hY⟩

/-- A second copy of the object of rational vector spaces, which carries the direct sum as
monoidal structure. -/
noncomputable def vectSum : LFPCat.{0, 0, 1} ℚ :=
  @LFPCat.mk _ _ ⟨ModuleCat.{0} ℚ⟩ (PrTensor.isLocallyFinitelyPresentable_moduleCat ℚ)

/-- The direct sum of vector spaces, with the zero space as unit (Mathlib's
`monoidalOfHasFiniteCoproducts`), as the monoidal structure of the object `vectSum`. -/
noncomputable instance vectSumMonoidalCategory : MonoidalCategory vectSum :=
  monoidalOfHasFiniteCoproducts (ModuleCat.{0} ℚ)

/-- Non-example. The rational vector spaces with the direct sum as monoidal product, the zero
space being the unit, are not a tensor category in `Pr^c`: the direct sum is not additive in
either variable. -/
theorem not_isEOneAlgebra_vectSum : ¬ LFPCat.IsEOneAlgebra vectSum := by
  intro h
  have := h.additive_tensorRight (ModuleCat.of ℚ ℚ)
  have h₁ : coprod.map (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) (𝟙 (ModuleCat.of ℚ ℚ)) = 0 :=
    (tensorRight (C := vectSum) (ModuleCat.of ℚ ℚ)).map_zero (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)
  have h₂ : (coprod.inr : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ⨿ ModuleCat.of ℚ ℚ) = 0 := by
    have := congrArg (fun f => coprod.inr ≫ f) h₁
    simpa using this
  have h₃ := congrArg (fun f => f ≫ coprod.desc (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ)
    (𝟙 (ModuleCat.of ℚ ℚ))) h₂
  simp only [coprod.inr_desc, zero_comp] at h₃
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero ℚ h₃

/-- Property. The compactness clauses hold for the direct sum: the zero space is compact and
the direct sum of two compact spaces is compact.  So it is the additivity of the monoidal
product in each variable that excludes it. -/
theorem vectSum_compact :
    IsFinitelyPresentable.{0} (𝟙_ vectSum) ∧
      ∀ X Y : vectSum, IsFinitelyPresentable.{0} X → IsFinitelyPresentable.{0} Y →
        IsFinitelyPresentable.{0} (X ⊗ Y) := by
  have := Cardinal.fact_isRegular_aleph0
  refine ⟨?_, fun X Y hX hY => ?_⟩
  · have h : ∀ j : Discrete PEmpty.{1},
        IsCardinalPresentable ((Functor.empty (ModuleCat.{0} ℚ)).obj j) Cardinal.aleph0 := by
      rintro ⟨⟨⟩⟩
    exact isCardinalPresentable_of_isColimit' _
      (colimit.isColimit (Functor.empty (ModuleCat.{0} ℚ))) Cardinal.aleph0
      ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  · have h : ∀ j : Discrete WalkingPair,
        IsCardinalPresentable ((pair (X : ModuleCat.{0} ℚ) Y).obj j) Cardinal.aleph0 := by
      rintro ⟨_ | _⟩
      · exact hX
      · exact hY
    exact isCardinalPresentable_of_isColimit' _
      (colimit.isColimit (pair (X : ModuleCat.{0} ℚ) Y)) Cardinal.aleph0
      ((hasCardinalLT_aleph0_iff _).2 inferInstance)

end Examples

end EOneAlgebraSanity

end CategoryTheory
