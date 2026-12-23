/-
Tests for indecomposable finite tensor categories.
-/
import Canon.Lemmas.TensorCat.Column.IndecomposableCriterion
import Canon.Lemmas.TensorCat.ZeroTensorCat
import Canon.FurtherNotions.IndecomposableTensorCat
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.IndecomposableMultifusion
import Canon.TensorCat.IndecomposableMultifusion.Sanity
import Canon.TensorCat.TC.Cells.Sanity
import Canon.TensorCat.TC.Vect

/-!
# Tests for indecomposable finite tensor categories

* Non-examples: the zero category; the pairs of vector spaces.
* Examples: every tensor category, that is one with only scalar endomorphisms of the unit object;
  the vector spaces; the representations of the group of order two in characteristic two, which are
  not semisimple; the 2 × 2 matrices of vector spaces, whose unit object is not simple.
* Criterion: the unit object has no nontrivial central idempotents.
* Links: for multifusion categories it is `TensorCat.IsIndecomposableMultifusion`; in general it is
  `CategoryTheory.MonoidalCategory.IsIndecomposable`, where the two summands may be any monoidal
  categories and the equivalence need not be linear.
-/

namespace FurtherNotions

namespace IndecomposableTensorCatSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

section General

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k)

/-- Every tensor category is indecomposable: the endomorphisms of its unit object are the scalars,
so only `0` and `1` are idempotent. -/
theorem of_isTensor (h : IsTensor k C.carrier) : IsIndecomposableTensorCat C := by
  refine (isIndecomposableTensorCat_iff C).2
    ⟨⟨𝟙_ C.carrier, fun h0 => one_ne_zero (h.unit_end.1 (h0.eq_of_src _ _))⟩, fun t htt _ => ?_⟩
  obtain ⟨c, rfl⟩ := h.unit_end.2 t
  have hcc : IsIdempotentElem c := h.unit_end.1 (by rw [map_mul]; exact htt)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · exact Or.inl (map_zero _)
  · exact Or.inr (map_one (algebraMap k (End (𝟙_ C.carrier))))

/-- A finite tensor category is indecomposable exactly if it is not zero and `0` and `𝟙` are the
only idempotent endomorphisms of the unit object that act in the same way from both sides. -/
theorem iff_central :
    IsIndecomposableTensorCat C ↔ (∃ X : C.carrier, ¬ IsZero X) ∧
      ∀ t : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier, t ≫ t = t →
        (∀ X : C.carrier, (λ_ X).inv ≫ t ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ t ≫ (ρ_ X).hom) →
          t = 0 ∨ t = 𝟙 _ :=
  isIndecomposableTensorCat_iff C

/-- An indecomposable finite tensor category is no direct sum of two nonzero monoidal categories of
any kind, along any monoidal equivalence. -/
theorem iff_isIndecomposable :
    IsIndecomposableTensorCat C ↔ MonoidalCategory.IsIndecomposable C.carrier :=
  isIndecomposableTensorCat_iff_isIndecomposable C

/-- For a multifusion category the notion is `TensorCat.IsIndecomposableMultifusion`. -/
theorem iff_isIndecomposableMultifusion (hC : IsMultifusion k C.carrier) :
    IsIndecomposableTensorCat C ↔ IsIndecomposableMultifusion k C.carrier := by
  let := IsLocallyFinite.toAbelian k C.carrier
  constructor
  · intro h
    refine ⟨hC, h.1, fun C₁ C₂ _ _ _ _ F _ _ => ?_⟩
    obtain ⟨z, hz⟩ := HasZeroObject.zero (C := C.carrier)
    exact forall_isZero_or_of_central hz ((isIndecomposableTensorCat_iff C).1 h).2 F
  · exact fun h => ⟨h.2.1, fun C₁ C₂ F₁ F₂ _ _ _ _ _ _ hF => h.2.2 _ _ (F₁.prod' F₂) hF⟩

end General

section Examples

/-- The zero category is not indecomposable. -/
theorem not_zero (k : Type w) [Field k] : ¬ IsIndecomposableTensorCat (FinTensorCat.zero k) :=
  fun h => h.1.elim fun X hX => hX (FinTensorCat.isZero_zero k X)

/-- The finite-dimensional vector spaces are indecomposable. -/
theorem vect (k : Type w) [Field k] : IsIndecomposableTensorCat (FinTensorCat.vect k) :=
  of_isTensor _ (fgModuleCat_isFusion (k := k)).toIsTensor

/-- The representations of the group of order two in characteristic two are indecomposable and not
semisimple. -/
theorem repCyclicTwo (k : Type w) [Field k] [CharP k 2] :
    IsIndecomposableTensorCat (FinTensorCat.repCyclicTwo k) ∧
      ¬ IsSemisimple (FinTensorCat.repCyclicTwo k).carrier :=
  ⟨of_isTensor _ (BasicSanity.isTensor_fdRep k _), FinTensorCat.not_isSemisimple_repCyclicTwo k⟩

/-- The pairs of vector spaces are the direct sum of two copies of the vector spaces, so they are
not indecomposable. -/
theorem not_pairVect (k : Type w) [Field k] :
    ¬ IsIndecomposableTensorCat (FinTensorCat.pairVect k) := fun h =>
  (IndecomposableMultifusionSanity.pair_not k).2 ((iff_isIndecomposableMultifusion _
    (IndecomposableMultifusionSanity.pair_not k).1).1 h)

/-- The 2 × 2 matrices of complex vector spaces are an indecomposable finite tensor category whose
unit object has other endomorphisms than the scalars: it is not simple. -/
theorem exists_not_isTensor :
    ∃ C : FinTensorCat.{0, 1, 1} ℂ, IsIndecomposableTensorCat C ∧ ¬ IsTensor ℂ C.carrier := by
  have h := EndPair.isMultifusion
  refine ⟨FinTensorCat.ofIsMultitensor EndPair.Cat inferInstance inferInstance,
    (iff_isIndecomposableMultifusion _ h).2 IndecomposableMultifusionSanity.endPair.1, fun h' => ?_⟩
  exact EndPair.not_isFusion { toIsMultifusion := h, unit_end := h'.unit_end }

end Examples

end IndecomposableTensorCatSanity

end FurtherNotions
