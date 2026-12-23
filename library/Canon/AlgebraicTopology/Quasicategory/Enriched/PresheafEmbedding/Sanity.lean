import Canon.AlgebraicTopology.Quasicategory.Enriched.PresheafEmbedding
import Canon.Lemmas.ComplementaryLemmas.EnrichedPresheaf.Existence
import Canon.Lemmas.ComplementaryLemmas.EnrichedPresheaf.ValueSpace
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingUnique

/-!
# Tests for the presheaf of a V-∞-category
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas.PresheafEmbedding

variable {V : SSet.{u + 1}} {q : V ⟶ deltaOpNerve.{u + 1}}

/-- The V-functors out of the `Δ_x` form a left fibration, so for each `x` they form a space. -/
theorem leftFibrations_functorsFromStrings {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}
    (D : DualCartesianFibration q) (C : CategoricalAlgebraOnSpace q) :
    leftFibrations (functorsFromStrings.proj D C) :=
  leftFibrations_arrowsBetween_fst (quasicategory_functor D) _ (leftFibrations_values D C)

/-- If `V` is small, every V-∞-category with a small space of objects has a presheaf. -/
theorem exists_dual_nonempty (hq : SSet.IsCocartesianFibration q)
    (hV : ∀ n, Small.{u} (V.obj n)) :
    ∃ D : DualCartesianFibration q, ∀ C : CategoricalAlgebraOnSpace q,
      (∀ n, Small.{u} (C.obj.obj n)) → Nonempty (PresheafEmbedding D C) := by
  obtain ⟨D, hD⟩ := exists_small_dual hq hV
  refine ⟨D, fun C hC => ?_⟩
  obtain ⟨P, hP⟩ := exists_isClassifiedBySpaces_presheaf D hD C hC
  exact ⟨⟨P, hP⟩⟩

/-- The presheaf is unique up to equivalence. -/
theorem areNaturallyEquivalent {D : DualCartesianFibration q} {C : CategoricalAlgebraOnSpace q}
    (P P' : PresheafEmbedding D C) :
    AreNaturallyEquivalent (presheaves.toHom P.presheaf) (presheaves.toHom P'.presheaf) := by
  have := innerFibration_left D.isEquivalenceOver_dualToNerve
  have : Quasicategory (deltaOpNerve.{u + 1}).op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory D.total := quasicategory_of_innerFibration D.proj
  have : Quasicategory D.total.op := SSet.JoyalHorn.quasicategory_op
  exact FurtherNotions.MappingSpectrum.areNaturallyEquivalent_of_isClassifiedBySpaces
    P.isClassified P'.isClassified

/-- The fibres of `V^{∨⊗}` are those of `V^⊗`, and the V-functors from `Δ_x` to `C`, for an object
`x = (V_1, …, V_n)`, are the lists `ξ = (ξ_0, …, ξ_n)` of objects of `C` with an arrow from `x` to
`(C(ξ_0, ξ_1), …, C(ξ_{n-1}, ξ_n))`. -/
theorem exists_isEquivalence_functorsFromStrings {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}
    (D : DualCartesianFibration q) :
    ∃ f : ∀ v : deltaOpNerve.{u} _⦋0⦌,
        (fibre q v : SSet.{u}) ⟶ (fibre D.proj (opObjEquiv.symm v) : SSet.{u}),
      (∀ v, IsEquivalence (f v)) ∧ ∀ (C : CategoricalAlgebraOnSpace q)
        (v : deltaOpNerve.{u} _⦋0⦌) (x : (fibre q v : SSet.{u}) _⦋0⦌),
        ∃ k : pullback (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ fibre q v))
            (fibreMap C.toHom toHom_comp v) ⟶
          (fibre (functorsFromStrings.proj D C) (opObjEquiv.symm ((f v).app _ x).1) : SSet.{u}),
          IsEquivalence k := by
  obtain ⟨f, hf, -, h⟩ := exists_isEquivalence_arrowsBetween D.isEquivalenceOver_toNerve
    D.isEquivalenceOver_dualToNerve
  refine ⟨f, hf, fun C v x => ?_⟩
  have := C.kan
  have := (leftFibrations_operatorsOnSpace C.obj).innerFibration
  exact h (toHom_comp (C := C)) v x

/-- The fibres of `V^{∨⊗}` are those of `V^⊗`, and the value of the presheaf of `C` at an object
`x = (V_1, …, V_n)` is the space of the lists `ξ = (ξ_0, …, ξ_n)` of objects of `C` with an arrow
from `x` to `(C(ξ_0, ξ_1), …, C(ξ_{n-1}, ξ_n))`. -/
theorem exists_isEquivalence_value (D : DualCartesianFibration q) :
    ∃ f : ∀ v : deltaOpNerve.{u + 1} _⦋0⦌,
        (fibre q v : SSet.{u + 1}) ⟶ (fibre D.proj (opObjEquiv.symm v) : SSet.{u + 1}),
      (∀ v, IsEquivalence (f v)) ∧ ∀ (C : CategoricalAlgebraOnSpace q) (P : PresheafEmbedding D C)
        (v : deltaOpNerve.{u + 1} _⦋0⦌) (x : (fibre q v : SSet.{u + 1}) _⦋0⦌),
        ∃ k : pullback (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ fibre q v))
            (fibreMap C.toHom toHom_comp v) ⟶
          mapSpace kanComplexNerve.{u} kanComplexNerve.point
            ((presheaves.toHom P.presheaf).app _ (opObjEquiv.symm ((f v).app _ x).1)),
          IsEquivalence k := by
  obtain ⟨f, hf, h⟩ := exists_isEquivalence_functorsFromStrings D
  refine ⟨f, hf, fun C P v x => ?_⟩
  obtain ⟨k, hk⟩ := h C v x
  obtain ⟨k', hk'⟩ := exists_isEquivalence_mapSpace P.isClassified
    (opObjEquiv.symm ((f v).app _ x).1)
  exact ⟨k ≫ k', hk.comp hk'⟩

end ComplementaryLemmas.PresheafEmbedding

end
