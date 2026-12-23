import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Lemmas.ComplementaryLemmas.DualFibration.Small
import Canon.Lemmas.ComplementaryLemmas.EnrichedPresheaf.FibreArrows
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor

/-!
# The presheaf of the arrows in the fibres

A functor to spaces classifies the left fibration of the arrows in the fibres of a relative nerve
with target in a small space, when the diagram is small.

## Main results

* `ComplementaryLemmas.FibreArrows.exists_isClassifiedBySpaces_source`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.Monadicity InfinityFoundations
open Export (relativeNerve)
open ComplementaryLemmas.SmallSimplicial

noncomputable section

namespace ComplementaryLemmas.FibreArrows

/-- Every functor from the opposite of `C` to spaces is a presheaf on `C`. -/
theorem exists_toHom_eq {C : SSet.{w + 1}} (Φ : C.op ⟶ kanComplexNerve.{w}) :
    ∃ P : (presheaves.{w} C) _⦋0⦌, presheaves.toHom P = Φ := by
  refine ⟨yonedaEquiv (MonoidalClosed.curry (fst C.op Δ[0] ≫ Φ)), ?_⟩
  rw [presheaves.toHom, homOfVertex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
    lift_fst_assoc, Category.id_comp]

variable {I : Type (w + 1)} [SmallCategory I] [Small.{w} I] [LocallySmall.{w} I]
  {F G F' : I ⥤ SSet.{w + 1}} {P S T : SSet.{w + 1}}

/-- **The arrows in the fibres with target in a small space have a presheaf of spaces**, when the
diagram of arrows is small. -/
theorem exists_isClassifiedBySpaces_source {a : G ⟶ F} {b : G ⟶ F'}
    (hab : ∀ i, leftFibrations (lift (a.app i) (b.app i))) (hG : ∀ i n, Small.{w} ((G.obj i).obj n))
    {c : S ⟶ relativeNerve F'} (hc : leftFibrations (c ≫ Export.relativeNerve.proj F'))
    (hS : ∀ n, Small.{w} (S.obj n)) [Quasicategory T] {t : T ⟶ relativeNerve F}
    {p₁ : P ⟶ relativeNerve G} {p₂ : P ⟶ T ⊗ S}
    (sq : IsPullback p₁ p₂ (lift (nerveMapNat a) (nerveMapNat b)) (t ⊗ₘ c)) :
    ∃ Φ : T ⟶ kanComplexNerve.{w}, IsClassifiedBySpaces (p₂ ≫ fst _ _) Φ := by
  refine FurtherNotions.MappingSpectrum.exists_isClassifiedBySpaces (leftFibrations_source hab hc sq)
    fun d t => ?_
  have := hS d
  have := small_relativeNerve hG d
  exact small_of_injective (β := (relativeNerve G).obj d × S.obj d)
    (f := fun x => (p₁.app d x.1, (p₂.app d x.1).2)) fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Subtype.ext (InfinityCat.app_ext_of_isPullback sq h₁ (Prod.ext (x.2.trans y.2.symm) h₂))

end ComplementaryLemmas.FibreArrows

end
