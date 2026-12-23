/-
Lemmas only: no choice matters for the class of an open book through its two-handle.
-/
import Canon.Lemmas.Supplements.ContactClass.Proofs.SignedComplex

/-!
# The cobordism class and its choices

A class of `ĤF(-Y)` is a cobordism class when some homogeneous class over the integers exists, and
every homogeneous class, every reduction of it modulo two and every map of the turned two-handle
give it.  At a generic path every class over the integers has a reduction, so none need be asked for,
and a cobordism class is unique, whatever the orientations.

## Main results

* `AdditionalLemmas.CobordismClass.existsUnique_reducesModTwo`: a class over the integers has exactly
  one reduction modulo two.
* `AdditionalLemmas.CobordismClass.isCobordismClass_iff`: the reduction need not be asked for.
* `AdditionalLemmas.CobordismClass.eq_of_isCobordismClass`: there is at most one cobordism class,
  whatever the orientations.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set Manifold3 HeegaardFloer FloerAnalysis

noncomputable section

namespace AdditionalLemmas.CobordismClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}
  {S : BindingSurgery X K π} {D₀ : AnalyticDiagram (-S.result.orientation)}
  {J₀ : D₀.StructurePath} {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {or₀ or₀' : D₀.Orientations} {e e' : D.homology J Flavour.hat univ}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Reduction modulo two is a map** at a generic path: every class over the integers of the first
manifold has exactly one reduction. -/
theorem existsUnique_reducesModTwo (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J)
    (hJ₀ : J₀ ∈ GenericPaths D₀)
    (a : D₀.integralHomology or₀ J₀ Flavour.hat (D₀.spinGenerators S.canonicalClass)) :
    ∃! g : D₀.homology J₀ Flavour.hat (D₀.spinGenerators S.canonicalClass),
      AnalyticDiagram.ReducesModTwo a g :=
  have := AnalyticBridge.finite_generator D₀
  ContactCurves.CobordismReduction.existsUnique_reducesModTwo
    (Supplements.ContactClass.isSignedComplex_of_turnedTwoHandle σ hJ₀ or₀ _).1 a

variable {σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J}

/-- **The reduction need not be asked for**: a class is the cobordism class exactly if there are a
homogeneous class whose image generates the plus group and a map of the two-handle, and every such
class, for any orientations, every reduction of it and every map of the two-handle give it. -/
theorem isCobordismClass_iff :
    IsCobordismClass α σ or₀ e ↔
      (IsSupportingOpenBook X.orientation α K π ∧ J₀ ∈ GenericPaths D₀ ∧ J ∈ GenericPaths D ∧
        IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1}) ∧
      (∃ a, D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a) ∧
      (∃ m, σ.IsMap (D₀.spinGenerators S.canonicalClass) univ m) ∧
      ∀ or a g m, D₀.IsHomogeneousGenerator or J₀ (D₀.spinGenerators S.canonicalClass) a →
        AnalyticDiagram.ReducesModTwo a g →
          σ.IsMap (D₀.spinGenerators S.canonicalClass) univ m → m g = e := by
  constructor
  · rintro ⟨hα, hJ₀, hJ, hg, ⟨a, -, -, ha, -, m, hm, -⟩, h⟩
    exact ⟨⟨hα, hJ₀, hJ, hg⟩, ⟨a, ha⟩, ⟨m, hm⟩,
      fun or a g m ha hag hm => h or a g m ha hag ⟨m, hm, rfl⟩⟩
  · rintro ⟨⟨hα, hJ₀, hJ, hg⟩, ⟨a, ha⟩, ⟨m, hm⟩, h⟩
    obtain ⟨g, hag, -⟩ := existsUnique_reducesModTwo σ hJ₀ a
    refine ⟨hα, hJ₀, hJ, hg, ⟨a, g, m, ha, hag, m, hm, rfl⟩, ?_⟩
    rintro or a g _ ha hag ⟨m, hm, rfl⟩
    exact h or a g m ha hag hm

/-- **There is at most one cobordism class**, whatever the orientations for which it is found. -/
theorem eq_of_isCobordismClass (h : IsCobordismClass α σ or₀ e)
    (h' : IsCobordismClass α σ or₀' e') : e = e' := by
  obtain ⟨-, -, -, -, ⟨a, g, f, ha, hag, hf⟩, h⟩ := h
  exact (h or₀ a g f ha hag hf).symm.trans (h'.2.2.2.2.2 or₀ a g f ha hag hf)

end AdditionalLemmas.CobordismClass

end
