import Canon.Lemmas.Algebra.Homology.AlternatingCech.HomologyClass
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.ChartSystem

/-!
# Finiteness of the Čech cohomology of complexes of diagrams

Over a Noetherian ring, if the cohomology objects of a bounded complex carry projective chart
ratios, the Čech complex of the complex has finitely generated cohomology.

## Main results

* `CategoryTheory.AlternatingCech.finite_homology_totalOn`
-/

universe v' u' w

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Type w} [CommRing B] [IsNoetherianRing B] {ι : Type} [LinearOrder ι] [Fintype ι]
  {E : Type u'} [Category.{v'} E] [Abelian E] (Φ : E ⥤ Finset ι ⥤ ModuleCat.{w} B) [Φ.Additive]
  [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) (ModuleCat.{w} B)).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) (ModuleCat.{w} B)).obj s)]

/-- The Čech complex of a complex of diagrams with bounded cohomology, each cohomology object with
chart ratios, has finitely generated cohomology. -/
theorem finite_homology_totalOn {a b : ℤ} (K : CochainComplex E ℤ) [K.IsGE a] [K.IsLE b]
    (hK : ∀ p, Nonempty (GradedCech.ChartRatios (Φ.obj (K.homology p)))) (n : ℤ) :
    Module.Finite B
      (((totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj K).homology n) := by
  refine prop_homology_totalOn Φ (P := fun X : ModuleCat.{w} B ↦ Module.Finite B X)
    (fun e h ↦ Module.Finite.equiv e.toLinearEquiv) (fun {X} hX ↦ ?_)
    (fun hS h₁ h₃ ↦ GradedCech.finite_of_exact hS h₁ h₃) (a := a) (b := b) K (fun p q ↦ ?_) n
  · have := ModuleCat.subsingleton_of_isZero hX
    infer_instance
  · obtain ⟨C⟩ := hK p
    exact C.finite_homology q

end CategoryTheory.AlternatingCech
