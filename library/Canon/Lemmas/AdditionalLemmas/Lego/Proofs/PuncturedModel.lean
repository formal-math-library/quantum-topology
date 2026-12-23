/-
The torus with holes and the torus with punctures.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CrossingLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CurvePlaces
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.NormalForm

/-!
# The interior of a torus with holes

The interior of a torus with holes is a torus with punctures.  Here are the two facts on the curves
of such a copy of the interior which concern the pentagons: disjoint curves which are not isotopic
do not cobound an annulus in the surface, and curves which cross once do so in the surface.

## Main results

* `AdditionalLemmas.Lego.exists_homeomorph_puncturedTorus`: the punctured torus.
* `AdditionalLemmas.Lego.compat_place`: disjoint curves which are not isotopic.
* `AdditionalLemmas.Lego.crossOnce_place`: curves which cross once.
-/

open scoped Manifold ContDiff
open Set Surface Topology BordismPresentation.Markings BordismPresentation.CurveComplex
open Canon (SimpleClosedCurve)

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **The interior of a torus with holes** is a torus with punctures. -/
theorem exists_homeomorph_puncturedTorus [IsManifold I ∞ S] (X : ESurface I S) {n : ℕ}
    (hS : IsOfType S 1 n 0) :
    ∃ P : Finset (standard 1), P.card = n ∧ Nonempty (puncturedTorus P ≃ₜ ↥(I.interior S)) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hS.interior I X.finrank_eq_two
  refine ⟨P, hP, ⟨.trans (.setCongr ?_) e.symm⟩⟩
  simp

/-- Disjoint curves which are not isotopic do not cobound an annulus in the surface. -/
theorem compat_place [T2Space S] {T : Type*} [TopologicalSpace T] (e : T ≃ₜ ↥(I.interior S))
    {C D : {C : Set T // IsEssentialCurve C}} (hCD : Disjoint C.1 D.1) (h : classOf C ≠ classOf D) :
    Compat (I.interior S) (place e C.1) (place e D.1) := by
  refine ⟨disjoint_place.2 hCD, fun hp => h (Subtype.ext (Quot.sound ?_))⟩
  have hi : ∀ A : Set T, e.symm '' (Subtype.val ⁻¹' place e A) = A := fun A => by
    rw [place, ← image_image Subtype.val, preimage_image_eq _ Subtype.val_injective]
    exact e.toEquiv.symm_image_image A
  have := (FurtherTheorems.FibredClass.isotopicB_of_isParallelIn hp).image e.symm
  rwa [hi, hi] at this

/-- Smooth curves which cross once do so in the surface. -/
theorem crossOnce_place [IsManifold I ∞ S] [FiniteDimensional ℝ E] {P : Finset (standard 1)}
    (e : puncturedTorus P ≃ₜ ↥(I.interior S)) {x z : SimpleClosedCurve (𝓡 2) (puncturedTorus P)}
    (h : x.MeetsOnce z) : CrossOnce (place e x.range) (place e z.range) :=
  (Published2.Links.MeetsOnce.crossOnce_of_isTransverse h.1 h.2).image
    ((I.isOpen_interior (n := ∞) (by simp)).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)

end AdditionalLemmas.Lego
