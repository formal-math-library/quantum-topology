/-
Translates of the Euler structures of an oriented three-manifold are given by tubes of knots.
-/
import Canon.EulerStructure.Translate
import Canon.Lemmas.EulerStructure.CurveNeighborhood
import Canon.Lemmas.EulerStructure.TranslateTwist
import Canon.Lemmas.FurtherTheory.ChargeChern.ClosedAction

/-!
# Translates of Euler structures and tubes of knots

In an oriented three-manifold no curve turns the orientation over, so a regular neighbourhood is a
solid torus about a knot, and the translates are the classes of the fields twisted along a knot.

## Main results

* `SmoothEulerStructure.isTranslate_iff_exists_isTwist`: the translates by solid tori.
* `SmoothEulerStructure.isTranslate_iff_exists_isTwistOn`: the translates by tubes of knots.
-/

universe u v w

open scoped Manifold ContDiff
open Set AlgebraicTopology FurtherTheory.IsEulerChernClass

noncomputable section

namespace SmoothEulerStructure

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {s t : SmoothEulerStructure (𝓡 3) M}

/-- **Translates by tubes of knots.**  On an oriented three-manifold without boundary `t` is the
translate of `s` by `h` exactly when some knot of class `h` has a tube along which a field of class
`s` is twisted to one of class `t`. -/
theorem isTranslate_iff_exists_isTwistOn [T2Space M] (o : Manifold.Orientation (𝓡 3) M) :
    IsTranslate h s t ↔ ∃ (K : Knot.Link (𝓡 3) M 1) (V : Knot.Tube K)
      (γ : C(stdSimplex ℝ (Fin 2), M)) (u v : ∀ x : M, TangentSpace (𝓡 3) x)
      (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v),
      (∀ x, γ x = K 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)) ∧
        cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) = h ∧
        Manifold3.IsChargeStructure.IsTwistOn univ V u v ∧ mk u hu = s ∧ mk v hv = t := by
  refine (isTranslate_iff_exists_isTwist o).trans ⟨?_, ?_⟩
  · rintro ⟨V, γ, u, v, hu, hv, huv, hγ, hh, hs, ht⟩
    obtain ⟨K, T, rfl⟩ :=
      FurtherTheory.ChargeChern.exists_tube_of_coordinates huv.1.1 huv.1.2
    exact ⟨K, T, γ, u, v, hu, hv, fun x => (hγ x).trans (T.core 0 _), hh,
      (isTwist_tube_iff T).1 huv, hs, ht⟩
  · rintro ⟨K, V, γ, u, v, hu, hv, hγ, hh, huv, hs, ht⟩
    exact ⟨V 0, γ, u, v, hu, hv, (isTwist_tube_iff V).2 huv,
      fun x => (hγ x).trans (V.core 0 _).symm, hh, hs, ht⟩

end SmoothEulerStructure
