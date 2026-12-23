import Canon.Lemmas.ClassicalLanglands.TorusTorsor.LocalSection
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Mathlib.AlgebraicGeometry.SpreadingOut

/-!
# Torsors of a split torus are Zariski locally trivial

An fppf torsor of a split torus on a locally Noetherian scheme over `k` has a section near each
point: over the local ring the torsor is trivial, and the section spreads out.

## Main results

* `AlgebraicGeometry.SplitTorus.exists_section_nhds`: local sections.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  {P X : Over (Spec (CommRingCat.of k))} [RightActObj (scheme k M) P] (π : P ⟶ X)

/-- **Torsors of a split torus are Zariski locally trivial**: a section exists near each point. -/
theorem exists_section_nhds [IsLocallyNoetherian X.left] [Flat π.left] [Surjective π.left]
    [LocallyOfFinitePresentation π.left]
    (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π)
    (y : X.left) : ∃ (U : X.left.Opens) (_ : y ∈ U) (s : openOver U ⟶ P), s ≫ π = openι U := by
  let φ : CommRingCat.of k ⟶ X.left.presheaf.stalk y :=
    Spec.preimage (X.left.fromSpecStalk y ≫ X.hom)
  let _ : Algebra k (X.left.presheaf.stalk y) := φ.hom.toAlgebra
  let f : spec k (X.left.presheaf.stalk y) ⟶ X :=
    Over.homMk (X.left.fromSpecStalk y) (Spec.map_preimage _).symm
  obtain ⟨s, hs⟩ := exists_lift_of_isLocalRing π hP f
  obtain ⟨U, hyU, g, -, hg⟩ := spread_out_of_isGermInjective' (𝟙 X.left) π.left s.left
    ((congrArg (fun f ↦ f.left) hs).trans (Category.comp_id _).symm)
  rw [Category.comp_id] at hg
  refine ⟨U, hyU, Over.homMk g ?_, Over.OverMorphism.ext hg⟩
  rw [← Over.w π, reassoc_of% hg]
  rfl

end AlgebraicGeometry.SplitTorus
