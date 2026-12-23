/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.EulerStructure.Charge.Sanity
import Canon.EulerStructure.Translate
import Canon.Lemmas.EulerStructure.SolidKleinBottle
import Canon.Lemmas.EulerStructure.TranslateKnot
import Canon.Lemmas.EulerStructure.ZeroSurgery.Twist
import Canon.Lemmas.FurtherTheory.ChargeChern.ActionLaws
import Canon.Lemmas.Manifold3.RingContact

/-!
# Tests for the action of first homology on Euler structures

On `S¹ × S²`, presented as the quotient of punctured space by a scaling, let `α` count the turns
around the circle.  The inward radial field and its twist along the fibre over the north pole,
which is null-homotopic as a map of the sphere, have different classes.

* The second class is a translate of the first by a class with one turn.
* By no class with one turn is the first a translate of the second, and by no class with minus
  one turn is the second a translate of the first: the sign of the action is seen.
* In the solid Klein bottle, which is not orientable, the class of the core acts.
* The class of a knot acts on every structure; on the surgery on the unknot framed by `0` the class
  of the charge `1` is a translate of that of the charge `-1`.
* On an oriented manifold the opposite class leads back and acts on the opposite structures, and
  the translates generate the action by which the Chern class of a structure is defined.
* A manifold without points has no translates.
-/

namespace SmoothEulerStructure.TranslateSanity

universe v w

open scoped Manifold ContDiff
open AlgebraicTopology ScalingQuotient

/-- Example. The twisted class is a translate of the radial one by a class with one turn. -/
theorem exists_isTranslate_ray :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Space)) →+ ℤ,
      IsWindingHom (fun z => (angle z : ℂ)) α ∧
        (∃ h, α h = 1 ∧ IsTranslate h radialClass turnedClass) ∧ turnedClass ≠ radialClass := by
  obtain ⟨α, hα⟩ := exists_winding
  exact ⟨α, hα, ⟨_, winding_ray hα, .of_isTwistOn rayTube _ _ (fun _ => rfl) rfl isTwistOn_ray⟩,
    turnedClass_ne_radialClass⟩

/-- Counterexample. By no class with one turn is the radial class a translate of the twisted
one. -/
theorem not_isTranslate_turned_radial
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Space)) →+ ℤ}
    (hα : IsWindingHom (fun z => (angle z : ℂ)) α) {h} (h1 : α h = 1) :
    ¬ IsTranslate h turnedClass radialClass := fun H => by
  obtain ⟨K, V, σ, u, v, hu, hv, hσ, rfl, htw, hs, ht⟩ :=
    (isTranslate_iff_exists_isTwistOn Manifold3.RingContact.orientation).1 H
  exact not_isTwistOn hα hσ hu hv htw (.inl ⟨h1, hs, ht⟩)

/-- Counterexample. By no class with minus one turn is the twisted class a translate of the
radial one. -/
theorem not_isTranslate_radial_turned
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Space)) →+ ℤ}
    (hα : IsWindingHom (fun z => (angle z : ℂ)) α) {h} (h1 : α h = -1) :
    ¬ IsTranslate h radialClass turnedClass := fun H => by
  obtain ⟨K, V, σ, u, v, hu, hv, hσ, rfl, htw, hs, ht⟩ :=
    (isTranslate_iff_exists_isTwistOn Manifold3.RingContact.orientation).1 H
  exact not_isTwistOn hα hσ hu hv htw (.inr ⟨h1, hs, ht⟩)

/-- Example. In the open solid Klein bottle, where the core turns the orientation over, the class of
the core acts. -/
theorem exists_isTranslate_core :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidKleinBottle.Space)) →+ ℤ,
      IsWindingHom (fun x => (SolidKleinBottle.angle x : ℂ)) α ∧
        ∃ h, α h = 1 ∧ IsTranslate h (mk _ SolidKleinBottle.isRelativeVectorField_straight)
          (mk _ SolidKleinBottle.isRelativeVectorField_twisted) := by
  obtain ⟨α, hα⟩ := SolidKleinBottle.exists_winding
  obtain ⟨hon, hoff⟩ := SolidKleinBottle.fieldOf_twisted
  exact ⟨α, hα, _, SolidKleinBottle.winding_core hα, SolidKleinBottle.proj, SolidKleinBottle.core,
    _, _, _, _, ⟨SolidKleinBottle.isLocalDiffeomorph_proj, Complex.conjLIE, .inr rfl,
      SolidKleinBottle.proj_eq_iff⟩, fun _ => rfl, rfl, hon, hoff, rfl, rfl⟩

section Boundary

variable {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {h : ((singularHomologyFunctor (ModuleCat.{w} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of M)} {s t : SmoothEulerStructure I M}

/-- Property. On an oriented manifold the opposite class leads back. -/
theorem isTranslate_neg [T2Space M] (o : Manifold.Orientation I M) (H : IsTranslate h s t) :
    IsTranslate (-h) t s := by
  obtain ⟨V, γ, u, v, hu, hv, huv, hγ, hh, rfl, rfl⟩ := (isTranslate_iff_exists_isTwist o).1 H
  obtain ⟨γ', hγ', hh'⟩ := huv.1.exists_backLoop hγ hh (1 / 2)
  obtain ⟨u', v', hu', hv', h1, h2, htw⟩ := huv.exists_back hu hv
  have h3 := IsTranslate.of_isTwist hu' hv' hγ' hh' htw
  rwa [show mk u' hu' = mk v hv from (Quotient.sound h1).symm,
    show mk v' hv' = mk u hu from (Quotient.sound h2).symm] at h3

/-- Property. On an oriented manifold bounded by tori the opposite class acts on the opposite
structures. -/
theorem isTranslate_conj [FiniteDimensional ℝ E] [TopologicalSpace.MetrizableSpace M]
    [HasTorusBoundary I M] (o : Manifold.Orientation I M) (H : IsTranslate h s t) :
    IsTranslate (-h) s.conj t.conj := by
  obtain ⟨V, γ, u, v, hu, hv, huv, hγ, hh, rfl, rfl⟩ := (isTranslate_iff_exists_isTwist o).1 H
  obtain ⟨γ', hγ', hh'⟩ := huv.1.exists_backLoop hγ hh 1
  obtain ⟨u', v', hu', hv', h1, h2, htw⟩ := huv.exists_conj hu hv
  rw [h1, h2]
  exact .of_isTwist hu' hv' hγ' hh' htw

/-- Property. On an oriented manifold the translates generate the action by which the Chern class
of a structure is defined. -/
theorem homologyAction_iff (o : Manifold.Orientation I M) :
    FurtherTheory.IsEulerChernClass.HomologyAction h s t ↔
      Relation.ReflTransGen (fun a b => IsTranslate (b.1 - a.1) a.2 b.2) (0, s) (h, t) := by
  refine iff_of_eq (congrArg (fun r => Relation.ReflTransGen r (0, s) (h, t)) ?_)
  refine funext₂ fun a b => propext ((isTranslate_iff_exists_isTwist o).symm)

end Boundary

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Property. Every structure has a translate by the class of every knot with a tube. -/
theorem exists_isTranslate [T2Space M] {K : Knot.Link (𝓡 3) M 1} (V : Knot.Tube K)
    {γ : C(stdSimplex ℝ (Fin 2), M)} (hγ : ∀ x, γ x = K 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    (s : SmoothEulerStructure (𝓡 3) M) :
    ∃ t, IsTranslate (cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 γ)) s t := by
  obtain ⟨u, v, hu, hv, rfl, htw⟩ := Manifold3.ZeroSurgery.exists_twist V s
  exact ⟨_, .of_isTwistOn V hu hv hγ rfl htw⟩

/-- Property. A twist along a knot is a translate. -/
theorem exists_isTranslate_of_isTwistOn {K : Knot.Link (𝓡 3) M 1} {V : Knot.Tube K}
    {u v : ∀ x : M, TangentSpace (𝓡 3) x} (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v)
    (htw : Manifold3.IsChargeStructure.IsTwistOn Set.univ V u v) :
    ∃ h, IsTranslate h (mk u hu) (mk v hv) :=
  ⟨_, .of_isTwistOn V (γ := ⟨fun x => K 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1),
    (K.contMDiff' 0).continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩) hu hv
    (fun _ => rfl) rfl htw⟩

/-- Value. On the surgery on the unknot framed by `0` the class of the charge `1` is a translate
of the different class of the charge `-1`. -/
theorem exists_isTranslate_charge [TopologicalSpace.MetrizableSpace M]
    {o : Manifold.Orientation (𝓡 3) M}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1 o φ) :
    ∃ (σ₁ σ₀ : SmoothEulerStructure (𝓡 3) M) (h : _),
      Manifold3.IsChargeStructure o (Knot.SphereTube.tube 0) φ (fun _ => 1) σ₁ ∧
      Manifold3.IsChargeStructure o (Knot.SphereTube.tube 0) φ (fun _ => -1) σ₀ ∧
      IsTranslate h σ₀ σ₁ ∧ σ₁ ≠ σ₀ := by
  obtain ⟨σ₁, σ₀, K, T', u, v, hu, hv, h1, h0, -, htw, rfl, rfl, hne, -, -⟩ :=
    Manifold3.exists_isChargeStructure_unknot_zero_one_ne hφ
  obtain ⟨h, hh⟩ := exists_isTranslate_of_isTwistOn hu hv htw
  exact ⟨_, _, h, h1, h0, hh, hne⟩

/-- A manifold without points has no translates. -/
theorem not_isTranslate_of_isEmpty [IsEmpty M] {h} {s t : SmoothEulerStructure (𝓡 3) M} :
    ¬ IsTranslate h s t := fun ⟨V, _⟩ => IsEmpty.false (V 0)

end SmoothEulerStructure.TranslateSanity
