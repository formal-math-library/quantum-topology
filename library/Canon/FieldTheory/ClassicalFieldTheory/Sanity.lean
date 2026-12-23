/-
Tests for classical field theories.
-/
import Canon.FieldTheory.ClassicalFieldTheory
import Canon.FieldTheory.FieldAssignment.Sanity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tests for classical field theories

* Locality of the action, for every theory and every gluing: the action of a field on a glued
  bordism is the sum of the actions of any two fields isomorphic to its two pieces; two fields on
  the pieces that agree on the manifold between them are the pieces of a field whose action is the
  sum of their actions; the exponential of the action is multiplicative.
* The action has the same value on isomorphic fields.
* The source's example, the gauge theory with a discrete gauge group and the action zero.
* A theory with an action that is not zero: on spacetimes with a volume, the integral of a potential
  along a map to a target space.  For a constant map it is the value of the potential times the
  volume.
* What fails: a constant other than zero is not a local action.
-/

namespace BordismB.ClassicalFieldTheorySanity

open CategoryTheory FieldAssignmentSanity Limits FurtherNotions

universe v' u' v u w

noncomputable section

section General

variable {m : ℕ} {𝒢 : SpacetimeClass.{w} m} {𝒮 : Type u} [Category.{v} 𝒮] [HasTerminal 𝒮]
  {J : GrothendieckTopology 𝒮} (T : ClassicalFieldTheory.{v', u'} 𝒢 J) {Y₀ Y₁ Y₂ : 𝒢.Boundary}
  {X : 𝒢.Bordism Y₀ Y₁} {X' : 𝒢.Bordism Y₁ Y₂} {Z : 𝒢.Bordism Y₀ Y₂}

/-- The fields of the theory `T` on the bordism `X`. -/
abbrev TheoryFields (X : 𝒢.Bordism Y₀ Y₁) : Type u' :=
  Fields T.toFieldAssignment X (⊤_ 𝒮)

/-- The action of a field on a bordism. -/
abbrev action {X : 𝒢.Bordism Y₀ Y₁} (Φ : TheoryFields T X) : ℂ :=
  T.action (𝒢.spacetime X) Φ

/-- Property. The action is a function of the fields up to isomorphism: isomorphic fields, such as
gauge-equivalent ones, have the same action. -/
theorem action_eq_of_iso (X : 𝒢.Spacetime) {Φ Ψ : (T.fields X).p.Fiber (⊤_ 𝒮)} (e : Φ ≅ Ψ) :
    T.action X Φ = T.action X Ψ :=
  T.action_eq_of_hom X e.hom

/-- Property. Locality of the action: the action of a field on a glued bordism is the sum of the
actions of any two fields on the pieces that are isomorphic to its restrictions. -/
theorem action_eq_add_of_iso (g : 𝒢.Gluing X X' Z) {Φ : TheoryFields T Z} {Φ₁ : TheoryFields T X}
    {Φ₂ : TheoryFields T X'} (a : left T.toFieldAssignment g Φ ≅ Φ₁)
    (b : right T.toFieldAssignment g Φ ≅ Φ₂) : action T Φ = action T Φ₁ + action T Φ₂ := by
  rw [action, T.action_gluing g Φ]
  exact congrArg₂ _ (action_eq_of_iso T _ a) (action_eq_of_iso T _ b)

/-- Property. Two fields on the two pieces with isomorphic restrictions to the manifold between them
are, up to isomorphism, the pieces of a field on the glued bordism, and the action of that field is
the sum of their actions. -/
theorem exists_field_action_eq_add (g : 𝒢.Gluing X X' Z) (Φ₁ : TheoryFields T X)
    (Φ₂ : TheoryFields T X') (φ : tgt T.toFieldAssignment Φ₁ ≅ src T.toFieldAssignment Φ₂) :
    ∃ Φ : TheoryFields T Z, Nonempty (left T.toFieldAssignment g Φ ≅ Φ₁) ∧
      Nonempty (right T.toFieldAssignment g Φ ≅ Φ₂) ∧ action T Φ = action T Φ₁ + action T Φ₂ := by
  obtain ⟨Φ, a, b, -⟩ := exists_field_restrict_seam T.toFieldAssignment g Φ₁ Φ₂ φ
  exact ⟨Φ, ⟨a⟩, ⟨b⟩, action_eq_add_of_iso T g a b⟩

/-- Property. The locality of the action is additive, that of the integrand of the path integral
multiplicative: the exponential of `i` times the action of a field on a glued bordism is the product
of the exponentials for its two pieces. -/
theorem exp_action (g : 𝒢.Gluing X X' Z) (Φ : TheoryFields T Z) :
    Complex.exp (Complex.I * action T Φ) =
      Complex.exp (Complex.I * action T (left T.toFieldAssignment g Φ)) *
        Complex.exp (Complex.I * action T (right T.toFieldAssignment g Φ)) := by
  rw [action_eq_add_of_iso T g (Iso.refl _) (Iso.refl _), mul_add, Complex.exp_add]

/-- Fails. A constant other than zero is not a local action: in a theory with a field on every
bordism, on a class of spacetimes with a bordism from some closed manifold to itself, the action is
not the same number `c ≠ 0` on all fields of all bordisms. -/
theorem not_action_eq_const {Y : 𝒢.Boundary} (X : 𝒢.Bordism Y Y)
    (hT : ∀ {Y₀ Y₁ : 𝒢.Boundary} (X : 𝒢.Bordism Y₀ Y₁), Nonempty (TheoryFields T X)) (c : ℂ)
    (hc : c ≠ 0) :
    ¬ ∀ {Y₀ Y₁ : 𝒢.Boundary} (X : 𝒢.Bordism Y₀ Y₁) (Φ : TheoryFields T X), action T Φ = c := by
  intro h
  obtain ⟨Z, ⟨g⟩⟩ := 𝒢.exists_gluing X X
  obtain ⟨Φ⟩ := hT Z
  have h1 := action_eq_add_of_iso T g (Iso.refl (left T.toFieldAssignment g Φ)) (Iso.refl _)
  rw [h Z, h X, h X] at h1
  exact hc (by linear_combination -h1)

end General

section Gauge

/-- The gauge theory with the discrete gauge group `Γ` and the action zero. -/
def gaugeTheory (Γ : Type u) [Group Γ] (m : ℕ) : ClassicalFieldTheory (SpacetimeClass.oriented m)
    (⊥ : GrothendieckTopology (Discrete PUnit.{1})) where
  toFieldAssignment := gaugeFields Γ m
  action _ _ := 0
  action_eq_of_hom _ _ _ _ := rfl
  action_gluing _ _ := (add_zero 0).symm

/-- Example (the source's kind: a finite gauge theory, with the simplest action).  In the gauge
theory with the discrete gauge group `Γ` the fields on a spacetime are the flat connections, with
the gauge transformations as their isomorphisms, and every field has the action `0`. -/
theorem gaugeTheory_action (Γ : Type u) [Group Γ] {m : ℕ}
    (X : (SpacetimeClass.oriented m).Spacetime)
    (Φ : ((gaugeTheory Γ m).fields X).p.Fiber (⊤_ (Discrete PUnit.{1}))) :
    (gaugeTheory Γ m).toFieldAssignment = gaugeFields Γ m ∧ (gaugeTheory Γ m).action X Φ = 0 :=
  ⟨rfl, rfl⟩

end Gauge

section Potential

open MeasureTheory

/-- The integral of a continuous function on a compact space for the sum of two image measures. -/
theorem integral_map_add_map {K₁ K₂ K : Type} [TopologicalSpace K₁] [TopologicalSpace K₂]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K₁] [MeasurableSpace K₂]
    [MeasurableSpace K] [BorelSpace K₁] [BorelSpace K₂] [BorelSpace K] {μ : Measure K₁}
    {ν : Measure K₂} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (j₁ : C(K₁, K)) (j₂ : C(K₂, K))
    (f : C(K, ℂ)) : ∫ z, f z ∂(μ.map j₁ + ν.map j₂) = ∫ x, f (j₁ x) ∂μ + ∫ x, f (j₂ x) ∂ν := by
  have hi (ρ : Measure K) [IsFiniteMeasure ρ] : Integrable f ρ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure (hi _) (hi _), integral_map j₁.continuous.aemeasurable
    f.continuous.aestronglyMeasurable, integral_map j₂.continuous.aemeasurable
    f.continuous.aestronglyMeasurable]

/-- The sigma model with the target `T` and the potential `V`, on the bordisms with a finite
measure: the action of a map `φ` from the spacetime to `T` is the integral of `V ∘ φ`. -/
def potentialTheory (m : ℕ) (T : Type) [TopologicalSpace T] (V : C(T, ℂ)) :
    ClassicalFieldTheory (SpacetimeClass.weighted m)
      SmallSmoothManifoldCat.grothendieckTopology where
  toFieldAssignment := sigmaModel (SpacetimeClass.weighted m) T
  action X Φ := ∫ x, V (fieldMap Φ x) ∂X.2.2.volume
  action_eq_of_hom X Φ Ψ f := by rw [fieldMap_eq_of_hom f]
  action_gluing {Y₀ Y₁ Y₂ X X' Z} g Φ := by
    have := X.isFiniteMeasure
    have := X'.isFiniteMeasure
    exact (congrArg (fun μ => ∫ z, V (fieldMap Φ z) ∂μ) g.2.2).trans
      (integral_map_add_map ⟨_, g.2.1.continuous_left⟩ ⟨_, g.2.1.continuous_right⟩
        (V.comp (fieldMap Φ)))

variable {m : ℕ} {T : Type} [TopologicalSpace T] (V : C(T, ℂ))

/-- Example. In the sigma model with a potential `V`, the action of a map `φ` from a spacetime to
the target is the integral of `V ∘ φ`. -/
theorem potentialTheory_action (X : (SpacetimeClass.weighted m).Spacetime)
    (φ : C((SpacetimeClass.weighted m).carrier X, T)) :
    (potentialTheory m T V).action X (fieldMap.symm φ) = ∫ x, V (φ x) ∂X.2.2.volume := by
  have h := fieldMap.apply_symm_apply φ
  change ∫ x, V (fieldMap (fieldMap.symm φ) x) ∂X.2.2.volume = _
  rw [h]

/-- Example. In the sigma model with a potential `V`, the action of a constant map with the value
`t` is the volume of the spacetime times `V t`. -/
theorem potentialTheory_action_const (X : (SpacetimeClass.weighted m).Spacetime) (t : T) :
    (potentialTheory m T V).action X (fieldMap.symm (ContinuousMap.const _ t)) =
      X.2.2.volume.real Set.univ * V t := by
  rw [potentialTheory_action]
  simp

end Potential

end

end BordismB.ClassicalFieldTheorySanity
