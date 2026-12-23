/-
Proof of the agreement of the curvature weights and the Atiyah class weights.
-/
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.Coordinates
import Canon.Lemmas.RozanskyWitten.Existence
import Canon.Lemmas.RozanskyWitten.Ihx
import Canon.FurtherTheorems.HyperkahlerWeights.Statements

/-!
# The weights of a hyper-Kähler manifold are Atiyah class weights

* `FurtherTheorems.HyperkahlerWeights.curvatureWeights_eq_atiyahWeights_proved`: the theorem.
-/

open Bundle Manifold RozanskyWitten
open scoped Manifold ContDiff DirectSum

namespace FurtherTheorems.HyperkahlerWeights

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, Coord m) ∞ (Coord m) fun x : X =>
    TangentSpace 𝓘(ℝ, Coord m) x}
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {R : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}

/-- The form of the curvature is determined by the metric and the two-form. -/
theorem IsCurvatureForm.eq {R' : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ]
    CovariantTensor (Coord m) 3} (h : IsCurvatureForm g σ R) (h' : IsCurvatureForm g σ R') :
    R = R' := by
  funext x
  refine ContinuousAlternatingMap.ext (M := Coord m) fun u => ?_
  have hu : u = fun _ => u 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hu]
  exact ContinuousMultilinearMap.ext fun a => (h.2 x (u 0) a).trans (h'.2 x (u 0) a).symm

/-- The form of a diagram has the same class for the curvature and for every representative. -/
theorem exists_class_weightForm_forall [T2Space X] [CompactSpace X]
    (hσ : IsNondegenerateHolomorphicTwoForm σ) (hR : IsThetaRepresentative σ R) {k : ℕ}
    (D : Jacobi.Diagram (Fin (2 * k)) Empty) :
    ∃ a, ∀ c : Choices D, ∀ Φ, IsThetaRepresentative σ Φ →
      DolbeaultCohomology.IsClassOf (weightForm σ Φ D c) a := by
  obtain ⟨c⟩ := nonempty_choices D
  obtain ⟨a, ha⟩ := exists_class_weightForm hσ hR c
  refine ⟨a, fun c' Φ hΦ => ?_⟩
  obtain ⟨b, hb⟩ := exists_class_weightForm hσ hΦ c'
  rwa [class_weightForm_unique hσ (isIsomorphicTo_refl D) hR hΦ c c' ha hb]

/-- The weights made of the curvature of a hyper-Kähler metric are those of the Atiyah class.

Route: Kapranov's proof of the second half of his Theorem 5.4.  Multiplication by `i` is parallel,
so the Levi-Civita connection is a connection of type `(1, 0)` whose curvature represents the Atiyah
class (`FurtherTheorems.HyperkahlerWeights.IsHyperkahler.isThetaRepresentative`); the two-form is
parallel, so it is holomorphic and the lowered curvature is totally symmetric
(`FurtherTheorems.HyperkahlerWeights.IsHyperkahler.thetaForm_comp_perm`).  The classes of the forms of
diagrams do not depend on the representative (`RozanskyWitten.class_weightForm_unique`). -/
theorem curvatureWeights_eq_atiyahWeights_proved (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℂ (Fin (2 * n))) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) ω X]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin (2 * n))) ∞
      (EuclideanSpace ℂ (Fin (2 * n)))
      fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin (2 * n))) x)
    (J : X → EuclideanSpace ℂ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℂ (Fin (2 * n)))
    (σ : (x : X) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) x [⋀^Fin 2]→L[ℂ] ℂ)
    (h : IsHyperkahler g J σ) :
    IsHolomorphicSymplecticForm σ ∧
    (∃ R, IsCurvatureForm g σ R ∧ IsThetaRepresentative σ R ∧
      (∀ x u a, ∀ p : Equiv.Perm (Fin 3), R x u (a ∘ p) = R x u a) ∧
      ∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty), Nonempty (Choices D) ∧
        ∃ a, ∀ c : Choices D, DolbeaultCohomology.IsClassOf (weightForm σ R D c) a ∧
          ∀ Φ, IsThetaRepresentative σ Φ → DolbeaultCohomology.IsClassOf (weightForm σ Φ D c) a) ∧
    (∃! W, IsWeightSystem σ W) ∧ ∀ W, IsWeightSystem σ W ↔ IsCurvatureWeightSystem g σ W := by
  have hσ := h.isHolomorphicSymplecticForm
  have hR := h.isThetaRepresentative
  have hc : ∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty), ∃ a, ∀ c : Choices D, ∀ Φ,
      IsThetaRepresentative σ Φ → DolbeaultCohomology.IsClassOf (weightForm σ Φ D c) a :=
    fun k D => exists_class_weightForm_forall hσ.1 hR D
  refine ⟨hσ, ⟨_, h.isCurvatureForm, hR, h.thetaForm_comp_perm,
    fun k D => ⟨nonempty_choices D, ?_⟩⟩, ?_, fun W => ⟨fun hW k D => ?_, fun hW k D Φ c hΦ => ?_⟩⟩
  · obtain ⟨a, ha⟩ := hc k D
    exact ⟨a, fun c => ⟨ha c _ hR, ha c⟩⟩
  · obtain ⟨W, hW⟩ := exists_isWeightSystem_of_ihx hσ.1 fun Γ hΓ hs {k} D {v w} hvw h c c' c'' =>
      orderedField_ihx hσ.1 hΓ hs D hvw h c c' c''
    refine ⟨W, hW, fun W' hW' => Jacobi.Space.hom_ext fun n D => ?_⟩
    obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 (even_vertices D)
    obtain ⟨c⟩ := nonempty_choices D
    obtain ⟨a, ha, hWa⟩ := hW k D _ c hR
    obtain ⟨b, hb, hWb⟩ := hW' k D _ c hR
    rw [hWa, hWb, class_weightForm_unique hσ.1 (isIsomorphicTo_refl D) hR hR c c hb ha]
  · obtain ⟨c⟩ := nonempty_choices D
    obtain ⟨a, ha, hWa⟩ := hW k D _ c hR
    exact ⟨_, a, ⟨_, h.isCurvatureForm, c, rfl⟩, ha, hWa⟩
  · obtain ⟨_, a, ⟨R, hg, c', rfl⟩, ha, hWa⟩ := hW k D
    obtain rfl := hg.eq h.isCurvatureForm
    obtain ⟨b, hb⟩ := hc k D
    rw [class_weightForm_unique hσ.1 (isIsomorphicTo_refl D) hR hR c' c' ha (hb c' _ hR)] at hWa
    exact ⟨b, hb c Φ hΦ, hWa⟩

end FurtherTheorems.HyperkahlerWeights
