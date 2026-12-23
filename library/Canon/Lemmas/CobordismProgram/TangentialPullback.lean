/-
The bundle of a tangential structure as a pullback of the tautological bundle.
-/
import Canon.CobordismProgram.TangentialStructure
import Mathlib.Topology.VectorBundle.Constructions

/-!
# The bundle of a tangential structure as a pullback

The tautological bundle `γ_d` over `BO(d)` is the bundle of the identity map of `BO(d)`.  The bundle
of a tangential structure `θ : X → BO(d)` is its pullback along `θ`, as Mathlib defines it.

## Main results

* `CobordismProgram.TangentialFibre.exists_homeomorph_pullback`: the bundle of `θ` is `θ^*γ_d`.
* `CobordismProgram.TangentialFibre.atlas_fiberBundle`: its charts are those of `γ_d`, pulled back.
-/

open Bundle Topology

noncomputable section

namespace CobordismProgram.TangentialFibre

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- **The bundle of a tangential structure is `θ^*γ_d`.**  Its total space is that of Mathlib's
pullback along `θ` of the tautological bundle, by a homeomorphism over `X` that is linear on the
fibres and keeps the vectors of `ℝ^∞`. -/
theorem exists_homeomorph_pullback :
    ∃ h : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) ≃ₜ
        TotalSpace (EuclideanSpace ℝ (Fin d))
          (θ *ᵖ (TangentialFibre (.id (TopCat.infiniteGrassmannian d)))),
      ∀ x, ∃ L : TangentialFibre θ x ≃ₗ[ℝ]
          TangentialFibre (.id (TopCat.infiniteGrassmannian d)) (θ x),
        ∀ v, h ⟨x, v⟩ = ⟨x, L v⟩ ∧ vec (L v) = vec v := by
  let e : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) ≃
      TotalSpace (EuclideanSpace ℝ (Fin d))
        (θ *ᵖ (TangentialFibre (.id (TopCat.infiniteGrassmannian d)))) :=
    ⟨fun p => ⟨p.1, p.2⟩, fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  have h1 : IsInducing fun p : TotalSpace (EuclideanSpace ℝ (Fin d))
      (θ *ᵖ (TangentialFibre (.id (TopCat.infiniteGrassmannian d)))) =>
        (p.proj, incl (Pullback.lift θ p)) :=
    (IsInducing.id.prodMap (.induced incl)).comp (inducing_pullbackTotalSpaceEmbedding _ _ _)
  have h2 : IsEmbedding fun q : X × (ℕ → ℝ) => (q.1, θ q.1, q.2) :=
    .of_leftInverse (f := fun q : X × _ × (ℕ → ℝ) => (q.1, q.2.2)) (fun _ => rfl) (by fun_prop)
      (by fun_prop)
  exact ⟨e.toHomeomorphOfIsInducing (h1.of_comp_iff.1 (h2.isInducing.comp (.induced incl))),
    fun x => ⟨.refl ℝ _, fun v => ⟨rfl, rfl⟩⟩⟩

/-- **The charts of `θ^*γ_d`** are the charts of the tautological bundle `γ_d`, pulled back along
`θ`: a chart lies over the points whose planes lie in the domain of the chart of `γ_d`, and a vector
has the same coordinates in both. -/
theorem atlas_fiberBundle :
    (∀ e ∈ (fiberBundle (.id (TopCat.infiniteGrassmannian d))).trivializationAtlas',
      ∃ e' ∈ (fiberBundle θ).trivializationAtlas', e'.baseSet = θ ⁻¹' e.baseSet ∧
        ∀ x (v : TangentialFibre θ x), e' ⟨x, v⟩ = (x, (e ⟨θ x, v⟩).2)) ∧
    ∀ e' ∈ (fiberBundle θ).trivializationAtlas',
      ∃ e ∈ (fiberBundle (.id (TopCat.infiniteGrassmannian d))).trivializationAtlas',
        e'.baseSet = θ ⁻¹' e.baseSet ∧
          ∀ x (v : TangentialFibre θ x), e' ⟨x, v⟩ = (x, (e ⟨θ x, v⟩).2) := by
  constructor
  · rintro _ ⟨q, b, rfl⟩
    exact ⟨_, ⟨q, b, rfl⟩, rfl, fun _ _ => rfl⟩
  · rintro _ ⟨q, b, rfl⟩
    exact ⟨_, ⟨q, b, rfl⟩, rfl, fun _ _ => rfl⟩

end CobordismProgram.TangentialFibre

end
