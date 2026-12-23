/-
Diffeomorphisms of bordisms of directed lines, in terms of their end points.
-/
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Points
import Canon.Lemmas.Manifold.CornerInverse

/-!
# Equality of dependent pairs
-/

open Set Function Topology Manifold Module Bordism Checks
open scoped ContDiff HnManifold Bundle

noncomputable section

namespace ComplementaryLemmas.LineBordism

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ}

variable {ι κ ι' κ' : Type} {Y₀ : ι → HnObject.{0} ρ} {Y₁ : κ → HnObject.{0} ρ}
  {Y₀' : ι' → HnObject.{0} ρ} {Y₁' : κ' → HnObject.{0} ρ}

/-- Points of principal bundles around the same object are equal when they lie over the same
point. -/
theorem sigma_bundle_ext {Y Y' : HnObject.{0} ρ} {p : Y.germ.hnStructure.bundle.E}
    {p' : Y'.germ.hnStructure.bundle.E}
    (h : (⟨Y, Y.germ.hnStructure.bundle.proj p⟩ : Σ Y : HnObject.{0} ρ, Y.germ.carrier) =
      ⟨Y', Y'.germ.hnStructure.bundle.proj p'⟩) :
    (⟨Y, p⟩ : Σ Y : HnObject.{0} ρ, Y.germ.hnStructure.bundle.E) = ⟨Y', p'⟩ := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  subst h1
  rw [(bijective_proj Y.germ).injective (eq_of_heq h2)]

omit [Subsingleton G] in
/-- Points of the same object are equal when they are equal as points of objects. -/
theorem eq_of_sigma_eq {Y : HnObject.{0} ρ} {y y' : Y.time ⁻¹' {0}}
    (h : (⟨Y, y.1⟩ : Σ Y : HnObject.{0} ρ, Y.germ.carrier) = ⟨Y, y'.1⟩) : y = y' :=
  Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)

end ComplementaryLemmas.LineBordism
