/-
The Fredholm index of a holomorphic curve in a symplectisation is unique.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Index.FrameChange
import Canon.Lemmas.EmbeddedContact.Index.OrbitIndex
import Canon.Lemmas.EmbeddedContact.Index.Turns
import Canon.Lemmas.FloerApplications.Taubes.Surface.FieldTurns

/-!
# The index of a curve

The Fredholm index of a holomorphic curve is a combination of its relative Chern number, of the
turns of a vector field on the surface and of the indices of the orbits at its ends.  It does not
depend on the frame of the contact planes and on the vector field.

## Main result

* `EmbeddedContact.HasCurveIndex.unique`
-/

universe u

open Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

/-- **The index of a curve is unique.** -/
theorem HasCurveIndex.unique [T2Space M] (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hu : u.IsCurve α J) {n n' : ℤ} (h : HasCurveIndex α J u n) (h' : HasCurveIndex α J u n') :
    n = n' := by
  classical
  have : CompactSpace u.Domain := hu.1
  have : T2Space u.Domain := hu.2.1
  have : IsManifold 𝓘(ℂ) ω u.Domain := hu.2.2.2.1
  obtain ⟨ψ, σ, C, a, l, i, X, c, hψ, -, hC, hX, hc, rfl⟩ := h
  obtain ⟨ψ', σ', C', a', l', i', X', c', hψ', -, hC', hX', hc', rfl⟩ := h'
  have he (p) (hp : p ∈ u.punctures) := (hC p hp).1.unique (hC' p hp).1
  have hX'' : FarFloer.Taubes.IsSurfaceField u σ l' X' :=
    ⟨hX'.contDiffOn, hX'.ne_zero, fun p hp => (he p hp).1 ▸ hX'.eventually_eq p hp⟩
  have hl := hX.sum_eq hX''
  have hd (p : u.Domain) : ∃ d, p ∈ u.punctures → HasTurns α J ψ ψ' (C p) d := by
    by_cases hp : p ∈ u.punctures
    · obtain ⟨-, γ, T, -, hγ, hγC, -⟩ := (hC p hp).1
      obtain ⟨d, hd⟩ := exists_hasTurns hα hJ ⟨γ, T, hγ, hγC⟩ (hC p hp).2.2.1
        ((he p hp).2.1 ▸ (hC' p hp).2.2.1) hψ.continuous.continuousOn hψ'.continuous.continuousOn
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose d hd using hd
  have hi (p) (hp : p ∈ u.punctures) : i' p = i p - 2 * a p * d p := by
    have h1 := (hC' p hp).2
    rw [← (he p hp).2.1, ← (he p hp).2.2] at h1
    exact (hC p hp).2.eq_sub hα hJ h1 (hd p hp)
  have h1 : ∑ p ∈ u.punctures, (σ' p : ℤ) * (l' p + i' p) =
      ∑ p ∈ u.punctures, ((σ p : ℤ) * l' p + σ p * i p - 2 * (σ p * (a p * d p))) :=
    Finset.sum_congr rfl fun p hp => by rw [← (he p hp).1, hi p hp]; ring
  rw [hc.eq_add_sum hα hJ hc' (fun p hp => (hC p hp).1) hd, h1]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

end EmbeddedContact
