/-
Motions of a contact manifold move closed orbits off themselves.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Lemmas.Manifold3.ReebField
import Canon.Lemmas.Manifold3.ReebVector

/-!
# Pushing closed orbits

A motion of a contact three-manifold that starts at the identity, with an initial velocity which on
a closed orbit lies in the contact planes and has no zeros, moves this orbit for a short time off
itself and off every other closed orbit.

## Main definitions

* `EmbeddedContact.IsMotion P ψ`: the maps `P t` start at the identity with the velocity `ψ`.

## Main results

* `EmbeddedContact.eq_of_mem_reebOrbits`: closed orbits with a common point are equal.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {P : ℝ → M → M}

/-- The smooth family of maps `P t` of `M` starts at the identity with the initial velocity `ψ`. -/
structure IsMotion (P : ℝ → M → M) (ψ : (x : M) → TangentSpace (𝓡 3) x) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun r : ℝ × M => P r.1 r.2
  map_zero (x : M) : P 0 x = x
  hasMFDerivAt (x : M) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x))

/-- Closed orbits with a common point are equal. -/
theorem eq_of_mem_reebOrbits [T2Space M] (hα : IsContactForm o α) {C C' : Set M}
    (hC : C ∈ reebOrbits α) (hC' : C' ∈ reebOrbits α) {x : M} (hx : x ∈ C) (hx' : x ∈ C') :
    C = C' := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  obtain ⟨γ', T', hγ', rfl⟩ := hC'
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, hb⟩ := hx'
  have h : γ' = γ ∘ (· + (a - b)) := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := b)
    ((Reeb.contMDiff_reebField hα).of_le (by simp)) (Reeb.isMIntegralCurve_field hα hγ'.2.1)
    ((Reeb.isMIntegralCurve_field hα hγ.2.1).comp_add (a - b)) (by simp [hb])
  rw [h]
  exact ((Equiv.addRight (a - b)).surjective.range_comp γ).symm

/-- A closed orbit passes a point once in a period. -/
theorem eq_of_isReebOrbit {γ : ℝ → M} {T a b : ℝ} (hγ : IsReebOrbit α γ T) (h : γ a = γ b)
    (hab : |a - b| < T) : a = b := by
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico hγ.1 a 0
  obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico hγ.1 b 0
  rw [zero_add] at hn hm
  have h1 := hγ.2.2.2 hn hm (by rw [hγ.2.2.1.sub_zsmul_eq, hγ.2.2.1.sub_zsmul_eq, h])
  have h2 : a - b = (n - m : ℤ) * T := by
    push_cast
    simp only [zsmul_eq_mul] at h1
    linarith
  rw [h2, abs_mul, abs_of_pos hγ.1] at hab
  have h3 : |((n - m : ℤ) : ℝ)| < 1 := by
    by_contra h
    exact hab.not_ge (le_mul_of_one_le_left hγ.1.le (not_lt.1 h))
  have h4 : n - m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h4, Int.cast_zero, zero_mul] at h2
  exact sub_eq_zero.1 h2

end EmbeddedContact
