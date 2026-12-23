/-
Coordinates near closed Reeb orbits in which the contact planes on the orbit are complex.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TubeExistence
import Canon.Lemmas.Manifold3.ReebFlow

/-!
# Unitary coordinates near closed Reeb orbits

Near a closed Reeb orbit there are coordinates `(t, z)` in which the contact form is
`(1 - H) dt + (x dy - y dx) / 2` and a given complex structure on the contact planes is on the orbit
the multiplication of `z` with `i`.

## Main results

* `EmbeddedContact.Flat.exists_isContactTube_unitary`: the coordinates.
-/

open Complex Manifold3
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- **Unitary coordinates near a closed orbit.** -/
theorem exists_isContactTube_unitary [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T) :
    ∃ ρ Ψ H, IsContactTube α T ρ Ψ H ∧ (∀ t, Ψ (t, 0) = γ t) ∧ ∀ (t : ℝ) (v : ℂ),
      J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, v)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * v) := by
  obtain ⟨φ, hφ⟩ := Reeb.exists_isReebFlow hα
  obtain ⟨ρ, Ψ, H, h, h0, U, hU, hp, hd, hJU⟩ := exists_isContactTube_complex hα hJ hφ hγ
  obtain ⟨ρ', h'⟩ := h.exists_comp hγ.1 hU hp hd
  have h1 (t : ℝ) (v : ℂ) : Ends.modelDeriv (fun p => Ψ (p.1, U p.1 p.2)) (t, 0) (0, v) =
      Ends.modelDeriv Ψ (t, 0) (0, U t v) := by
    obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_linearChange hU (t, 0)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, U t 0) :=
      (h.contMDiffOn.contMDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (by simpa using h.radius_pos))).mdifferentiableAt (by simp)
    rw [modelDeriv_comp (h := fun p : ℝ × ℂ => (p.1, U p.1 p.2)) h2 hL, hL', map_zero]
    simp
  refine ⟨ρ', _, _, h', fun t => by rw [map_zero, h0], fun t v => ?_⟩
  refine (congrArg _ (h1 t v)).trans (Eq.trans ?_ (h1 t _).symm)
  let J' (x : M) : Reeb.E3 →L[ℝ] Reeb.E3 := J x
  exact (congrArg (fun z => J' (Ψ (t, z)) _) (map_zero (U t))).trans (hJU t v)

end EmbeddedContact.Flat
