/-
The index of an orbit as the index of a loop of symmetric maps.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Covers
import Canon.Lemmas.EmbeddedContact.Index.OrbitIndex
import Canon.Lemmas.FloerApplications.Taubes.Frames.AdaptedTube
import Canon.Lemmas.FloerApplications.Taubes.Surface.LoopIndex

/-!
# The index of an orbit by its potential

The potential of the operator of an end, in a frame of area one, is a loop of symmetric maps whose
index is the Conley–Zehnder index of the orbit.

## Main result

* `FarFloer.Taubes.hasLoopIndex_asymptoticPotential`
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- **The index of an orbit** is that of the potential of the operator of its end. -/
theorem hasLoopIndex_asymptoticPotential [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {x : M} {T : ℝ}
    (hx : IsReebOrbit α (fun t => φ t x) T)
    (h1 : ∀ y ∈ range fun t => φ t x, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1) {k : ℕ}
    {i : ℤ} (hi : HasOrbitIndex α J ψ (range fun t => φ t x) k i) :
    HasLoopIndex (asymptoticPotential α J ψ φ x (k * T)) i := by
  obtain ⟨φ', hφ', hn'⟩ := id hn
  obtain rfl := Reeb.flow_unique hα hφ hφ'
  have hk : 0 < k * T := mul_pos (Nat.cast_pos.2 hi.1) hx.1
  have hψx := hi.2.1
  obtain ⟨φ', hφ', hi'⟩ := exists_hasOrbitIndex_range hα hn hJ hψ hx hψx
  obtain rfl := Reeb.flow_unique hα hφ hφ'
  obtain rfl := (hi' k hi.1).eq_of_eqOn hα hJ hi fun _ _ => rfl
  have h0 : φ 0 x = x := hφ.2.1 x
  have hxx : x ∈ range fun t => φ t x := ⟨0, h0⟩
  have hp : φ (k * T) x = x := by simpa [h0] using hx.2.2.1.nat_mul k 0
  obtain ⟨Ψ, K, hK, hd⟩ := exists_isTube_frame hα hJ hψ hψα hk hx.2.1 (hx.2.2.1.nat_mul k)
    fun t => h1 _ (mem_range_self t)
  have hS := hK.isTubeStructure.isSymmetricLoop
  obtain ⟨hΦ0, hΦ⟩ := hasDerivAt_framedFlow hα hJ hφ hψx hK hd
  rw [funext fun t => asymptoticPotential_eq hα hJ hφ hψx hK hd t]
  have hxt (t : ℝ) : φ t x ∈ range fun t => φ t x := mem_range_self t
  refine ⟨hS, (isNondegeneratePotential_iff_fixed hS hΦ0 hΦ).2 fun w hw => ?_, _, hΦ0, hΦ, ?_⟩
  · rw [mul_one] at hw
    have h2 := frameVector_framedFlow hα hJ hφ hψx hxx (t := k * T) (hp.symm ▸ hxx) w
    rw [hw, hp] at h2
    have h3 := hn' x (k * T) hk.ne' hp _ (apply_frameVector hα hJ hψx hxx w) h2.symm
    have h4 := frameCoord_frameVector hα hJ hψx hxx
    rw [← h4 w, h3, ← map_zero (frameVector J ψ x), h4]
  · rw [h0]
    exact conleyZehnderIndex_comp_mul (continuous_framedFlow hα hJ hφ hψx hxt
      hψ.continuous.continuousOn) (injective_framedFlow hα hJ hφ hψx hxt) hk

end FarFloer.Taubes
