/-
The Conley–Zehnder indices of the covers of a closed orbit and its rotation number.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.FramedTube
import Canon.Lemmas.EmbeddedContact.Adjunction.GraphEnd
import Canon.Lemmas.EmbeddedContact.Ends.FlowParameters
import Canon.Lemmas.EmbeddedContact.Ends.OrbitIndex
import Canon.Lemmas.EmbeddedContact.Ends.RotationNumber
import Canon.Lemmas.EmbeddedContact.Index.OrbitIndex

/-!
# The rotation number of a closed orbit

The Conley–Zehnder indices of all covers of a nondegenerate closed orbit are determined by one real
number, the mean number of turns of the linearised flow.

## Main result

* `EmbeddedContact.exists_hasOrbitIndex_eq_floor_add_ceil`
-/

open Complex Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- **The indices of the covers** of a closed orbit are given by its rotation number. -/
theorem exists_hasOrbitIndex_eq_floor_add_ceil [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {C : Set M} (hC : C ∈ reebOrbits α)
    (hψC : IsFrameOn α ψ C) :
    ∃ θ : ℝ, ∀ (k : ℕ) (n : ℤ), HasOrbitIndex α J ψ C k n → n = ⌊k * θ⌋ + ⌈k * θ⌉ := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  have hψ0 (t : ℝ) := hψC _ (mem_range_self (f := γ) t)
  obtain ⟨Ψ, K, hΨ⟩ := exists_isFramedTube hα hJ hψ hψα hγ fun t => (hψ0 t).2
  obtain ⟨Φ, h0, hΦ, hΦn⟩ := hΨ.exists_flow hα hn 1
  have hK := Ends.isTubeStructure_pulledBack hΨ.isTube.isTubeStructure (1 : ℤˣ).ne_zero
  obtain ⟨θ, hθ⟩ := Ends.exists_conleyZehnderIndex_eq_floor_add_ceil hK.isSymmetricLoop h0 hΦ hΦn
  obtain ⟨φ, hφ, hi⟩ := exists_hasOrbitIndex_range hα hn hJ hψ hγ hψC
  refine ⟨θ, fun k n h => ?_⟩
  have hk := h.1
  rw [(hi k hk).eq_of_eqOn hα hJ h (eqOn_refl ψ _), ← hθ k hk]
  obtain ⟨Φ', h0', hΦ', h1⟩ := (hΨ.isTube.cover hk).exists_conleyZehnderIndex_eq (ψ := ψ) hα hφ
    (mul_pos (Nat.cast_pos.2 hk) hγ.1) hγ.2.1 (fun t => (hJ.2.2.2 _ _ (hψ0 t).1).2 (hψ0 t).2)
    (hΨ.exists_smul_cover k)
  have h2 : Ends.pulledBack k (Ends.pulledBack (1 : ℤˣ) K) = Ends.pulledBack k K := by
    rw [Ends.pulledBack_pulledBack, Units.val_one, one_mul]
  have h3 := Ends.hasDerivAt_flow_pulledBack hK hΦ k
  rw [h2] at h3
  rw [← h1, Ends.linearFlow_unique (hΨ.isTube.cover hk).isTubeStructure.isSymmetricLoop
    (by simp [h0, h0']) hΦ' h3]
  exact Ends.conleyZehnderIndex_comp_mul (continuous_iff_continuousAt.2 fun t =>
    (hΦ t).continuousAt) (Ends.injective_flow hK.isSymmetricLoop h0 hΦ) (Nat.cast_pos.2 hk)

end EmbeddedContact
