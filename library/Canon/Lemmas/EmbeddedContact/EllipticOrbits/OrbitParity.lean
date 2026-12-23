/-
The Conley–Zehnder indices of the covers of an elliptic orbit are odd.
-/
import Canon.Lemmas.EmbeddedContact.Ends.RotationNumber
import Canon.Lemmas.EmbeddedContact.Index.NormalisedSection
import Canon.Lemmas.EmbeddedContact.Index.OrbitIndex
import Canon.Lemmas.FloerApplications.Taubes.Orientation.Exists
import Canon.Lemmas.Manifold3.ConleyZehnder.Arcs

/-!
# The indices of elliptic orbits

The linearised return map of a closed orbit that is not hyperbolic has no real eigenvectors.  So no
vector makes full turns under the linearised flow along a cover of the orbit, and the index of each
cover is odd.

## Main result

* `EmbeddedContact.HasOrbitIndex.odd`
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- **The covers of an elliptic orbit** have odd indices. -/
theorem HasOrbitIndex.odd [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {C : Set M} (hh : ¬ IsHyperbolicOrbit α C) {k : ℕ} {n : ℤ}
    (h : HasOrbitIndex α J ψ C k n) : Odd n := by
  obtain ⟨hk, hf, -, -, -, -, γ₀, T₀, -, hγ₀, hC₀, -⟩ := id h
  have hC : C ∈ reebOrbits α := ⟨γ₀, T₀, hγ₀, hC₀⟩
  -- a section of area one on the orbit
  obtain ⟨ψ', hψ', hψα', h0, h1, hT⟩ := exists_normalised_section hα hJ hψ hψα
    (isCompact_of_mem_reebOrbits hα hC) fun y hy => (hf y hy).2
  obtain ⟨n', h'⟩ := exists_hasOrbitIndex hα hn hJ hψ' hC
    (fun y hy => ⟨hψα' y, fun h => (hf y hy).2 ((h0 y).1 h)⟩) hk
  obtain rfl : n' = n := by simpa using h.eq_sub hα hJ h' (hT C hC hf)
  obtain ⟨-, -, -, -, -, φ, γ, T, hφ, hγ, rfl, hnd, rfl⟩ := h'
  have h2 (t : ℝ) : φ t (γ 0) = γ t := (flow_trajectory hα hφ hγ.2.1 t 0).trans (by rw [add_zero])
  have h3 (t : ℝ) := h1 (φ t (γ 0)) ⟨t, (h2 t).symm⟩
  have h4 : φ T (γ 0) = γ 0 := (h2 T).trans hγ.2.2.1.eq
  obtain ⟨hc, hid, hadd, hdet, -, -⟩ := framedFlow_spec hα hn hJ hφ hψ' hψα' h3 hγ.1 h4
  have hkT : 0 < k * T := mul_pos (Nat.cast_pos.2 hk) hγ.1
  have hkγ : φ (k * T) (γ 0) = γ 0 := (h2 _).trans (hγ.2.2.1.nat_mul k).eq
  obtain ⟨-, -, hadd', -, -, -⟩ := framedFlow_spec hα hn hJ hφ hψ' hψα' h3 hkT hkγ
  have hnd' := (framedFlow_spec hα hn hJ hφ hψ' hψα' h3 (add_pos hkT hkT)
    (by rw [flow_add hα hφ, hkγ, hkγ])).2.2.2.2.1
  set F := framedFlow α J ψ' φ (γ 0)
  by_contra hodd
  obtain ⟨j, hj⟩ := Int.not_odd_iff_even.1 hodd
  obtain ⟨v, hv, hvj⟩ := (IsNondegenerateArc.conleyZehnderIndex_eq_two_mul_iff
    ⟨hc.continuous.continuousOn, fun t _ => hdet t, hid, hnd⟩ hkT.le).1 (hj.trans (two_mul j).symm)
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by simp [hv])
  obtain ⟨l, -, hl⟩ := exists_apply_eq_smul hid hc.continuous hkT.le
    (fun t h => hv0 (injective_of_det_eq_one (hdet t) (h.trans (map_zero _).symm))) hvj
  have h5 : F (k * T) (F T v) = l • F T v := by
    rw [← ContinuousLinearMap.comp_apply, ← hadd, add_comm, hadd', ContinuousLinearMap.comp_apply,
      hl, map_smul]
  have hl1 : l ^ 2 ≠ 1 := fun h => hv0 <| hnd' v <| by
    rw [hadd', ContinuousLinearMap.comp_apply, hl, map_smul, hl, smul_smul, ← sq, h, one_smul]
  -- the eigenspace is a line
  have h6 := cross_map (F (k * T) : ℂ →ₗ[ℝ] ℂ) v (F T v)
  rw [show LinearMap.det (F (k * T) : ℂ →ₗ[ℝ] ℂ) = 1 from hdet _, one_mul,
    ContinuousLinearMap.coe_coe, hl, h5] at h6
  have h7 : cross v (F T v) = 0 := by
    have h8 : (l ^ 2 - 1) * cross v (F T v) = 0 := by
      simp only [cross_eq, smul_re, smul_im, smul_eq_mul] at h6 ⊢
      linear_combination h6
    exact (mul_eq_zero.1 h8).resolve_left (sub_ne_zero.2 hl1)
  refine hv0 (eq_zero_of_framedFlow_eq_smul hα hn hJ hφ hψ' hψα' hγ h1 hh (r := (F T v / v).re) ?_)
  have h8 : (F T v / v).im = 0 := by
    rw [cross_eq] at h7
    rw [div_im, ← sub_div, div_eq_zero_iff]
    exact .inl (by linarith)
  rw [real_smul, show ((F T v / v).re : ℂ) = F T v / v from Complex.ext rfl h8.symm,
    div_mul_cancel₀ _ hv0]

end EmbeddedContact
