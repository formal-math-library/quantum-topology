/-
The winding of an end and the index of the orbit.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.EndWinding
import Canon.Lemmas.EmbeddedContact.Adjunction.FramedTube
import Canon.Lemmas.EmbeddedContact.Ends.OrbitIndex
import Canon.Lemmas.EmbeddedContact.Ends.ReversedIndex

/-!
# The winding of an end and the index of the orbit

A positive end of a holomorphic curve winds round the orbit at most half as often as the
Conley–Zehnder index of the orbit says, and a negative end winds back at least half as often.

## Main result

* `EmbeddedContact.HasEndWinding.two_mul_le`
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {u : Parametrisation M}
  {p : u.Domain} {σ : ℤˣ} {a : ℕ}

/-- **The winding of an end** is bounded by half the index of the orbit. -/
theorem HasEndWinding.two_mul_le [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hu : u.IsCurve α J) {C : Set M}
    (he : u.IsEnd α p σ C a) {w n : ℤ} (hw : HasEndWinding α J ψ u p w)
    (hi : HasOrbitIndex α J ψ C a n) : 2 * w ≤ σ * n := by
  obtain ⟨γ, T, hγ, rfl, hcz⟩ := Ends.exists_conleyZehnderIndex_eq hα hi
  have ha := he.1
  obtain ⟨Ψ, K, hΨ⟩ := exists_isFramedTube hα hJ hψ hψα hγ fun t =>
    (hi.2.1 _ (mem_range_self t)).2
  obtain ⟨h, hh⟩ := hu.exists_isGraphEnd hα hn hJ hΨ he
  obtain ⟨hK, e, μ, k, hμ, he0, heμ, hk, hk', -⟩ := hh.exists_eigenvector hα hn hJ hψ hψα hΨ
    (hh.not_eventuallyEq_zero hα hn hJ hψ hψα hΨ hw)
  obtain rfl : w = k := neg_inj.1 (hw.unique hk')
  obtain ⟨Φ, hΦ0, hΦ, hΦn⟩ := hcz _ _ (hΨ.isTube.cover ha) (hΨ.exists_smul_cover a)
  have hK₀ := hΨ.isTube.isTubeStructure
  have hS := (Ends.isTubeStructure_pulledBack hK₀
    (Nat.cast_ne_zero.2 ha.ne' : (a : ℤ) ≠ 0)).isSymmetricLoop
  have h1 := hk.two_mul_le hK.isSymmetricLoop (Φ := fun t => Φ ((σ : ℤ) * t)) (by simp [hΦ0])
    (fun t => by
      refine ((hΦ ((σ : ℤ) * t)).scomp t ((hasDerivAt_id t).const_mul ((σ : ℤ) : ℝ))).congr_deriv ?_
      rw [Ends.normalTerm_pulledBack hK₀, Ends.normalTerm_pulledBack
        (Ends.isTubeStructure_pulledBack hK₀ σ.ne_zero), Ends.normalTerm_pulledBack hK₀]
      ext
      simp
      ring_nf) he0 heμ hμ
  obtain rfl | rfl := Int.units_eq_one_or σ
  · simpa [hΦn] using h1
  · have h2 := Ends.conleyZehnderIndex_neg hS hΦ0 hΦ 1
    rw [Nat.cast_one, hΦn] at h2
    simpa [h2] using h1

end EmbeddedContact
