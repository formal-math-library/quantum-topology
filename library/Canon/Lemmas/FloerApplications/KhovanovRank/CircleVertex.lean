/-
Lemmas only: the homology of a crossingless weighted grid after pinning the marked circle.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.CirclePin
import Canon.Lemmas.FloerApplications.KhovanovRank.PinnedHomology
import Canon.Lemmas.FloerApplications.KhovanovRank.Vertex

/-!
# A vertex with the marked circle pinned

Let a crossingless grid and a scalar over `K[X_s : s ∈ Option σ]` have as relations the preimage
of the deformed circles before pinning.  Setting the variable `none` to zero gives free homology
over the preimage of the deformed circles under `ψ`, on `M` generators with
`M * 2 ^ (|σ| - 1) = 2 ^ (n - 1)` (`FarFloer.KhovanovRank.exists_hasFreeHomology_pinned`).
-/

open MvPolynomial Grid

namespace FarFloer.KhovanovRank

variable {K : Type} [Field K] [CharP K 2] {σ C : Type} [Finite σ] [Finite C]
  (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial (Option C) K)

omit [CharP K 2] [Finite σ] [Finite C] in
/-- The variable of the marked circle makes the lift of a form with linear image survive. -/
theorem unpinnedMap_rename_add_X_none_ne_zero {u : MvPolynomial σ K}
    (hu : (ψ u).IsHomogeneous 1) : unpinnedMap ψ (rename some u + X none) ≠ 0 := by
  intro h
  rw [map_add, unpinnedMap_rename, unpinnedMap_X_none] at h
  have h₀ := congrArg (aeval fun a : Option (Option C) => a.elim (1 : K) fun _ => 0) h
  rw [map_add, map_zero, aeval_X, aeval_rename] at h₀
  rw [show ((fun a : Option (Option C) => a.elim (1 : K) fun _ => 0) ∘ some) =
      fun _ : Option C => 0 from funext fun _ => rfl] at h₀
  simp [aeval_zero', constantCoeff_eq, hu.coeff_eq_zero (d := 0) (by simp)] at h₀

variable (hψ : ∀ a, (ψ (X a)).IsHomogeneous 1) (hsurj : Function.Surjective ψ)

include hψ hsurj in
/-- **A crossingless grid pinned.** -/
theorem exists_hasFreeHomology_pinned {n : ℕ} (hn : 2 ≤ n) {d : Fin n × Fin n → ℕ}
    (hd : IsCrossingless d) (W : Fin n × Fin n → MvPolynomial (Option σ) K)
    (S : SignAssignment n) (hW : ∀ q, (W q).IsHomogeneous (d q))
    (hu : ∀ q, d q = 0 → IsUnit (W q))
    (hone : ∀ q, d q = 1 → unpinnedMap ψ (W q) ≠ 0)
    {L : MvPolynomial (Option σ) K} (hL : L.IsHomogeneous 1) (hsum : potential W + L * L = 0)
    (hLmem : L ∈ relationIdeal W) (hrel : relationIdeal W = unpinnedIdeal ψ) :
    ∃ (M : ℕ) (g : Fin M → Equiv.Perm (Fin n) → MvPolynomial σ K),
      M * 2 ^ (Nat.card σ - 1) = 2 ^ (n - 1) ∧
      HasFreeHomology (weightedMatrix S (pinMap K σ ∘ W) + pinMap K σ L • 1).vecMulLinear
        ((deformedIdeal K C).comap ψ) g := by
  have := Fintype.ofFinite σ
  obtain ⟨n, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, l, ell, Q, hkl, hell, hQ, hspan, hreg⟩ := exists_regular_unpinned ψ hψ hsurj
  obtain ⟨M, g, hM, hg⟩ := exists_hasFreeHomology_crossingless hell hQ hreg hd W S hW hu
    (fun q hq hmem => hone q hq
      (unpinnedMap_eq_zero_of_mem ψ hψ (hq ▸ hW q) (hspan ▸ hmem))) hL hsum
    (by
      rw [hspan, ← hrel, sup_eq_right, Ideal.span_le, Set.singleton_subset_iff]
      exact hLmem)
  have hsq : (weightedMatrix S W + L • 1) * (weightedMatrix S W + L • 1) = 0 := by
    have e : L • weightedMatrix S W + L • weightedMatrix S W = 0 := by
      rw [← add_smul, CharTwo.add_self_eq_zero, zero_smul]
    have e' : (weightedMatrix S W + L • 1) * (weightedMatrix S W + L • 1) =
        (potential W + L * L) •
            (1 : Matrix (Equiv.Perm (Fin (n + 1))) (Equiv.Perm (Fin (n + 1))) _) +
          (L • weightedMatrix S W + L • weightedMatrix S W) := by
      rw [add_mul, mul_add, mul_add, weightedMatrix_mul_self S hn]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_smul,
        add_smul]
      abel
    rw [e', hsum, e, zero_smul, add_zero]
  have h := hg.map (pinMap K σ).toRingHom hsq (fun q => ⟨rename some q, pinMap_rename q⟩)
    (fun r => pinMap_eq_zero_iff) (fun r hr => (mul_eq_zero.1 hr).resolve_left (X_ne_zero none))
    (fun r hr => hspan ▸ mem_unpinnedIdeal_of_X_none_mul_mem ψ (hspan ▸ hr))
  refine ⟨M, fun i => pinMap K σ ∘ g i, ?_, ?_⟩
  · rw [show Nat.card σ - 1 = k + l by omega, Nat.add_sub_cancel]
    exact hM
  · rw [hspan, show (unpinnedIdeal ψ).map (pinMap K σ).toRingHom = (deformedIdeal K C).comap ψ from
      map_pinMap_unpinnedIdeal ψ] at h
    rwa [Matrix.map_add _ (map_add (pinMap K σ).toRingHom),
      Matrix.map_smul' _ _ _ (map_mul (pinMap K σ).toRingHom),
      Matrix.map_one _ (map_zero (pinMap K σ).toRingHom) (map_one (pinMap K σ).toRingHom),
      weightedMatrix_map] at h

end FarFloer.KhovanovRank
