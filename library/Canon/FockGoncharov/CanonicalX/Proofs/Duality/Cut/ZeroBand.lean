import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Nonneg

/-!
# The threshold of a band of value zero

On a top face where a band has no positive value, maximise a weight with equal entries on the two
edges of the band plus a negative multiple of the tie of the band, the first edge minus the
second, over the exponents of value zero. The maximisers have no positive entry at the first edge:
a multiple of the class turns the weight into one whose shear vanishes on the band, with the same
maximisers of value zero, and there the entries are symmetric about zero.

## Main results

* `IsBand.apply_fst_nonpos_of_tie`: the threshold.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E] [Fintype E] {Γ : TrivalentRibbonGraph E}

/-- A vector with equal entries on the band, doubled, and a multiple of the class have zero shear
on the band. -/
theorem IsBand.shear_two_smul_sub {z₀ z₁ : E} (hb : IsBand Γ z₀ z₁) {T : E → ℤ}
    (hT : T z₀ = T z₁) :
    shear Γ ((2 : ℤ) • T - shear Γ T z₁ • bandClass z₀ z₁) z₀ = 0 ∧
      shear Γ ((2 : ℤ) • T - shear Γ T z₁ • bandClass z₀ z₁) z₁ = 0 := by
  have h1 := hb.shear_bandClass
  have h0 : shear Γ (bandClass z₀ z₁) z₀ = -2 := by
    rw [(hb.shear_eq _).2, pairing_beforeEnds]
    simp [bandClass, hb.ne.symm, hb.leg_ne]
  obtain ⟨s1, s0⟩ := hb.shear_eq T
  simp only [shear_sub, shear_smul, Pi.sub_apply, Pi.smul_apply, h0, h1, smul_eq_mul]
  constructor <;> omega

namespace IsBand

variable {f : FractionRing (MvPolynomial E ℤ)} (hf : f ∈ goodLaurent (aAtlas Γ))
  {v : E → ℤ} {t : ℤ} {w : List E} {z₀ z₁ : E} {P : LPoly E}
  (hb : IsBand (flips Γ w) z₀ z₁)
  (hv₀ : shear (flips Γ w) v z₀ = 0) (hv₁ : shear (flips Γ w) v z₁ = 0)
  (hP : evalLP (aAtlas Γ w) P = f) (ht : IsTopWeight v P t)
  (hle : ∀ k ∈ P.coeff.support, pairing v k = t → pairing (bandClass z₀ z₁) k ≤ 0)

include hf hb hv₀ hv₁ hP ht hle

/-- Among the exponents of value zero one of largest weight at a vector with equal entries on
the band has no positive entry at the first edge. -/
theorem exists_isMax_apply_fst_nonpos {T : E → ℤ} (hT : T z₀ = T z₁) :
    ∃ k ∈ P.coeff.support, pairing v k = t ∧ pairing (bandClass z₀ z₁) k = 0 ∧ k z₀ ≤ 0 ∧
      ∀ n ∈ P.coeff.support, pairing v n = t → pairing (bandClass z₀ z₁) n = 0 →
        pairing T n ≤ pairing T k := by
  obtain ⟨hs₀, hs₁⟩ := hb.shear_two_smul_sub hT
  set c := shear (flips Γ w) T z₁
  set U : E → ℤ := (2 : ℤ) • T - c • bandClass z₀ z₁ with hU
  have hUk : ∀ k, pairing U k = 2 * pairing T k - c * pairing (bandClass z₀ z₁) k := fun k => by
    rw [hU, pairing_comm, pairing_sub_right, pairing_smul_right, pairing_smul_right,
      pairing_comm k, pairing_comm k]
  set L : ℤ := 2 * (∑ k ∈ P.coeff.support, |pairing U k|) + 1 with hL
  set u : E → ℤ := L • v + U with hu
  have huk : ∀ k, pairing u k = L * pairing v k + pairing U k := fun k => by
    rw [hu, pairing_add_left, pairing_smul_left]
  obtain ⟨m₀, hm₀, hm₀t⟩ := ht.2
  obtain ⟨m₁, hm₁, hmax⟩ := P.coeff.support.exists_max_image (pairing u) ⟨m₀, hm₀⟩
  have htop : IsTopWeight u P (pairing u m₁) := ⟨hmax, m₁, hm₁, rfl⟩
  have hface : ∀ k ∈ P.coeff.support, pairing u k = pairing u m₁ → pairing v k = t := by
    intro k hk hku
    by_contra hne
    have h1 : pairing v k + 1 ≤ t := lt_of_le_of_ne (ht.1 k hk) hne
    have h2 := hmax m₀ hm₀
    rw [← hku, huk, huk, hm₀t] at h2
    have h3 := Finset.single_le_sum (f := fun k => |pairing U k|) (fun _ _ => abs_nonneg _) hk
    have h4 := Finset.single_le_sum (f := fun k => |pairing U k|) (fun _ _ => abs_nonneg _) hm₀
    have h5 := neg_abs_le (pairing U m₀)
    have h6 := le_abs_self (pairing U k)
    have h7 := abs_nonneg (pairing U k)
    nlinarith
  have hu₀ : shear (flips Γ w) u z₀ = 0 := by
    rw [hu, shear_add, shear_smul, Pi.add_apply, Pi.smul_apply, hv₀, hs₀, smul_zero, add_zero]
  have hu₁ : shear (flips Γ w) u z₁ = 0 := by
    rw [hu, shear_add, shear_smul, Pi.add_apply, Pi.smul_apply, hv₁, hs₁, smul_zero, add_zero]
  have hle' : ∀ k ∈ P.coeff.support, pairing u k = pairing u m₁ →
      pairing (bandClass z₀ z₁) k ≤ 0 := fun k hk hku => hle k hk (hface k hk hku)
  obtain ⟨k₀, hk₀, hk₀u, hk₀d⟩ := exists_nonneg hf hb hu₀ hu₁ hP htop
  have hk₀0 := le_antisymm (hle' k₀ hk₀ hk₀u) hk₀d
  obtain ⟨k, hk, hku, hk0, hkz⟩ : ∃ k ∈ P.coeff.support,
      pairing u k = pairing u m₁ ∧ pairing (bandClass z₀ z₁) k = 0 ∧ k z₀ ≤ 0 := by
    by_cases hs : k₀ z₀ ≤ 0
    · exact ⟨k₀, hk₀, hk₀u, hk₀0, hs⟩
    · obtain ⟨k, hk, hku, hk0, hkz⟩ := exists_le_neg hf hb hu₀ hu₁ hP htop hle' hk₀ hk₀u hk₀0
      exact ⟨k, hk, hku, hk0, by omega⟩
  refine ⟨k, hk, hface k hk hku, hk0, hkz, fun n hn hnt hn0 => ?_⟩
  have h1 := hmax n hn
  rw [← hku, huk, huk, hnt, hface k hk hku, hUk, hUk, hn0, hk0] at h1
  omega

/-- **The threshold of a band of value zero**: with a negative tie a maximiser among the
exponents of value zero has no positive entry at the first edge. -/
theorem apply_fst_nonpos_of_tie {T : E → ℤ} (hT : T z₀ = T z₁) {σ : ℤ} (hσ : σ < 0) {m : E → ℤ}
    (hm : m ∈ P.coeff.support) (hmt : pairing v m = t)
    (hm0 : pairing (bandClass z₀ z₁) m = 0)
    (hmax : ∀ n ∈ P.coeff.support, pairing v n = t → pairing (bandClass z₀ z₁) n = 0 →
      pairing (T + σ • (Pi.single z₀ 1 - Pi.single z₁ 1)) n ≤
        pairing (T + σ • (Pi.single z₀ 1 - Pi.single z₁ 1)) m) : m z₀ ≤ 0 := by
  obtain ⟨k, hk, hkt, hk0, hkz, hkmax⟩ := exists_isMax_apply_fst_nonpos hf hb hv₀ hv₁ hP ht hle hT
  have htie : ∀ n, pairing (bandClass z₀ z₁) n = 0 →
      pairing (T + σ • (Pi.single z₀ 1 - Pi.single z₁ 1)) n = pairing T n + σ * (2 * n z₀) := by
    intro n hn
    rw [pairing_bandClass] at hn
    rw [pairing_add_left, pairing_smul_left, pairing_comm (Pi.single z₀ 1 - Pi.single z₁ 1) n,
      pairing_sub_right, pairing_single, pairing_single, show n z₁ = -n z₀ from by omega]
    ring
  have h1 := hmax k hk hkt hk0
  rw [htie k hk0, htie m hm0] at h1
  have h2 := hkmax m hm hmt hm0
  nlinarith

end IsBand

end ConjectureProofs.FGDuality
