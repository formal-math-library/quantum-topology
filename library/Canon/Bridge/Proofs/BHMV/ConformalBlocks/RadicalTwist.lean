/-
The radicals of the handlebody pairings at a root of unity of odd order.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SignTwist
import Canon.Bridge.Proofs.BHMV.RadicalEmbedding

/-!
# The radical of a handlebody at a root of unity of odd order

At an odd order `N` of `A` the parameter `-A` has order `2 N`, where the radical of the standard
handlebody is that of every embedded copy.  So at `A` the two radicals differ by the product of the
pulled back flip signs, which is a sign of the class modulo two.

## Main results

* `Canon.exists_radicalTwist`: the twist between the radicals at an odd order.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- The negative of a root of unity of odd order has twice the order. -/
theorem isPrimitiveRoot_neg_of_odd {K : Type*} [CommRing K] [IsDomain K] [CharZero K] {a : K}
    {n : ℕ} (h : IsPrimitiveRoot a n) (hn : Odd n) : IsPrimitiveRoot (-a) (2 * n) := by
  refine ⟨by rw [neg_pow, pow_mul, neg_one_sq, one_pow, one_mul, mul_comm 2 n, pow_mul,
    h.pow_eq_one, one_pow], fun l hl => ?_⟩
  have h2 : a ^ (2 * l) = 1 := by
    rw [pow_mul, ← neg_sq, ← pow_mul, mul_comm, pow_mul, hl, one_pow]
  have hnl : n ∣ l := (Nat.Coprime.dvd_of_dvd_mul_left hn.coprime_two_right
      (h.dvd_of_pow_eq_one _ h2))
  have h1 : a ^ l = 1 := (h.pow_eq_one_iff_dvd l).2 hnl
  rw [neg_pow, h1, mul_one] at hl
  exact (Nat.coprime_two_left.2 hn).mul_dvd_of_dvd_of_dvd
    ((IsPrimitiveRoot.neg_one (R := K) 0 (by norm_num)).dvd_of_pow_eq_one _ hl) hnl

open Skein in
/-- **The radicals at an odd order.**  For a flip sign of space, the skeins multiplied by the
product of its pullbacks along an embedding and along the inclusion carry the radical of the
standard handlebody into the radical along the embedding. -/
theorem exists_radicalTwist {A : ℂˣ} {n : ℕ} (hA : IsPrimitiveRoot (A : ℂ) n) (hn : Odd n)
    (hn3 : 3 ≤ n) {g : ℕ} {ε : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) → ℤˣ}
    (hε : IsFlipSign (standardOrientation 3) ε)
    (hcirc : ∀ L L', IsTrivialCircleExtension (standardOrientation 3) L L' → ε L' = ε L)
    {f : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
    (ho : IsOrientationPreserving (standardHandlebodyOrientation [g]) (standardOrientation 3) f) :
    ∃ τ : SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ]
        SkeinModule (standardHandlebodyOrientation [g]) ℂ A,
      (∀ L, τ (SkeinModule.mk _ ℂ A L) =
        (((ε (L.map hf hfi ho.injective_mfderiv) *
          ε (L.map (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
            Subtype.val_injective
            (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv) : ℤˣ) :
            ℤ) : ℂ) • SkeinModule.mk _ ℂ A L) ∧
      ∀ x ∈ pairingRadical ℂ A (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]),
        τ x ∈ pairingRadical ℂ A hf hfi ho := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hv := isOrientationPreserving_standardHandlebodyOrientation [g]
  obtain ⟨T, hT⟩ := (hε.comap (o := standardHandlebodyOrientation [g]) hE contMDiff_subtype_val
      Subtype.val_injective hv.injective_mfderiv).exists_negHom
    (comap_trivialCircle hcirc hE contMDiff_subtype_val Subtype.val_injective hv.injective_mfderiv)
    (A := A) (B := -A) rfl
  obtain ⟨U, hU⟩ := (hε.comap (o := standardHandlebodyOrientation [g]) hE hf hfi
      ho.injective_mfderiv).exists_negHom
    (comap_trivialCircle hcirc hE hf hfi ho.injective_mfderiv) (A := -A) (B := A) (neg_neg A).symm
  obtain ⟨S, hS⟩ := hε.exists_negHom hcirc (A := A) (B := -A) rfl
  obtain ⟨S', hS'⟩ := hε.exists_negHom hcirc (A := -A) (B := A) (neg_neg A).symm
  refine ⟨U.comp T, fun L => ?_, fun x hx => ?_⟩
  · rw [LinearMap.comp_apply, hT, map_smul, hU, smul_smul, Units.val_mul, Int.cast_mul, mul_comm]
  · refine hε.mem_pairingRadical_negHom hS' (ho := ho) hU ?_
    exact mem_pairingRadical_of_embedding hn3 (isPrimitiveRoot_neg_of_odd hA hn) hf hfi ho
      (hε.mem_pairingRadical_negHom hS (ho := hv) hT hx)

end Canon

end
