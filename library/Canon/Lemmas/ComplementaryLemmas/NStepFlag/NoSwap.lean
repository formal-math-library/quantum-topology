import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Crossing
import Mathlib.Algebra.DualNumber

/-!
# Two lines that cannot change places

If the first of two lines goes to a block of rank one and the second comes from it, then in this
order the second line is the whole block, while it is only a part of it in the other order.
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag

/-- The blocks of a flag can be trivial. -/
theorem IsFlagRing.exists_trivial {W : ∀ (R : Type) [CommRing R], PowerSeries R → Prop} {m : ℕ}
    {N : Fin m → ℕ} {H : Type} [CommRing H] {c : Fin m → PowerSeries H} (h : IsFlagRing W N c)
    (hW : W (DualNumber ℚ) 1) : ∃ φ : H →+* DualNumber ℚ, ∀ b, (c b).map φ = 1 :=
  h.lift (algebraMap ℚ (DualNumber ℚ)) 1 (fun b => map_one _)
    (fun b a ha => by rw [Pi.one_apply, PowerSeries.coeff_one, if_neg (by omega)])
    (by simpa using hW)

/-- A line that leaves a block of rank one is the whole block, but not if another line came there
before: no map that respects the block takes the one line to the other. -/
theorem IsComposite.not_swap {β : Type*} [DecidableEq β] {B S T P : Type} [CommRing B] [CommRing S]
    [CommRing T] [CommRing P] {v : β → PowerSeries P} {n : β → ℕ} {u : β → PowerSeries B}
    {f₁ f₂ t₂ : β} {l : P →+* S} {r : B →+* S} {x₁ x₂ : S} {l' : P →+* T} {r' : B →+* T} {y₁ y₂ : T}
    (hS : IsComposite v n u f₁ f₂ f₂ t₂ l r x₁ x₂) (hT : IsComposite v n u f₂ t₂ f₁ f₂ l' r' y₂ y₁)
    (h₁ : 0 < n f₁) (h₂ : n f₂ = 1) {φ : B →+* DualNumber ℚ} (hφ : ∀ b, (u b).map φ = 1)
    (hu : PowerSeries.constantCoeff (u f₂) = 1) {f : S →+ T}
    (hf : ∀ b s, f (r b * s) = r' b * f s) (hf₁ : f 1 = 1) : f x₂ ≠ y₂ := by
  intro h
  have e₁ : x₂ = r (PowerSeries.coeff 1 (u f₂)) := by
    have := hS.root₂ 1 h₂.le
    rw [PowerSeries.coeff_mul] at this
    simp [Finset.Nat.antidiagonal_succ, linInv, hu] at this
    linear_combination -this
  have e₂ : y₂ = r' (PowerSeries.coeff 1 (u f₂)) := by
    rw [← h, e₁, ← mul_one (r _), hf, hf₁, mul_one]
  have h₀ : linInv (0 : DualNumber ℚ) = 1 := by
    have := lin_mul_linInv (0 : DualNumber ℚ)
    rwa [lin, map_zero, zero_mul, add_zero, one_mul] at this
  obtain ⟨ψ, hr, hy, -⟩ := hT.lift φ DualNumber.eps 0
    (fun a ha => by rw [hφ, h₀, mul_one, PowerSeries.coeff_one, if_neg (by omega)])
    (fun a ha => by
      rw [if_pos rfl, h₂] at ha
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
      rw [hφ, factor, if_pos rfl, lin, map_zero, zero_mul, add_zero, one_mul, one_mul, linInv,
        PowerSeries.coeff_mk, pow_add, neg_sq, sq, DualNumber.eps_mul_eps, mul_zero])
  have : (DualNumber.eps : DualNumber ℚ) = 0 := by
    rw [← hy, e₂, ← RingHom.comp_apply, hr, ← PowerSeries.coeff_map, hφ, PowerSeries.coeff_one,
      if_neg one_ne_zero]
  have := congrArg TrivSqZeroExt.snd this
  simp at this

variable {r : ℕ}

/-- The first line goes to a block of rank one, from which the second line comes: the two lines of
the bimodule cannot change places. -/
theorem not_swap_strandDiagram {k : DimSeq r} (hk : IsValid k) {s s' : ℤˣ × Fin r}
    (h : (signedAction [s, s'] k).isSome) (h' : (signedAction [s', s] k).isSome)
    (hs : target s = source s') (h₁ : 0 < blockSize k (source s)) (h₂ : blockSize k (source s') = 1)
    {f : (iterated k [s, s']).1 →+ (iterated k [s', s]).1}
    (hf : ∀ b x, f ((iterated k [s, s']).2.2 b * x) = (iterated k [s', s]).2.2 b * f x)
    (hv : ∀ a b, f (strandDiagram k [s, s'] [(a, 1), (b, 1)]) =
      strandDiagram k [s', s] [(b, 1), (a, 1)]) : False := by
  have hF := isFlagRing_cohomology k hk
  obtain ⟨φ, hφ⟩ := hF.exists_trivial rfl
  have hS := isComposite_iterated hk h
  have hT := isComposite_iterated hk h'
  rw [hs] at hS hT
  refine hS.not_swap hT h₁ h₂ hφ (hF.const _) hf ?_ (hv 0 1)
  have := hv 0 0
  rwa [strandDiagram_eq, strandDiagram_eq, pow_zero, pow_zero, pow_zero, pow_zero, one_mul,
    one_mul] at this

end ComplementaryLemmas.NStepFlag
