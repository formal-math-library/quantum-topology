/-
The links of a lattice gauge theory of a finite cyclic group.
-/
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.CharModel
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.CyclicCharacters

/-!
# The links of a lattice gauge theory of a finite cyclic group

For a primitive character `ψ` of `ℤ/N` the operators of two links that point to one vertex, their
only common end, are exchanged with the factor `ψ(-p q)`.

## Main results

* `ComplementaryLemmas.LatticeGauge.cyclicOp_exchange`, `ComplementaryLemmas.LatticeGauge.cyclicOp_mul_ne`: the
  exchange of two links that point to one vertex; for `N ≠ 1` they do not commute.
-/

open TensorProduct Coalgebra Hopf Hopf.LatticeAlgebra HandleCalculus

noncomputable section

namespace ComplementaryLemmas.LatticeGauge

variable {N : ℕ} [NeZero N] {ψ : AddChar (ZMod N) ℂ} (hψ : ψ.IsPrimitive)

include hψ

section Links

variable {S L : Type*} [LinearOrder L] [Fintype L] (Γ : Combinatorics.CiliatedLinkGraph S L)

/-- The operator of a link with a label in `ℤ/N`. -/
abbrev cyclicOp (i : L) (p : ZMod N) : Module.End ℂ
    ((Edge Γ → ZMod N) →₀ ⨂[ℂ] _ : S, MonoidAlgebra ℂ (Multiplicative (ZMod N))) :=
  linkOp Γ (cyclicChar_add ψ)
    (isUniversalRMatrix_cyclicRMatrix hψ (Nat.cast_ne_zero.2 (NeZero.ne N)))
    (norm_charPair_cyclicChar hψ) i p

variable {Γ} {i j : L} (h : Before Γ i j)
  (hss : Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j))
  (hst : Γ.target (Γ.reverse i) ≠ Γ.target j) (hts : Γ.target i ≠ Γ.target (Γ.reverse j))

include h hss hst hts

/-- The exchange of two links that point to one vertex, their only common end. -/
theorem cyclicOp_exchange (p q : ZMod N) :
    cyclicOp hψ Γ i p * cyclicOp hψ Γ j q =
      ψ (-(p * q)) • (cyclicOp hψ Γ j q * cyclicOp hψ Γ i p) := by
  have he : edgeOf Γ i ≠ edgeOf Γ j := by
    rw [Ne, edgeOf_eq_iff]
    rintro (rfl | rfl)
    · exact hss rfl
    · exact hst (by rw [Γ.reverse_reverse])
  rw [linkOp_exchange Γ _ _ _ he, linkForm_of_before Γ _ h hss hst hts, circleChar_charForm,
    charPair_cyclicChar hψ]

/-- For `N ≠ 1` two such links do not commute. -/
theorem cyclicOp_mul_ne [Fintype S] (hN : N ≠ 1) :
    cyclicOp hψ Γ i 1 * cyclicOp hψ Γ j 1 ≠ cyclicOp hψ Γ j 1 * cyclicOp hψ Γ i 1 := by
  have _ := nontrivial_piTensor (MonoidAlgebra ℂ (Multiplicative (ZMod N))) S
  have _ : Nontrivial (ZMod N) := ZMod.nontrivial_iff.2 hN
  intro h'
  rw [cyclicOp_exchange hψ h hss hst hts, mul_one] at h'
  have hinv : cyclicOp hψ Γ j 1 * cyclicOp hψ Γ i 1 *
      (cyclicOp hψ Γ (Γ.reverse i) 1 * cyclicOp hψ Γ (Γ.reverse j) 1) = 1 := by
    rw [mul_assoc, ← mul_assoc (cyclicOp hψ Γ i 1), linkOp_mul_reverse, one_mul, linkOp_mul_reverse]
  have h₁ := congrArg
    (· * (cyclicOp hψ Γ (Γ.reverse i) 1 * cyclicOp hψ Γ (Γ.reverse j) 1)) h'
  simp only [smul_mul_assoc, hinv] at h₁
  have h₂ := DFunLike.congr_fun (LinearMap.congr_fun h₁ (Finsupp.single 0 1)) 0
  rw [LinearMap.smul_apply, Module.End.one_apply, Finsupp.smul_apply, Finsupp.single_eq_same] at h₂
  have h₃ := smul_left_injective ℂ one_ne_zero (h₂.trans (one_smul ℂ _).symm)
  refine (AddChar.zmod_char_ne_one_iff N (ψ.mulShift (-1))).1 (hψ (neg_ne_zero.2 one_ne_zero)) ?_
  exact (congrArg ψ (mul_one _)).trans h₃

end Links

end ComplementaryLemmas.LatticeGauge
