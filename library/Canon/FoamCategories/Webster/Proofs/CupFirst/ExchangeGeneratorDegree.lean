/-
The degree of the generator of the exchange of a cup and a cap.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeJoin
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeSides
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeValueDegree

/-!
# The degree of the generator of the exchange

The units of the second pair, of the box that takes its place and of the strands beside both,
carried past the box of the cup, give an element of the degree of the generator of the cup: each
of their summands is a straight diagram below the exchange of two pairs, which has degree `0`.

## Main statements

* `FloerLinks.Webster.CupFirst.frontPairClass_exchangeTail_boxJoin_mem_deg`
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit Triple extParams)
open FloerLinks.Webster.Stendhal (insertBox)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] instModuleCrossedCup

section Colours

variable {I : Type u} {k : Type v} [Field k] {E : Canon.CartanDatum I}
  (P : Canon.KLRParameters E k) {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ}
  {L : Fin (m + 2) → I → ℕ}

/-- The unit of a box times that of the strands beside it, on colours, is the sum of the straight
diagrams of the arrangements with the box in front. -/
theorem leftColours_boxJoin_redUnit (μr g : I →₀ ℕ)
    (hL : ∀ c, Canon.Stendhal.redValue L c =
      Canon.Stendhal.redValue lam (restColour (pairPlace m) c)) :
    leftColours P μr g hL (boxJoin 0 L P μr g (redUnit P _ g ⊗ₜ redUnit P _ μr)) =
      ∑ a : Triple g 2 × Triple μr m,
        Canon.KLR.e _ (pairColumnSeq (insertBox a.2 0 a.1)) := by
  rw [Fintype.sum_prod_type, redUnit, redUnit, TensorProduct.sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (congrArg (leftColours P μr g hL)
    (boxJoin_e L (P := P) (j := (0 : Fin (m + 1))) rfl t z)).trans
    (leftColours_e P hL _)

/-- The unit of a pair in front is the sum of its straight diagrams. -/
theorem embedIso_redUnit_eq_sum {n N : ℕ} {L' : Fin n → I → ℕ} {Lam : Fin N → I → ℕ}
    {f : ℕ ↪ ℕ}
    (g : I →₀ ℕ) (hf : ∀ c, Canon.Stendhal.redValue L' c = Canon.Stendhal.redValue Lam (f c)) :
    embedIso P g hf (redUnit P L' g) =
      ∑ b : Triple g n, Canon.KLR.e _ (embedSeq f g b) := by
  rw [redUnit, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [embedIso_e]; rfl

end Colours

/-- A linear image of sums of straight sequences past the exchange lies in a subgroup with the
images of the summands. -/
theorem map_exchangeTail_mul_frontLift_mem {J : Type u} {E : Canon.CartanDatum J} {k : Type v}
    [Field k] {P : Canon.KLRParameters E k} {ν₀ ν₁ ν₂ : J →₀ ℕ} {M : Type*} [AddCommMonoid M]
    [Module k M] (F : Canon.KLR.KLRAlgebra P (ν₀ + (ν₁ + ν₂)) →ₗ[k] M) {σ : Type*} [SetLike σ M]
    [AddSubmonoidClass σ M] (S : σ) {α β : Type*} {A : Finset α} {B : Finset β}
    {v : α → Canon.KLR.Seq (ν₀ + ν₂)} {t : β → Canon.KLR.Seq ν₁}
    {x : Canon.KLR.KLRAlgebra P (ν₀ + ν₂)} {y : Canon.KLR.KLRAlgebra P ν₁}
    (hx : x = ∑ a ∈ A, Canon.KLR.e P (v a)) (hy : y = ∑ b ∈ B, Canon.KLR.e P (t b))
    (h : ∀ a b, F (exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.e P (frontSeq (t b) (v a))) ∈ S) :
    F (exchangeTail P ν₀ ν₁ ν₂ x * frontLift P ν₀ ν₁ ν₂ y) ∈ S := by
  subst hx hy
  rw [exchangeTail_sum_e_mul_frontLift_sum_e, map_sum]
  refine sum_mem fun a _ => ?_
  rw [map_sum]
  exact sum_mem fun b _ => h a b

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I} {m : ℕ}

/-- **The units of the pair and of the two parts behind it, carried past the box, have the degree
of the generator of the cup.** -/
theorem frontPairClass_exchangeTail_boxJoin_mem_deg {lam : Fin (m + 2 + 2) → I → ℕ}
    {τ : Equiv.Perm (Fin (m + 2 + 2))}
    {ν : Multiset I} {μr g g₂ : I →₀ ℕ} (hQ : IsParameterPolynomials C Q)
    (hν : Finsupp.toMultiset (μr + g₂) = ν)
    (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
    (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
    (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)
    (hD : (D : ℤ) = C.index) (hw : C.IsLongestWord w)
    (hdual : lam 1 = dualWeight C w (lam 0)) :
    frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
        (exchangeTail (extParams hQ.toOther lam) _ _ _
            (leftColours hQ.toOther μr g (redValue_frontRest hτr)
              (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
                (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))) *
          frontLift (extParams hQ.toOther lam) _ _ _
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) ∈
      (crossedCup C Q D w lam ν τ).deg (-(D * boxShift C w (lam 0) : ℤ)) := by
  refine map_exchangeTail_mul_frontLift_mem (frontPairClass (D := D) (τ := τ) hν hg hQ
    (pairsRest_right μr g₂)) _ (leftColours_boxJoin_redUnit hQ.toOther μr g _)
    (embedIso_redUnit_eq_sum hQ.toOther g₂ _) fun a b => ?_
  obtain ⟨c, hc⟩ := exists_orderSeq_insertBox hτb hτb' hτr
    (show μr + g₂ + g = μr + g + g₂ from add_right_comm _ _ _) (insertBox a.2 0 a.1) b
  exact crossedClass_mem_deg hν hg hQ (crossedDiagram_exchangeWord_mem_degreePiece hν hg hQ hD hw
    hdual τ (labelPerm_of_pairExchange hτb hτb' hτr) (inversions_of_pairExchange hτb hτb' hτr)
    (pairsRest_right μr g₂) _ _ c hc)

end FloerLinks.Webster.CupFirst

end
