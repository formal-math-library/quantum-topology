import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeDegree
import Canon.FoamCategories.Webster.Proofs.CupFirst.InducedBridge

/-!
# The degree of the exchanged generator

The units of the second pair and of the strands behind it, carried past the box of the cup, give
an element of the cup above two exchanged pairs. It has the degree of the generator of the cup:
the exchange itself has degree `0`.

## Main statements

* `FloerLinks.Webster.CupFirst.frontPairClass_exchangeTail_mem_deg`: the degree.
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

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

attribute [local instance high] instBEqOfDecidableEq

attribute [local instance] instModuleCrossedCup

section Generic

variable {J : Type u} {E : Canon.CartanDatum J} {k : Type v} [Field k]
  (P : Canon.KLRParameters E k) {ν₀ ν₁ ν₂ : J →₀ ℕ}

/-- Straight strands behind the block with a diagram on it, past the exchange. -/
theorem exchangeTail_sum_e_mul_frontLift_sum_e {α β : Type*} (A : Finset α) (B : Finset β)
    (v : α → Canon.KLR.Seq (ν₀ + ν₂)) (t : β → Canon.KLR.Seq ν₁) :
    exchangeTail P ν₀ ν₁ ν₂ (∑ a ∈ A, Canon.KLR.e P (v a)) *
        frontLift P ν₀ ν₁ ν₂ (∑ b ∈ B, Canon.KLR.e P (t b)) =
      ∑ a ∈ A, ∑ b ∈ B, exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.e P (frontSeq (t b) (v a)) := by
  show exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.weightCast P (add_left_comm ν₁ ν₀ ν₂)
      (Canon.KLR.juxtapose P _ _ (1 ⊗ₜ ∑ a ∈ A, Canon.KLR.e P (v a))) *
    Canon.KLR.weightCast P (add_left_comm ν₁ ν₀ ν₂)
      (Canon.KLR.juxtapose P _ _ ((∑ b ∈ B, Canon.KLR.e P (t b)) ⊗ₜ 1)) = _
  rw [mul_assoc, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    TensorProduct.tmul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TensorProduct.sum_tmul, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e]
  rfl

/-- Straight strands behind the block with a diagram on it, past the exchange, for elements given
as sums of straight strands. -/
theorem exchangeTail_mul_frontLift_eq_sum {α β : Type*} {A : Finset α} {B : Finset β}
    {v : α → Canon.KLR.Seq (ν₀ + ν₂)} {t : β → Canon.KLR.Seq ν₁}
    {x : Canon.KLR.KLRAlgebra P (ν₀ + ν₂)} {y : Canon.KLR.KLRAlgebra P ν₁}
    (hx : x = ∑ a ∈ A, Canon.KLR.e P (v a)) (hy : y = ∑ b ∈ B, Canon.KLR.e P (t b)) :
    exchangeTail P ν₀ ν₁ ν₂ x * frontLift P ν₀ ν₁ ν₂ y =
      ∑ a ∈ A, ∑ b ∈ B, exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.e P (frontSeq (t b) (v a)) := by
  subst hx hy
  exact exchangeTail_sum_e_mul_frontLift_sum_e P A B v t

end Generic

/-- A map sends a double sum to a subgroup if it sends the terms there. -/
theorem apply_mem_of_eq_sum {R M N α β : Type*} [Semiring R] [AddCommMonoid M] [AddCommGroup N]
    [Module R M] [Module R N] {S : AddSubgroup N} {F : M →ₗ[R] N} {A : Finset α} {B : Finset β}
    {f : α → β → M} {x : M} (hx : x = ∑ a ∈ A, ∑ b ∈ B, f a b) (h : ∀ a b, F (f a b) ∈ S) :
    F x ∈ S := by
  subst hx
  rw [map_sum]
  refine sum_mem fun a _ => ?_
  rw [map_sum]
  exact sum_mem fun b _ => h a b

section Order

variable {I : Type u} {l : ℕ} {j : Fin (l + 1)} {τ : Equiv.Perm (Fin (l + 2))}

/-- A triple of the pair in front of one of the other strands is a triple in the order of `τ`. -/
theorem exists_orderSeq_insertBox {μ μ' g' : I →₀ ℕ} (h₀ : τ⁻¹ 0 = j.castSucc)
    (h₁ : τ⁻¹ 1 = j.succ) (hr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (l + 1)) c) = gapSkip j c)
    (hN : μ = μ' + g') (t : Triple μ' l) (z : Triple g' 2) :
    ∃ z' : Triple μ (l + 2), (embedSeq (boxColour j) g' z).1 ++ (embedSeq (restColour j) μ' t).1 =
      (orderSeq μ τ z').1 := by
  subst hN
  refine ⟨insertBox t 0 z, ?_⟩
  rw [orderSeq_val]
  refine Eq.trans ?_ (congrArg (List.map _)
    (toSeq_insertBox (j := (0 : Fin (l + 1))) rfl t z)).symm
  rw [List.map_append, embedSeq_val, embedSeq_val, embedSeq_val, embedSeq_val, List.map_map,
    List.map_map]
  exact congrArg₂ (· ++ ·)
    (List.map_congr_left fun c _ => (orderColour_boxColour_front h₀ h₁ c).symm)
    (List.map_congr_left fun c _ => (orderColour_restColour_front hr c).symm)

end Order

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] {w : List I}
  [Fact (IsParameterPolynomials C Q)] {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ}
  {τ : Equiv.Perm (Fin (m + 2 + 2))} {ν : Multiset I}

/-- An element of a diagram of degree `0` has the degree of the generator of the cup. -/
theorem crossedClass_mem_deg {μ g : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
    (hQ : IsParameterPolynomials C Q) {r : RedAlgebra hQ.toOther lam (μ + g)}
    (hr : crossedDiagram hν hg hQ τ r ∈
      (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0)).deg 0) :
    crossedClass (D := D) hν hg hQ τ r ∈
      (crossedCup C Q D w lam ν τ).deg (-(D * boxShift C w (lam 0) : ℤ)) :=
  AddSubgroup.subset_closure
    ⟨-(D * boxShift C w (lam 0) : ℤ), 0, frontClass C Q D w lam ν 1,
      frontClass_one_mem_deg (C := C) (Q := Q) (D := D) (w₀ := w) (ν := ν) lam
        (w := (1 : Equiv.Perm (Fin (m + 2 + 2)))) rfl,
      crossedDiagram hν hg hQ τ r, hr, add_zero _, rfl⟩

variable {μr g g₂ : I →₀ ℕ} (hQ : IsParameterPolynomials C Q)
  (hν : Finsupp.toMultiset (μr + g₂) = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
  (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
  (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)

/-- **The units behind the pair, carried past the box, have the degree of the generator.** -/
theorem frontPairClass_exchangeTail_mem_deg (hD : (D : ℤ) = C.index) (hw : C.IsLongestWord w)
    (hdual : lam 1 = dualWeight C w (lam 0))
    (hτ : ∀ c, labelPerm τ c = if c < 2 then c + 2 else if c < 4 then c - 2 else c)
    (hinv : WStendhalDiagram.inversions τ = 4) :
    frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
        (exchangeTail (extParams hQ.toOther lam) _ _ _
            (Canon.KLR.weightCast _ (pairsRest_left μr g).symm
              (embedIso hQ.toOther (μr + g) (redValue_frontRest hτr)
                (redUnit hQ.toOther _ (μr + g)))) *
          frontLift (extParams hQ.toOther lam) _ _ _
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) ∈
      (crossedCup C Q D w lam ν τ).deg (-(D * boxShift C w (lam 0) : ℤ)) := by
  have h₁ : Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_left μr g).symm
      (embedIso hQ.toOther (μr + g) (redValue_frontRest hτr)
        (redUnit hQ.toOther _ (μr + g))) =
      ∑ a : Triple (μr + g) (m + 2), Canon.KLR.e _ (pairColumnSeq a) := by
    rw [redUnit, map_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [embedIso_e, Canon.KLR.weightCast_e]; rfl
  have h₂ : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' =
      ∑ b : Triple g₂ 2, Canon.KLR.e _ (embedSeq (boxColour (pairPlace m)) g₂ b) := by
    rw [frontPairUnit, redUnit, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [embedIso_e]; rfl
  refine apply_mem_of_eq_sum (S := (crossedCup C Q D w lam ν τ).deg _)
    (exchangeTail_mul_frontLift_eq_sum _ h₁ h₂) fun a b => ?_
  obtain ⟨z, hz⟩ := exists_orderSeq_insertBox hτb hτb' hτr
    (show μr + g₂ + g = μr + g + g₂ from add_right_comm _ _ _) a b
  exact crossedClass_mem_deg hν hg hQ (crossedDiagram_exchangeWord_mem_degreePiece hν hg hQ hD hw
    hdual τ hτ hinv (pairsRest_right μr g₂) _ _ z hz)

end FloerLinks.Webster.CupFirst

end
