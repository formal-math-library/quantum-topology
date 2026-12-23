import Canon.FoamCategories.Webster.Proofs.CupFirst.FrontPairFrame
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrontProjective

/-!
# The strands beside the two pairs act on the frame of a pair in front

A diagram beside the cup, put above a diagram with the box of a pair in front below, is its class
acting on the left of the product. A diagram of the strands behind the pair below is the same
diagram beside the box in the row read in the order of the crossings, acting on the right.

## Main statements

* `FloerLinks.Webster.CupFirst.frontPairClass_rest_mul`: the strands beside the cup.
* `FloerLinks.Webster.CupFirst.op_restBelow_smul_frontPairClass`: the strands behind the pair.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open Canon.Stendhal (redUnit RedAlgebra redContent extParams)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedStrip (algebraValue colourValue)
open scoped TensorProduct Classical

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

attribute [local instance high] instBEqOfDecidableEq

attribute [local instance] instModuleCrossedCup

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] {w : List I} {l : ℕ}
  {lam : Fin (l + 2) → I → ℕ} {ν ν' : Multiset I} {μ g μ' g' : I →₀ ℕ} {j : Fin (l + 1)}
  {τ : Equiv.Perm (Fin (l + 2))} {e : I ⊕ ℕ →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)] (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)
  (hg' : Finsupp.toMultiset g' = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)))
  (he : embedContent (boxColour j) g' 2 + e = embedContent (restColour (0 : Fin (l + 1))) μ l)

/-- **A diagram beside the cup acts on the left by its class.** -/
theorem frontPairClass_rest_mul
    (b : RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1))) μ)
    (q : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _) :
    frontPairClass (D := D) (τ := τ) hν hg hQ he (Canon.KLR.juxtapose _ _ _ (1 ⊗ₜ
        (Canon.KLR.weightCast _ he).symm (embedIso hQ.toOther μ (redValue_restColour 0 lam)
          (redUnit hQ.toOther _ μ * b * redUnit hQ.toOther _ μ))) * q) =
      topValue Q lam hν hQ b • frontPairClass (D := D) (τ := τ) hν hg hQ he q := by
  set y := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)) lam)
    (redUnit hQ.toOther _ μ * b * redUnit hQ.toOther _ μ) with hy
  have h := juxtapose_weightCast_right (P := extParams hQ.toOther lam) he
    (1 : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (l + 1))) g 2)) ((Canon.KLR.weightCast _ he).symm y)
  rw [AlgEquiv.apply_symm_apply] at h
  rw [frontPairClass, LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, map_mul, ← weightCast_trans (congrArg (_ + ·) he)
      (embedContent_add (0 : Fin (l + 1)) μ g)
      (Canon.KLR.juxtapose _ _ _ (1 ⊗ₜ (Canon.KLR.weightCast _ he).symm y)), ← h,
    ← crossedClass_restTop_mul hν hg hQ τ b, boxJoin_tmul, map_one, hy]

/-- Two ways of identifying the weights of a juxtaposition agree. -/
theorem weightCast_juxtapose_congr {J : Type u} {E : Canon.CartanDatum J} {k : Type v} [Field k]
    {P : Canon.KLRParameters E k} {μ₀ ν₀ ν₁ ρ ρ' σ : J →₀ ℕ} (h : ν₀ = ν₁)
    {a a' : Canon.KLR.KLRAlgebra P μ₀} (ha : a = a') (y : Canon.KLR.KLRAlgebra P ν₀)
    (p₁ : μ₀ + ν₀ = ρ) (p₂ : ρ = σ) (q₁ : μ₀ + ν₁ = ρ') (q₂ : ρ' = σ) :
    Canon.KLR.weightCast P p₂ (Canon.KLR.weightCast P p₁ (Canon.KLR.juxtapose P _ _ (a ⊗ₜ y))) =
      Canon.KLR.weightCast P q₂ (Canon.KLR.weightCast P q₁
        (Canon.KLR.juxtapose P _ _ (a' ⊗ₜ Canon.KLR.weightCast P h y))) := by
  subst ha h
  rw [weightCast_trans, weightCast_trans]
  rfl

variable (hτb : τ⁻¹ 0 = j.castSucc) (hτb' : τ⁻¹ 1 = j.succ)
  (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (l + 1)) c) = gapSkip j c)
  (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)) = ν + capContent C w lam 0)
  (hν' : Finsupp.toMultiset μ' = ν')
  (h : embedContent (restColour j) μ' l = embedContent (boxColour (0 : Fin (l + 1))) g 2 + e)

/-- **A diagram behind the pair below acts on the right by the diagram beside the box.** -/
theorem op_restBelow_smul_frontPairClass
    (b : RedAlgebra hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ')
    (q : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _) :
    op (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg' hQ b :
        TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0)) •
        frontPairClass (D := D) (τ := τ) hν hg hQ he q =
      frontPairClass (D := D) (τ := τ) hν hg hQ he (q * Canon.KLR.weightCast _
        (add_left_comm _ _ _)
        (Canon.KLR.juxtapose _ _ _ (frontPairUnit lam g' j τ hQ hτb hτb' ⊗ₜ
          Canon.KLR.weightCast _ h (embedIso hQ.toOther μ' (redValue_frontRest hτr)
            (redUnit hQ.toOther _ μ' * b * redUnit hQ.toOther _ μ'))))) := by
  have hN' := contents_eq hν hg hg' hν' hN
  set B := boxJoin 0 (lam ∘ ⇑τ⁻¹) hQ.toOther μ' g' (redUnit hQ.toOther _ g' ⊗ₜ
    redUnit hQ.toOther _ μ') with hB
  set r := boxJoin 0 (lam ∘ ⇑τ⁻¹) hQ.toOther μ' g' (redUnit hQ.toOther _ g' ⊗ₜ
    (redUnit hQ.toOther _ μ' * b * redUnit hQ.toOther _ μ')) with hr
  have hU : redUnit hQ.toOther (lam ∘ ⇑τ⁻¹) (μ' + g') * r *
      redUnit hQ.toOther (lam ∘ ⇑τ⁻¹) (μ' + g') = r := by
    have hu' := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
      ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ').eq
    have hBr : B * r * B = r := by
      rw [hB, hr, ← boxJoin_mul_tmul, ← boxJoin_mul_tmul,
        (Canon.Stendhal.isIdempotentElem_redUnit _ _ g').eq,
        (Canon.Stendhal.isIdempotentElem_redUnit _ _ g').eq, ← mul_assoc, ← mul_assoc, hu',
        mul_assoc (redUnit hQ.toOther _ μ' * b), hu']
    obtain ⟨h₁, h₂⟩ := redUnit_boxJoin_redUnit (P := hQ.toOther) (Lam := lam ∘ ⇑τ⁻¹) (μ' := μ')
      (g' := g') (j := (0 : Fin (l + 1))) rfl
    rw [← hB] at h₁ h₂
    rw [← hBr, ← mul_assoc, ← mul_assoc, h₁, mul_assoc _ _ (redUnit _ _ _), h₂]
  have hv : (algebraValue hQ lam (toMultiset_add_capContent C w lam 0 hν hg) τ rfl
      (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg' hQ b :
        TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0))).val =
      colourValue hQ.toOther lam (μ + g) (Canon.KLR.weightCast (extParams hQ.toOther lam)
        ((congrArg (_ + ·) he).trans (embedContent_add (0 : Fin (l + 1)) μ g))
        (Canon.KLR.weightCast _ (add_left_comm _ _ _) (Canon.KLR.juxtapose _ _ _
          (frontPairUnit lam g' j τ hQ hτb hτb' ⊗ₜ
            Canon.KLR.weightCast _ h (embedIso hQ.toOther μ' (redValue_frontRest hτr)
              (redUnit hQ.toOther _ μ' * b * redUnit hQ.toOther _ μ')))))) := by
    refine (val_algebraValue_cast_toBelow hQ hg' hν' hN hN' _ r).trans (congrArg _ ?_)
    rw [hU, hr, orderIso_boxJoin_front hQ.toOther hτb hτb' hτr]
    -- an equation between abstract maps: the two sides order their universes differently
    have key := fun ρ ρ' σ y p₁ p₂ q₁ q₂ => weightCast_juxtapose_congr
      (P := extParams hQ.toOther lam) (ρ := ρ) (ρ' := ρ') (σ := σ) h
      (show embedIso hQ.toOther g' (redValue_frontPair hτb hτb')
          (redUnit hQ.toOther (boxLabels (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1))) g') =
        frontPairUnit lam g' j τ hQ hτb hτb' by rw [frontPairUnit])
      y p₁ p₂ q₁ q₂
    revert key
    generalize @Canon.KLR.weightCast _ _ _ _ (extParams hQ.toOther lam) = W
    generalize @Canon.KLR.juxtapose _ _ _ _ (extParams hQ.toOther lam) = J
    intro key
    as_aux_lemma => exact key _ _ _ _ _ _ _ _
  refine (op_smul_crossedClass hν hg hQ _ _ _ hv.symm).trans ?_
  rw [AlgEquiv.toLinearMap_apply, ← map_mul]
  rfl

end FloerLinks.Webster.CupFirst

end
