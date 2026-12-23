import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedSides
import Canon.FoamCategories.Webster.Proofs.RedKLR.RotatedCarry

/-!
# Carried juxtapositions in the part at an arrangement

Above the exchange the units of the parts may be dropped, and juxtaposed diagrams carried past the
box are, below an arrangement, rotated juxtapositions acted on by the box of the pair.

## Main statements

* `FloerLinks.Webster.CupFirst.frontPairClass_units_mul`: the units may be dropped.
* `FloerLinks.Webster.CupFirst.frontPairClass_juxtapose_mul_exchangeTail`: the value.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redContent Triple extParams)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
attribute [local instance] instModuleCrossedCup

section Generic

variable {J : Type u} {E : Canon.CartanDatum J} {k : Type v} [Field k]
  (P : Canon.KLRParameters E k) {ν₀ ν₁ ν₂ : J →₀ ℕ}

/-- A cut column below straight strands carried past the exchange picks its sequence. -/
theorem exchangeTail_mul_frontLift_mul_blockColumn (s : Canon.KLR.KLRAlgebra P (ν₀ + ν₂))
    (v : Canon.KLR.Seq (ν₀ + ν₂)) {u d : Canon.KLR.KLRAlgebra P ν₁} (hud : u * d = d) :
    exchangeTail P ν₀ ν₁ ν₂ s * frontLift P ν₀ ν₁ ν₂ u *
        (blockColumn P ν₀ ν₁ v u * frontLift P ν₀ ν₁ ν₂ d) =
      exchangeTail P ν₀ ν₁ ν₂ (s * Canon.KLR.e P v) * frontLift P ν₀ ν₁ ν₂ d := by
  have hcol : exchangeTail P ν₀ ν₁ ν₂ s * frontColumn P ν₁ v =
      exchangeTail P ν₀ ν₁ ν₂ (s * Canon.KLR.e P v) := by
    have h : frontColumn P ν₁ v = Canon.KLR.weightCast P (add_left_comm ν₁ ν₀ ν₂)
        (Canon.KLR.juxtapose P ν₁ (ν₀ + ν₂) (1 ⊗ₜ Canon.KLR.e P v)) := by
      rw [← Canon.KLR.sum_e (P := P) (ν := ν₁), TensorProduct.sum_tmul, map_sum, map_sum]
      exact Finset.sum_congr rfl fun t _ => by
        rw [Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e]; rfl
    show exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.weightCast P (add_left_comm ν₁ ν₀ ν₂)
        (Canon.KLR.juxtapose P _ _ (1 ⊗ₜ s)) * _ =
      exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.weightCast P (add_left_comm ν₁ ν₀ ν₂)
        (Canon.KLR.juxtapose P _ _ (1 ⊗ₜ (s * Canon.KLR.e P v)))
    rw [h, mul_assoc, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [blockColumn, mul_assoc (frontColumn P ν₁ v), ← frontLift_mul, hud, mul_assoc,
    ← mul_assoc (frontLift P ν₀ ν₁ ν₂ u), frontLift_mul_frontColumn, mul_assoc, ← frontLift_mul,
    hud, ← mul_assoc, hcol]

variable {v : Canon.KLR.Seq (ν₀ + ν₂)}

/-- Below a cut column a combination over the rotations keeps its diagram of the block. -/
theorem rotatedSum_mul_frontLift_mul_blockColumn
    (c : Canon.KLR.Shuffle ν₀ ν₂ v → Canon.KLR.KLRAlgebra P ν₀ ⊗[k]
      Canon.KLR.KLRAlgebra P (ν₁ + ν₂)) {u d : Canon.KLR.KLRAlgebra P ν₁} (hud : u * d = d) :
    rotatedSum v c * frontLift P ν₀ ν₁ ν₂ u * (blockColumn P ν₀ ν₁ v u * frontLift P ν₀ ν₁ ν₂ d) =
      rotatedSum v c * frontLift P ν₀ ν₁ ν₂ d := by
  have hR : rotatedSum v c * frontColumn P ν₁ v = rotatedSum v c := by
    rw [← concatUnit_mul_rotatedSum_mul_frontColumn c, mul_assoc _ (frontColumn P ν₁ v),
      frontColumn_mul_self]
  rw [blockColumn, mul_assoc (frontColumn P ν₁ v), ← frontLift_mul, hud, mul_assoc,
    ← mul_assoc (frontLift P ν₀ ν₁ ν₂ u), frontLift_mul_frontColumn, mul_assoc, ← frontLift_mul,
    hud, ← mul_assoc, hR]

/-- A carried juxtaposition less a combination over the rotations ends in the cut column. -/
theorem concatUnit_mul_carried_sub_mul_blockColumn
    (c : Canon.KLR.Shuffle ν₀ ν₂ v → Canon.KLR.KLRAlgebra P ν₀ ⊗[k]
      Canon.KLR.KLRAlgebra P (ν₁ + ν₂)) {u d : Canon.KLR.KLRAlgebra P ν₁} (hu : u * u = u)
    (hud : u * d = d) (hdu : d * u = d) (Z : Canon.KLR.KLRAlgebra P (ν₁ + ν₂))
    {X : Canon.KLR.KLRAlgebra P (ν₀ + ν₂)} (hX : X * Canon.KLR.e P v = X) :
    Canon.KLR.concatUnit P ν₀ (ν₁ + ν₂) *
        (Canon.KLR.juxtapose P ν₀ (ν₁ + ν₂) (1 ⊗ₜ Z) * exchangeTail P ν₀ ν₁ ν₂ X *
            frontLift P ν₀ ν₁ ν₂ u -
          rotatedSum v c * frontLift P ν₀ ν₁ ν₂ d) * blockColumn P ν₀ ν₁ v u =
      Canon.KLR.juxtapose P ν₀ (ν₁ + ν₂) (1 ⊗ₜ Z) * exchangeTail P ν₀ ν₁ ν₂ X *
          frontLift P ν₀ ν₁ ν₂ u -
        rotatedSum v c * frontLift P ν₀ ν₁ ν₂ d := by
  have hcol : blockColumn P ν₀ ν₁ v u * frontLift P ν₀ ν₁ ν₂ u = blockColumn P ν₀ ν₁ v u := by
    rw [blockColumn, mul_assoc, ← frontLift_mul, hu]
  have hR : Canon.KLR.concatUnit P ν₀ (ν₁ + ν₂) * rotatedSum v c = rotatedSum v c := by
    rw [rotatedSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by
      rw [← mul_assoc, Canon.KLR.concatUnit_mul_juxtapose]
  rw [mul_sub, sub_mul]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [← mul_assoc, ← mul_assoc, Canon.KLR.concatUnit_mul_juxtapose, mul_assoc _ _
      (frontLift P ν₀ ν₁ ν₂ u), mul_assoc _ _ (blockColumn P ν₀ ν₁ v u)]
    refine congrArg (_ * ·) ?_
    have h := exchangeTail_mul_frontLift_mul_blockColumn P X v hu
    rwa [hcol, hX] at h
  · rw [← mul_assoc, hR]
    conv_rhs => rw [← rotatedSum_mul_frontLift_mul_blockColumn P c hud,
      blockColumn_mul_frontLift v hud hdu, ← mul_assoc, mul_assoc (rotatedSum v c),
      ← frontLift_mul, hud]

end Generic

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I} {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ} {τ : Equiv.Perm (Fin (m + 2 + 2))}
  {ν ν' : Multiset I} {μr g g₂ : I →₀ ℕ} (hQ : IsParameterPolynomials C Q)
  (hν : Finsupp.toMultiset (μr + g₂) = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
  (hg₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
  (hν' : Finsupp.toMultiset (μr + g) = ν')
  (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
  (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)
  (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
  (hmod : HasCapModules C Q D w lam 0 ν)
  (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
    ν + capContent C w lam (0 : Fin (m + 2 + 1)))

/-- Above, the units of both parts of the cup may be dropped. -/
theorem frontPairClass_units_mul
    (q : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 +
        (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr))) :
    frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
        (Canon.KLR.juxtapose _ _ _ (embedIso hQ.toOther g (redValue_boxColour 0 lam)
            (redUnit hQ.toOther _ g) ⊗ₜ
          (Canon.KLR.weightCast _ (pairsRest_right μr g₂)).symm
            (embedIso hQ.toOther (μr + g₂) (redValue_restColour 0 lam)
              (redUnit hQ.toOther _ (μr + g₂)))) * q) =
      frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂) q := by
  rw [frontPairClass, LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, map_mul,
    ← weightCast_trans (congrArg (_ + ·) (pairsRest_right μr g₂))
      (embedContent_add (0 : Fin (m + 2 + 1)) (μr + g₂) g)
      (Canon.KLR.juxtapose _ _ _ (_ ⊗ₜ (Canon.KLR.weightCast _ (pairsRest_right μr g₂)).symm _)),
    ← juxtapose_weightCast_right (pairsRest_right μr g₂), AlgEquiv.apply_symm_apply, ← boxJoin_tmul]
  exact crossedClass_boxJoin_redUnit_mul hν hg hQ _

variable (tr : Triple (μr + g) (m + 2))
  (φ : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
      ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
    TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1))))
  (hφ : ∀ b, φ b = (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹)
      ((tripleEquiv (lam := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hν').symm tr) b :
    TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1)))))

include hτr hν' hN hbox hrest hmod hφ in
/-- **A juxtaposition carried past the box, under the right part.** -/
theorem frontPairClass_juxtapose_mul_exchangeTail
    (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr))
    (a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2))
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr))
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2))
    (hd : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d *
      frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d) :
    frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
        (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
            (1 ⊗ₜ (z * Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
              (d ⊗ₜ Canon.KLR.e _ f.rightSeq))) *
          exchangeTail (extParams hQ.toOther lam) _ _ _
            (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
              ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ Canon.KLR.e _ f.rightSeq) *
              (Canon.KLR.crossingWord (extParams hQ.toOther lam) _
                  (Canon.KLR.shuffleLetters 0 f.1) *
                Canon.KLR.e _ (pairColumnSeq tr))) *
          frontLift (extParams hQ.toOther lam) _ _ _
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) =
      (op (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d) •
        crossedPartClass (D := D) (lam := lam) (τ := τ) hQ hν hg φ
          (rotatedSum (pairColumnSeq tr) (Pi.single f (a ⊗ₜ z)) *
            frontLift (extParams hQ.toOther lam) _ _ _
              (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb'))).1 := by
  have hu := frontPairUnit_mul_self (lam := lam) (g' := g₂) hQ hτb hτb'
  have hud : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d = d := by
    conv_lhs => rw [← hd, ← mul_assoc, ← mul_assoc, hu]
    exact hd
  have hdu : d * frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d := by
    conv_lhs => rw [← hd, mul_assoc, hu]
    exact hd
  refine Eq.trans ?_ (Eq.symm (show op (φ (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb'
        d)) • op (φ 1) • frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
          (rotatedSum (pairColumnSeq tr) (Pi.single f (a ⊗ₜ z)) *
            frontLift (extParams hQ.toOther lam) _ _ _
              (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) = _ from by
    rw [smul_smul, ← op_mul, ← map_mul, one_mul, hφ, op_placedBox_smul_frontPairClass (D := D) hν hg
      hQ hg₂ (pairsRest_right μr g₂) hτb hτb' hτr (pairColumnSeq tr) tr rfl hN hν' _ d hd,
      rotatedSum_mul_frontLift_mul_blockColumn _ _ hud]))
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans ?_)
  have hmem := juxtapose_mul_exchangeTail_shuffle_sub_mem
    (Y := frontPairKilled lam (μr + g₂) hQ (pairsRest_right μr g₂))
    (mul_mem_map_boxKilledColours (D := D) hg hQ)
    (fun u i hi hu r => mul_e_mem_boxKilledColours_of_head (D := D) hg hQ u i le_rfl hi hu r)
    f a z d (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')
  rw [hdu] at hmem
  have hfix := concatUnit_mul_carried_sub_mul_blockColumn (extParams hQ.toOther lam)
    (Pi.single f (a ⊗ₜ z)) hu hud hdu
    (z * Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (d ⊗ₜ Canon.KLR.e _ f.rightSeq))
    (X := Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
        ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ Canon.KLR.e _ f.rightSeq) *
      (Canon.KLR.crossingWord (extParams hQ.toOther lam) _ (Canon.KLR.shuffleLetters 0 f.1) *
        Canon.KLR.e _ (pairColumnSeq tr)))
    (by rw [mul_assoc, mul_assoc, Canon.KLR.e_mul_self])
  rw [← hfix]
  exact (frontPairClass_eq_zero_iff (D := D) hν hg hQ hg₂ (pairsRest_right μr g₂) hτb hτb' hτr
    (pairColumnSeq tr) tr rfl hN hν' hmod hbox hrest _).2 (hfix.symm ▸ hmem)

end FloerLinks.Webster.CupFirst

end
