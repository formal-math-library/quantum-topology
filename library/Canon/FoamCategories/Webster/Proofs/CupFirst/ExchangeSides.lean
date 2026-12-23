/-
The two sides of the exchange of a cup with a pair, in the colours of the row of the cup.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeColumns
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeMap

/-!
# The two sides of an exchange

Let `τ` bring the second pair of red strands to the first places. The strands beside both pairs
are those beside the first box of either of the two rows without a pair, and in these colours a
diagram beside the cup is, below the exchange, one of the row read in the order of `τ`, with the
diagram of the pair in front.

## Main statements

* `FloerLinks.Webster.CupFirst.embedIso_boxJoin_tail`: a box beside the others, on colours.
* `FloerLinks.Webster.CupFirst.op_restBelow_smul_exchange_frontLift`: the algebra below.
* `FloerLinks.Webster.CupFirst.topValue_boxJoin_smul_exchange`: the algebra above.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redContent Triple extParams redValue)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

attribute [local instance high] instBEqOfDecidableEq

attribute [local instance] instModuleCrossedCup

/-- A diagram on the block with straight strands behind is the exchange of their product. -/
theorem exchangeTail_mul_frontLift_mul_juxtapose {J : Type u} {E : Canon.CartanDatum J}
    {k : Type v} [Field k] {P : Canon.KLRParameters E k} {ν₀ ν₁ ν₂ : J →₀ ℕ}
    (r s : Canon.KLR.KLRAlgebra P (ν₀ + ν₂)) {d u : Canon.KLR.KLRAlgebra P ν₁} (hdu : d * u = d) :
    exchangeTail P ν₀ ν₁ ν₂ r * frontLift P ν₀ ν₁ ν₂ d *
        Canon.KLR.weightCast _ (add_left_comm _ _ _) (Canon.KLR.juxtapose _ _ _ (u ⊗ₜ s)) =
      exchangeTail P ν₀ ν₁ ν₂ (r * s) * frontLift P ν₀ ν₁ ν₂ d := by
  show exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.weightCast P _
        (Canon.KLR.juxtapose P ν₁ (ν₀ + ν₂) (1 ⊗ₜ r)) *
      Canon.KLR.weightCast P _ (Canon.KLR.juxtapose P ν₁ (ν₀ + ν₂) (d ⊗ₜ 1)) * _ =
    exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.weightCast P _
        (Canon.KLR.juxtapose P ν₁ (ν₀ + ν₂) (1 ⊗ₜ (r * s))) *
      Canon.KLR.weightCast P _ (Canon.KLR.juxtapose P ν₁ (ν₀ + ν₂) (d ⊗ₜ 1))
  simp only [mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hdu]

section Colours

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k)

/-- The units of rows with equal labels on a renaming are renamed alike. -/
theorem embedIso_redUnit_congr {n N : ℕ} {L L' : Fin n → I → ℕ} {Lam : Fin N → I → ℕ}
    {f : ℕ ↪ ℕ} {g : I →₀ ℕ} (hf : ∀ c, redValue L c = redValue Lam (f c))
    (hf' : ∀ c, redValue L' c = redValue Lam (f c)) :
    embedIso P g hf (redUnit P L g) = embedIso P g hf' (redUnit P L' g) := by
  rw [redUnit, redUnit, map_sum, map_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [embedIso_e, embedIso_e]

/-- An embedding of diagrams does not depend on the proof that the colours match. -/
theorem embedIso_congr_proof {n N : ℕ} {L : Fin n → I → ℕ} {Lam : Fin N → I → ℕ} {f : ℕ ↪ ℕ}
    {g : I →₀ ℕ} (hf hf' : ∀ c, redValue L c = redValue Lam (f c)) (a : RedAlgebra P L g) :
    embedIso P g hf a = embedIso P g hf' a :=
  rfl

variable {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ} {μr g g₂ : I →₀ ℕ}

/-- The units beside both boxes of two rows are the same colours. -/
theorem tailColours_redUnit_congr {T T' : Fin m → I → ℕ}
    (hT : ∀ c, redValue T c = redValue lam (tailColour m c))
    (hT' : ∀ c, redValue T' c = redValue lam (tailColour m c)) :
    tailColours P lam μr T hT (redUnit P T μr) = tailColours P lam μr T' hT' (redUnit P T' μr) :=
  congrArg (Canon.KLR.weightCast (extParams P lam) (embedContent_tailColour μr))
    (embedIso_redUnit_congr P hT hT')

/-- **A box of the row without the first pair, beside the others.** -/
theorem embedIso_boxJoin_tail
    (hT : ∀ c, redValue ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) c =
      redValue lam (tailColour m c))
    (a : RedAlgebra P (boxLabels (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) g₂)
    (b : RedAlgebra P ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μr) :
    (Canon.KLR.weightCast (extParams P lam) (pairsRest_right μr g₂)).symm
        (embedIso P (μr + g₂) (redValue_restColour 0 lam)
          (boxJoin 0 (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) P μr g₂ (a ⊗ₜ b))) =
      Canon.KLR.juxtapose (extParams P lam) _ _
        (embedIso P g₂ (redValue_restPair (j := pairPlace m) rfl rfl) a ⊗ₜ
          tailColours P lam μr _ hT b) := by
  refine Eq.trans ?_ (AlgEquiv.symm_apply_apply
    (Canon.KLR.weightCast (extParams P lam) (pairsRest_right μr g₂)) _)
  refine congrArg _ (((embedIso_congr_proof P _ _ _).trans
    (embedIso_boxJoin_pair P rfl rfl (pairsRest_right μr g₂) a b)).trans
      (congrArg _ (congrArg _ (congrArg₂ (TensorProduct.tmul k) rfl ?_))))
  have hc : ∀ c : I ⊕ ℕ, strandColour I (restColour (0 : Fin (m + 2 + 1)))
      (strandColour I (restColour (0 : Fin (m + 1))) c) = strandColour I (tailColour m) c :=
    fun c => by
    rcases c with i | c <;> rfl
  have hrest : (embedContent (restColour (0 : Fin (m + 1))) μr m).mapDomain
      (strandColour I (restColour (0 : Fin (m + 2 + 1)))) = embedContent (tailColour m) μr m :=
    (embedContent_tailColour μr).symm
  exact (weightCast_colourIso _ (embedContent_tailColour μr) hrest _ _).symm.trans
    (congrArg (Canon.KLR.weightCast (extParams P lam) (embedContent_tailColour μr))
      (colourIso_embedIso_of_comp P _ (redValue_restColour 0 _) hT hc hrest b))

/-- A juxtaposition of diagrams between units is between units. -/
theorem redUnit_mul_boxJoin_mul_redUnit {L : Fin (m + 2) → I → ℕ}
    {a : RedAlgebra P (boxLabels L (0 : Fin (m + 1))) g}
    {b : RedAlgebra P (L ∘ gapSkip (0 : Fin (m + 1))) μr}
    (ha : redUnit P _ g * a * redUnit P _ g = a)
    (hb : redUnit P _ μr * b * redUnit P _ μr = b) :
    redUnit P L (μr + g) * boxJoin 0 L P μr g (a ⊗ₜ b) * redUnit P L (μr + g) =
      boxJoin 0 L P μr g (a ⊗ₜ b) := by
  obtain ⟨h₁, h₂⟩ := redUnit_boxJoin_redUnit (P := P) (Lam := L) (μ' := μr) (g' := g)
    (j := (0 : Fin (m + 1))) rfl
  conv_lhs => rw [← ha, ← hb, boxJoin_mul_tmul, boxJoin_mul_tmul, ← mul_assoc, ← mul_assoc, h₁,
    mul_assoc _ _ (redUnit P L (μr + g)), h₂, ← boxJoin_mul_tmul, ← boxJoin_mul_tmul, ha, hb]

end Colours

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I} {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ} {τ : Equiv.Perm (Fin (m + 2 + 2))}
  {μ ν ν' : Multiset I} {μr g g₂ : I →₀ ℕ}

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Diagrams beside both boxes with one value in either row. -/
theorem exists_tailColours_eq (hQ : IsParameterPolynomials C Q) (hμ : Finsupp.toMultiset μr = μ)
    {L L' : Fin (m + 2) → I → ℕ}
    (e : L ∘ gapSkip (0 : Fin (m + 1)) = L' ∘ gapSkip (0 : Fin (m + 1)))
    (hT : ∀ c, redValue (L ∘ gapSkip (0 : Fin (m + 1))) c = redValue lam (tailColour m c))
    (hT' : ∀ c, redValue (L' ∘ gapSkip (0 : Fin (m + 1))) c = redValue lam (tailColour m c))
    (b : RedAlgebra hQ.toOther (L' ∘ gapSkip (0 : Fin (m + 1))) μr) :
    ∃ b₂, tailColours hQ.toOther lam μr _ hT
          (redUnit hQ.toOther _ μr * b₂ * redUnit hQ.toOther _ μr) =
        tailColours hQ.toOther lam μr _ hT'
          (redUnit hQ.toOther _ μr * b * redUnit hQ.toOther _ μr) ∧
      topValue Q L' hμ hQ b = relabelEquiv Q e rfl (topValue Q L hμ hQ b₂) := by
  suffices aux : ∀ {T T' : Fin m → I → ℕ} (e : T = T')
      (hT : ∀ c, redValue T c = redValue lam (tailColour m c))
      (hT' : ∀ c, redValue T' c = redValue lam (tailColour m c))
      (b : RedAlgebra hQ.toOther T' μr),
      ∃ b₂, tailColours hQ.toOther lam μr T hT
            (redUnit hQ.toOther _ μr * b₂ * redUnit hQ.toOther _ μr) =
          tailColours hQ.toOther lam μr T' hT'
            (redUnit hQ.toOther _ μr * b * redUnit hQ.toOther _ μr) ∧
        (TensorProductAlgebra.otherEquiv hQ T' hμ).symm
            (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther T' μr b)) =
          relabelEquiv Q e rfl ((TensorProductAlgebra.otherEquiv hQ T hμ).symm
            (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther T μr b₂))) from
    aux e hT hT' b
  intro T T' e hT hT' b
  subst e
  exact ⟨b, rfl, rfl⟩

section Class

variable (hQ : IsParameterPolynomials C Q) (hν : Finsupp.toMultiset (μr + g₂) = ν)
  (hν' : Finsupp.toMultiset (μr + g) = ν')
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
  (hg₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
  (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
    ν + capContent C w lam (0 : Fin (m + 2 + 1)))
  (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
  (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)

include hν' hg₂ hN in
/-- **The algebra below, with any diagram of the pair in front.** -/
theorem op_restBelow_smul_exchange_frontLift
    {c : RedAlgebra hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (μr + g)}
    (hc : redUnit hQ.toOther _ (μr + g) * c * redUnit hQ.toOther _ (μr + g) = c)
    {d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2)}
    (hd : d * frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d) :
    op (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg₂ hQ c :
        TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1)))) •
      frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
        (exchangeTail (extParams hQ.toOther lam) _ _ _
            (leftColours hQ.toOther μr g (redValue_frontRest hτr)
              (redUnit hQ.toOther _ (μr + g))) *
          frontLift (extParams hQ.toOther lam) _ _ _ d) =
      frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
        (exchangeTail (extParams hQ.toOther lam) _ _ _
            (leftColours hQ.toOther μr g (redValue_frontRest hτr) c) *
          frontLift (extParams hQ.toOther lam) _ _ _ d) := by
  refine (op_restBelow_smul_frontPairClass hν hg hQ hg₂ (pairsRest_right μr g₂) hτb hτb' hτr hN
    hν' (pairsRest_left μr g).symm c _).trans (congrArg _ ?_)
  rw [hc, show Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_left μr g).symm
      (embedIso hQ.toOther (μr + g) (redValue_frontRest hτr) c) =
    leftColours hQ.toOther μr g (redValue_frontRest hτr) c from rfl]
  refine (exchangeTail_mul_frontLift_mul_juxtapose _ _ hd).trans ?_
  refine congrArg₂ HMul.hMul (congrArg _ ?_) rfl
  refine (map_mul (leftColours hQ.toOther μr g (redValue_frontRest hτr)) _ c).symm.trans
    (congrArg _ ?_)
  rw [← hc, ← mul_assoc, ← mul_assoc, (Canon.Stendhal.isIdempotentElem_redUnit _ _ (μr + g)).eq]

omit [Fintype I] [NeZero D] in
/-- The complement of the units of the box is killed. -/
theorem one_sub_mem_cupBoxKilled :
    1 - embedIso hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam)
      (redUnit hQ.toOther (boxLabels lam (0 : Fin (m + 2 + 1))) g) ∈
        cupBoxKilled C Q D w hg hQ := by
  refine ⟨1 - redUnit hQ.toOther _ g, mem_boxKilledColours.2 fun b => ?_,
    (map_sub (embedIso hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam)) 1 _).trans
      (congrArg (· - _) (map_one _))⟩
  rw [← cornerValue_redUnit_mul, ← mul_assoc, mul_sub, mul_one,
    (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq, sub_self, zero_mul, map_zero]
  exact zero_mem _

variable (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
  (hmod : HasCapModules C Q D w lam 0 ν)

include hbox hrest hmod in
/-- **The algebra above, past the exchange.** -/
theorem topValue_boxJoin_smul_exchange
    (hT : ∀ c, redValue ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) c =
      redValue lam (tailColour m c))
    {a : RedAlgebra hQ.toOther (boxLabels (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
      g₂} (ha : redUnit hQ.toOther _ g₂ * a * redUnit hQ.toOther _ g₂ = a)
    {y₂ : RedAlgebra hQ.toOther
      ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μr}
    (hy₂ : redUnit hQ.toOther _ μr * y₂ * redUnit hQ.toOther _ μr = y₂)
    {y₀ : RedAlgebra hQ.toOther
      (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μr}
    (hy₀ : redUnit hQ.toOther _ μr * y₀ * redUnit hQ.toOther _ μr = y₀)
    (hy : tailColours hQ.toOther lam μr _ hT y₂ =
      tailColours hQ.toOther lam μr _ (redValue_tailColour (redValue_frontRest hτr)) y₀) :
    topValue Q lam hν hQ (boxJoin 0 (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g₂
        (a ⊗ₜ y₂)) •
      frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
        (exchangeTail (extParams hQ.toOther lam) _ _ _
            (leftColours hQ.toOther μr g (redValue_frontRest hτr)
              (redUnit hQ.toOther _ (μr + g))) *
          frontLift (extParams hQ.toOther lam) _ _ _
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) =
      frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
        (exchangeTail (extParams hQ.toOther lam) _ _ _
            (leftColours hQ.toOther μr g (redValue_frontRest hτr)
              (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
                (redUnit hQ.toOther _ g ⊗ₜ y₀))) *
          frontLift (extParams hQ.toOther lam) _ _ _
            (embedIso hQ.toOther g₂ (redValue_restPair (j := pairPlace m) rfl rfl) a)) := by
  have hu : embedIso hQ.toOther g₂ (redValue_restPair (j := pairPlace m) rfl rfl)
      (redUnit hQ.toOther (boxLabels (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) g₂) =
        frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' :=
    embedIso_redUnit_congr hQ.toOther _ _
  refine (topValue_smul_exchange hν hg hQ (pairsRest_right μr g₂) hmod hbox hrest le_rfl
    (x := tailColours hQ.toOther lam μr _ hT y₂)
    (d := embedIso hQ.toOther g₂ (redValue_restPair (j := pairPlace m) rfl rfl) a) ?_ ?_ _).trans ?_
  · rw [← hu, ← map_mul]
    refine congrArg _ ?_
    conv_lhs => rw [← ha, mul_assoc, (Canon.Stendhal.isIdempotentElem_redUnit _ _ g₂).eq]
    exact ha
  · rw [redUnit_mul_boxJoin_mul_redUnit hQ.toOther ha hy₂]
    exact embedIso_boxJoin_tail hQ.toOther hT a y₂
  have hU₀ : embedIso hQ.toOther g (redValue_boxColour_zero (redValue_frontRest hτr))
      (redUnit hQ.toOther
        (boxLabels ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) g) =
      embedIso hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam)
        (redUnit hQ.toOther (boxLabels lam (0 : Fin (m + 2 + 1))) g) :=
    embedIso_redUnit_congr hQ.toOther _ _
  have hsplit : Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
        ((1 : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
          (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)) ⊗ₜ
          tailColours hQ.toOther lam μr _ hT y₂) *
          leftColours hQ.toOther μr g (redValue_frontRest hτr) (redUnit hQ.toOther _ (μr + g)) =
      Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          ((1 - embedIso hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam)
            (redUnit hQ.toOther (boxLabels lam (0 : Fin (m + 2 + 1))) g)) ⊗ₜ
              tailColours hQ.toOther lam μr _ hT y₂) *
          leftColours hQ.toOther μr g (redValue_frontRest hτr) (redUnit hQ.toOther _ (μr + g)) +
        leftColours hQ.toOther μr g (redValue_frontRest hτr)
          (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
            (redUnit hQ.toOther _ g ⊗ₜ y₀)) := by
    have hB := redUnit_mul_boxJoin_mul_redUnit (g := g) hQ.toOther
      (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (a := redUnit hQ.toOther _ g)
      (by rw [(Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq,
        (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq]) hy₀
    have hX : boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
          (redUnit hQ.toOther _ g ⊗ₜ y₀) * redUnit hQ.toOther _ (μr + g) =
        boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
          (redUnit hQ.toOther _ g ⊗ₜ y₀) := by
      conv_lhs => rw [← hB, mul_assoc, (Canon.Stendhal.isIdempotentElem_redUnit _ _ (μr + g)).eq]
      exact hB
    rw [show Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
        (((1 : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
          (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)) -
          embedIso hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam)
            (redUnit hQ.toOther (boxLabels lam (0 : Fin (m + 2 + 1))) g)) ⊗ₜ
          tailColours hQ.toOther lam μr _ hT y₂) =
        Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          (1 ⊗ₜ tailColours hQ.toOther lam μr _ hT y₂) -
        leftColours hQ.toOther μr g (redValue_frontRest hτr)
          (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
            (redUnit hQ.toOther _ g ⊗ₜ y₀)) by
      rw [TensorProduct.sub_tmul, map_sub, leftColours_boxJoin, hU₀, hy], sub_mul,
      ← map_mul (leftColours hQ.toOther μr g (redValue_frontRest hτr)), hX, sub_add_cancel]
  rw [hsplit, map_add, add_mul, map_add,
    frontPairClass_exchangeTail_eq_zero hν hg hQ (pairsRest_right μr g₂) hmod hbox hrest le_rfl
      (one_sub_mem_cupBoxKilled hQ hg) _ _ _, zero_add]

end Class

end FloerLinks.Webster.CupFirst

end
