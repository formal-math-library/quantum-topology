/-
The exchange of a cup with a pair, as diagrams below a cup above crossed red strands.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedSides
import Canon.FoamCategories.Webster.Proofs.RedKLR.ExchangeSlide

/-!
# The exchange of a cup with a pair

A diagram of the box at the first place and the strands behind a pair is carried past the box by
the exchange word, with a diagram of the pair in front below. In the cup above crossed red strands
this is zero when the box kills it, the box below gives a diagram of the pair, and the algebra
above slides down past the exchange.

## Main statements

* `FloerLinks.Webster.CupFirst.frontPairClass_exchangeTail_eq_zero`: what the box kills gives
  zero.
* `FloerLinks.Webster.CupFirst.exchange_frontLift_eq`: the box below.
* `FloerLinks.Webster.CupFirst.topValue_smul_exchange`: the algebra above.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redContent Triple extParams redQuotientMap)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedStrip (colourValue blockMap blockUnit)
open scoped TensorProduct Classical

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

attribute [local instance high] instBEqOfDecidableEq

attribute [local instance] instModuleCrossedCup

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] {w : List I}
  [Fact (IsParameterPolynomials C Q)]

section Exchange

variable {J : Type u} {E : Canon.CartanDatum J} {k' : Type v} [Field k']
  {P : Canon.KLRParameters E k'} {ν₀ ν₁ ν₂ : J →₀ ℕ}
  {X : Submodule k' (Canon.KLR.KLRAlgebra P ν₀)}

/-- Killed on the left above, killed past the exchange. -/
theorem exchangeTail_juxtapose_mul_mem_killed (hX : ∀ x ∈ X, ∀ r, x * r ∈ X)
    (hJ : ∀ (u : Canon.KLR.Seq ν₀) (i : J), ν₁ i ≠ 0 → u.1.head? = some i →
      ∀ r, r * Canon.KLR.e P u ∈ X)
    (d : Canon.KLR.KLRAlgebra P ν₁) {a : Canon.KLR.KLRAlgebra P ν₀} (ha : a ∈ X)
    (b : Canon.KLR.KLRAlgebra P ν₂) (r : Canon.KLR.KLRAlgebra P (ν₀ + ν₂)) :
    exchangeTail P ν₀ ν₁ ν₂ (Canon.KLR.juxtapose P _ _ (a ⊗ₜ b) * r) * frontLift P ν₀ ν₁ ν₂ d ∈
      juxtaposeKilled X (⊥ : Submodule k' (Canon.KLR.KLRAlgebra P (ν₁ + ν₂))) := by
  set z := Canon.KLR.juxtapose P _ _ (a ⊗ₜ b) * r with hz
  have hsum : z = ∑ v, Canon.KLR.concatUnit P _ _ * z * Canon.KLR.e P v := by
    rw [← Finset.mul_sum, Canon.KLR.sum_e, mul_one, hz, ← mul_assoc,
      Canon.KLR.concatUnit_mul_juxtapose]
  rw [hsum, map_sum, Finset.sum_mul]
  refine sum_mem fun v _ => exchangeTail_mem_killed hX hJ
    (Y₀ := (⊥ : Submodule k' (Canon.KLR.KLRAlgebra P ν₂))) (fun y hy b => ?_) d
    (fun g y hy => ?_) ?_
  · rw [(Submodule.mem_bot k').1 hy, zero_mul]
    exact zero_mem _
  · rw [(Submodule.mem_bot k').1 hy, TensorProduct.tmul_zero, map_zero]
    exact zero_mem _
  rw [hz, ← mul_assoc, Canon.KLR.concatUnit_mul_juxtapose, mul_assoc]
  refine Submodule.subset_span ⟨_, _, ?_, rfl⟩
  exact (congrArg (· ⊗ₜ[k'] _) ((Submodule.Quotient.mk_eq_zero _).2 ha)).trans
    (TensorProduct.zero_tmul _ _)

/-- The exchange of a straight sequence. -/
theorem exchangeTail_e (v : Canon.KLR.Seq (ν₀ + ν₂)) :
    exchangeTail P ν₀ ν₁ ν₂ (Canon.KLR.e P v) =
      exchangeWord P ν₀ ν₁ ν₂ * frontColumn P ν₁ v := by
  show exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.weightCast P _ (Canon.KLR.juxtapose P ν₁ (ν₀ + ν₂)
    (1 ⊗ₜ Canon.KLR.e P v)) = _
  rw [← Canon.KLR.sum_e (P := P) (ν := ν₁), TensorProduct.sum_tmul, map_sum, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
  rw [Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e]
  rfl

/-- The exchange word begins with juxtapositions. -/
theorem concatUnit_mul_exchangeWord :
    Canon.KLR.concatUnit P ν₀ (ν₁ + ν₂) * exchangeWord P ν₀ ν₁ ν₂ =
      exchangeWord P ν₀ ν₁ ν₂ := by
  rw [exchangeWord, ← mul_assoc, ← Canon.KLR.juxtapose_one, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]

/-- Only juxtapositions are exchanged. -/
theorem exchangeTail_concatUnit_mul (r : Canon.KLR.KLRAlgebra P (ν₀ + ν₂)) :
    exchangeTail P ν₀ ν₁ ν₂ (Canon.KLR.concatUnit P ν₀ ν₂ * r) = exchangeTail P ν₀ ν₁ ν₂ r := by
  have hmul : ∀ x y, exchangeTail P ν₀ ν₁ ν₂ (x * y) = exchangeTail P ν₀ ν₁ ν₂ x *
      Canon.KLR.weightCast P (add_left_comm ν₁ ν₀ ν₂)
        (Canon.KLR.juxtapose P ν₁ (ν₀ + ν₂) (1 ⊗ₜ y)) := fun x y => by
    show exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.weightCast P _
        (Canon.KLR.juxtapose P ν₁ (ν₀ + ν₂) (1 ⊗ₜ (x * y))) =
      exchangeWord P ν₀ ν₁ ν₂ * Canon.KLR.weightCast P _
        (Canon.KLR.juxtapose P ν₁ (ν₀ + ν₂) (1 ⊗ₜ x)) * _
    simp only [mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  conv_rhs => rw [← one_mul r, ← Canon.KLR.sum_e (P := P) (ν := ν₀ + ν₂), Finset.sum_mul, map_sum]
  conv_lhs => rw [← one_mul r, ← Canon.KLR.sum_e (P := P) (ν := ν₀ + ν₂), ← mul_assoc,
    Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hmul (Canon.KLR.concatUnit P ν₀ ν₂ * Canon.KLR.e P v), hmul (Canon.KLR.e P v), hmul,
    exchangeTail_e]
  refine congrArg (· * _) ?_
  have e' : Canon.KLR.weightCast P (add_left_comm ν₁ ν₀ ν₂)
      (Canon.KLR.juxtapose P ν₁ (ν₀ + ν₂) (1 ⊗ₜ Canon.KLR.e P v)) = frontColumn P ν₁ v := by
    rw [← Canon.KLR.sum_e (P := P) (ν := ν₁), TensorProduct.sum_tmul, map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by
      rw [Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e]; rfl
  have e₀ : exchangeTail P ν₀ ν₁ ν₂ (Canon.KLR.concatUnit P ν₀ ν₂) =
      exchangeWord P ν₀ ν₁ ν₂ * tailLift P ν₀ ν₁ ν₂ 1 := by
    rw [← Canon.KLR.juxtapose_one]
    rfl
  rw [e', e₀, frontColumn, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => exchangeWord_mul_tailLift_one t v

/-- The exchange of a sum of straight sequences, over a diagram of the block. -/
theorem exchangeTail_sum_e_mul_frontLift {ι : Type*} [Fintype ι]
    (v : ι → Canon.KLR.Seq (ν₀ + ν₂)) {x : Canon.KLR.KLRAlgebra P (ν₀ + ν₂)}
    (hx : x = ∑ i, Canon.KLR.e P (v i)) (d : Canon.KLR.KLRAlgebra P ν₁) :
    exchangeTail P ν₀ ν₁ ν₂ x * frontLift P ν₀ ν₁ ν₂ d =
      ∑ i, Canon.KLR.concatUnit P _ _ * exchangeWord P ν₀ ν₁ ν₂ *
        (frontColumn P ν₁ (v i) * frontLift P ν₀ ν₁ ν₂ d) := by
  subst hx
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [concatUnit_mul_exchangeWord, ← mul_assoc, exchangeTail_e]

/-- **A diagram of the block and the strands behind it slides down past the exchange.** -/
theorem juxtapose_mul_exchangeTail_sub_mem_all (hX : ∀ x ∈ X, ∀ r, x * r ∈ X)
    (hJ : ∀ (u : Canon.KLR.Seq ν₀) (i : J), ν₁ i ≠ 0 → u.1.head? = some i →
      ∀ r, r * Canon.KLR.e P u ∈ X)
    (x : Canon.KLR.KLRAlgebra P ν₂) {u d : Canon.KLR.KLRAlgebra P ν₁} (hdu : d * u = d)
    (r : Canon.KLR.KLRAlgebra P (ν₀ + ν₂)) :
    Canon.KLR.juxtapose P ν₀ (ν₁ + ν₂) (1 ⊗ₜ Canon.KLR.juxtapose P ν₁ ν₂ (d ⊗ₜ x)) *
          (exchangeTail P ν₀ ν₁ ν₂ r * frontLift P ν₀ ν₁ ν₂ u) -
        exchangeTail P ν₀ ν₁ ν₂ (Canon.KLR.juxtapose P ν₀ ν₂ (1 ⊗ₜ x) * r) *
          frontLift P ν₀ ν₁ ν₂ d ∈
      juxtaposeKilled X (⊥ : Submodule k' (Canon.KLR.KLRAlgebra P (ν₁ + ν₂))) := by
  have hr : Canon.KLR.concatUnit P ν₀ ν₂ * r =
      ∑ v, Canon.KLR.concatUnit P ν₀ ν₂ * r * Canon.KLR.e P v := by
    rw [← Finset.mul_sum, Canon.KLR.sum_e, mul_one]
  rw [← exchangeTail_concatUnit_mul r, show Canon.KLR.juxtapose P ν₀ ν₂ (1 ⊗ₜ x) * r =
      Canon.KLR.juxtapose P ν₀ ν₂ (1 ⊗ₜ x) * (Canon.KLR.concatUnit P ν₀ ν₂ * r) by
        rw [← mul_assoc, Canon.KLR.juxtapose_mul_concatUnit],
    hr, map_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, map_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact sum_mem fun v _ => by
    rw [← mul_assoc]
    exact juxtapose_mul_exchangeTail_sub_mem hX hJ x hdu v r

end Exchange

section Class

variable {l : ℕ} {lam : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g g' : I →₀ ℕ} {j : Fin (l + 1)}
  {τ : Equiv.Perm (Fin (l + 2))} {e : I ⊕ ℕ →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)
  (he : embedContent (boxColour j) g' 2 + e = embedContent (restColour (0 : Fin (l + 1))) μ l)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The sequences of an order together are idempotent. -/
theorem sum_orderSeq_mul_self :
    (∑ z : Triple (μ + g) (l + 2), Canon.KLR.e (extParams hQ.toOther lam) (orderSeq (μ + g) τ z)) *
        ∑ z : Triple (μ + g) (l + 2), Canon.KLR.e _ (orderSeq (μ + g) τ z) =
      ∑ z : Triple (μ + g) (l + 2), Canon.KLR.e _ (orderSeq (μ + g) τ z) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single z]
  · exact Canon.KLR.e_mul_self _ _
  · exact fun z' _ hne => Canon.KLR.e_mul_of_ne _
      fun e => hne (orderSeq_injective (μ + g) τ e).symm
  · simp

/-- Below, only the sequences of the order matter. -/
theorem crossedClass_mul_sum_orderSeq (r : RedAlgebra hQ.toOther lam (μ + g)) :
    crossedClass (D := D) hν hg hQ τ (r * ∑ z, Canon.KLR.e _ (orderSeq (μ + g) τ z)) =
      crossedClass (D := D) hν hg hQ τ r := by
  show prodTmul (cupBimodule C Q D w lam 0 ν)
      (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0)) _
        (crossedDiagram hν hg hQ τ _) =
    prodTmul (cupBimodule C Q D w lam 0 ν)
      (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0)) _
        (crossedDiagram hν hg hQ τ r)
  refine congrArg _ (braidingValue_injective hν hg hQ τ ?_)
  rw [braidingValue_crossedDiagram, braidingValue_crossedDiagram, orderedValue_apply,
    orderedValue_apply, blockUnit, blockUnit, orderUnit, orderUnit]
  simp only [← map_mul]
  refine congrArg _ (congrArg _ ?_)
  rw [mul_assoc, sum_orderSeq_mul_self]

variable (hmod : HasCapModules C Q D w lam 0 ν)
  (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (l + 1)) c))

include hmod hbox hrest in
/-- What the box kills above gives zero, whatever stands below. -/
theorem frontPairClass_juxtapose_mul_eq_zero
    {a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (l + 1))) g 2)}
    (ha : a ∈ (boxKilledColours hQ.toOther lam 0 g (boxSubmodule C Q D w lam hg hQ)).map
      (embedIso hQ.toOther g (redValue_boxColour 0 lam)).toLinearMap)
    (b : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g' 2 + e))
    (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _) :
    frontPairClass (D := D) (τ := τ) hν hg hQ he
      (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (a ⊗ₜ b) * r) = 0 := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lam) (embedContent_add (0 : Fin (l + 1)) μ g)
  set S := ∑ z : Triple (μ + g) (l + 2),
    Canon.KLR.e (extParams hQ.toOther lam) (orderSeq (μ + g) τ z) with hS
  set y := Canon.KLR.weightCast (extParams hQ.toOther lam)
    (congrArg (embedContent (boxColour (0 : Fin (l + 1))) g 2 + ·) he)
    (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (a ⊗ₜ b) * r) with hy
  show crossedClass hν hg hQ τ (Canon.KLR.weightCast _ _ _) = 0
  rw [show Canon.KLR.weightCast (extParams hQ.toOther lam) _ _ = φ y from
    (weightCast_trans _ _ _).symm, ← crossedClass_mul_sum_orderSeq, ← hS, ← φ.apply_symm_apply S,
    ← map_mul, ← crossedClass_weightCast_restTop_mul,
    crossedClass_eq_zero_iff hν hg hQ hmod hbox hrest (y * φ.symm S) Finset.univ
      (by rw [mul_assoc, ← map_mul, sum_orderSeq_mul_self])]
  rw [← mul_assoc, hy, map_mul]
  refine mul_mem_juxtaposeKilled _ _ (?_ : restTop lam μ g hQ * (_ * _) ∈ _) _
  rw [← mul_assoc]
  refine mul_mem_juxtaposeKilled _ _ ?_ _
  have hcast : ∀ {e' : I ⊕ ℕ →₀ ℕ} (h : embedContent (boxColour j) g' 2 + e = e'),
      Canon.KLR.weightCast (extParams hQ.toOther lam)
          (congrArg (embedContent (boxColour (0 : Fin (l + 1))) g 2 + ·) h)
          (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (a ⊗ₜ b)) =
        Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          (a ⊗ₜ Canon.KLR.weightCast (extParams hQ.toOther lam) h b) := fun h => by
    subst h
    rfl
  rw [hcast he, restTop, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine Submodule.subset_span ⟨_, 1, ?_, (mul_one _).symm⟩
  exact (congrArg (· ⊗ₜ[k] _) ((Submodule.Quotient.mk_eq_zero _).2 ha)).trans
    (TensorProduct.zero_tmul _ _)

include hmod hbox hrest in
/-- What is killed in the left part alone gives zero. -/
theorem frontPairClass_eq_zero_of_mem
    {y : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _}
    (hy : y ∈ juxtaposeKilled
      ((boxKilledColours hQ.toOther lam 0 g (boxSubmodule C Q D w lam hg hQ)).map
        (embedIso hQ.toOther g (redValue_boxColour 0 lam)).toLinearMap)
      (⊥ : Submodule k (Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
        (embedContent (boxColour j) g' 2 + e)))) :
    frontPairClass (D := D) (τ := τ) hν hg hQ he y = 0 := by
  induction hy using Submodule.span_induction with
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]
  | mem y hy =>
    obtain ⟨c, r, hc, rfl⟩ := hy
    rw [← LinearMap.mem_ker, TensorProduct.map_ker (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _)] at hc
    obtain ⟨c₁, ⟨a₁, rfl⟩, c₂, ⟨a₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    clear hc
    rw [map_add, add_mul, map_add]
    have h₁ : LinearMap.lTensor _ (⊥ : Submodule k (Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
        (embedContent (boxColour j) g' 2 + e))).subtype a₁ = 0 := by
      rw [Subsingleton.elim (Submodule.subtype _) 0, LinearMap.lTensor_zero, LinearMap.zero_apply]
    rw [h₁, map_zero, zero_mul, map_zero, zero_add]
    induction a₂ using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, add_mul, ha, ha', add_zero]
    | tmul x b =>
      obtain ⟨x, hx⟩ := x
      exact frontPairClass_juxtapose_mul_eq_zero hν hg hQ he hmod hbox hrest hx b r

include hmod hbox hrest in
/-- **What the box kills gives zero past the exchange.** -/
theorem frontPairClass_exchangeTail_eq_zero (hj : 2 ≤ (j : ℕ))
    {a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (l + 1))) g 2)}
    (ha : a ∈ (boxKilledColours hQ.toOther lam 0 g (boxSubmodule C Q D w lam hg hQ)).map
      (embedIso hQ.toOther g (redValue_boxColour 0 lam)).toLinearMap)
    (b : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) e)
    (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _)
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g' 2)) :
    frontPairClass (D := D) (τ := τ) hν hg hQ he
      (exchangeTail (extParams hQ.toOther lam) _ _ _
          (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (a ⊗ₜ b) * r) *
        frontLift (extParams hQ.toOther lam) _ _ _ d) = 0 := by
  refine frontPairClass_eq_zero_of_mem hν hg hQ he hmod hbox hrest
    (exchangeTail_juxtapose_mul_mem_killed ?_
      (fun u i hi hu r => mul_e_mem_boxKilledColours_of_head hg hQ u i hj hi hu r) d ha b r)
  rintro _ ⟨x, hx, rfl⟩ y
  obtain ⟨y, rfl⟩ := (embedIso hQ.toOther g (redValue_boxColour 0 lam)).surjective y
  exact ⟨x * y, mul_mem_boxKilledColours hx y, map_mul (embedIso hQ.toOther g _) x y⟩

variable (hg' : Finsupp.toMultiset g' = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)))
  (hτb : τ⁻¹ 0 = j.castSucc) (hτb' : τ⁻¹ 1 = j.succ)
  (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (l + 1)) c) = gapSkip j c) {ν' : Multiset I} {μ' : I →₀ ℕ}
  (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)) = ν + capContent C w lam 0)
  (hν' : Finsupp.toMultiset μ' = ν')
  (h : embedContent (restColour j) μ' l = embedContent (boxColour (0 : Fin (l + 1))) g 2 + e)

include hν hg he hN hν' hg' h hτr in
/-- **A diagram of the pair below the exchange is one of the box below.** -/
theorem exchange_frontLift_eq
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g' 2))
    (hd : frontPairUnit lam g' j τ hQ hτb hτb' * d * frontPairUnit lam g' j τ hQ hτb hτb' = d) :
    frontPairClass (D := D) (τ := τ) hν hg hQ he
        (exchangeTail (extParams hQ.toOther lam) _ _ _ (Canon.KLR.weightCast _ h
            (embedIso hQ.toOther μ' (redValue_frontRest hτr) (redUnit hQ.toOther _ μ'))) *
          frontLift (extParams hQ.toOther lam) _ _ _ d) =
      op (hN ▸ boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν' (frontPairValue C Q w lam j τ hQ hg' hτb hτb' d) :
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0)) •
        frontPairClass (D := D) (τ := τ) hν hg hQ he
          (exchangeTail (extParams hQ.toOther lam) _ _ _ (Canon.KLR.weightCast _ h
              (embedIso hQ.toOther μ' (redValue_frontRest hτr) (redUnit hQ.toOther _ μ'))) *
            frontLift (extParams hQ.toOther lam) _ _ _
              (frontPairUnit lam g' j τ hQ hτb hτb')) := by
  have hu := frontPairUnit_mul_self (lam := lam) (g' := g') hQ hτb hτb'
  have hud : frontPairUnit lam g' j τ hQ hτb hτb' * d = d := by
    conv_lhs => rw [← hd, ← mul_assoc, ← mul_assoc, hu]
    exact hd
  let v (z : Triple μ' l) : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 + e) :=
    ⟨(embedSeq (restColour j) μ' z).1,
      (embedSeq (restColour j) μ' z).2.trans (congrArg _ h)⟩
  have hsum : Canon.KLR.weightCast (extParams hQ.toOther lam) h
        (embedIso hQ.toOther μ' (redValue_frontRest hτr) (redUnit hQ.toOther _ μ')) =
      ∑ z, Canon.KLR.e (extParams hQ.toOther lam) (v z) := by
    rw [redUnit, map_sum, map_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [embedIso_e, Canon.KLR.weightCast_e]; rfl
  have key : ∀ d₀, _ = _ := fun d₀ =>
    exchangeTail_sum_e_mul_frontLift (P := extParams hQ.toOther lam)
      (ν₁ := embedContent (boxColour j) g' 2) v hsum d₀
  rw [key d, key, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h' := frontPairClass_mul_frontLift (D := D) hν hg hQ hg' he hτb hτb' hτr (v z) z rfl hN hν'
    (exchangeWord (extParams hQ.toOther lam) _ _ e) d hd
  rw [blockColumn] at h'
  refine Eq.trans (congrArg _ ?_) h'
  simp only [mul_assoc, ← frontLift_mul, hud]

include hν hg he hmod hbox hrest in
/-- **A diagram beside the cup acts as one below the exchange.** -/
theorem topValue_smul_exchange (hj : 2 ≤ (j : ℕ))
    {c : RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1))) μ}
    {x : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) e}
    {u d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g' 2)}
    (hdu : d * u = d)
    (hc : (Canon.KLR.weightCast _ he).symm (embedIso hQ.toOther μ (redValue_restColour 0 lam)
        (redUnit hQ.toOther _ μ * c * redUnit hQ.toOther _ μ)) =
      Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (d ⊗ₜ x))
    (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (l + 1))) g 2 + e)) :
    topValue Q lam hν hQ c • frontPairClass (D := D) (τ := τ) hν hg hQ he
        (exchangeTail (extParams hQ.toOther lam) _ _ _ r *
          frontLift (extParams hQ.toOther lam) _ _ _ u) =
      frontPairClass (D := D) (τ := τ) hν hg hQ he
        (exchangeTail (extParams hQ.toOther lam) _ _ _
            (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (1 ⊗ₜ x) * r) *
          frontLift (extParams hQ.toOther lam) _ _ _ d) := by
  rw [← frontPairClass_rest_mul, hc, ← sub_eq_zero, ← map_sub]
  refine frontPairClass_eq_zero_of_mem hν hg hQ he hmod hbox hrest
    (juxtapose_mul_exchangeTail_sub_mem_all ?_
      (fun u i hi hu r => mul_e_mem_boxKilledColours_of_head hg hQ u i hj hi hu r) x hdu r)
  rintro _ ⟨a, ha, rfl⟩ y
  obtain ⟨y, rfl⟩ := (embedIso hQ.toOther g (redValue_boxColour 0 lam)).surjective y
  exact ⟨a * y, mul_mem_boxKilledColours ha y, map_mul (embedIso hQ.toOther g _) a y⟩

end Class

end FloerLinks.Webster.CupFirst

end
