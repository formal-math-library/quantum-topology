/-
The cup at the last place is induced from its box and the strands beside it.
-/
import Canon.FoamCategories.Webster.Proofs.CupLast.Frame
import Canon.FoamCategories.Webster.Proofs.CupSlide.CupMaps
import Canon.FoamCategories.Webster.Proofs.OrderStrips.BoxExchange
import Canon.FoamCategories.Webster.Proofs.RedKLR.MiddleSpans
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockPull

/-!
# The cup at the last place as an induced module

A diagram of all strands, read in the block of all orders behind the cup at each arrangement,
gives a map onto the bimodule of the cup. It kills exactly what the induction from the module of
the box and the other strands modulo the cut kills, so the cup is that induced module, and the
algebra below acts through the block.

## Main definitions

* `FloerLinks.Webster.CupLast.blockBelow`: a diagram of all strands, below the cup.
* `FloerLinks.Webster.CupLast.cupValue`: the map onto the cup.

## Main statements

* `FloerLinks.Webster.CupLast.exists_inducedBridge`: the identification.
-/

noncomputable section

universe u v

open MulOpposite
open scoped TensorProduct Classical

namespace FloerLinks.Webster.CupLast

open FoamCat.Webster KLR KLR.CupCap KLR.StendhalTriple
open Canon.Stendhal (finP finColour extParams redUnit)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open FloerLinks.Webster.RedCut (redColours orderList cutMap cutIdeal)

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
  tensorLeftModule tensorRightModule

/-- Lifts of the killed diagrams in the middle above any give lifts of all they span. -/
theorem exists_lift_of_middleKilled {J : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum J}
    {P : Canon.KLRParameters D k} {ν₁ ν₂ ν₃ : J →₀ ℕ} {A B M : Type*} [Ring A]
    [Algebra k A] [Ring B]
    [Algebra k B] [AddCommGroup M] {X : Submodule k (Canon.KLR.KLRAlgebra P ν₂)}
    (π : A →ₙ+* B) (hπ : ∀ (c : k) r, π (c • r) = c • π r) (cls : A →+ M)
    (G : Canon.KLR.KLRAlgebra P (ν₁ + (ν₂ + ν₃)) →ₐ[k] B) (b : B)
    (h : ∀ p ∈ X, ∀ r, ∃ R, (∀ c : k, cls (c • R) = 0) ∧ π R = b * G (inMiddle ν₁ ν₃ p * r))
    {y} (hy : y ∈ middleKilled ν₁ ν₃ X) :
    ∃ R, (∀ c : k, cls (c • R) = 0) ∧ π R = b * G y := by
  let S : Submodule k (Canon.KLR.KLRAlgebra P (ν₁ + (ν₂ + ν₃))) :=
    { carrier := {y | ∃ R, (∀ c : k, cls (c • R) = 0) ∧ π R = b * G y}
      zero_mem' := ⟨0, fun c => by rw [smul_zero, map_zero], by simp⟩
      add_mem' := fun {y y'} ⟨R, hR, he⟩ ⟨R', hR', he'⟩ => ⟨R + R',
        fun c => by rw [smul_add, map_add, hR, hR', add_zero],
        by rw [map_add, he, he', map_add, mul_add]⟩
      smul_mem' := fun a y ⟨R, hR, he⟩ => ⟨a • R, fun c => by rw [smul_smul]; exact hR _,
        by rw [hπ, he, map_smul, mul_smul_comm]⟩ }
  exact (middleKilled_le (S := S) h) hy

/-- A diagram times an element of the corner has the class moved by that element. -/
theorem op_smul_inducedClass {A R N : Type u} [Ring A] [Ring R] {f : A} {e : R}
    {hf : IsIdempotentElem f} {he : IsIdempotentElem e} {j : A →ₙ+* R} [AddCommGroup N]
    [Module hf.Cornerᵐᵒᵖ N] (m₀ : N) (a : he.Corner) (z : R) :
    inducedClass (hf := hf) (j := j) (he := he) m₀ (z * cornerVal a) =
      op a • inducedClass (hf := hf) (j := j) (he := he) m₀ z := by
  show BalancedTensorProduct.tmulHom _ _ _ _ _ = op a • BalancedTensorProduct.tmulHom _ _ _ _ _
  rw [smul_tmul_right]
  refine congrArg _ (Strip.ext ?_)
  rw [val_stripBelow, Strip.val_op_smul, val_stripBelow, NonUnitalRingHom.id_apply]
  simp only [mul_assoc, cornerVal_mul_self, mul_cornerVal, unop_op]

variable {I : Type u} [Fintype I] {l : ℕ} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w₀ : List I}
  (hQ : IsParameterPolynomials C Q) (lam : Fin (l + 2) → I → ℕ) {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (hg : Finsupp.toMultiset g = capContent C w₀ lam (Fin.last l))

omit [Fact (IsParameterPolynomials C Q)] in
/-- Diagrams modulo the cut are killed in the block. -/
theorem toBlock_eq_zero_of_mem_cutIdeal {z : WholeAlgebra hQ lam μ g}
    (hz : z ∈ cutIdeal (finP hQ.toOther lam) (redColours I (l + 2)) _) :
    toBlock hQ.toOther lam (size_add μ g) z = 0 :=
  (congrArg (RedCut.cutProj hQ.toOther lam (size_add μ g)) (RedCut.cutMap_eq_zero.2 hz)).trans
    (map_zero _)

omit [Fact (IsParameterPolynomials C Q)] in
/-- What vanishes modulo the cut beside the box vanishes in the block. -/
theorem toBlock_lastBlock_eq_zero
    (a : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g))
    {x : Canon.KLR.SizeAlgebra (finP hQ.toOther lam) (Canon.KLR.size (restWeight l μ))}
    (hx : x ∈ cutIdeal (finP hQ.toOther lam) (redColours I (l + 2)) _) :
    toBlock hQ.toOther lam (size_add μ g)
      (lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ) (a ⊗ₜ[k] x)) = 0 := by
  have hsplit : lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ) (a ⊗ₜ[k] x) =
      (∑ s : Canon.KLR.Seq (endsWeight l g),
          appendStrands (finP hQ.toOther lam) (restWeight l μ) s x) *
        lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ) (a ⊗ₜ[k] 1) := by
    rw [show (∑ s : Canon.KLR.Seq (endsWeight l g),
        appendStrands (finP hQ.toOther lam) (restWeight l μ) s x) =
        lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ)
          ((∑ s : Canon.KLR.Seq (endsWeight l g), Canon.KLR.e (finP hQ.toOther lam) s) ⊗ₜ[k] x) by
        rw [TensorProduct.sum_tmul, map_sum]
        exact Finset.sum_congr rfl fun s _ => rfl,
      Canon.KLR.sum_e, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [hsplit, map_mul, toBlock_eq_zero_of_mem_cutIdeal hQ lam
    (sum_mem fun s _ => appendStrands_mem_cutIdeal hx), zero_mul]

/-- A diagram of all strands, read below the cup. -/
def blockBelow : WholeAlgebra hQ lam μ g →+
    TensorProductAlgebra Q lam (ν + capContent C w₀ lam (Fin.last l)) :=
  AddMonoidHom.mk' (fun z => (algebraValue hQ lam
      (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1 (eq_comp_one lam)).symm
    (IsIdempotentElem.Corner.mk' _ (toBlock hQ.toOther lam (size_add μ g) z))) fun z z' => by
    rw [← map_add]
    exact congrArg _ (IsIdempotentElem.Corner.val_injective (by simp [mul_add, add_mul]))

omit [Fact (IsParameterPolynomials C Q)] in
/-- The idempotent of all strands is that of the block. -/
theorem toBlock_wholeIdem : toBlock hQ.toOther lam (size_add μ g) (wholeIdem hQ lam μ g) =
    blockUnit hQ.toOther lam (μ + g) 1 := by
  rw [← toBlock_orderIdem (P := hQ.toOther) (lam := lam) (size_add μ g) 1, orderList_one]

omit [Fact (IsParameterPolynomials C Q)] in
/-- Its value in the block. -/
theorem val_algebraValue_blockBelow (z : WholeAlgebra hQ lam μ g) :
    (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1 (eq_comp_one lam)
        (blockBelow hQ lam hν hg z)).val =
      toBlock hQ.toOther lam (size_add μ g)
        (wholeIdem hQ lam μ g * z * wholeIdem hQ lam μ g) := by
  rw [blockBelow, AddMonoidHom.mk'_apply, RingEquiv.apply_symm_apply,
    IsIdempotentElem.Corner.val_mk', map_mul, map_mul, toBlock_wholeIdem]

omit [Fact (IsParameterPolynomials C Q)] in
/-- It is multiplicative through the idempotent of all strands. -/
theorem blockBelow_mul (p q : WholeAlgebra hQ lam μ g) :
    blockBelow hQ lam hν hg (p * wholeIdem hQ lam μ g * q) =
      blockBelow hQ lam hν hg p * blockBelow hQ lam hν hg q := by
  refine (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1
    (eq_comp_one lam)).injective (IsIdempotentElem.Corner.val_injective ?_)
  rw [RingEquiv.map_mul, IsIdempotentElem.Corner.val_mul,
    val_algebraValue_blockBelow, val_algebraValue_blockBelow, val_algebraValue_blockBelow,
    ← map_mul (toBlock hQ.toOther lam (size_add μ g))]
  refine congrArg _ ?_
  simp only [mul_assoc]
  rw [← mul_assoc (wholeIdem hQ lam μ g) (wholeIdem hQ lam μ g),
    (isIdempotentElem_wholeIdem hQ lam μ g).eq]

/-- The idempotent of an arrangement with the ends behind. -/
abbrev arrIdem (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) : WholeAlgebra hQ lam μ g :=
  lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ)
    (endsIdem hQ lam g ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- An arrangement lies below the order of the other strands. -/
theorem E_restSeq_mul_restIdem (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1 * restIdem hQ lam μ =
        Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1 ∧
      restIdem hQ lam μ * Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1 =
        Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1 :=
  ⟨(E_mul_cornerIdem _ _).trans (if_pos (restSeq_mem_orderLists hν t)),
    (cornerIdem_mul_E _ _).trans (if_pos (restSeq_mem_orderLists hν t))⟩

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The juxtaposition of two diagrams of the parts lies below all strands in their order. -/
theorem lastBlock_mul_wholeIdem
    {c : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g) ⊗[k]
      Canon.KLR.SizeAlgebra (finP hQ.toOther lam) (Canon.KLR.size (restWeight l μ))}
    (hc : c * pairIdem hQ lam μ g = c) :
    lastBlock (finP hQ.toOther lam) _ _ c * wholeIdem hQ lam μ g =
      lastBlock (finP hQ.toOther lam) _ _ c := by
  conv_lhs => rw [← hc, map_mul, mul_assoc, lastBlock_mul_orderIdem.1, ← map_mul, hc]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The idempotent of all strands absorbs the juxtapositions. -/
theorem wholeIdem_mul_lastBlock
    {c : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g) ⊗[k]
      Canon.KLR.SizeAlgebra (finP hQ.toOther lam) (Canon.KLR.size (restWeight l μ))}
    (hc : pairIdem hQ lam μ g * c = c) :
    wholeIdem hQ lam μ g * lastBlock (finP hQ.toOther lam) _ _ c =
      lastBlock (finP hQ.toOther lam) _ _ c := by
  conv_lhs => rw [← hc, map_mul, ← mul_assoc, lastBlock_mul_orderIdem.2, ← map_mul, hc]

omit [Fact (IsParameterPolynomials C Q)] in
/-- A diagram of the box behind an arrangement, in the block. -/
theorem val_blockBelow_box (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν)
    {a : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g)}
    (h₁ : endsIdem hQ lam g * a = a) (h₂ : a * endsIdem hQ lam g = a) :
    (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1 (eq_comp_one lam)
        (blockBelow hQ lam hν hg (lastBlock (finP hQ.toOther lam) _ _
          (a ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1)))).val =
      CupMiddle.placedBox hQ.toOther lam (1 : Equiv.Perm (Fin (l + 2))) (backPlace t) hg
        (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg)
        (boxColours hQ.toOther lam g a) := by
  rw [val_algebraValue_blockBelow,
    wholeIdem_mul_lastBlock hQ lam (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, h₁, (E_restSeq_mul_restIdem hQ lam hν t).2]),
    lastBlock_mul_wholeIdem hQ lam (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, h₂, (E_restSeq_mul_restIdem hQ lam hν t).1]),
    toBlock_lastBlock lam hν hg (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) t a]

variable (hcap : HasCapModules C Q D w₀ lam (Fin.last l) ν)

variable (C Q D w₀) in
/-- The class of the cup behind an arrangement. -/
abbrev backClass (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    (cupBimodule C Q D w₀ lam (Fin.last l) ν).carrier :=
  gapClass C Q D w₀ lam (Fin.last l) t ((backPlace t).pos + (Fin.last l : ℕ))

omit [Fintype I] in
include hcap in
/-- The middle arrangements fix the class. -/
theorem op_smul_backClass (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν)
    (z : TensorProductAlgebra Q lam (ν + capContent C w₀ lam (Fin.last l))) :
    op (capIdem C Q w₀ (backPlace t) * z) •
        backClass C Q D w₀ lam t =
      op z • backClass C Q D w₀ lam t := by
  have h : op (1 - capIdem C Q w₀ (backPlace t)) • backClass C Q D w₀ lam t =
      0 := (op_smul_gapClass_eq_zero_iff hcap (backPlace t) _).2
    (Submodule.subset_span (Or.inl rfl))
  rw [op_sub, sub_smul, op_one, one_smul, sub_eq_zero] at h
  rw [op_mul, mul_smul, ← h]

include hcap in
/-- The ends in their order fix the class. -/
theorem op_blockBelow_arrIdem_smul (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    op (blockBelow hQ lam hν hg (arrIdem hQ lam hν t)) •
        backClass C Q D w₀ lam t =
      backClass C Q D w₀ lam t := by
  have hidem := isIdempotentElem_endsIdem hQ lam g
  rw [← op_smul_backClass lam hcap,
    show capIdem C Q w₀ (backPlace t) * blockBelow hQ lam hν hg (arrIdem hQ lam hν t) =
      capIdem C Q w₀ (backPlace t) by
    refine (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1
      (eq_comp_one lam)).injective (IsIdempotentElem.Corner.val_injective ?_)
    rw [RingEquiv.map_mul, IsIdempotentElem.Corner.val_mul,
      CupMiddle.val_algebraValue_capIdem hg _ hQ (eq_comp_one lam) (backPlace t),
      val_blockBelow_box hQ lam hν hg t hidem.eq hidem.eq, ← CupMiddle.placedBox_mul,
      boxColours_blockOrder lam g (eq_comp_one lam),
      ← map_mul (CupMiddle.pairEquiv _ g hQ.toOther (eq_comp_one lam)),
      CupMiddle.middleUnit_mul_redUnit],
    ← mul_one (capIdem C Q w₀ (backPlace t)), op_smul_backClass lam hcap, op_one, one_smul]

include hcap in
/-- A killed diagram of the box kills the class. -/
theorem op_blockBelow_box_smul (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν)
    {a : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g)}
    (h₁ : endsIdem hQ lam g * a = a) (h₂ : a * endsIdem hQ lam g = a)
    (ha : boxColours hQ.toOther lam g a ∈
      CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam)) :
    op (blockBelow hQ lam hν hg (lastBlock (finP hQ.toOther lam) _ _
      (a ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1))) •
        backClass C Q D w₀ lam t = 0 := by
  obtain ⟨r, hr⟩ := (CupMiddle.pairEquiv (1 : Equiv.Perm (Fin (l + 2))) g hQ.toOther
    (eq_comp_one lam)).surjective (boxColours hQ.toOther lam g a)
  rw [← hr, CupMiddle.pairEquiv_mem_pairKilled] at ha
  have hru : redUnit hQ.toOther (boxLabels lam (Fin.last l)) g * r *
      redUnit hQ.toOther (boxLabels lam (Fin.last l)) g = r :=
    (CupMiddle.pairEquiv (1 : Equiv.Perm (Fin (l + 2))) g hQ.toOther (eq_comp_one lam)).injective
      (by
        rw [map_mul (CupMiddle.pairEquiv _ g hQ.toOther (eq_comp_one lam)),
          map_mul (CupMiddle.pairEquiv _ g hQ.toOther (eq_comp_one lam)),
          ← boxColours_blockOrder lam g (eq_comp_one lam), hr,
          ← map_mul (boxColours hQ.toOther lam g), ← map_mul (boxColours hQ.toOther lam g), h₁, h₂])
  obtain ⟨v, hv⟩ := (StendhalAlgebra.otherEquiv hQ (capPair lam (Fin.last l)) hg).surjective
    (cornerValue hQ.toOther (boxLabels lam (Fin.last l)) g r)
  obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q _ v
  have hkill : insertDiagram (backPlace t) v ∈ boxKilled C Q D w₀ (backPlace t) := by
    refine Submodule.subset_span (Or.inr ⟨v, ?_, rfl⟩)
    refine (toOther_mem_boxRelations_iff hg hQ (StendhalAlgebra.mk Q _ v)).1 ?_
    rw [← CupFirst.coe_boxSubmodule]
    show StendhalAlgebra.otherEquiv hQ (capPair lam (Fin.last l)) hg (StendhalAlgebra.mk Q _ v) ∈
      CupFirst.boxSubmodule C Q D w₀ lam hg hQ
    rw [hv, ← mul_one r]
    exact CupFirst.mem_boxKilledColours.1 ha 1
  rw [← op_smul_backClass lam hcap,
    show capIdem C Q w₀ (backPlace t) * blockBelow hQ lam hν hg (lastBlock (finP hQ.toOther lam) _ _
        (a ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1)) =
      capIdem C Q w₀ (backPlace t) * insertDiagram (backPlace t) v from
    (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1
      (eq_comp_one lam)).injective (IsIdempotentElem.Corner.val_injective (by
        rw [RingEquiv.map_mul, IsIdempotentElem.Corner.val_mul,
          CupMiddle.val_capIdem_mul_insertDiagram hg _ hQ (eq_comp_one lam) (backPlace t) v
            (hv.symm : cornerValue hQ.toOther _ g r = _),
          CupMiddle.val_capIdem_mul_gapMap_inMiddle,
          CupMiddle.val_algebraValue_capIdem hg _ hQ (eq_comp_one lam) (backPlace t),
          val_blockBelow_box hQ lam hν hg t h₁ h₂, ← CupMiddle.placedBox_mul, ← hr,
          ← map_mul (CupMiddle.pairEquiv _ g hQ.toOther (eq_comp_one lam)), hru])),
    op_smul_backClass lam hcap]
  exact (op_smul_gapClass_eq_zero_iff hcap (backPlace t) _).2 hkill

variable (D) in
/-- A diagram of all strands below the cup. -/
def cupValue : WholeAlgebra hQ lam μ g →+ (cupBimodule C Q D w₀ lam (Fin.last l) ν).carrier :=
  AddMonoidHom.mk' (fun z => ∑ t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν,
      op (blockBelow hQ lam hν hg (arrIdem hQ lam hν t * z)) • backClass C Q D w₀ lam t)
    fun z z' => by
      rw [← Finset.sum_add_distrib]
      simp only [mul_add, map_add, op_add, add_smul]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Different arrangements are orthogonal. -/
theorem arrIdem_mul_arrIdem (s t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    arrIdem hQ lam (g := g) hν s * arrIdem hQ lam hν t =
      if s = t then arrIdem hQ lam hν t else 0 := by
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, (isIdempotentElem_endsIdem hQ lam g).eq]
  rcases eq_or_ne s t with rfl | hne
  · rw [if_pos rfl, (isIdempotentElem_E _).eq]
  · rw [if_neg hne, E_mul_E, if_neg fun h => hne (restSeq_injective hν (Canon.KLR.Seq.ext h)),
      TensorProduct.tmul_zero, map_zero]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The arrangements add up to the idempotent of the pair. -/
theorem sum_arrIdem : ∑ t, arrIdem hQ lam (g := g) hν t =
    lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ) (pairIdem hQ lam μ g) :=
  (lastBlock_orderIdem_eq_sum lam hν (endsIdem hQ lam g)).symm

include hcap in
/-- Every element of the cup is the value of a diagram. -/
theorem cupValue_surjective : Function.Surjective (cupValue D hQ lam hν hg) := fun x => by
  choose c hc using fun t => exists_idem_smul_eq_op_smul_gapClass hcap (backPlace t) x
  have hlift : ∀ a : RedStrip.CutBlock hQ.toOther lam (μ + g),
      ∃ r, toBlock hQ.toOther lam (size_add μ g) r = a := fun a => by
    obtain ⟨r, hr⟩ := RedCut.cutMap_surjective
      (RedCut.blockValue hQ.toOther lam (size_add μ g) a)
    exact ⟨r, (congrArg (RedCut.cutProj hQ.toOther lam (size_add μ g)) hr).trans
      (RedCut.cutProj_blockValue _ a)⟩
  choose r hr using fun t => hlift (algebraValue hQ lam
    (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1 (eq_comp_one lam) (c t)).val
  have hβ : ∀ t, blockBelow hQ lam hν hg (r t) = c t := fun t => by
    rw [blockBelow, AddMonoidHom.mk'_apply, hr, RingEquiv.symm_apply_eq]
    exact IsIdempotentElem.Corner.val_injective (by
      rw [IsIdempotentElem.Corner.val_mk', IsIdempotentElem.Corner.mul_val,
        IsIdempotentElem.Corner.val_mul_self])
  refine ⟨∑ t, arrIdem hQ lam hν t * r t, ?_⟩
  conv_rhs => rw [← one_smul (TensorProductAlgebra Q (lam ∘ gapSkip (Fin.last l)) ν) x,
    ← TensorProductAlgebra.sum_idem Q, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single t (fun s _ hs => by
      rw [← mul_assoc, arrIdem_mul_arrIdem, if_neg hs.symm, zero_mul]) (by simp),
    ← mul_assoc, arrIdem_mul_arrIdem, if_pos rfl,
    show arrIdem hQ lam hν t = arrIdem hQ lam hν t * wholeIdem hQ lam μ g from
      (lastBlock_mul_wholeIdem hQ lam (by
        rw [Algebra.TensorProduct.tmul_mul_tmul, (isIdempotentElem_endsIdem hQ lam g).eq,
          (E_restSeq_mul_restIdem hQ lam hν t).1])).symm,
    blockBelow_mul, op_mul, mul_smul, op_blockBelow_arrIdem_smul hQ lam hν hg hcap, hβ]
  exact (hc t).symm

variable {hf : IsIdempotentElem (pairIdem hQ lam μ g)}

include hcap in
/-- What kills the generator kills the values. -/
theorem cupValue_lastBlock_mul_eq_zero (a : hf.Corner)
    (ha : blockAct (isIdempotentElem_endsIdem hQ lam g) (isIdempotentElem_restIdem hQ lam μ)
      (BoxModule C Q hQ lam g D w₀ hg) (RestStrip hQ lam μ) (cornerVal a)
      (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) = 0)
    (z : WholeAlgebra hQ lam μ g) :
    cupValue D hQ lam hν hg
      (lastBlock (finP hQ.toOther lam) _ _ (cornerVal a) * z) = 0 := by
  let p := (cornerAct (k := k) (isIdempotentElem_endsIdem hQ lam g)
    (BoxModule C Q hQ lam g D w₀ hg)).flip (boxGen C Q hQ lam g D w₀ hg)
  let q := (cornerAct (k := k) (isIdempotentElem_restIdem hQ lam μ) (RestStrip hQ lam μ)).flip
    (restGen hQ lam μ)
  let S := {c | ∃ u v, (p u = 0 ∨ q v = 0) ∧ u ⊗ₜ[k] v = c}
  have hmap : ∀ c, blockAct (isIdempotentElem_endsIdem hQ lam g)
      (isIdempotentElem_restIdem hQ lam μ) (BoxModule C Q hQ lam g D w₀ hg) (RestStrip hQ lam μ) c
      (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) = TensorProduct.map p q c := fun c => by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c c' hc hc' => rw [map_add, LinearMap.add_apply, hc, hc', map_add]
    | tmul u v => rw [blockAct_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]; rfl
  have hspan : cornerVal a ∈ Submodule.span k S := by
    rw [← Submodule.Quotient.mk_eq_zero]
    refine eq_zero_of_map_eq_zero p q (Submodule.span k S).mkQ
      (fun u v h => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span
        ⟨u, v, Or.inl h, rfl⟩))
      (fun u v h => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span
        ⟨u, v, Or.inr h, rfl⟩)) ?_
    rw [← hmap]
    exact ha
  have key : ∀ c ∈ Submodule.span k S, ∀ (b : k) (z : WholeAlgebra hQ lam μ g),
      cupValue D hQ lam hν hg (lastBlock (finP hQ.toOther lam) _ _
        (pairIdem hQ lam μ g * (b • c) * pairIdem hQ lam μ g) * z) = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | zero => intro b z; simp
    | add c c' _ _ hc hc' =>
      intro b z
      rw [smul_add, mul_add, add_mul, map_add, add_mul, map_add, hc, hc', add_zero]
    | smul b' c _ hc => intro b z; rw [smul_smul]; exact hc _ z
    | mem c hc =>
      intro b z
      obtain ⟨u, v, huv, rfl⟩ := hc
      rw [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      set A := endsIdem hQ lam g * (b • u) * endsIdem hQ lam g with hA
      set B := restIdem hQ lam μ * v * restIdem hQ lam μ with hB
      have hA₁ : endsIdem hQ lam g * A = A := by
        simp only [hA, ← mul_assoc, (isIdempotentElem_endsIdem hQ lam g).eq]
      have hA₂ : A * endsIdem hQ lam g = A := by
        simp only [hA, mul_assoc, (isIdempotentElem_endsIdem hQ lam g).eq]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hA₁]
      rcases huv with hu | hv
      · have hA' : boxColours hQ.toOther lam g A ∈
            CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam) := by
          refine (cornerAct_boxGen_eq_zero_iff C Q hQ lam g D w₀ hg (b • u)).1 ?_
          show p (b • u) = 0
          rw [map_smul, hu, smul_zero]
        rw [show A ⊗ₜ[k] (Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1 * B) =
            (A ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1) *
              (endsIdem hQ lam g ⊗ₜ[k] B) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, hA₂],
          map_mul (lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ)), mul_assoc,
          ← lastBlock_mul_wholeIdem hQ lam (c := A ⊗ₜ[k] _) (by
            rw [Algebra.TensorProduct.tmul_mul_tmul, hA₂,
              (E_restSeq_mul_restIdem hQ lam hν t).1]),
          blockBelow_mul, op_mul, mul_smul,
          op_blockBelow_box_smul hQ lam hν hg hcap t hA₁ hA₂ hA', smul_zero]
      · have hB' : cutMap (finP hQ.toOther lam) (redColours I (l + 2)) _ B = 0 :=
          (cornerAct_restGen_eq_zero_iff hQ lam μ v).1 hv
        rw [show blockBelow hQ lam hν hg (lastBlock (finP hQ.toOther lam) _ _
            (A ⊗ₜ[k] (Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1 * B)) * z) =
          0 from (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1
            (eq_comp_one lam)).injective (IsIdempotentElem.Corner.val_injective (by
              rw [val_algebraValue_blockBelow, map_mul, map_mul, map_mul,
                toBlock_lastBlock_eq_zero hQ lam A
                  (Ideal.mul_mem_left _ _ (RedCut.cutMap_eq_zero.1 hB')),
                zero_mul, mul_zero, zero_mul, map_zero, IsIdempotentElem.Corner.val_zero])),
          op_zero, zero_smul]
  have h := key _ hspan 1 z
  rwa [one_smul, mul_cornerVal, cornerVal_mul_self] at h

omit [Fact (IsParameterPolynomials C Q)] in
/-- The scalars pass to the block. -/
theorem toBlock_smul (c : k) (r : WholeAlgebra hQ lam μ g) :
    toBlock hQ.toOther lam (size_add μ g) (c • r) =
      c • toBlock hQ.toOther lam (size_add μ g) r := by
  show RedCut.cutProj hQ.toOther lam (size_add μ g) (cutMap _ _ _ (c • r)) = _
  rw [RedCut.cutMap_smul, map_smul]
  rfl

include hcap in
/-- Where the value at an arrangement vanishes, that part is killed below the maximum. -/
theorem blockBelow_mem_boxKilled {z : WholeAlgebra hQ lam μ g}
    (hz : cupValue D hQ lam hν hg z = 0) (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    blockBelow hQ lam hν hg (arrIdem hQ lam hν t * z) ∈ boxKilled C Q D w₀ (backPlace t) := by
  rw [← op_smul_gapClass_eq_zero_iff hcap]
  have h := congrArg (TensorProductAlgebra.idem Q (lam ∘ gapSkip (Fin.last l)) t • ·) hz
  rw [smul_zero] at h
  refine Eq.trans ?_ h
  show _ = TensorProductAlgebra.idem Q (lam ∘ gapSkip (Fin.last l)) t • ∑ s, _
  have hzero : ∀ s, s ≠ t → TensorProductAlgebra.idem Q (lam ∘ gapSkip (Fin.last l)) t •
      backClass C Q D w₀ lam s = 0 := fun s hs =>
    (congrArg (TensorProductAlgebra.idem Q (lam ∘ gapSkip (Fin.last l)) t • ·)
      (idem_smul_gapClass (C := C) (D := D) (w := w₀) s _).symm).trans
      ((smul_smul _ _ _).trans (by
        rw [TensorProductAlgebra.idem_mul_idem_of_ne Q _ hs.symm, zero_smul]))
  rw [Finset.smul_sum, Finset.sum_eq_single t (fun s _ hs => by
    rw [smul_comm, hzero s hs, smul_zero]) (by simp), smul_comm]
  exact congrArg _ (idem_smul_gapClass t _).symm

/-- The class reads a diagram below the idempotent of all strands. -/
theorem inducedClass_mul_wholeIdem (z : WholeAlgebra hQ lam μ g) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
      (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
      (RestStrip hQ lam μ)
    inducedClass (hf := hf)
      (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
      (he := isIdempotentElem_wholeIdem hQ lam μ g)
      (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) z =
    inducedClass (hf := hf)
      (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
      (he := isIdempotentElem_wholeIdem hQ lam μ g)
      (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) (z * wholeIdem hQ lam μ g) :=
  let := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
    (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
    (RestStrip hQ lam μ)
  congrArg (BalancedTensorProduct.tmulHom _ _ _ _) (Strip.ext (by
    rw [val_stripBelow, val_stripBelow]
    simp only [mul_assoc, (isIdempotentElem_wholeIdem hQ lam μ g).eq]))

include hg in
/-- What the box kills, before any diagrams, kills the class. -/
theorem inducedClass_lastBlock_tmul_eq_zero
    {a : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g)}
    (ha : boxColours hQ.toOther lam g a ∈
      CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam))
    (b : Canon.KLR.SizeAlgebra (finP hQ.toOther lam) (Canon.KLR.size (restWeight l μ)))
    (w : WholeAlgebra hQ lam μ g) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
      (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
      (RestStrip hQ lam μ)
    inducedClass (hf := hf)
      (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
      (he := isIdempotentElem_wholeIdem hQ lam μ g)
      (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) 
      (lastBlock (finP hQ.toOther lam) _ _ (a ⊗ₜ[k] b) * w) = 0 := by
  let := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
    (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
    (RestStrip hQ lam μ)
  refine inducedClass_lastBlock_mul_eq_zero (by convert filter_endsWeight g)
    (by convert filter_restWeight μ) ?_ _ _ _ _
    (Or.inl fun d => cornerAct_boxGen_eq_zero hQ lam g hg ha d) w
  rw [← orderList_one]
  exact (List.nodup_finRange (l + 2)).map fun a b h => by simpa using Sum.inr_injective h

/-- The middle arrangements of the box, among the ends. -/
def backMiddle : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g) :=
  (boxColours hQ.toOther lam g).symm (CupMiddle.pairEquiv (1 : Equiv.Perm (Fin (l + 2))) g
    hQ.toOther (eq_comp_one lam) (CupMiddle.middleUnit C Q w₀ lam (Fin.last l) hg hQ))

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Its value on coloured strands. -/
theorem boxColours_backMiddle : boxColours hQ.toOther lam g (backMiddle hQ lam hg) =
    CupMiddle.pairEquiv (1 : Equiv.Perm (Fin (l + 2))) g hQ.toOther (eq_comp_one lam)
      (CupMiddle.middleUnit C Q w₀ lam (Fin.last l) hg hQ) :=
  (boxColours hQ.toOther lam g).apply_symm_apply _

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- It lies below the order of the ends. -/
theorem backMiddle_mul_endsIdem :
    backMiddle hQ lam hg * endsIdem hQ lam g = backMiddle hQ lam hg :=
  (boxColours hQ.toOther lam g).injective (by
    rw [map_mul (boxColours hQ.toOther lam g), boxColours_blockOrder lam g (eq_comp_one lam),
      boxColours_backMiddle, ← map_mul (CupMiddle.pairEquiv _ g hQ.toOther (eq_comp_one lam)),
      CupMiddle.middleUnit_mul_redUnit])

omit [Fact (IsParameterPolynomials C Q)] in
/-- Below the middle arrangements, an arrangement reads in the block as placed in the middle. -/
theorem placedBox_backMiddle_mul (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν)
    (z : WholeAlgebra hQ lam μ g) :
    CupMiddle.placedBox hQ.toOther lam (1 : Equiv.Perm (Fin (l + 2))) (backPlace t) hg
        (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg)
        (boxColours hQ.toOther lam g (backMiddle hQ lam hg)) *
      (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1
        (eq_comp_one lam) (capIdem C Q w₀ (backPlace t) *
          blockBelow hQ lam hν hg (arrIdem hQ lam hν t * z))).val =
      toBlock hQ.toOther lam (size_add μ g) (lastBlock (finP hQ.toOther lam) _ _
        (backMiddle hQ lam hg ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam)
          (restSeq hν t).1) * z * wholeIdem hQ lam μ g) := by
  have h₁ : wholeIdem hQ lam μ g * arrIdem hQ lam hν t = arrIdem hQ lam hν t :=
    wholeIdem_mul_lastBlock hQ lam (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, (isIdempotentElem_endsIdem hQ lam g).eq,
        (E_restSeq_mul_restIdem hQ lam hν t).2])
  have h₂ : lastBlock (finP hQ.toOther lam) _ _
      (backMiddle hQ lam hg ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1) *
        arrIdem hQ lam hν t = lastBlock (finP hQ.toOther lam) _ _
      (backMiddle hQ lam hg ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam)
        (restSeq hν t).1) := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, backMiddle_mul_endsIdem,
      (isIdempotentElem_E _).eq]
  rw [RingEquiv.map_mul, IsIdempotentElem.Corner.val_mul,
    CupMiddle.val_algebraValue_capIdem hg _ hQ (eq_comp_one lam) (backPlace t),
    ← boxColours_backMiddle hQ lam hg, ← mul_assoc, ← CupMiddle.placedBox_mul,
    ← map_mul (boxColours hQ.toOther lam g), show
      backMiddle hQ lam hg * backMiddle hQ lam hg = backMiddle hQ lam hg from
      (boxColours hQ.toOther lam g).injective (by
        rw [map_mul (boxColours hQ.toOther lam g), boxColours_backMiddle,
          ← map_mul (CupMiddle.pairEquiv _ g hQ.toOther (eq_comp_one lam)),
          CupMiddle.middleUnit_mul_middleUnit]),
    val_algebraValue_blockBelow,
    ← toBlock_lastBlock lam hν hg (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) t
      (backMiddle hQ lam hg),
    ← map_mul (toBlock hQ.toOther lam (size_add μ g))]
  refine congrArg _ ?_
  rw [← mul_assoc, ← mul_assoc (wholeIdem hQ lam μ g), h₁, ← mul_assoc, h₂]

include hν in
/-- What is killed in the middle, below the middle arrangements, lifts to what is killed by the
induction. -/
theorem exists_lift_middleKilled (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) {y}
    (hy : y ∈ middleKilled (CupMiddle.gapLeft (1 : Equiv.Perm (Fin (l + 2))) (backPlace t))
      (CupMiddle.gapRight (1 : Equiv.Perm (Fin (l + 2))) (backPlace t))
      (CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
      (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
      (RestStrip hQ lam μ)
    ∃ R : WholeAlgebra hQ lam μ g, (∀ c : k, inducedClass (hf := hf)
        (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
        (he := isIdempotentElem_wholeIdem hQ lam μ g)
        (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) (c • R) = 0) ∧
      toBlock hQ.toOther lam (size_add μ g) R =
        CupMiddle.placedBox hQ.toOther lam (1 : Equiv.Perm (Fin (l + 2))) (backPlace t) hg
            (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg)
            (boxColours hQ.toOther lam g (backMiddle hQ lam hg)) *
          CupMiddle.gapMap lam (1 : Equiv.Perm (Fin (l + 2))) hQ.toOther (backPlace t) hg
            (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) y := by
  let := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
    (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
    (RestStrip hQ lam μ)
  refine exists_lift_of_middleKilled (toBlock hQ.toOther lam (size_add μ g)) (toBlock_smul hQ lam)
    (inducedClass (hf := hf)
      (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
      (he := isIdempotentElem_wholeIdem hQ lam μ g)
      (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ))
    (CupMiddle.gapMap lam (1 : Equiv.Perm (Fin (l + 2))) hQ.toOther (backPlace t) hg
      (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg)) _ (fun p hp r => ?_) hy
  obtain ⟨R, hR⟩ : ∃ R, toBlock hQ.toOther lam (size_add μ g) R =
      CupMiddle.gapMap lam (1 : Equiv.Perm (Fin (l + 2))) hQ.toOther
      (backPlace t) hg (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) r := by
    obtain ⟨R, hR⟩ := RedCut.cutMap_surjective (RedCut.blockValue hQ.toOther lam (size_add μ g)
      (CupMiddle.gapMap lam (1 : Equiv.Perm (Fin (l + 2))) hQ.toOther (backPlace t) hg
        (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) r))
    exact ⟨R, (congrArg (RedCut.cutProj hQ.toOther lam (size_add μ g)) hR).trans
      (RedCut.cutProj_blockValue _ _)⟩
  refine ⟨lastBlock (finP hQ.toOther lam) _ _
    ((boxColours hQ.toOther lam g).symm (boxColours hQ.toOther lam g (backMiddle hQ lam hg) * p)
      ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1) * R,
    fun c => ?_, ?_⟩
  · rw [← mul_smul_comm]
    refine inducedClass_lastBlock_tmul_eq_zero hQ lam hg ?_ _ _
    rw [AlgEquiv.apply_symm_apply, boxColours_backMiddle]
    obtain ⟨p, rfl⟩ := (CupMiddle.pairEquiv (1 : Equiv.Perm (Fin (l + 2))) g hQ.toOther
      (eq_comp_one lam)).surjective p
    rw [← map_mul (CupMiddle.pairEquiv _ g hQ.toOther (eq_comp_one lam)),
      CupMiddle.pairEquiv_mem_pairKilled]
    exact CupMiddle.middleUnit_mul_mem hg hQ ((CupMiddle.pairEquiv_mem_pairKilled hg hQ _).1 hp)
  · rw [map_mul (toBlock hQ.toOther lam (size_add μ g)), hR,
      toBlock_lastBlock lam hν hg (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg),
      AlgEquiv.apply_symm_apply, map_mul (CupMiddle.gapMap lam _ hQ.toOther _ hg _), ← mul_assoc,
      CupMiddle.placedBox_mul_inMiddle]

/-- What is killed below the maximum is killed by the induction. -/
theorem inducedClass_middle_eq_zero {z : WholeAlgebra hQ lam μ g}
    (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν)
    (hbox : blockBelow hQ lam hν hg (arrIdem hQ lam hν t * z) ∈ boxKilled C Q D w₀ (backPlace t)) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
      (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
      (RestStrip hQ lam μ)
    inducedClass (hf := hf)
      (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
      (he := isIdempotentElem_wholeIdem hQ lam μ g)
      (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) (lastBlock (finP hQ.toOther lam) _ _
        (backMiddle hQ lam hg ⊗ₜ[k]
          Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1) * z) = 0 := by
  let := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
    (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
    (RestStrip hQ lam μ)
  obtain ⟨y, hy, hye⟩ := CupMiddle.val_capIdem_mul_mem hg
    (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) hQ (eq_comp_one lam) (backPlace t) hbox
  rw [AlgHom.toLinearMap_apply] at hye
  obtain ⟨R, hR, hRπ⟩ := exists_lift_middleKilled (hf := hf) hQ lam hν hg t hy
  rw [hye, placedBox_backMiddle_mul hQ lam hν hg t z] at hRπ
  have h1 := hR 1
  rw [one_smul] at h1
  refine (inducedClass_mul_wholeIdem hQ lam hg _).trans ?_
  have h2 := inducedClass_eq_zero_of_toBlock (D := D) (hf := hf) hQ lam g hg
    (sub_eq_zero.2 hRπ.symm |> (map_sub (toBlock hQ.toOther lam (size_add μ g)) _ _).trans)
  exact (sub_eq_zero.1 ((map_sub (inducedClass (hf := hf)
    (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
    (he := isIdempotentElem_wholeIdem hQ lam μ g)
    (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ)) _ _).symm.trans h2)).trans h1

include hcap in
/-- What goes to zero in the cup is killed by the induction. -/
theorem inducedClass_eq_zero_of_cupValue {z : WholeAlgebra hQ lam μ g}
    (hz : cupValue D hQ lam hν hg z = 0) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
      (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
      (RestStrip hQ lam μ)
    inducedClass (hf := hf)
      (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
      (he := isIdempotentElem_wholeIdem hQ lam μ g)
      (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) z = 0 := by
  let := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
    (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
    (RestStrip hQ lam μ)
  let cls := inducedClass (hf := hf)
    (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
    (he := isIdempotentElem_wholeIdem hQ lam μ g)
    (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ)
  show cls z = 0
  rw [show cls z = cls (lastBlock (finP hQ.toOther lam) _ _ (pairIdem hQ lam μ g) * z) from
      congrArg (BalancedTensorProduct.tmulHom _ _ _ _) (Strip.ext (by
        rw [val_stripBelow, val_stripBelow, ← mul_assoc, ← map_mul, hf.eq])),
    ← sum_arrIdem hQ lam hν, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hout : cls (lastBlock (finP hQ.toOther lam) _ _ ((endsIdem hQ lam g -
      backMiddle hQ lam hg) ⊗ₜ[k]
      Canon.KLR.SizeAlgebra.E (finP hQ.toOther lam) (restSeq hν t).1) * z) = 0 := by
    refine inducedClass_lastBlock_tmul_eq_zero hQ lam hg ?_ _ _
    rw [map_sub (boxColours hQ.toOther lam g), boxColours_blockOrder lam g (eq_comp_one lam),
      boxColours_backMiddle, ← map_sub (CupMiddle.pairEquiv _ g hQ.toOther (eq_comp_one lam)),
      CupMiddle.pairEquiv_mem_pairKilled]
    exact CupMiddle.redUnit_sub_middleUnit_mem hg hQ
  rw [TensorProduct.sub_tmul, map_sub, sub_mul, map_sub, sub_eq_zero] at hout
  exact hout.trans (inducedClass_middle_eq_zero hQ lam hν hg t
    (blockBelow_mem_boxKilled hQ lam hν hg hcap hz t))

omit [Fact (IsParameterPolynomials C Q)] in
/-- The value below the cup reads a diagram below the idempotent of all strands. -/
theorem blockBelow_mul_wholeIdem (w : WholeAlgebra hQ lam μ g) :
    blockBelow hQ lam hν hg (w * wholeIdem hQ lam μ g) = blockBelow hQ lam hν hg w :=
  (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1
    (eq_comp_one lam)).injective (IsIdempotentElem.Corner.val_injective (by
      rw [val_algebraValue_blockBelow, val_algebraValue_blockBelow]
      simp only [mul_assoc, (isIdempotentElem_wholeIdem hQ lam μ g).eq]))

/-- The values read a diagram between the pair and all strands. -/
theorem cupValue_pairIdem_mul (z : WholeAlgebra hQ lam μ g) :
    cupValue D hQ lam hν hg (lastBlock (finP hQ.toOther lam) _ _ (pairIdem hQ lam μ g) * z *
      wholeIdem hQ lam μ g) = cupValue D hQ lam hν hg z :=
  Finset.sum_congr rfl fun t _ => by
    rw [← mul_assoc, ← mul_assoc, show arrIdem hQ lam hν t *
        lastBlock (finP hQ.toOther lam) _ _ (pairIdem hQ lam μ g) = arrIdem hQ lam hν t by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, (isIdempotentElem_endsIdem hQ lam g).eq,
        (E_restSeq_mul_restIdem hQ lam hν t).1], blockBelow_mul_wholeIdem]

/-- The algebra below acts on the values through the block. -/
theorem op_smul_cupValue (t : TensorProductAlgebra Q lam (ν + capContent C w₀ lam (Fin.last l)))
    (a : (isIdempotentElem_wholeIdem hQ lam μ g).Corner)
    (hta : (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1
        (eq_comp_one lam) t).val = toBlock hQ.toOther lam (size_add μ g) (cornerVal a))
    (z : WholeAlgebra hQ lam μ g) :
    op t • cupValue D hQ lam hν hg z = cupValue D hQ lam hν hg (z * cornerVal a) := by
  have hβ : blockBelow hQ lam hν hg (cornerVal a) = t :=
    (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1
      (eq_comp_one lam)).injective (IsIdempotentElem.Corner.val_injective (by
        rw [val_algebraValue_blockBelow, mul_cornerVal, cornerVal_mul_self, hta]))
  refine Finset.smul_sum.trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [smul_smul, ← op_mul, ← hβ, ← blockBelow_mul, mul_assoc (_ * z), mul_cornerVal, ← mul_assoc]

include hcap in
/-- The cup at the last place is induced along the class. -/
theorem exists_cupInduced :
    letI := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
      (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
      (RestStrip hQ lam μ)
    ∃ κ : (cupBimodule C Q D w₀ lam (Fin.last l) ν).carrier ≃+ BalancedTensorProduct hf.Corner
        (BoxModule C Q hQ lam g D w₀ hg ⊗[k] RestStrip hQ lam μ)
        (Strip (lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ)) hf
          (NonUnitalRingHom.id _) (isIdempotentElem_wholeIdem hQ lam μ g)),
      ∀ z, κ (cupValue D hQ lam hν hg z) = inducedClass (hf := hf)
        (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
        (he := isIdempotentElem_wholeIdem hQ lam μ g)
        (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) z := by
  let := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
    (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
    (RestStrip hQ lam μ)
  have h := exists_addEquiv_induced (hf := hf)
    (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
    (he := isIdempotentElem_wholeIdem hQ lam μ g)
    (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) (exists_op_smul_generator hQ lam μ g hg)
    (M := (cupBimodule C Q D w₀ lam (Fin.last l) ν).carrier) (cupValue D hQ lam hν hg)
    (cupValue_surjective hQ lam hν hg hcap) (cupValue_pairIdem_mul hQ lam hν hg)
    (fun a ha z => cupValue_lastBlock_mul_eq_zero hQ lam hν hg hcap a ha z)
    (fun z hz => inducedClass_eq_zero_of_cupValue hQ lam hν hg hcap hz)
  obtain ⟨κ, hκ, -⟩ := h
  exact ⟨κ, hκ⟩

include hcap in
/-- **The cup at the last place is induced**, and the algebra below acts through the block. -/
theorem exists_inducedBridge :
    letI := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
      (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
      (RestStrip hQ lam μ)
    ∃ κ : (cupBimodule C Q D w₀ lam (Fin.last l) ν).carrier ≃+ BalancedTensorProduct hf.Corner
        (BoxModule C Q hQ lam g D w₀ hg ⊗[k] RestStrip hQ lam μ)
        (Strip (lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ)) hf
          (NonUnitalRingHom.id _) (isIdempotentElem_wholeIdem hQ lam μ g)),
      ∀ (t : TensorProductAlgebra Q lam (ν + capContent C w₀ lam (Fin.last l)))
        (a : (isIdempotentElem_wholeIdem hQ lam μ g).Corner),
        (algebraValue hQ lam (toMultiset_add_capContent C w₀ lam (Fin.last l) hν hg) 1
            (eq_comp_one lam) t).val = toBlock hQ.toOther lam (size_add μ g) (cornerVal a) →
          ∀ x, κ (op t • x) = op a • κ x := by
  let := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
    (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
    (RestStrip hQ lam μ)
  have h := exists_cupInduced (hf := hf) hQ lam hν hg hcap
  refine h.elim fun κ hκ => ⟨κ, fun t a hta x => ?_⟩
  refine (cupValue_surjective hQ lam hν hg hcap x).elim fun z hz => ?_
  refine (congrArg (fun y => κ (op t • y)) hz.symm).trans (Eq.trans ?_
    (congrArg (fun y => op a • κ y) hz))
  exact (congrArg κ (op_smul_cupValue hQ lam hν hg t a hta z)).trans ((hκ _).trans
    ((op_smul_inducedClass _ a z).trans (congrArg (op a • ·) (hκ z).symm)))

end FloerLinks.Webster.CupLast

end
