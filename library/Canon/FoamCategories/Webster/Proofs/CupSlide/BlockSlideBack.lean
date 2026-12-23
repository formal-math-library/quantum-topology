import Canon.FoamCategories.Webster.Proofs.CupSlide.BlockSlide
import Canon.FoamCategories.Webster.Proofs.RedStrip.CutKernel

/-!
# A red strand slides back past a part, in the block

In the colours of the block take a part and, next to it, a red strand that comes after the red
strands of the part in the order of the bottom. Modulo what is killed in the part, putting the
word back of the strand over the diagrams to that order is bijective from those with the strand on
the right of the part onto those with it on the left, if the diagrams of the part from sequences
that end with a black strand are killed.

## Main definitions

* `FloerLinks.Webster.RedStrip.slideWordBack`: the word back of the strand.

## Main statements

* `FloerLinks.Webster.RedStrip.exists_slideWordBack_mul`: the slide back is onto.
* `FloerLinks.Webster.RedStrip.slideTop_mul_mem`: only what is killed goes to what is killed.
* `FloerLinks.Webster.RedStrip.slideWordBack_mul_mem`: what is killed goes to what is killed.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (Triple redContent extParams)
open Canon.KLR (weightCast juxtapose crossingWord passLetters)
open RedKLR
open scoped Classical TensorProduct

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) {L : ℕ} (lam : Fin L → I → ℕ) {μ : I →₀ ℕ}
  {ν₁ β ν₃ : I ⊕ ℕ →₀ ℕ} (rc : Fin L)
  (hN : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) = redContent μ L)

/-- The word that brings the strand back past the part. -/
def slideWordBack : CutBlock P lam μ :=
  slideMap P lam rc hN (inMiddle ν₁ ν₃ (passWordBack (extParams P lam) β _))

variable {P lam}
variable {X : Submodule k (Canon.KLR.KLRAlgebra (extParams P lam) β)}

/-- The word back moves a diagram of the part past the strand. -/
theorem slideWordBack_mul_slideTop (u : Canon.KLR.KLRAlgebra (extParams P lam) β) :
    slideWordBack P lam rc hN * slideTop P lam rc hN u =
      slideBottom P lam rc hN u * slideWordBack P lam rc hN := by
  rw [slideWordBack, slideBottom, slideTop, ← map_mul, ← map_mul, ← inMiddle_mul, ← inMiddle_mul,
    ← besideStrand_mul_passWordBack (apply_eq_zero_of_content rc hN)]

/-- **What is killed goes to what is killed.** -/
theorem slideWordBack_mul_mem {y : CutBlock P lam μ} (hy : y ∈ topKilled rc hN X) :
    slideWordBack P lam rc hN * y ∈ bottomKilled rc hN X := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, q, rfl⟩ := hy
    rw [← mul_assoc, slideWordBack_mul_slideTop, mul_assoc]
    exact Submodule.subset_span ⟨x, hx, _, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hy

/-- The word back of the strand is that of the reversed pass at its positions. -/
theorem slideWordBack_eq :
    slideWordBack P lam rc hN = colourValue P lam μ (crossingWord (extParams P lam) _
      (passLetters (Canon.KLR.size ν₁) (Canon.KLR.size β)).reverse) *
        slideTop P lam rc hN 1 := by
  have hc := apply_eq_zero_of_content rc hN
  have hsz : Canon.KLR.size (β + Finsupp.single (Sum.inr (rc : ℕ)) 1) = Canon.KLR.size β + 1 := by
    simp [Canon.KLR.size]
  have hJ : juxtapose (extParams P lam) β (Finsupp.single (Sum.inr (rc : ℕ)) 1) (1 ⊗ₜ 1) =
      ∑ t : Canon.KLR.Seq β,
      Canon.KLR.e _ (t.append (Canon.KLR.Seq.const (Sum.inr (rc : ℕ)) 1)) := by
    rw [← Canon.KLR.sum_e (extParams P lam) (ν := β), TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Canon.KLR.e_const (extParams P lam), Canon.KLR.juxtapose_e]
  have hword : passWordBack (extParams P lam) β (Sum.inr (rc : ℕ)) =
      crossingWord (extParams P lam) _ (passLetters 0 (Canon.KLR.size β)).reverse *
        juxtapose (extParams P lam) β (Finsupp.single (Sum.inr (rc : ℕ)) 1) (1 ⊗ₜ 1) := by
    have hfix : passWordBack (extParams P lam) β (Sum.inr (rc : ℕ)) *
        juxtapose (extParams P lam) β (Finsupp.single (Sum.inr (rc : ℕ)) 1) (1 ⊗ₜ 1) =
          passWordBack (extParams P lam) β (Sum.inr (rc : ℕ)) := by
      rw [← besideStrand_mul_passWordBack hc, passWordBack, passWord, map_mul,
        MulOpposite.unop_mul, ← mul_assoc]
      congr 1
      have hR : MulOpposite.unop (Canon.KLR.reflection (extParams P lam) _
          (besideStrand (Sum.inr (rc : ℕ)) (1 : Canon.KLR.KLRAlgebra (extParams P lam) β))) =
            besideStrand (Sum.inr (rc : ℕ)) 1 := by
        rw [← Canon.KLR.sum_e (extParams P lam) (ν := β), besideStrand, TensorProduct.tmul_sum,
          map_sum, map_sum, map_sum, Finset.unop_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        show MulOpposite.unop (Canon.KLR.reflection _ _ (besideStrand _ (Canon.KLR.e _ t))) =
          besideStrand _ (Canon.KLR.e _ t)
        rw [besideStrand_e, Canon.KLR.reflection_e, MulOpposite.unop_op]
      rw [hR, ← besideStrand_mul, one_mul]
    rw [← hfix, hJ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => passWordBack_mul_e t ?_
    rw [Canon.KLR.Seq.append_val, Canon.KLR.Seq.const_val, List.replicate_one]
  rw [slideWordBack, hword, slideTop,
    inMiddle_crossingWord_mul _ (fun a ha => by
      have := Canon.KLR.mem_passLetters (List.mem_reverse.1 ha); omega),
    map_mul, List.map_reverse, map_passLetters, Nat.add_zero]
  refine congrArg (· * slideMap P lam rc hN _) ?_
  refine congrArg (colourValue P lam μ) ?_
  show weightCast (extParams P lam) hN (crossingWord _ _ _) = _
  rw [crossingWord, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => Canon.KLR.weightCast_tau _ hN a)

/-- The sequences that have the strand after the reds of the part. -/
def IsOrderedBack (β : I ⊕ ℕ →₀ ℕ) (rc : Fin L) (s : List (I ⊕ ℕ)) : Prop :=
  ∀ r ∈ Set.range (Sum.inr : ℕ → I ⊕ ℕ), β r ≠ 0 → ¬ [Sum.inr (rc : ℕ), r].Sublist s

/-- They are closed under taking a black strand to the front. -/
theorem isFrontClosed_isOrderedBack :
    IsFrontClosed {s : Canon.KLR.Seq (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃)) |
      IsOrderedBack β rc s.1} := by
  intro s hs v a l₁ l₂ hl hv r hr hβ hsub
  refine hs r hr hβ ?_
  rw [hv] at hsub
  rw [hl]
  rcases List.sublist_cons_iff.1 hsub with h | ⟨_, he, -⟩
  · exact h.trans ((List.Sublist.refl l₁).append (List.sublist_cons_self _ _))
  · simp at he

variable {π' : Equiv.Perm (Fin L)}
  (hord : ∀ m : Fin L, β (Sum.inr (m : ℕ)) ≠ 0 → π' m < π' rc)

include hN hord in
/-- Sequences of the order have the strand last. -/
theorem isOrderedBack_orderSeq (z : Triple μ L) : IsOrderedBack β rc (orderSeq μ π' z).1 := by
  rintro _ ⟨m, rfl⟩ hβ
  have hm : m < L := by
    by_contra hm
    have h := congrArg (fun f => f (Sum.inr m : I ⊕ ℕ)) hN
    have h0 : redContent μ L (Sum.inr m : I ⊕ ℕ) = 0 := by
      rw [← Finsupp.count_toMultiset, Canon.Stendhal.toMultiset_redContent]
      exact Multiset.count_eq_zero.2 (by simp [hm])
    simp only [Finsupp.add_apply, h0] at h
    omega
  exact not_sublist_orderSeq ⟨m, hm⟩ (hord ⟨m, hm⟩ hβ) z

section Slide

variable (hXmul : ∀ x ∈ X, ∀ r, x * r ∈ X)
  (hXR : ∀ (t : Canon.KLR.Seq β) (i : I) (l : List (I ⊕ ℕ)), t.1 = l ++ [Sum.inl i] →
    ∀ u, u * Canon.KLR.e (extParams P lam) t ∈ X)

include hN hXmul hXR in
/-- The slide back above one sequence with the strand last. -/
theorem isMove_orderedBack
    {s : Canon.KLR.Seq (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃))}
    (hs : IsOrderedBack β rc s.1) :
    IsMove (inMiddle ν₁ ν₃ (besideStrand _ 1))
      (inMiddle ν₁ ν₃ (juxtapose _ β (Finsupp.single (Sum.inr (rc : ℕ)) 1) (1 ⊗ₜ 1)))
      (inMiddle ν₁ ν₃ (passWordBack (extParams P lam) β _))
      (middleKilled ν₁ ν₃ (besideKilled (Sum.inr (rc : ℕ)) X (strandDots P lam _)))
      (middleKilled ν₁ ν₃ (juxtaposeKilled X (strandDots P lam (Sum.inr (rc : ℕ))))) s := by
  refine isMove_slideBack (apply_eq_zero_of_content rc hN) hXmul
    (fun y hy r => mul_mem_strandDots hy r) (exists_sub_mem_strandDots _)
    (R := Set.range Sum.inr) (fun t a l ht ha u => ?_) hs
  rcases a with i | m
  · rw [one_mul]
    exact hXR t i l ht u
  · exact absurd ⟨m, rfl⟩ ha

include hord hXmul hXR

/-- **The slide back is onto**: a diagram to the order with the strand on the left of the part is,
modulo what is killed, the word back over one with the strand on the right. -/
theorem exists_slideWordBack_mul (q : CutBlock P lam μ) :
    ∃ q', slideBottom P lam rc hN 1 * q * blockUnit P lam μ π' -
      slideWordBack P lam rc hN * (slideTop P lam rc hN 1 * q' * blockUnit P lam μ π') ∈
        bottomKilled rc hN X := by
  obtain ⟨r, rfl⟩ := slideMap_surjective rc hN q
  have key : ∀ z : Triple μ L, ∃ r', slideBottom P lam rc hN 1 * slideMap P lam rc hN r *
      colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z)) -
      slideWordBack P lam rc hN * (slideTop P lam rc hN 1 * slideMap P lam rc hN r' *
        colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z))) ∈ bottomKilled rc hN X := fun z => by
    obtain ⟨r', m, hm, hme⟩ := (isMove_orderedBack rc hN hXmul hXR
      (s := ⟨(orderSeq μ π' z).1, hN.symm ▸ (orderSeq μ π' z).2⟩)
      (isOrderedBack_orderSeq rc hN hord z)).exists_map_sub_mem_map (slideMap P lam rc hN) r
    refine ⟨r', ?_⟩
    have h := slideMap_mem_bottomKilled rc hN X hm
    rw [← AlgHom.toLinearMap_apply, hme] at h
    simp only [map_mul] at h
    have he : ∀ s, slideMap P lam rc hN (Canon.KLR.e _ s) = colourValue P lam μ
        (Canon.KLR.e _ ⟨s.1, hN ▸ s.2⟩) := fun s => by
      rw [slideMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Canon.KLR.weightCast_e]
    rw [he] at h
    exact h
  choose r' hr' using key
  refine ⟨∑ z, slideMap P lam rc hN (r' z) *
    colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z)), ?_⟩
  have e : slideTop P lam rc hN 1 * (∑ z, slideMap P lam rc hN (r' z) *
      colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z))) * blockUnit P lam μ π' =
      ∑ z, slideTop P lam rc hN 1 * slideMap P lam rc hN (r' z) *
        colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_assoc _ _ (blockUnit P lam μ π'), mul_assoc (slideMap P lam rc hN (r' z)),
      colourValue_e_mul_blockUnit, ← mul_assoc]
  rw [e, blockUnit_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun z _ => hr' z

/-- **Only what is killed goes to what is killed**, below diagrams to the order. -/
theorem slideTop_mul_mem (q : CutBlock P lam μ)
    (h : slideWordBack P lam rc hN * (slideTop P lam rc hN 1 * q * blockUnit P lam μ π') ∈
      bottomKilled rc hN X) :
    slideTop P lam rc hN 1 * q * blockUnit P lam μ π' ∈ topKilled rc hN X := by
  obtain ⟨r, rfl⟩ := slideMap_surjective rc hN q
  have hc := apply_eq_zero_of_content rc hN
  rw [blockUnit_eq_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun z _ => ?_
  let s : Canon.KLR.Seq (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃)) :=
    ⟨(orderSeq μ π' z).1, hN.symm ▸ (orderSeq μ π' z).2⟩
  have e : slideTop P lam rc hN 1 * slideMap P lam rc hN r *
      colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z)) =
      slideMap P lam rc hN (inMiddle ν₁ ν₃ (juxtapose _ β _ (1 ⊗ₜ 1)) * r *
        Canon.KLR.e _ s) := by
    rw [map_mul, map_mul, slideTop]
    refine congrArg (slideMap P lam rc hN (inMiddle ν₁ ν₃ (juxtapose _ β _ (1 ⊗ₜ 1))) *
      slideMap P lam rc hN r * ·) ?_
    rw [slideMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Canon.KLR.weightCast_e]
  rw [e]
  set K := middleKilled ν₁ ν₃
    (besideKilled (Sum.inr (rc : ℕ)) X (strandDots P lam (Sum.inr (rc : ℕ))))
  have hle : bottomKilled rc hN X ≤ K.map (slideMap P lam rc hN).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, p, rfl⟩
    obtain ⟨p, rfl⟩ := slideMap_surjective rc hN p
    refine ⟨inMiddle ν₁ ν₃ (besideStrand (Sum.inr (rc : ℕ)) x) * p, mul_mem_middleKilled
      (inMiddle_mem_middleKilled ?_) p, map_mul (slideMap P lam rc hN) _ _⟩
    refine ⟨_, Submodule.subset_span ⟨1 ⊗ₜ x, 1, ?_, (mul_one _).symm⟩, rfl⟩
    rw [TensorProduct.map_tmul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero X).2 hx, TensorProduct.tmul_zero]
  have hleft : ∀ x ∈ K, inMiddle ν₁ ν₃ (besideStrand (Sum.inr (rc : ℕ)) 1) * x ∈ K := by
    intro x hx
    refine (show K ≤ K.comap (LinearMap.mulLeft k
      (inMiddle ν₁ ν₃ (besideStrand (Sum.inr (rc : ℕ)) 1))) from
      middleKilled_le fun w hw p => ?_) hx
    simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc, ← inMiddle_mul]
    refine mul_mem_middleKilled (inMiddle_mem_middleKilled ?_) p
    obtain ⟨w, hw, rfl⟩ := hw
    refine ⟨_, concatUnit_mul_mem_juxtaposeKilled hw, ?_⟩
    rw [AlgEquiv.toLinearMap_apply, map_mul, besideStrand, Canon.KLR.juxtapose_one]
    rfl
  have hψ : inMiddle ν₁ ν₃ (besideStrand (Sum.inr (rc : ℕ)) 1) *
      (inMiddle ν₁ ν₃ (passWordBack (extParams P lam) β (Sum.inr (rc : ℕ))) *
        inMiddle ν₁ ν₃ (juxtapose _ β _ (1 ⊗ₜ 1))) =
      inMiddle ν₁ ν₃ (passWordBack (extParams P lam) β (Sum.inr (rc : ℕ))) *
        inMiddle ν₁ ν₃ (juxtapose _ β _ (1 ⊗ₜ 1)) := by
    rw [← inMiddle_mul, ← inMiddle_mul, ← besideStrand_mul_passWordBack hc, ← mul_assoc,
      ← besideStrand_mul, one_mul]
  have hz : slideMap P lam rc hN (inMiddle ν₁ ν₃ (passWordBack (extParams P lam) β _) *
      (inMiddle ν₁ ν₃ (juxtapose _ β _ (1 ⊗ₜ 1)) * r * Canon.KLR.e _ s)) ∈
        K.map (slideMap P lam rc hN).toLinearMap := by
    refine hle ?_
    rw [map_mul, ← e]
    have := mul_mem_bottomKilled rc hN X h (colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z)))
    rw [mul_assoc, mul_assoc (slideTop P lam rc hN 1 * _), blockUnit_mul_colourValue_e] at this
    exact this
  obtain ⟨m, hm, hme⟩ := IsFrontClosed.mem_map_of_mem_map (isFrontClosed_isOrderedBack rc) hN
    (fun x hx p => mul_mem_middleKilled hx p) hleft hψ
    (fun t ht => isMove_orderedBack rc hN hXmul hXR ht)
    (s := s) (isOrderedBack_orderSeq rc hN hord z) hz
  exact hme ▸ slideMap_mem_topKilled rc hN X hm

end Slide

end FloerLinks.Webster.RedStrip

end
