import Canon.FoamCategories.Webster.Proofs.CupMiddle.Killed
import Canon.FoamCategories.Webster.Proofs.RedKLR.MiddleSpans

/-!
# What is killed in the middle comes from what is killed below the maximum

Above an order of the red strands that keeps the two ends of the box in their order, what is
killed in the middle of straight strands lies in the span of the values of what the box kills
below the maximum times diagrams of the block between the two orders.

## Main statements

* `FloerLinks.Webster.CupMiddle.mul_gapMap_mul_blockUnit_mem`: the inclusion.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.RedKLR

open Canon.KLR
open scoped TensorProduct

variable {J : Type u} {D : Canon.CartanDatum J} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k}

/-- Below three juxtaposed tops the middle one may be taken down to a colour sequence that is a
part of the one at the bottom. -/
theorem juxtapose_mul_e_mem_span {ν₁ ν₂ ν₃ : J →₀ ℕ} (c₁ : KLRAlgebra P ν₁)
    (c₂ : KLRAlgebra P ν₂) (c₃ : KLRAlgebra P ν₃) (r : KLRAlgebra P (ν₁ + (ν₂ + ν₃)))
    (s : Canon.KLR.Seq (ν₁ + (ν₂ + ν₃))) :
    juxtapose P ν₁ (ν₂ + ν₃) (c₁ ⊗ₜ juxtapose P ν₂ ν₃ (c₂ ⊗ₜ c₃)) * r * e P s ∈
      Submodule.span k {y | ∃ u, ∃ m : Canon.KLR.Seq ν₂, ∃ q, m.1.Sublist s.1 ∧
        y = juxtapose P ν₁ (ν₂ + ν₃) (c₁ ⊗ₜ juxtapose P ν₂ ν₃ ((c₂ * u * e P m) ⊗ₜ c₃)) * q} := by
  classical
  obtain ⟨K, hK⟩ := exists_juxtapose_mul_eq_sum (s := s)
    (c₁ ⊗ₜ juxtapose P ν₂ ν₃ (c₂ ⊗ₜ c₃)) r
  rw [hK]
  refine Submodule.sum_mem _ fun f _ => ?_
  generalize K f = c
  set W := crossingWord P (ν₁ + (ν₂ + ν₃)) (shuffleLetters 0 f.1) * e P s
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add c c' hc hc' => simp only [mul_add, add_mul, map_add]; exact add_mem hc hc'
  | tmul a₁ b₁ =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    obtain ⟨K', hK'⟩ := exists_juxtapose_mul_eq_sum (s := f.rightSeq) (c₂ ⊗ₜ c₃) b₁
    rw [hK', TensorProduct.tmul_sum, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun f' _ => ?_
    generalize K' f' = c'
    induction c' using TensorProduct.induction_on with
    | zero => simp
    | add c c' hc hc' =>
      simp only [mul_add, add_mul, map_add, TensorProduct.tmul_add]
      exact add_mem hc hc'
    | tmul a₂ b₂ =>
      set W' := crossingWord P (ν₂ + ν₃) (shuffleLetters 0 f'.1) * e P f.rightSeq
      refine Submodule.subset_span ⟨a₂, f'.leftSeq, juxtapose P ν₁ (ν₂ + ν₃) ((a₁ * e P f.leftSeq)
          ⊗ₜ (juxtapose P ν₂ ν₃ (1 ⊗ₜ (b₂ * e P f'.rightSeq)) * W')) * W,
        (leftPart_sublist f'.1 _).trans (rightPart_sublist f.1 s.1), ?_⟩
      clear_value W W'
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc,
        ← juxtapose_mul_mul, ← mul_assoc, ← mul_assoc, ← juxtapose_mul_mul, mul_one,
        ← mul_assoc c₃]

end FloerLinks.Webster.RedKLR

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (extParams RedAlgebra redUnit colours redContent redQuotientMap Triple redCount
  toSeq_mul_redUnit)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped TensorProduct

variable {I : Type u} {l : ℕ} {π ρ : Equiv.Perm (Fin (l + 2))} {j : Fin (l + 1)} {g N : I →₀ ℕ}

/-- Where an order has the two ends in their order, a part with both is that of a triple. -/
theorem exists_toSeq_eq_of_sublist (hρ : ρ (π⁻¹ j.castSucc) < ρ (π⁻¹ j.succ))
    (t : Canon.KLR.Seq (redContent g 2)) (z : Triple N (l + 2))
    (hsub : (t.1.map (strandColour I (pairColour π j))).Sublist (orderSeq N ρ z).1) :
    ∃ z' : Triple g 2, z'.toSeq = t := by
  refine exists_toSeq_eq t ?_
  set σ := (labelPerm ρ).symm
  have hmap : ∀ (f : I ⊕ ℕ → I ⊕ ℕ) (F : ℕ → ℕ), (∀ c, f c = Sum.map id F c) →
      ∀ L : List (I ⊕ ℕ), (L.map f).filterMap Sum.getRight? =
        (L.filterMap Sum.getRight?).map F := fun f F hf L => by
    induction L with
    | nil => rfl
    | cons c L ih => rcases c with i | m <;> simp [List.filterMap_cons, hf, ih]
  have hbig : ((orderSeq N ρ z).1.filterMap Sum.getRight?).Pairwise fun a b => σ a < σ b := by
    rw [orderSeq_val, hmap _ (labelPerm ρ) (fun c => by rcases c with i | m <;> rfl),
      filterMap_getRight_colours, List.pairwise_map]
    exact (List.pairwise_lt_range' (s := 0) (n := redCount z.1)).imp
      fun {a b} hab => by simpa [σ] using hab
  have hsmall := hbig.sublist (hsub.filterMap Sum.getRight?)
  rw [hmap _ (pairColour π j) (fun c => by rcases c with i | m <;> rfl), List.pairwise_map]
    at hsmall
  have hσ : ∀ (c : ℕ) (m : Fin (l + 2)), c < 2 → (m : ℕ) = j + c →
      σ (pairColour π j c) = (ρ (π⁻¹ m) : ℕ) := fun c m hc hm => by
    rw [Equiv.symm_apply_eq, pairColour_of_lt π hc, ← hm, labelPerm_val, labelPerm_val]
    simp
  have h01 : σ (pairColour π j 0) < σ (pairColour π j 1) := by
    rw [hσ 0 j.castSucc (by omega) (by simp), hσ 1 j.succ (by omega) (by simp)]
    exact hρ
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hsmall
  have hlt : ∀ {c : ℕ}, c ∈ t.1.filterMap Sum.getRight? → c < 2 := fun {c} hc => by
    obtain ⟨d, hd, hdc⟩ := List.mem_filterMap.1 hc
    rcases d with i | d
    · simp at hdc
    · obtain rfl : d = c := by simpa using hdc
      exact (CupFirst.mem_inr_iff t d).1 hd
  have := hlt ha
  have := hlt hb
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · exact absurd hab (lt_irrefl _)
  · exact Nat.zero_lt_one
  · exact absurd hab (not_lt.2 h01.le)
  · exact absurd hab (lt_irrefl _)

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  {lam lam' : Fin (l + 2) → I → ℕ} {ν : Multiset I}
  (hg : Finsupp.toMultiset g = capContent C w lam' j)
  (hN : Finsupp.toMultiset N = ν + capContent C w lam' j)
  (hQ : IsParameterPolynomials C Q) (h : lam' = lam ∘ ⇑π⁻¹)

omit [Fintype I] [DecidableEq I] in
/-- A killed diagram of middle arrangements over triples is the value of what is killed. -/
theorem placedBox_mul_mem_closure (x : CapPlace lam' j ν)
    {b : RedAlgebra hQ.toOther (boxLabels lam' j) g}
    (hb : b ∈ CupFirst.boxKilledColours hQ.toOther lam' j g
      (CupFirst.boxSubmodule C Q D w lam' hg hQ))
    (hleft : middleUnit C Q w lam' j hg hQ * b = b)
    (hright : b * redUnit hQ.toOther (boxLabels lam' j) g = b)
    (q : CutBlock hQ.toOther lam N) :
    placedBox hQ.toOther lam π x hg hN (pairEquiv π g hQ.toOther h b) * q *
        blockUnit hQ.toOther lam N ρ ∈
      AddSubgroup.closure {q | ∃ z ∈ boxKilled C Q D w x, ∃ y,
        blockUnit hQ.toOther lam N π * y * blockUnit hQ.toOther lam N ρ = y ∧
          q = (algebraValue hQ lam hN π h (capIdem C Q w x * z)).val * y} := by
  classical
  obtain ⟨v', hv'⟩ := (StendhalAlgebra.otherEquiv hQ (capPair lam' j) hg).surjective
    (cornerValue hQ.toOther (boxLabels lam' j) g b)
  obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q _ v'
  have hv'' : cornerValue hQ.toOther (boxLabels lam' j) g b =
      StendhalAlgebra.toOther hQ (capPair lam' j) hg (StendhalAlgebra.mk Q _ v) := hv'.symm
  have hR : cornerValue hQ.toOther (boxLabels lam' j) g b ∈
      boxRelations C Q D w lam' j hg hQ := by
    have := CupFirst.mem_boxKilledColours.1 hb 1
    rwa [mul_one] at this
  rw [hv''] at hR
  have hval : (algebraValue hQ lam hN π h (capIdem C Q w x * insertDiagram x v)).val =
      placedBox hQ.toOther lam π x hg hN (pairEquiv π g hQ.toOther h b) := by
    rw [val_capIdem_mul_insertDiagram hg hN hQ h x v hv'', val_capIdem_mul_gapMap_inMiddle,
      ← mul_assoc, ← mul_assoc, middleUnit_mul_redUnit, hleft, hright]
  refine AddSubgroup.subset_closure ⟨insertDiagram x v, Submodule.subset_span
    (Set.mem_insert_of_mem _ ⟨v, (toOther_mem_boxRelations_iff hg hQ _).1 hR, rfl⟩),
    blockUnit hQ.toOther lam N π * q * blockUnit hQ.toOther lam N ρ, ?_, ?_⟩
  · simp only [← mul_assoc]
    rw [(isIdempotentElem_blockUnit π).eq, mul_assoc _ (blockUnit hQ.toOther lam N ρ),
      (isIdempotentElem_blockUnit ρ).eq]
  · rw [← hval, ← mul_assoc, ← mul_assoc, IsIdempotentElem.Corner.val_mul_self]

omit [Fintype I] [DecidableEq I] in
/-- **Above an order that keeps the two ends in their order what is killed in the middle comes
from what is killed below the maximum.** -/
theorem mul_gapMap_mul_blockUnit_mem (x : CapPlace lam' j ν)
    (hρ : ρ (π⁻¹ j.castSucc) < ρ (π⁻¹ j.succ))
    {y : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x))}
    (hy : y ∈ middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)) :
    (algebraValue hQ lam hN π h (capIdem C Q w x)).val * gapMap lam π hQ.toOther x hg hN y *
        blockUnit hQ.toOther lam N ρ ∈
      AddSubgroup.closure {q | ∃ z ∈ boxKilled C Q D w x, ∃ y',
        blockUnit hQ.toOther lam N π * y' * blockUnit hQ.toOther lam N ρ = y' ∧
          q = (algebraValue hQ lam hN π h (capIdem C Q w x * z)).val * y'} := by
  classical
  set F := (algebraValue hQ lam hN π h (capIdem C Q w x)).val
  set G := gapMap lam π hQ.toOther x hg hN
  set U := blockUnit hQ.toOther lam N ρ with hU
  set A := AddSubgroup.closure {q | ∃ z ∈ boxKilled C Q D w x, ∃ y',
    blockUnit hQ.toOther lam N π * y' * U = y' ∧
      q = (algebraValue hQ lam hN π h (capIdem C Q w x * z)).val * y'}
  let S : Submodule k (Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x))) :=
    { carrier := {y | ∀ r, F * G (y * r) * U ∈ A}
      add_mem' := fun {a b} ha hb r => by
        rw [add_mul, map_add, mul_add, add_mul]; exact add_mem (ha r) (hb r)
      zero_mem' := fun r => by
        rw [zero_mul, map_zero, mul_zero, zero_mul]; exact zero_mem A
      smul_mem' := fun c a ha r => by
        rw [smul_mul_assoc, ← mul_smul_comm]; exact ha (c • r) }
  suffices hS : middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h) ≤ S by
    have e := hS hy 1
    rwa [mul_one] at e
  refine middleKilled_le fun a ha r r₀ => ?_
  obtain ⟨a, rfl⟩ := (pairEquiv π g hQ.toOther h).surjective a
  rw [mul_assoc _ r r₀, map_mul, ← mul_assoc F, val_capIdem_mul_gapMap_inMiddle]
  generalize r * r₀ = r
  set φ := pairEquiv π g hQ.toOther h (j := j)
  have ha' := middleUnit_mul_mem hg hQ ((pairEquiv_mem_pairKilled hg hQ h).1 ha)
  have hleft : middleUnit C Q w lam' j hg hQ * (middleUnit C Q w lam' j hg hQ * a) =
      middleUnit C Q w lam' j hg hQ * a := by
    rw [← mul_assoc, middleUnit_mul_middleUnit]
  generalize middleUnit C Q w lam' j hg hQ * a = a' at ha' hleft ⊢
  rw [hU, blockUnit, orderUnit, map_sum, map_sum, Finset.mul_sum]
  refine sum_mem fun z _ => ?_
  -- the idempotent at the bottom
  set s : Canon.KLR.Seq (gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x)) :=
    ⟨(orderSeq N ρ z).1, by rw [gapContent_eq π x hg hN]; exact (orderSeq N ρ z).2⟩ with hs
  have hGs : G (Canon.KLR.e _ s) = blockMap hQ.toOther lam N (redQuotientMap hQ.toOther lam N
      (Canon.KLR.e (extParams hQ.toOther lam) (orderSeq N ρ z))) := by
    rw [gapMap_apply, Canon.KLR.weightCast_e]
  have hUs : blockMap hQ.toOther lam N (redQuotientMap hQ.toOther lam N
      (Canon.KLR.e (extParams hQ.toOther lam) (orderSeq N ρ z))) * U =
      blockMap hQ.toOther lam N (redQuotientMap hQ.toOther lam N
        (Canon.KLR.e (extParams hQ.toOther lam) (orderSeq N ρ z))) := by
    rw [hU, blockUnit, orderUnit, map_sum, map_sum, Finset.mul_sum, Finset.sum_eq_single z]
    · rw [← map_mul, ← map_mul, Canon.KLR.e_mul_self]
    · exact fun z' _ hne => by
        rw [← map_mul, ← map_mul,
          Canon.KLR.e_mul_of_ne _ fun he => hne (orderSeq_injective N ρ he).symm, map_zero,
          map_zero]
    · simp
  rw [← hUs, ← hGs, ← mul_assoc, placedBox_apply, ← map_mul G, ← map_mul G]
  -- the middle part taken down to a triple
  have key := juxtapose_mul_e_mem_span (P := extParams hQ.toOther lam)
    (Canon.KLR.e _ (leftColours π x)) (φ a') (Canon.KLR.e _ (rightColours π x)) r s
  generalize Canon.KLR.juxtapose _ _ _ (Canon.KLR.e (extParams hQ.toOther lam) (leftColours π x) ⊗ₜ
    Canon.KLR.juxtapose _ _ _ (φ a' ⊗ₜ Canon.KLR.e _ (rightColours π x))) * r *
      Canon.KLR.e _ s = q₀ at key ⊢
  suffices ∀ q₁, G (q₀ * q₁) * U ∈ A by simpa using this 1
  induction key using Submodule.span_induction with
  | mem y hy =>
    intro q₁
    obtain ⟨u, m, q, hm, rfl⟩ := hy
    obtain ⟨t, rfl⟩ :=
      (Canon.KLR.seqEquiv (strandColour I (pairColour π j)) rfl).surjective m
    obtain ⟨z', rfl⟩ := exists_toSeq_eq_of_sublist hρ t z (by
      rw [← Canon.KLR.seqEquiv_val]; exact hm)
    obtain ⟨u, rfl⟩ := φ.surjective u
    have hb : φ a' * φ u * Canon.KLR.e _
        (Canon.KLR.seqEquiv (strandColour I (pairColour π j)) rfl z'.toSeq) =
          φ (a' * u * Canon.KLR.e _ z'.toSeq) := by
      rw [map_mul φ, map_mul φ]
      exact congrArg (_ * ·) (embedIso_e hQ.toOther g (redValue_pairColour π h) _).symm
    rw [hb, mul_assoc, map_mul G, ← placedBox_apply]
    refine placedBox_mul_mem_closure hg hN hQ h x ?_ ?_ ?_ _
    · exact CupFirst.mul_mem_boxKilledColours (CupFirst.mul_mem_boxKilledColours ha' _) _
    · rw [← mul_assoc, ← mul_assoc, hleft]
    · rw [mul_assoc, toSeq_mul_redUnit]
  | zero => intro q₁; rw [zero_mul, map_zero, zero_mul]; exact zero_mem A
  | add a b _ _ ha hb =>
    intro q₁
    rw [add_mul, map_add, add_mul]
    exact add_mem (ha q₁) (hb q₁)
  | smul c a _ ha =>
    intro q₁
    rw [smul_mul_assoc, ← mul_smul_comm]
    exact ha (c • q₁)

end FloerLinks.Webster.CupMiddle

end
