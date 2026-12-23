import Canon.FoamCategories.Webster.Proofs.CupMiddle.Frames
import Canon.FoamCategories.Webster.Proofs.CupSlide.ProductValues

/-!
# The kernel and the span of a slide step

A diagram below a cup times crossed red strands whose value is a word of the block over the
arrangements between the red ends of the moved cup is zero exactly when the box of the moved cup
kills it, once the word takes exactly what is killed to what is killed. If the word is onto, these
diagrams span. The word of a red strand that slides to the left past the box is such a word.

## Main statements

* `FloerLinks.Webster.CupMiddle.mem_boxKilled_iff_value`: what the box kills, in the block.
* `FloerLinks.Webster.CupMiddle.IsBlockMove.prodTmul_eq_zero_iff`,
  `FloerLinks.Webster.CupMiddle.IsBlockMove.exists_prodTmul_eq`: the kernel and the span.
* `FloerLinks.Webster.CupMiddle.isBlockMove_slideWord`: the word of the strand.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (extParams redContent)
open FloerLinks.Webster.Stendhal (boxLabels)
open Canon.KLR (weightCast)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u}

/-- A projection passes a word. -/
theorem mul_mul_pass {R : Type v} [Semigroup R] {W S T : R} (h : S * W = W * T) {F q U : R} :
    S * (W * (F * q * U)) = W * (T * (F * q) * U) := by
  rw [← mul_assoc, h]
  simp only [mul_assoc]

/-- A difference seen below an idempotent that a word carries to another. -/
theorem mul_sub_absorb {R : Type v} [Ring R] {W S T F F' : R} (hS : F * S = F)
    (hW : F * W = W * F') (hT : F' * T = F') (hF : F * F = F) {q q' U : R} :
    F * (S * (F * q) * U - W * (T * q' * U)) = F * q * U - W * (F' * q' * U) := by
  simp only [mul_sub, ← mul_assoc, hS, hF]
  rw [hW]
  simp only [mul_assoc]
  rw [← mul_assoc F' T, hT]

/-- The red colours of a pair are those of its two places. -/
theorem eq_or_eq_of_pairColour {l : ℕ} {π : Equiv.Perm (Fin (l + 2))} {j : Fin (l + 1)}
    {g : I →₀ ℕ} {m : Fin (l + 2)}
    (hm : embedContent (pairColour π j) g 2 (Sum.inr (m : ℕ)) ≠ 0) :
    m = π⁻¹ j.castSucc ∨ m = π⁻¹ j.succ := by
  rw [← Finsupp.count_toMultiset, Multiset.count_ne_zero, embedContent,
    ← Finsupp.toMultiset_map, Multiset.mem_map] at hm
  obtain ⟨d, hd, hdm⟩ := hm
  rw [Canon.Stendhal.toMultiset_redContent] at hd
  rcases d with i | c
  · simp at hdm
  · have hc : c < 2 := by
      simp at hd
      omega
    have hv : pairColour π j c = m := by simpa using hdm
    rw [pairColour_of_lt π hc] at hv
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · left
      refine Fin.ext ?_
      rw [← hv, show (j : ℕ) + 0 = (j.castSucc : ℕ) by simp, labelPerm_val]
    · right
      refine Fin.ext ?_
      rw [← hv, show (j : ℕ) + 1 = (j.succ : ℕ) by simp, labelPerm_val]

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}
  {l : ℕ} {lam lam' lam'' : Fin (l + 2) → I → ℕ} {π π' σ : Equiv.Perm (Fin (l + 2))}
  {j j' : Fin (l + 1)} {ν : Multiset I} {g N : I →₀ ℕ}
  (hg : Finsupp.toMultiset g = capContent C w lam' j)
  (hg' : Finsupp.toMultiset g = capContent C w lam'' j')
  (hN : Finsupp.toMultiset N = ν + capContent C w lam' j)
  (hN' : Finsupp.toMultiset N = ν + capContent C w lam'' j')
  (hQ : IsParameterPolynomials C Q) (h : lam' = lam ∘ ⇑π⁻¹) (h' : lam'' = lam ∘ ⇑π'⁻¹)
  (x : CapPlace lam' j ν) (x' : CapPlace lam'' j' ν)

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The middle arrangements below the maximum keep what is killed in the middle. -/
theorem val_capIdem_mul_mem_middleKilled {q : CutBlock hQ.toOther lam N}
    (hq : q ∈ (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
      (gapMap lam π hQ.toOther x hg hN).toLinearMap) :
    (algebraValue hQ lam hN π h (capIdem C Q w x)).val * q ∈
      (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
        (gapMap lam π hQ.toOther x hg hN).toLinearMap := by
  obtain ⟨y, hy, rfl⟩ := hq
  set K := (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
    (gapMap lam π hQ.toOther x hg hN).toLinearMap
  refine (show middleKilled _ _ _ ≤ K.comap ((LinearMap.mulLeft k
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val).comp
        (gapMap lam π hQ.toOther x hg hN).toLinearMap) from middleKilled_le fun c hc r => ?_) hy
  obtain ⟨c, rfl⟩ := (pairEquiv π g hQ.toOther h).surjective c
  rw [Submodule.mem_comap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply, map_mul, ← mul_assoc, val_capIdem_mul_gapMap_inMiddle]
  obtain ⟨y, hy, he⟩ := placedBox_mem_map_middleKilled hg hN hQ h x
    ((pairEquiv_mem_pairKilled hg hQ h).2
      (middleUnit_mul_mem hg hQ ((pairEquiv_mem_pairKilled hg hQ h).1 hc)))
  refine ⟨y * r, mul_mem_middleKilled hy r, ?_⟩
  rw [AlgHom.toLinearMap_apply] at he ⊢
  rw [map_mul, he]

omit [Fintype I] [DecidableEq I] [NeZero D] in
include h in
/-- **What the box kills is what is killed in the middle below the maximum.** -/
theorem mem_boxKilled_iff_value
    (z : TensorProductAlgebra Q lam' (ν + capContent C w lam' j)) :
    z ∈ boxKilled C Q D w x ↔
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val * (algebraValue hQ lam hN π h z).val ∈
        (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
          (gapMap lam π hQ.toOther x hg hN).toLinearMap := by
  set A := algebraValue hQ lam hN π h
  constructor
  · intro hz
    have := val_capIdem_mul_mem hg hN hQ h x hz
    rwa [map_mul, IsIdempotentElem.Corner.val_mul] at this
  rintro ⟨y, hy, he⟩
  rw [AlgHom.toLinearMap_apply] at he
  have hord : π (π⁻¹ j.castSucc) < π (π⁻¹ j.succ) := by simp
  have hmem := mul_gapMap_mul_blockUnit_mem hg hN hQ h x hord hy
  rw [he, ← mul_assoc, val_capIdem_mul_val_capIdem hN hQ h x, mul_assoc,
    IsIdempotentElem.Corner.val_mul_self, ← IsIdempotentElem.Corner.val_mul, ← map_mul] at hmem
  have hleft : ∀ {a}, a ∈ boxKilled C Q D w x → capIdem C Q w x * a ∈ boxKilled C Q D w x :=
    fun {a} ha => by
      rw [show capIdem C Q w x * a = a - (1 - capIdem C Q w x) * a by
        rw [sub_mul, one_mul, sub_sub_cancel]]
      exact Submodule.sub_mem _ ha (Submodule.smul_mem _ (op a)
        (Submodule.subset_span (Set.mem_insert _ _)))
  have key : ∀ q ∈ AddSubgroup.closure {q | ∃ z₀ ∈ boxKilled C Q D w x, ∃ y',
      blockUnit hQ.toOther lam N π * y' * blockUnit hQ.toOther lam N π = y' ∧
        q = (A (capIdem C Q w x * z₀)).val * y'},
      ∃ t ∈ boxKilled C Q D w x, (A t).val = q := by
    intro q hq
    induction hq using AddSubgroup.closure_induction with
    | mem q hq =>
      obtain ⟨z₀, hz₀, y', hy', rfl⟩ := hq
      obtain ⟨z₁, hz₁⟩ := A.surjective (IsIdempotentElem.Corner.mk' _ y')
      refine ⟨op z₁ • (capIdem C Q w x * z₀), Submodule.smul_mem _ _ (hleft hz₀), ?_⟩
      rw [MulOpposite.smul_eq_mul_unop, unop_op, map_mul, IsIdempotentElem.Corner.val_mul, hz₁,
        IsIdempotentElem.Corner.val_mk', hy']
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, IsIdempotentElem.Corner.val_zero]⟩
    | add p q _ _ hp hq =>
      obtain ⟨t, ht, rfl⟩ := hp
      obtain ⟨t', ht', rfl⟩ := hq
      exact ⟨t + t', add_mem ht ht', by rw [map_add, IsIdempotentElem.Corner.val_add]⟩
    | neg p _ hp =>
      obtain ⟨t, ht, rfl⟩ := hp
      exact ⟨-t, Submodule.neg_mem _ ht, eq_neg_of_add_eq_zero_left (by
        rw [← IsIdempotentElem.Corner.val_add, ← map_add, neg_add_cancel, map_zero,
          IsIdempotentElem.Corner.val_zero])⟩
  obtain ⟨t, ht, hte⟩ := key _ hmem
  rw [A.injective (IsIdempotentElem.Corner.val_injective hte)] at ht
  rw [show z = capIdem C Q w x * z + (1 - capIdem C Q w x) * z by
    rw [← add_mul, add_sub_cancel, one_mul]]
  exact add_mem ht (Submodule.smul_mem _ (op z) (Submodule.subset_span (Set.mem_insert _ _)))

/-- A word of the block that takes exactly what is killed below the moved cup, and all of it up
to what is killed, to what is killed below the cup. -/
structure IsBlockMove (W : CutBlock hQ.toOther lam N) : Prop where
  /-- The word joins the arrangements between the red ends. -/
  comm : (algebraValue hQ lam hN π h (capIdem C Q w x)).val * W =
    W * (algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val
  /-- What is killed goes to what is killed. -/
  map_killed : ∀ q, (algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val * q ∈
      (middleKilled (gapLeft π' x') (gapRight π' x') (pairKilled C Q D w lam π' hg' hQ h')).map
        (gapMap lam π' hQ.toOther x' hg' hN').toLinearMap →
    W * ((algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val * q) ∈
      (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
        (gapMap lam π hQ.toOther x hg hN).toLinearMap
  /-- Only what is killed goes to what is killed. -/
  killed_of_map : ∀ q,
    W * ((algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val * q *
        blockUnit hQ.toOther lam N π') ∈
      (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
        (gapMap lam π hQ.toOther x hg hN).toLinearMap →
    (algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val * q * blockUnit hQ.toOther lam N π' ∈
      (middleKilled (gapLeft π' x') (gapRight π' x') (pairKilled C Q D w lam π' hg' hQ h')).map
        (gapMap lam π' hQ.toOther x' hg' hN').toLinearMap
  /-- The word is onto up to what is killed. -/
  onto : ∀ q, ∃ q', (algebraValue hQ lam hN π h (capIdem C Q w x)).val * q *
        blockUnit hQ.toOther lam N π' -
      W * ((algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val * q' *
        blockUnit hQ.toOther lam N π') ∈
    (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
      (gapMap lam π hQ.toOther x hg hN).toLinearMap

variable {hg hg' hN hN' hQ h h' x x'} {W : CutBlock hQ.toOther lam N}

section Product

variable (hcap : HasCapModules C Q D w lam' j ν) (hπ : π' = σ * π)
  (hord : π' (π⁻¹ j.castSucc) < π' (π⁻¹ j.succ))
  (hW : IsBlockMove hg hg' hN hN' hQ h h' x x' W (D := D))
include hcap hπ hord hW

/-- **The kernel of a step**: a diagram below the class with the value of the word over a diagram
below the moved cup is zero exactly when the moved box kills the latter. -/
theorem IsBlockMove.prodTmul_eq_zero_iff
    (z : TensorProductAlgebra Q lam'' (ν + capContent C w lam'' j'))
    {b : BraidingBimodule Q lam' σ (ν + capContent C w lam' j)}
    (he : (algebraValue hQ lam hN π h (capIdem C Q w x)).val * braidingValue hQ lam hN π σ h b =
      W * ((algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val *
        (algebraValue hQ lam hN' π' h' z).val)) :
    prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (gapClass C Q D w lam' j x.triple (x.pos + j)) b = 0 ↔
      z ∈ boxKilled C Q D w x' := by
  rw [prodTmul_gapClass_eq_zero_iff_value hg hN hQ h x hcap hπ hord, he,
    mem_boxKilled_iff_value hg' hN' hQ h' x']
  refine ⟨fun hz => ?_, hW.map_killed _⟩
  have e : (algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val *
      (algebraValue hQ lam hN' π' h' z).val * blockUnit hQ.toOther lam N π' =
      (algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val *
        (algebraValue hQ lam hN' π' h' z).val := by
    rw [mul_assoc, IsIdempotentElem.Corner.val_mul_self]
  rw [← e] at hz ⊢
  exact hW.killed_of_map _ hz

/-- **The span of a step**: below the class every diagram is one with the value of the word over
a diagram below the moved cup. -/
theorem IsBlockMove.exists_prodTmul_eq
    (b : BraidingBimodule Q lam' σ (ν + capContent C w lam' j)) :
    ∃ z : TensorProductAlgebra Q lam'' (ν + capContent C w lam'' j'),
      ∀ b' : BraidingBimodule Q lam' σ (ν + capContent C w lam' j),
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val * braidingValue hQ lam hN π σ h b' =
        W * ((algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val *
          (algebraValue hQ lam hN' π' h' z).val) →
      prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j x.triple (x.pos + j)) b =
        prodTmul (cupBimodule C Q D w lam' j ν)
          (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
          (gapClass C Q D w lam' j x.triple (x.pos + j)) b' := by
  obtain ⟨q', hq'⟩ := hW.onto (braidingValue hQ lam hN π σ h b)
  obtain ⟨z, hz⟩ := (algebraValue hQ lam hN' π' h').surjective
    (IsIdempotentElem.Corner.mk' _ q')
  refine ⟨z, fun b' hb' => sub_eq_zero.1 ((map_sub _ b b').symm.trans
    ((prodTmul_gapClass_eq_zero_iff_value hg hN hQ h x hcap hπ hord (b - b')).2 ?_))⟩
  rw [mul_assoc _ (braidingValue hQ lam hN π σ h b),
    show braidingValue hQ lam hN π σ h b * blockUnit hQ.toOther lam N π' =
      braidingValue hQ lam hN π σ h b from (braidingStrip hQ lam hN π σ h hπ b).2.2] at hq'
  rw [map_sub, mul_sub, hb', hz, IsIdempotentElem.Corner.val_mk', ← mul_assoc
    (algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val, ← mul_assoc
    (algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val,
    IsIdempotentElem.Corner.val_mul_self]
  exact hq'

end Product

section Slide

variable {β : I ⊕ ℕ →₀ ℕ} {rc : Fin (l + 2)}
  (hβ : embedContent (pairColour π j) g 2 = β) (hβ' : embedContent (pairColour π' j') g 2 = β)

omit [Fintype I] [DecidableEq I] [NeZero D] in
include hβ hβ' in
/-- **The word of a strand that slides to the left past the box is a move.** -/
theorem isBlockMove_slideWord (hb : boxLabels lam' j = boxLabels lam'' j')
    (hcol : ∀ c < 2, pairColour π j c = pairColour π' j' c)
    (hc : gapRight π x = Finsupp.single (Sum.inr (rc : ℕ)) 1 + gapRight π' x')
    (hc' : gapLeft π' x' = gapLeft π x + Finsupp.single (Sum.inr (rc : ℕ)) 1)
    (hsplit : gapLeft π x + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight π' x') =
      redContent N (l + 2))
    (hR : (rightColours π x).1 = Sum.inr (rc : ℕ) :: (rightColours π' x').1)
    (hL : (leftColours π' x').1 = (leftColours π x).1 ++ [Sum.inr (rc : ℕ)])
    (hr₀ : π' rc < π' (π⁻¹ j.castSucc)) (hr₁ : π' rc < π' (π⁻¹ j.succ)) :
    IsBlockMove hg hg' hN hN' hQ h h' x x' (slideWord hQ.toOther lam rc hsplit) (D := D) := by
  have hF := val_capIdem_mul_slideTop hg hN hQ h hβ x hc hsplit hR
  have hF' := val_capIdem_mul_slideBottom hg' hN' hQ h' hβ' x' hc' hsplit hL
  have hX := map_weightCast_pairKilled_eq (D := D) (w := w) hg hg' hQ h h' hβ hβ' hb hcol
  have hord : ∀ m : Fin (l + 2), β (Sum.inr (m : ℕ)) ≠ 0 → π' rc < π' m := fun m hm => by
    rcases eq_or_eq_of_pairColour (π := π) (j := j) (g := g) (m := m) (by rwa [hβ])
      with rfl | rfl
    · exact hr₀
    · exact hr₁
  have hXR := mul_e_mem_castKilled_of_head (D := D) (w := w) hg hQ h hβ
  have hXmul := fun a ha r => mul_mem_castKilled (D := D) (w := w) hg hQ h hβ (a := a) ha r
  have hFW := val_capIdem_mul_slideWord hg hg' hQ h h' hβ hβ' hN hN' hb hcol x x' hc hc' hsplit
    hR hL
  have hWS := slideWord_mul_slideBottom (P := hQ.toOther) (lam := lam) rc hsplit 1
  refine ⟨hFW, fun q hq => ?_, fun q hq => ?_, fun q => ?_⟩
  · have key := slideBottom_mul_mem x' hg' hN' hβ' hc' hsplit hq
    rw [← mul_assoc, hF'.2, ← hX] at key
    exact topKilled_le_map_middleKilled x hg hN hβ hc hsplit (slideWord_mul_mem rc hsplit key)
  · have key := slideTop_mul_mem x hg hN hβ hc hsplit hq
    rw [mul_mul_pass hWS.symm] at key
    have key' := RedStrip.slideBottom_mul_mem rc hsplit hord hXmul hXR _ key
    rw [← mul_assoc, hF'.2, hX] at key'
    exact bottomKilled_le_map_middleKilled x' hg' hN' hβ' hc' hsplit key'
  · obtain ⟨q', hq'⟩ := exists_slideWord_mul rc hsplit hord hXmul hXR
      ((algebraValue hQ lam hN π h (capIdem C Q w x)).val * q)
    refine ⟨q', ?_⟩
    have key := val_capIdem_mul_mem_middleKilled hg hN hQ h x
      (topKilled_le_map_middleKilled x hg hN hβ hc hsplit hq')
    rwa [mul_sub_absorb hF.1 hFW hF'.1 (val_capIdem_mul_val_capIdem hN hQ h x)] at key

end Slide

end FloerLinks.Webster.CupMiddle

end
