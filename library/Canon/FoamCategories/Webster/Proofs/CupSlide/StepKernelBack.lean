import Canon.FoamCategories.Webster.Proofs.CupSlide.BlockSlideBack
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepKernel

/-!
# The word back of a red strand is a move of a slide step

A red strand that follows the box of the moved cup and precedes the box of the cup takes the
arrangements between the red ends of the one to those of the other by its word back. So the word
back gives the kernel and the span of a step to the left.

## Main statements

* `FloerLinks.Webster.CupMiddle.val_capIdem_mul_slideWordBack`: the word between the frames.
* `FloerLinks.Webster.CupMiddle.isBlockMove_slideWordBack`: the word back is a move.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (extParams redContent)
open FloerLinks.Webster.Stendhal (boxLabels)
open Canon.KLR (weightCast)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}
  {l : ℕ} {lam lam' lam'' : Fin (l + 2) → I → ℕ} {π π' : Equiv.Perm (Fin (l + 2))}
  {j j' : Fin (l + 1)} {ν : Multiset I} {g N : I →₀ ℕ} {β : I ⊕ ℕ →₀ ℕ}
  {hg : Finsupp.toMultiset g = capContent C w lam' j}
  {hg' : Finsupp.toMultiset g = capContent C w lam'' j'}
  {hN : Finsupp.toMultiset N = ν + capContent C w lam' j}
  {hN' : Finsupp.toMultiset N = ν + capContent C w lam'' j'}
  {hQ : IsParameterPolynomials C Q} {h : lam' = lam ∘ ⇑π⁻¹} {h' : lam'' = lam ∘ ⇑π'⁻¹}
  {x : CapPlace lam' j ν} {x' : CapPlace lam'' j' ν} {rc : Fin (l + 2)}
  (hβ : embedContent (pairColour π j) g 2 = β) (hβ' : embedContent (pairColour π' j') g 2 = β)
  (hb : boxLabels lam' j = boxLabels lam'' j')
  (hcol : ∀ c < 2, pairColour π j c = pairColour π' j' c)
  (hc : gapLeft π x = gapLeft π' x' + Finsupp.single (Sum.inr (rc : ℕ)) 1)
  (hc' : gapRight π' x' = Finsupp.single (Sum.inr (rc : ℕ)) 1 + gapRight π x)
  (hsplit : gapLeft π' x' + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight π x) =
    redContent N (l + 2))
  (hR : (rightColours π' x').1 = Sum.inr (rc : ℕ) :: (rightColours π x).1)
  (hL : (leftColours π x).1 = (leftColours π' x').1 ++ [Sum.inr (rc : ℕ)])

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- What the box kills contains, with its content identified, what ends with a black strand. -/
theorem mul_e_mem_castKilled_of_last (t : Canon.KLR.Seq β) (i : I) (L : List (I ⊕ ℕ))
    (ht : t.1 = L ++ [Sum.inl i]) (u : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) β) :
    u * Canon.KLR.e _ t ∈ (pairKilled C Q D w lam π hg hQ h).map
      (weightCast (extParams hQ.toOther lam) hβ).toLinearMap := by
  subst hβ
  exact ⟨u * Canon.KLR.e _ t, mul_e_mem_pairKilled_of_last hg hQ h u ht, rfl⟩

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
include hg hg' hβ hβ' hb hcol hc hc' hR hL in
/-- **The word back of the strand joins the middle arrangements of the two frames.** -/
theorem val_capIdem_mul_slideWordBack :
    (algebraValue hQ lam hN π h (capIdem C Q w x)).val *
        slideWordBack hQ.toOther lam rc hsplit =
      slideWordBack hQ.toOther lam rc hsplit *
        (algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val := by
  rw [val_algebraValue_capIdem hg hN hQ h x, val_algebraValue_capIdem hg' hN' hQ h' x',
    placedBox_eq_slideMap_left x hg hN hβ hc hsplit hL,
    placedBox_eq_slideMap_right x' hg' hN' hβ' hc' hsplit hR,
    weightCast_pairEquiv_middleUnit_eq hg hg' hQ h h' hβ hβ' hb hcol]
  generalize weightCast (extParams hQ.toOther lam) hβ'
    (pairEquiv π' g hQ.toOther h' (middleUnit C Q w lam'' j' hg' hQ)) = u
  simp only [slideWordBack, inMiddle, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, besideStrand_mul_passWordBack (apply_eq_zero_of_content rc hsplit)]

omit [Fintype I] [DecidableEq I] [NeZero D] in
include hβ hβ' hb hcol hc hc' hR hL in
/-- **The word of a strand that slides to the right past the box is a move.** -/
theorem isBlockMove_slideWordBack (hr₀ : π' (π⁻¹ j.castSucc) < π' rc)
    (hr₁ : π' (π⁻¹ j.succ) < π' rc) :
    IsBlockMove hg hg' hN hN' hQ h h' x x' (slideWordBack hQ.toOther lam rc hsplit) (D := D) := by
  have hF := val_capIdem_mul_slideBottom hg hN hQ h hβ x hc hsplit hL
  have hF' := val_capIdem_mul_slideTop hg' hN' hQ h' hβ' x' hc' hsplit hR
  have hX := map_weightCast_pairKilled_eq (D := D) (w := w) hg hg' hQ h h' hβ hβ' hb hcol
  have hord : ∀ m : Fin (l + 2), β (Sum.inr (m : ℕ)) ≠ 0 → π' m < π' rc := fun m hm => by
    rcases eq_or_eq_of_pairColour (π := π) (j := j) (g := g) (m := m) (by rwa [hβ])
      with rfl | rfl
    · exact hr₀
    · exact hr₁
  have hXR := mul_e_mem_castKilled_of_last (D := D) (w := w) (hg := hg) (hQ := hQ) (h := h) hβ
  have hXmul := fun a ha r => mul_mem_castKilled (D := D) (w := w) hg hQ h hβ (a := a) ha r
  have hFW := val_capIdem_mul_slideWordBack (hg := hg) (hg' := hg') (hN := hN) (hN' := hN')
    (hQ := hQ) (h := h) (h' := h') hβ hβ' hb hcol hc hc' hsplit hR hL
  have hWS := slideWordBack_mul_slideTop (P := hQ.toOther) (lam := lam) rc hsplit 1
  refine ⟨hFW, fun q hq => ?_, fun q hq => ?_, fun q => ?_⟩
  · have key := slideTop_mul_mem x' hg' hN' hβ' hc' hsplit hq
    rw [← mul_assoc, hF'.2, ← hX] at key
    exact bottomKilled_le_map_middleKilled x hg hN hβ hc hsplit
      (slideWordBack_mul_mem rc hsplit key)
  · have key := slideBottom_mul_mem x hg hN hβ hc hsplit hq
    rw [mul_mul_pass hWS.symm] at key
    have key' := RedStrip.slideTop_mul_mem rc hsplit hord hXmul hXR _ key
    rw [← mul_assoc, hF'.2, hX] at key'
    exact topKilled_le_map_middleKilled x' hg' hN' hβ' hc' hsplit key'
  · obtain ⟨q', hq'⟩ := exists_slideWordBack_mul rc hsplit hord hXmul hXR
      ((algebraValue hQ lam hN π h (capIdem C Q w x)).val * q)
    refine ⟨q', ?_⟩
    have key := val_capIdem_mul_mem_middleKilled hg hN hQ h x
      (bottomKilled_le_map_middleKilled x hg hN hβ hc hsplit hq')
    rwa [mul_sub_absorb hF.1 hFW hF'.1 (val_capIdem_mul_val_capIdem hN hQ h x)] at key

end FloerLinks.Webster.CupMiddle

end
