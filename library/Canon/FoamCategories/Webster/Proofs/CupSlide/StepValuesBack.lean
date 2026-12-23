import Canon.FoamCategories.Webster.Proofs.CupSlide.BoxPass
import Canon.FoamCategories.Webster.Proofs.CupSlide.PassWords
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepKernelBack
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepColours
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepMaps
import Canon.Lemmas.FloerLinks.Webster.Moves.SlideFrames

/-!
# The kernel and the span of a step to the left

In a step of a cup to the left the red strand before the gap ends up after it. In the colours of
the row of the cup the two gaps are frames of one box with that strand on either side, so the
element whose value is the word of the pass is killed exactly by what the box of the moved cup
kills, and it spans.

## Main statements

* `FloerLinks.Webster.CupMiddle.passBack_kernel_span`: the kernel and the span.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (extParams redContent colours redCount redCount_append colours_append)
open FloerLinks.Webster.Stendhal (boxLabels)
open Canon.KLR (crossingWord passLetters)
open KLRAlgebra (lo hi)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {l : ℕ}

/-- A label fixed by an order is fixed by its renaming of the labels. -/
theorem labelPerm_eq_self (π : Equiv.Perm (Fin l)) {m : ℕ}
    (h : ∀ hm : m < l, π ⟨m, hm⟩ = ⟨m, hm⟩) : labelPerm π m = m := by
  by_cases hm : m < l
  · rw [show m = ((⟨m, hm⟩ : Fin l) : ℕ) from rfl, labelPerm_val,
      Equiv.Perm.inv_eq_iff_eq.2 (h hm).symm]
  · exact labelPerm_of_le π (not_lt.1 hm)

variable {j j' : Fin (l + 1)} {i₁ i₂ : Fin (l + 2 - 1)}
  (hi₁ : (i₁ : ℕ) + 1 = j) (hi₂ : (i₂ : ℕ) = j) (hj : (j' : ℕ) + 1 = j)

include hi₁ hi₂ hj in
/-- The step to the left takes the strand before the pair behind it. -/
theorem stepBack_apply :
    ((crossingPerm i₂ * crossingPerm i₁) j'.castSucc : ℕ) = (j : ℕ) + 1 ∧
      ∀ m : Fin (l + 2), (m : ℕ) < j' ∨ (j : ℕ) + 1 < m →
        (crossingPerm i₂ * crossingPerm i₁) m = m := by
  refine ⟨?_, fun m hm => Fin.ext ?_⟩ <;>
    (simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, KLRAlgebra.lo_val,
      KLRAlgebra.hi_val, Fin.val_castSucc]
     split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega)

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I} {lam : Fin (l + 2) → I → ℕ} {ν : Multiset I}

include hj in
/-- **The kernel and the span of a step to the left**, for an element that has the value of the
word of the pass. -/
theorem passBack_kernel_span {τ : Equiv.Perm (Fin (l + 2))} (hτ : MovesGap τ j j')
    (hτr : (τ j'.castSucc : ℕ) = (j : ℕ) + 1)
    (hτfix : ∀ m : Fin (l + 2), (m : ℕ) < j' ∨ (j : ℕ) + 1 < m → τ m = m)
    (hcap : HasCapModules C Q D w lam j ν)
    (hM : ν + capContent C w (lam ∘ ⇑τ⁻¹) j' =
      ν + capContent C w lam j)
    (t : StendhalTriple (lam ∘ gapSkip j) ν) {q : ℕ} (hq : t.word[q]? = some none)
    (hc : redCount (t.word.take q) = j')
    (x' : CapPlace (lam ∘ ⇑τ⁻¹) j' ν)
    (hw : x'.triple.word = t.word) (hp : x'.pos + j' = q)
    {θ : BraidingBimodule Q lam τ (ν + capContent C w lam j)}
    (hθ : ∀ (hQ : IsParameterPolynomials C Q) (lam₀ : Fin (l + 2) → I → ℕ) {μ : I →₀ ℕ}
        (hν : Finsupp.toMultiset μ = ν + capContent C w lam j)
        (π : Equiv.Perm (Fin (l + 2))) (h : lam = lam₀ ∘ ⇑π⁻¹)
        (h' : lam ∘ ⇑τ⁻¹ =
          lam₀ ∘ ⇑(τ * π)⁻¹),
        braidingValue hQ lam₀ hν π τ h θ =
          colourValue hQ.toOther lam₀ μ (crossingWord (extParams hQ.toOther lam₀) _
            (List.range' q (Multiset.card (capContent C w lam j) + 2))) *
            (algebraValue hQ lam₀ hν (τ * π) h'
              (gapIdem Q _ (capContent C w lam j) t.word q)).val) :
    (∀ (z : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
          (ν + capContent C w (lam ∘ ⇑τ⁻¹) j'))
        (z' : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
          (ν + capContent C w lam j)), HEq z z' →
      (prodTmul (cupBimodule C Q D w lam j ν)
          (braidingGradedBimodule C D Q lam τ
            (ν + capContent C w lam j))
          (gapClass C Q D w lam j t (q + 1)) (op z' • θ) = 0 ↔
        z ∈ boxKilled C Q D w x')) ∧
      ∀ y : (prodBimodule (cupBimodule C Q D w lam j ν)
          (braidingGradedBimodule C D Q lam τ
            (ν + capContent C w lam j))).carrier,
        ∃ z' : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
            (ν + capContent C w lam j),
          KLR.TensorProductAlgebra.idem Q (lam ∘ gapSkip j) t • y =
            prodTmul (cupBimodule C Q D w lam j ν)
              (braidingGradedBimodule C D Q lam τ
                (ν + capContent C w lam j))
              (gapClass C Q D w lam j t (q + 1)) (op z' • θ) := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  -- the colour of the strand and its image
  have hlow : ∀ c < (j' : ℕ), labelPerm τ c = c := fun c hc' =>
    labelPerm_eq_self _ fun hm => hτfix ⟨c, hm⟩ (.inl hc')
  have hhigh : ∀ c, (j : ℕ) + 2 ≤ c → labelPerm τ c = c := fun c hc' =>
    labelPerm_eq_self _ fun hm => hτfix ⟨c, hm⟩ (.inr (show (j : ℕ) + 1 < c by omega))
  have hends : labelPerm τ (j' : ℕ) = (j : ℕ) ∧ labelPerm τ ((j' : ℕ) + 1) = (j : ℕ) + 1 ∧
      labelPerm τ ((j' : ℕ) + 2) = (j' : ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show (j' : ℕ) = (j'.castSucc : ℕ) from rfl, labelPerm_val,
        Equiv.Perm.inv_eq_iff_eq.2 hτ.first.symm]
      rfl
    · rw [show (j' : ℕ) + 1 = (j'.succ : ℕ) by simp, labelPerm_val,
        Equiv.Perm.inv_eq_iff_eq.2 hτ.second.symm]
      simp
    · rw [show (j' : ℕ) + 2 = (τ j'.castSucc : ℕ) by omega, labelPerm_val]
      simp
  -- the two gaps
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hq
  have hc₁ : redCount (t.word.take (q + 1)) = j := by
    rw [List.take_add_one, hq, redCount_append, hc, ← hj]
    rfl
  obtain ⟨x, hx, hxp⟩ := exists_capPlace (lamPlus := lam) (j := j) t (P := q + 1)
    (by simpa using hlt) hc₁
  subst hx
  have hleft : (leftColours (1 : Equiv.Perm (Fin (l + 2))) x).1 =
      (leftColours τ x').1 ++ [Sum.inr (j'.castSucc : ℕ)] := by
    show (colours 0 _).map _ = (colours 0 _).map _ ++ _
    rw [hxp, hw, hp, List.take_add_one, hq, colours_append, hc,
      map_orderColour_congr (π := τ) (π' := 1) _ _ fun c _ hc' => by
        rw [labelPerm_one]; exact hlow c (by omega),
      List.map_append]
    simp [colours, orderColour, labelPerm_one]
  have hright : (rightColours τ x').1 =
      Sum.inr (j'.castSucc : ℕ) :: (rightColours (1 : Equiv.Perm (Fin (l + 2))) x).1 := by
    show (colours _ _).map _ = _ :: (colours _ _).map _
    rw [hxp, hw, hp, List.drop_eq_getElem_cons hlt, he, colours, List.map_cons,
      map_orderColour_congr (π := τ) (π' := 1) _ _ (fun c h₁ _ => by
        rw [labelPerm_one]; exact hhigh c (by omega)),
      show (j' : ℕ) + 2 + 1 = (j : ℕ) + 2 by omega]
    simp [orderColour, hends.2.2]
  have hinj : ∀ {a b : I ⊕ ℕ →₀ ℕ}, Finsupp.toMultiset a = Finsupp.toMultiset b → a = b :=
    fun {a b} h => Function.LeftInverse.injective (g := Multiset.toFinsupp)
      Finsupp.toMultiset_toFinsupp h
  have hgl : gapLeft (1 : Equiv.Perm (Fin (l + 2))) x =
      gapLeft τ x' + Finsupp.single (Sum.inr (j'.castSucc : ℕ)) 1 := hinj (by
    rw [map_add, ← (leftColours _ x).2, ← (leftColours τ x').2, hleft,
      Finsupp.toMultiset_single, one_smul, ← Multiset.coe_add, Multiset.coe_singleton])
  have hgr : gapRight τ x' = Finsupp.single (Sum.inr (j'.castSucc : ℕ)) 1 +
      gapRight (1 : Equiv.Perm (Fin (l + 2))) x := hinj (by
    rw [map_add, ← (rightColours τ x').2, ← (rightColours _ x).2, hright,
      Finsupp.toMultiset_single, one_smul, Multiset.singleton_add, Multiset.cons_coe])
  -- the box
  set g := Multiset.toFinsupp (capContent C w lam j)
  have hg : Finsupp.toMultiset g = capContent C w lam j := Multiset.toFinsupp_toMultiset _
  have hg' : Finsupp.toMultiset g = capContent C w (lam ∘ ⇑τ⁻¹) j' :=
    hg.trans (add_left_cancel hM).symm
  set N := Multiset.toFinsupp (ν + capContent C w lam j)
  have hN : Finsupp.toMultiset N = ν + capContent C w lam j := Multiset.toFinsupp_toMultiset _
  have hN' : Finsupp.toMultiset N = ν + capContent C w (lam ∘ ⇑τ⁻¹) j' := hN.trans hM.symm
  have h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹ := by simp
  have hπ : τ = τ * 1 := (mul_one _).symm
  have h' : lam ∘ ⇑τ⁻¹ = lam ∘ ⇑(τ * 1)⁻¹ := by rw [mul_one]
  have hord : τ ((1 : Equiv.Perm (Fin (l + 2)))⁻¹ j.castSucc) < τ ((1 : Equiv.Perm (Fin (l + 2)))⁻¹ j.succ) := by
    rw [inv_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply, hτ.first, hτ.second]
    exact Fin.castSucc_lt_succ
  have hcol : ∀ c < 2, pairColour (1 : Equiv.Perm (Fin (l + 2))) j c = pairColour τ j' c :=
    fun c hc' => by
      rw [pairColour_of_lt _ hc', pairColour_of_lt _ hc', labelPerm_one]
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · simp [hends.1]
      · simp [hends.2.1]
  have hb : boxLabels lam j = boxLabels (lam ∘ ⇑τ⁻¹) j' := by
    funext c
    fin_cases c
    · exact hτ.comp_castSucc lam
    · exact congrArg lam (Equiv.Perm.eq_inv_iff_eq.2 hτ.second)
  set β := embedContent (pairColour (1 : Equiv.Perm (Fin (l + 2))) j) g 2 with hβ
  have hβ' : embedContent (pairColour τ j') g 2 = β := by
    refine hinj ?_
    rw [hβ, embedContent, embedContent, ← Finsupp.toMultiset_map, ← Finsupp.toMultiset_map]
    refine Multiset.map_congr rfl fun a ha => ?_
    rw [Canon.Stendhal.toMultiset_redContent] at ha
    rcases a with i | c
    · rfl
    · simp at ha
      exact congrArg Sum.inr (hcol c (by omega)).symm
  have hsplit : gapLeft τ x' + ((β + Finsupp.single (Sum.inr (j'.castSucc : ℕ)) 1) +
      gapRight (1 : Equiv.Perm (Fin (l + 2))) x) = redContent N (l + 2) := by
    rw [← gapContent_eq _ x hg hN, hgl, ← hβ]
    abel
  have hr : ∀ m, (m = j.castSucc ∨ m = j.succ) →
      τ ((1 : Equiv.Perm (Fin (l + 2)))⁻¹ m) < τ j'.castSucc := by
    rintro m (rfl | rfl) <;>
      simp only [inv_one, Equiv.Perm.one_apply, hτ.first, hτ.second, Fin.lt_def, hτr,
        Fin.val_castSucc, Fin.val_succ] <;> omega
  have hW := isBlockMove_slideWordBack (D := D) (hg := hg) (hg' := hg') (hN := hN) (hN' := hN')
    (hQ := hQ) (h := h) (h' := rfl) (x := x) (x' := x') rfl hβ' hb hcol hgl hgr hsplit hright hleft
    (hr _ (.inl rfl)) (hr _ (.inr rfl))
  -- the value of the pass below the class
  have hgap : (algebraValue hQ lam hN (τ * 1) h'
      (gapIdem Q _ (capContent C w lam j) x.triple.word q)).val =
      (algebraValue hQ lam hN' τ rfl (capIdem C Q w x')).val := by
    generalize hπ' : τ * 1 = π' at h' ⊢
    obtain rfl : τ = π' := by rw [← hπ', mul_one]
    refine val_algebraValue_eq_of_heq hQ hN hN' τ rfl ?_
    rw [← gapIdem_eq_capIdem, ← hp, hw]
    rw [add_left_cancel hM]
  have hword : (List.range' q (Multiset.card (capContent C w lam j) + 2)) =
      (passLetters (Canon.KLR.size (gapLeft τ x')) (Canon.KLR.size β)).reverse := by
    rw [size_gapLeft, hp, size_pairBox, Canon.KLR.size, hg,
      ← reverse_map_range_eq_passLetters, ← List.map_reverse, List.reverse_reverse,
      List.range'_eq_map_range]
  have hF' := val_capIdem_mul_slideTop hg' hN' hQ rfl hβ' x' hgr hsplit hright
  have hval : ∀ z' : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam j),
      (algebraValue hQ lam hN 1 h (capIdem C Q w x)).val *
          braidingValue hQ lam hN 1 τ h (op z' • θ) =
        slideWordBack hQ.toOther lam j'.castSucc hsplit *
          ((algebraValue hQ lam hN' τ rfl (capIdem C Q w x')).val *
            (algebraValue hQ lam hN τ rfl z').val) := by
    intro z'
    have e : colourValue hQ.toOther lam N (crossingWord (extParams hQ.toOther lam) _
        (List.range' q (Multiset.card (capContent C w lam j) + 2))) *
          (algebraValue hQ lam hN' τ rfl (capIdem C Q w x')).val =
        slideWordBack hQ.toOther lam j'.castSucc hsplit *
          (algebraValue hQ lam hN' τ rfl (capIdem C Q w x')).val := by
      rw [slideWordBack_eq, hword, mul_assoc (colourValue _ _ _ _), hF'.2]
    rw [braidingValue_op_smul hQ lam hN 1 τ h hπ rfl, hθ hQ lam hN 1 h h', hgap, e,
      ← mul_assoc, ← mul_assoc, hW.comm, mul_assoc (slideWordBack _ _ _ _),
      val_capIdem_mul_val_capIdem hN' hQ rfl x', mul_assoc]
  refine ⟨fun z z' hz => ?_, fun y => ?_⟩
  · rw [← hxp]
    refine hW.prodTmul_eq_zero_iff hcap hπ hord z ?_
    rw [hval, val_algebraValue_eq_of_heq hQ hN' hN τ rfl hz]
  · obtain ⟨b, hy⟩ := exists_idem_smul_eq_prodTmul hcap
      (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam j)) x y
    obtain ⟨z, hz⟩ := hW.exists_prodTmul_eq hcap hπ hord b
    obtain ⟨z', hz'⟩ : ∃ z' : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam j),
        HEq z z' := ⟨cast (congrArg (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)) hM) z, (cast_heq _ _).symm⟩
    refine ⟨z', hy.trans ?_⟩
    rw [← hxp]
    refine hz _ ?_
    rw [hval, val_algebraValue_eq_of_heq hQ hN' hN τ rfl hz']

end FloerLinks.Webster.CupMiddle

end
