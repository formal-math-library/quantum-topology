/-
The product of a cup and the step of a red strand past its box is the moved cup.
-/
import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.FoamCategories.Webster.Proofs.CupSlide.BoxPass
import Canon.FoamCategories.Webster.Proofs.CupSlide.GapZeros
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepColours
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepGenerators
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepKernel
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepMaps
import Canon.Lemmas.FloerLinks.Webster.Moves.SlideFrames

/-!
# A step of a cup to the right

A cup at a place times the two crossings that take the red strand behind its box to the front is
the cup at the next place. At each arrangement the element is the class of the cup at the gap
before the strand times the pass of the strand; it is killed by what the moved box kills and moves
as the class of the moved cup.

## Main statements

* `FloerLinks.Webster.CupMiddle.nonempty_slideStep_right`: the product of a step to the right.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory
open KLR.StendhalTriple
open Canon.Stendhal (extParams redCount redCount_append redContent)
open FloerLinks.Webster.Stendhal (boxLabels)
open Canon.KLR (passLetters crossingWord)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

section Zero

variable {n : ℕ} {lam : Fin n → I → ℕ} {ν g : Multiset I} {W : List (Option I)} {P p : ℕ}

/-- An exchange out of range or of two red letters keeps the word. -/
theorem swapAt_eq_self
    (h : W.length ≤ p + 1 ∨ W[p]? = some none ∧ W[p + 1]? = some none) :
    Canon.KLR.swapAt W p = W := by
  rcases h with h | ⟨h1, h2⟩
  · exact Canon.KLR.swapAt_of_length_le h
  · obtain ⟨l₁, l₂, rfl, rfl, -⟩ := exists_split_pair h1 h2
    exact Canon.KLR.swapAt_append ..

/-- A crossing away from the gap below the middle arrangements is zero where its strands are both
red or there are none. -/
theorem gapIdem_mul_crossPos_eq_zero (hP : P ≤ W.length) (hp : p + 1 ≠ P)
    (h : W.length ≤ p + 1 ∨ W[p]? = some none ∧ W[p + 1]? = some none) :
    gapIdem (ν := ν) Q lam g W P * crossPos Q lam (boxShiftPos P (Multiset.card g) p) = 0 := by
  conv_lhs => rw [← swapAt_eq_self h]
  rw [gapIdem_swapAt_mul_crossPos hP hp, crossPos_mul_gapIdem_eq_zero hP hp h]

/-- Diagrams of equal blocks correspond. -/
theorem exists_heq_of_eq {A B : Multiset I} (e : A = B) (z : TensorProductAlgebra Q lam A) :
    ∃ z' : TensorProductAlgebra Q lam B, HEq z z' := by
  subst e
  exact ⟨z, HEq.rfl⟩

/-- The values of the middle arrangements of equal boxes in equal blocks. -/
theorem val_algebraValue_gapIdem_congr {C : CartanDatum I} {lam₀ : Fin n → I → ℕ}
    {A B g₁ : Multiset I} {N : I →₀ ℕ} (hQ : IsParameterPolynomials C Q)
    (hA : Finsupp.toMultiset N = A) (hB : Finsupp.toMultiset N = B) (π : Equiv.Perm (Fin n))
    (h : lam = lam₀ ∘ ⇑π⁻¹) (hg : g₁ = g) :
    (algebraValue hQ lam₀ hA π h (gapIdem Q lam g₁ W P)).val =
      (algebraValue hQ lam₀ hB π h (gapIdem Q lam g W P)).val := by
  subst hg hA hB
  rfl

end Zero

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} [Fact (IsParameterPolynomials C Q)]
  {D : ℕ} [NeZero D] {w : List I} {l : ℕ} {lam : Fin (l + 2) → I → ℕ} {j j' : Fin (l + 1)}
  {i₁ i₂ : Fin (l + 2 - 1)} {ν : Multiset I} {g N : I →₀ ℕ}

section Kernel

variable (hi₁ : (i₁ : ℕ) = j + 1) (hi₂ : (i₂ : ℕ) = j) (hj' : (j' : ℕ) = j + 1)
  (hg : Finsupp.toMultiset g = capContent C w lam j)
  (hN : Finsupp.toMultiset N = ν + capContent C w lam j) (hQ : IsParameterPolynomials C Q)
  (h₁ : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹)
  (h₂ : lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹ =
    lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁ * 1)⁻¹)
  (hμ : lam j.castSucc = (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j'.castSucc)
  (hcap : HasCapModules C Q D w lam j ν)

include hi₁ hi₂ hj' hg hN h₁ h₂ hμ hcap

/-- The element of a step is killed by exactly what the box of the moved cup kills, and spans. -/
theorem stepPass_kernel_span {t : StendhalTriple (lam ∘ gapSkip j) ν} {q : ℕ}
    (hqt : t.word[q]? = some none) (hr : redCount (t.word.take q) = j)
    {θ : BraidingBimodule Q lam (crossingPerm i₂ * crossingPerm i₁) (ν + capContent C w lam j)}
    (hθ : gapIdem (ν := ν + capContent C w lam j) Q lam (capContent C w lam j) t.word q • θ = θ)
    (hθv : braidingValue hQ lam hN 1 (crossingPerm i₂ * crossingPerm i₁) h₁ θ =
      colourValue hQ.toOther lam N (crossingWord (extParams hQ.toOther lam) _
          (passLetters q (Multiset.card (capContent C w lam j) + 2))) *
        (algebraValue hQ lam hN (crossingPerm i₂ * crossingPerm i₁ * 1) h₂
          (gapIdem Q _ (capContent C w lam j) t.word (q + 1))).val)
    (x' : CapPlace (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j' ν)
    (hx'w : x'.triple.word = t.word) (hx'p : x'.pos + j' = q + 1) :
    (∀ (z : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹)
          (ν + capContent C w (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j'))
      (z' : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹)
          (ν + capContent C w lam j)), HEq z z' →
      (op z' • prodTmul (cupBimodule C Q D w lam j ν)
          (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
            (ν + capContent C w lam j)) (gapClass C Q D w lam j t q) θ = 0 ↔
        z ∈ boxKilled C Q D w x')) ∧
    ∀ y, ∃ z' : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹)
        (ν + capContent C w lam j),
      TensorProductAlgebra.idem Q (lam ∘ gapSkip j) t • y =
        op z' • prodTmul (cupBimodule C Q D w lam j ν)
          (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
            (ν + capContent C w lam j)) (gapClass C Q D w lam j t q) θ := by
  have hσ : MovesGap (crossingPerm i₂ * crossingPerm i₁) j j' :=
    movesGap_crossingPerm (.inl ⟨hi₁, hi₂, hj'⟩)
  have hcc : capContent C w (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j' =
      capContent C w lam j := congrArg (content C w) hμ.symm
  have hM : ν + capContent C w (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j' =
      ν + capContent C w lam j := congrArg (ν + ·) hcc
  have hg' : Finsupp.toMultiset g =
      capContent C w (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j' :=
    hg.trans hcc.symm
  have hN' : Finsupp.toMultiset N =
      ν + capContent C w (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j' := hN.trans hM.symm
  have hj := j.isLt
  have hj₂ := j'.isLt
  have hb : boxLabels lam j = boxLabels (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j' := by
    show ![lam j.castSucc, lam j.succ] =
      ![(lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j'.castSucc,
      (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j'.succ]
    rw [hμ, show lam j.succ = (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j'.succ from
      congrArg lam (Equiv.Perm.eq_inv_iff_eq.2 hσ.second)]
  obtain ⟨x, hxt, hxp⟩ := exists_capPlace (lamPlus := lam) (j := j) t (P := q)
    (by simpa using (List.getElem?_eq_some_iff.1 hqt).1.le) hr
  subst hxt hxp
  obtain ⟨hcol, hβ', hR, hL, hc, hc'⟩ :=
    colours_of_step (g := g) hi₁ hi₂ hj' x x' hx'w (by omega) hqt
  set rc : Fin (l + 2) := ⟨(j : ℕ) + 2, by omega⟩
  have hsplit : gapLeft 1 x + ((embedContent (pairColour 1 j) g 2 +
      Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight (crossingPerm i₂ * crossingPerm i₁ * 1) x') =
        redContent N (l + 2) := by
    rw [add_assoc (embedContent _ g 2), ← hc]
    exact gapContent_eq 1 x hg hN
  have hrc : (crossingPerm i₂ * crossingPerm i₁ * 1) rc = ⟨(j : ℕ), by omega⟩ := by
    refine Equiv.Perm.eq_inv_iff_eq.1 (Fin.ext ?_)
    rw [← labelPerm_val, labelPerm_step hi₁ hi₂, if_pos rfl]
  rw [mul_one] at hrc
  have hord : (crossingPerm i₂ * crossingPerm i₁ * 1)
      ((1 : Equiv.Perm (Fin (l + 2)))⁻¹ j.castSucc) <
      (crossingPerm i₂ * crossingPerm i₁ * 1) ((1 : Equiv.Perm (Fin (l + 2)))⁻¹ j.succ) := by
    simp only [mul_one, inv_one, Equiv.Perm.one_apply, hσ.first, hσ.second]
    exact Fin.castSucc_lt_succ
  have hW := isBlockMove_slideWord (D := D) (hg := hg) (hg' := hg') (hN := hN) (hN' := hN')
    (hQ := hQ) (h := h₁) (h' := h₂) (x := x) (x' := x') rfl hβ' hb hcol hc hc' hsplit hR hL
    (by simp only [mul_one, hrc, inv_one, Equiv.Perm.one_apply, hσ.first, Fin.lt_def,
          Fin.val_castSucc]; omega)
    (by simp only [mul_one, hrc, inv_one, Equiv.Perm.one_apply, hσ.second, Fin.lt_def,
          Fin.val_succ]; omega)
  have hS := (val_capIdem_mul_slideBottom (T := (leftColours 1 x).1) hg' hN' hQ h₂ hβ' x' hc'
    hsplit hL).2
  have hsize : Canon.KLR.size (embedContent (pairColour (1 : Equiv.Perm (Fin (l + 2))) j) g 2) =
      Multiset.card (capContent C w lam j) + 2 := by
    rw [size_pairBox, Canon.KLR.size, hg]
  have he : ∀ (z : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹)
        (ν + capContent C w (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j'))
      (z' : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹)
        (ν + capContent C w lam j)), HEq z z' →
      (algebraValue hQ lam hN 1 h₁ (capIdem C Q w x)).val *
          braidingValue hQ lam hN 1 (crossingPerm i₂ * crossingPerm i₁) h₁ (op z' • θ) =
        slideWord hQ.toOther lam rc hsplit *
          ((algebraValue hQ lam hN' (crossingPerm i₂ * crossingPerm i₁ * 1) h₂
              (capIdem C Q w x')).val *
            (algebraValue hQ lam hN' (crossingPerm i₂ * crossingPerm i₁ * 1) h₂ z).val) := by
    intro z z' hz
    rw [← braidingValue_smul, ← gapIdem_eq_capIdem x, smul_comm, hθ,
      braidingValue_op_smul hQ lam hN 1 (crossingPerm i₂ * crossingPerm i₁) h₁ rfl h₂, hθv,
      ← val_algebraValue_eq_of_heq hQ hN' hN (crossingPerm i₂ * crossingPerm i₁ * 1) h₂ hz,
      ← val_algebraValue_gapIdem_congr hQ hN' hN (crossingPerm i₂ * crossingPerm i₁ * 1) h₂ hcc,
      ← hx'w, ← hx'p,
      gapIdem_eq_capIdem x', ← mul_assoc, slideWord_eq, size_gapLeft, hsize,
      mul_assoc _ (slideBottom _ _ _ _ 1), hS]
  refine ⟨fun z z' hz => ?_, fun y => ?_⟩
  · refine (Iff.of_eq (congrArg (· = 0) (op_smul_prodTmul _ _ _ _ _))).trans ?_
    exact hW.prodTmul_eq_zero_iff hcap rfl hord z (he z z' hz)
  · obtain ⟨b, hb⟩ := exists_idem_smul_eq_prodTmul hcap
      (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
        (ν + capContent C w lam j)) x y
    obtain ⟨z, hz⟩ := hW.exists_prodTmul_eq hcap rfl hord b
    obtain ⟨z', hz'⟩ := exists_heq_of_eq hM z
    exact ⟨z', hb.trans ((hz _ (he z z' hz')).trans (op_smul_prodTmul _ _ _ _ _).symm)⟩

omit hμ in
/-- A crossing away from the gap takes the element of a step to that of the exchanged
arrangement. -/
theorem crossPos_smul_stepPass {t : StendhalTriple (lam ∘ gapSkip j) ν} {q p : ℕ}
    (hqt : t.word[q]? = some none) (hr : redCount (t.word.take q) = j) (hp : p ≠ q)
    (hp' : p + 1 ≠ q)
    {θ θ' : BraidingBimodule Q lam (crossingPerm i₂ * crossingPerm i₁) (ν + capContent C w lam j)}
    (hθ : gapIdem (ν := ν + capContent C w lam j) Q lam (capContent C w lam j) t.word q • θ = θ)
    (hθE : op (gapIdem (ν := ν + capContent C w lam j) Q
      (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹)
      (capContent C w lam j) t.word (q + 1)) • θ = θ)
    (hθ' : t.swapPos p = t → θ' = θ)
    (hθv : braidingValue hQ lam hN 1 (crossingPerm i₂ * crossingPerm i₁) h₁ θ =
      colourValue hQ.toOther lam N (crossingWord (extParams hQ.toOther lam) _
          (passLetters q (Multiset.card (capContent C w lam j) + 2))) *
        (algebraValue hQ lam hN (crossingPerm i₂ * crossingPerm i₁ * 1) h₂
          (gapIdem Q _ (capContent C w lam j) t.word (q + 1))).val)
    (hθ'v : braidingValue hQ lam hN 1 (crossingPerm i₂ * crossingPerm i₁) h₁ θ' =
      colourValue hQ.toOther lam N (crossingWord (extParams hQ.toOther lam) _
          (passLetters q (Multiset.card (capContent C w lam j) + 2))) *
        (algebraValue hQ lam hN (crossingPerm i₂ * crossingPerm i₁ * 1) h₂
          (gapIdem Q _ (capContent C w lam j) (t.swapPos p).word (q + 1))).val) :
    crossPos (ν := ν) Q (lam ∘ gapSkip j) p • prodTmul (cupBimodule C Q D w lam j ν)
        (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
          (ν + capContent C w lam j)) (gapClass C Q D w lam j t q) θ =
      op (crossPos (ν := ν + capContent C w lam j) Q
        (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹)
        (boxShiftPos (q + 1) (Multiset.card (capContent C w lam j)) p)) •
        prodTmul (cupBimodule C Q D w lam j ν)
          (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
            (ν + capContent C w lam j)) (gapClass C Q D w lam j (t.swapPos p) q) θ' := by
  have hσ : MovesGap (crossingPerm i₂ * crossingPerm i₁) j j' :=
    movesGap_crossingPerm (.inl ⟨hi₁, hi₂, hj'⟩)
  have hlt := (List.getElem?_eq_some_iff.1 hqt).1
  by_cases hred : t.word.length ≤ p + 1 ∨ t.word[p]? = some none ∧ t.word[p + 1]? = some none
  · have hswap : t.swapPos p = t := word_injective (by rw [word_swapPos, swapAt_eq_self hred])
    refine (smul_prodTmul _ _ _ _ _).trans (Eq.trans ?_ (op_smul_prodTmul _ _ _ _ _).symm)
    have hγ : crossPos (ν := ν) Q (lam ∘ gapSkip j) p • gapClass C Q D w lam j t q = 0 := by
      rw [← idem_smul_gapClass t, smul_smul, Webster.crossPos_mul_idem_eq_zero t hred, zero_smul]
    have h0 : op (crossPos (ν := ν + capContent C w lam j) Q
        (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹)
        (boxShiftPos (q + 1) (Multiset.card (capContent C w lam j)) p)) • θ = 0 := by
      rw [← hθE, smul_smul, ← op_mul, gapIdem_mul_crossPos_eq_zero hlt (by omega) hred, op_zero,
        zero_smul]
    rw [hswap, hθ' hswap, hγ, map_zero]
    exact ((congrArg _ h0).trans (map_zero _)).symm
  obtain ⟨hlen, hxy⟩ := not_or.1 hred
  obtain ⟨a, ha⟩ : ∃ a, t.word[p]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b, t.word[p + 1]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hab : a ≠ none ∨ b ≠ none := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hxy ⟨ha.trans (congrArg some hc.1), hb.trans (congrArg some hc.2)⟩
  exact crossPos_smul_pass_far (hg := hg) (hN := hN) (hQ := hQ) (h := h₁) (hcap := hcap)
    (hπ := rfl) (h' := h₂) (hord := by
      simp only [mul_one, inv_one, Equiv.Perm.one_apply, hσ.first, hσ.second]
      exact Fin.castSucc_lt_succ) (hn := rfl) (g' := capContent C w lam j) (hg' := rfl)
    hlt hr hp hp' ha hb hab hθ hθv hθ'v

end Kernel

/-- **The product of a cup and a step to the right is the moved cup.** -/
theorem nonempty_slideStep_right (hD : (D : ℤ) = C.index) (hw : C.IsLongestWord w)
    (lam : Fin (l + 2) → I → ℕ) (j j' : Fin (l + 1)) (i₁ i₂ : Fin (l + 2 - 1))
    (hi : (i₁ : ℕ) = j + 1 ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) = j + 1)
    (hlab : lam j.succ = dualWeight C w (lam j.castSucc))
    (e : lam ∘ gapSkip j = (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) ∘ gapSkip j')
    (hμ : lam j.castSucc = (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j'.castSucc)
    (ν : Multiset I) :
    Nonempty (prodBimodule (cupBimodule C Q D w lam j ν)
        (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
          (ν + capContent C w lam j)) ≅
      castBimodule e.symm rfl rfl (congrArg (fun μ => ν + content C w μ) hμ.symm)
        (cupBimodule C Q D w (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j' ν)) := by
  obtain ⟨hi₁, hi₂, hj'⟩ := hi
  have hQ : IsParameterPolynomials C Q := Fact.out
  have hσ : MovesGap (crossingPerm i₂ * crossingPerm i₁) j j' :=
    movesGap_crossingPerm (.inl ⟨hi₁, hi₂, hj'⟩)
  set σ := crossingPerm i₂ * crossingPerm i₁
  set lam' := lam ∘ ⇑σ⁻¹
  have hμ₂ : lam j.succ = lam' j'.succ := congrArg lam (Equiv.Perm.eq_inv_iff_eq.2 hσ.second)
  have hlab' : lam' j'.succ = dualWeight C w (lam' j'.castSucc) := by rw [← hμ₂, ← hμ, hlab]
  have hcap := hasCapModules_of_isLongestWord C Q D w lam j hw hlab ν
  have hcap' := hasCapModules_of_isLongestWord C Q D w lam' j' hw hlab' ν
  have hcc : capContent C w lam' j' = capContent C w lam j := congrArg (content C w) hμ.symm
  have hM : ν + capContent C w lam' j' = ν + capContent C w lam j := congrArg (ν + ·) hcc
  have hn : Multiset.card (capContent C w lam' j') = Multiset.card (capContent C w lam j) :=
    congrArg Multiset.card hcc
  have hj := j.isLt
  have hj₂ := j'.isLt
  set r : Fin l := ⟨j, by omega⟩
  set N : I →₀ ℕ := Multiset.toFinsupp (ν + capContent C w lam j)
  have hN : Finsupp.toMultiset N = ν + capContent C w lam j := Multiset.toFinsupp_toMultiset _
  set g : I →₀ ℕ := Multiset.toFinsupp (capContent C w lam j)
  have hg : Finsupp.toMultiset g = capContent C w lam j := Multiset.toFinsupp_toMultiset _
  have h₁ : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹ := by simp
  have h₂ : lam' = lam ∘ ⇑(σ * 1)⁻¹ := by rw [mul_one]
  have hord : (σ * 1) ((1 : Equiv.Perm (Fin (l + 2)))⁻¹ j.castSucc) <
      (σ * 1) ((1 : Equiv.Perm (Fin (l + 2)))⁻¹ j.succ) := by
    simp only [mul_one, inv_one, Equiv.Perm.one_apply, hσ.first, hσ.second]
    exact Fin.castSucc_lt_succ
  have hq : ∀ t : StendhalTriple (lam ∘ gapSkip j) ν,
      t.word[redPos t.kappa r]? = some none ∧
        redCount (t.word.take (redPos t.kappa r)) = j := fun t =>
    ⟨getElem?_redPos t r, redCount_take_redPos t r⟩
  choose θ hθ₁ hθ₂ hθ₃ hθ₄ using fun t : StendhalTriple (lam ∘ gapSkip j) ν =>
    exists_gapPass (D := D) (Q := Q) hD hw hi₁ hi₂ hlab t (hq t).1 (hq t).2
  have hlt : ∀ t : StendhalTriple (lam ∘ gapSkip j) ν, redPos t.kappa r < t.word.length := fun t =>
    (List.getElem?_eq_some_iff.1 (hq t).1).1
  refine nonempty_iso_castBimodule_cup_of_moves hcap' e.symm hM r (by simp [r, hj'])
    (fun t => prodTmul (cupBimodule C Q D w lam j ν)
      (braidingGradedBimodule C D Q lam σ (ν + capContent C w lam j))
      (gapClass C Q D w lam j t (redPos t.kappa r)) (θ t))
    (fun t => ?_) (fun t => ?_)
    (fun t x' hw' hp' => (stepPass_kernel_span hi₁ hi₂ hj' hg hN hQ h₁ h₂ hμ hcap (hq t).1
      (hq t).2 (hθ₁ t) (hθ₄ t hQ lam hN 1 h₁ h₂) x' hw' hp').1)
    (fun t y => ?_) (fun t p => ?_) (fun t p hp hp' => ?_) (fun t i hi => ?_)
    (fun t p i hp hi => ?_)
  · exact (smul_prodTmul _ _ _ _ _).trans (by rw [idem_smul_gapClass])
  · rw [← hμ]
    exact AddSubgroup.subset_closure ⟨_, 0, _, gapClass_mem_deg (hlt t).le (hq t).2, θ t,
      hθ₃ t, add_zero _, rfl⟩
  · obtain ⟨x', hx', hx'p⟩ := exists_capPlace (lamPlus := lam') (j := j') (t.relabel _)
      (P := redPos t.kappa r + 1) (by simpa using hlt t) (by
        show redCount (t.word.take _) = _
        rw [List.take_add_one, (hq t).1, redCount_append, (hq t).2, hj']
        simp)
    exact (stepPass_kernel_span hi₁ hi₂ hj' hg hN hQ h₁ h₂ hμ hcap (hq t).1 (hq t).2 (hθ₁ t)
      (hθ₄ t hQ lam hN 1 h₁ h₂) x' (by rw [hx']; rfl) hx'p).2 y
  · rw [hn]
    exact dotPos_smul_pass (hg := hg) (hN := hN) (hQ := hQ) (h := h₁) (hcap := hcap) (hπ := rfl)
      (h' := h₂) (hord := hord) (hn := rfl) (g' := capContent C w lam j) (hθ := hθ₁ t)
      (hθv := hθ₄ t hQ lam hN 1 h₁ h₂) (hlt t) (hq t).2 p
  · rw [hn]
    have hword : redPos (t.swapPos p).kappa r = redPos t.kappa r := redPos_eq_of_redCount _
      (by rw [word_swapPos, Canon.KLR.swapAt_getElem? _ (Ne.symm hp) (Ne.symm hp')]
          exact (hq t).1)
      (by rw [word_swapPos, redCount_take_swapAt _ hp', (hq t).2])
    have h₄ := hθ₄ (t.swapPos p) hQ lam hN 1 h₁ h₂
    rw [hword] at h₄
    rw [hword]
    exact crossPos_smul_stepPass hi₁ hi₂ hj' hg hN hQ h₁ h₂ hcap (hq t).1 (hq t).2 hp hp'
      (hθ₁ t) (hθ₂ t) (congrArg θ) (hθ₄ t hQ lam hN 1 h₁ h₂) h₄
  · rw [hn]
    obtain ⟨hq', -, -⟩ := redPos_swapPos_right t r hi
    have e₁ := hθ₁ (t.swapPos (redPos t.kappa r))
    have e₄ := hθ₄ (t.swapPos (redPos t.kappa r)) hQ lam hN 1 h₁ h₂
    rw [hq'] at e₁ e₄
    rw [hq']
    exact crossPos_smul_pass_right (hg := hg) (hN := hN) (hQ := hQ) (h := h₁) (hcap := hcap)
      (hπ := rfl) (h' := h₂) (hord := hord) (hn := rfl) (g' := capContent C w lam j) (hg' := rfl)
      (hq t).2 (hq t).1 hi (hθ₁ t) (hθ₄ t hQ lam hN 1 h₁ h₂) e₁ e₄
  · rw [hn]
    obtain ⟨hq', -, -⟩ := redPos_swapPos_left t r hp hi
    have e₁ := hθ₁ t
    have e₁' := hθ₄ t hQ lam hN 1 h₁ h₂
    have e₄ := hθ₄ (t.swapPos p) hQ lam hN 1 h₁ h₂
    rw [← hp] at e₁ e₁'
    rw [hq'] at e₄
    rw [← hp, hq']
    exact crossPos_smul_pass_left (hg := hg) (hN := hN) (hQ := hQ) (h := h₁) (hcap := hcap)
      (hπ := rfl) (h' := h₂) (hord := hord) (hn := rfl) (g' := capContent C w lam j) (hg' := rfl)
      (hp ▸ (hq t).2) hi (hp ▸ (hq t).1) e₁ e₁' e₄

end FloerLinks.Webster.CupMiddle

end
