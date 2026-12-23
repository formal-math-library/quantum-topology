/-
Words of crossings in a window with a certificate.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.CommutesNear
import Canon.Lemmas.BorderedKnot.Duality.DD.WordModel
import Canon.Lemmas.BorderedKnot.Duality.Retraction

/-!
# Words of crossings with a certificate

Five tables of a window are a certificate of two words of crossings with the same strands when
they are a certificate for the tables of the words, have the degrees of a map and of the blocks of
a null homotopy, and commute with the letters at the two points next to the window.  All this is
decided in the window, and it makes the words equivalent along their strands.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.DDWindow.IsWordCertificate`: a certificate of two words of a window.

## Main results

* `BorderedKnot.isEquivalentAlong_crossingWord`: the equivalence.
-/

open scoped TensorProduct

namespace BorderedKnot

open SliceAlgebra DAOperations DD Duality DDWindow

variable {m k o w n : ℕ} {S S₂ T : Finset ℕ} {upA upB : List Bool} {st st' : List Cross}
  {C D f a b c e : Tab}

/-- Carriers with graded frames and a graded certificate are equivalent. -/
theorem isEquivalentAlong_of_frames {P : DAOperations m k S₂ m k S}
    (Q : DAOperations m k T m k S) (eT : T = S₂) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    {grP : P.Gen → ℕ ⊕ ℕ → ℚ} {grQ : Q.Gen → ℕ ⊕ ℕ → ℚ} {G H : List Gen}
    (FP : Frame m k o w G P.Gen) (FQ : Frame m k o w H Q.Gen)
    (hcert : IsCertificate w upA upB G H C D f a b c e)
    (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hW : IsOrientedMatching m S₂ m S W)
    (hWst : W = crossingWordArcs (shiftWord o st))
    (hWst' : W = crossingWordArcs (shiftWord o st'))
    (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) (hst' : ∀ x ∈ st', 1 ≤ x.2 ∧ x.2 + 1 ≤ w)
    (hS₂ : upwardBelow (shiftWord o st) S = S₂) (hT : upwardBelow (shiftWord o st') S = T)
    (hAP : ∀ x, P.alexander x = (∑ p ∈ boundaryPoints m m, grP x p) / 2)
    (hAQ : ∀ x, Q.alexander x = (∑ p ∈ boundaryPoints m m, grQ x p) / 2)
    (hdegP : ∀ x as y q, coeff (P.op x as y) q ≠ 0 →
      HasDegree P W grP (-1) x (inputWeight as) (wordDegree as) y q)
    (hdegQ : ∀ x as y q, coeff (Q.op x as y) q ≠ 0 →
      HasDegree Q W grQ (-1) x (inputWeight as) (wordDegree as) y q)
    (hnP : ∀ x as y, n < as.length → P.op x as y = 0)
    (hnQ : ∀ x as y, n < as.length → Q.op x as y = 0)
    (hgP : IsGradedFrame P W grP st 0 FP id) (hgQ : IsGradedFrame Q W grQ st' 0 FQ id)
    (htopP : ∀ z, FP.top z = P.right z) (htopQ : ∀ z, FQ.top z = Q.right z)
    (hs : Frame.Sees o w S₂ m S upA upB) (hG : G.Nodup) (hH : H.Nodup)
    (hMP : wordMatrix P n = FP.farPart + FP.real FP C)
    (hMQ : wordMatrix Q n = FQ.farPart + FQ.real FQ D)
    (hcf : (FP.farPart : Matrix P.Gen P.Gen (Coef m k S₂ S)) *
      (FP.real FQ f : Matrix P.Gen Q.Gen (Coef m k S₂ S)) +
        FP.real FQ f * (FQ.farPart : Matrix Q.Gen Q.Gen (Coef m k S₂ S)) = 0)
    (hca : (FP.farPart : Matrix P.Gen P.Gen (Coef m k S₂ S)) *
      (FP.real FP a : Matrix P.Gen P.Gen (Coef m k S₂ S)) +
        FP.real FP a * (FP.farPart : Matrix P.Gen P.Gen (Coef m k S₂ S)) = 0)
    (hcb : (FP.farPart : Matrix P.Gen P.Gen (Coef m k S₂ S)) *
      (FP.real FQ b : Matrix P.Gen Q.Gen (Coef m k S₂ S)) +
        FP.real FQ b * (FQ.farPart : Matrix Q.Gen Q.Gen (Coef m k S₂ S)) = 0)
    (hcc : (FQ.farPart : Matrix Q.Gen Q.Gen (Coef m k S₂ S)) *
      (FQ.real FP c : Matrix Q.Gen P.Gen (Coef m k S₂ S)) +
        FQ.real FP c * (FP.farPart : Matrix P.Gen P.Gen (Coef m k S₂ S)) = 0)
    (hce : (FQ.farPart : Matrix Q.Gen Q.Gen (Coef m k S₂ S)) *
      (FQ.real FQ e : Matrix Q.Gen Q.Gen (Coef m k S₂ S)) +
        FQ.real FQ e * (FQ.farPart : Matrix Q.Gen Q.Gen (Coef m k S₂ S)) = 0)
    (hgf : isGradedTab w (upAt o w S) st st' 1 0 (-1) G H f = true)
    (hga : isGradedTab w (upAt o w S) st st 1 1 1 G G a = true)
    (hgb : isGradedTab w (upAt o w S) st st' 1 0 1 G H b = true)
    (hgc : isGradedTab w (upAt o w S) st' st 0 1 1 H G c = true)
    (hge : isGradedTab w (upAt o w S) st' st' 0 0 1 H H e = true) :
    IsEquivalentAlong W P (Q.retarget eT) := by
  subst eT
  have h₁ := hgP.inl (Q := Q) (gr' := grQ)
  have h₂ := hgQ.inr (P := P) (gr := grP)
  exact hcert.isEquivalentAlong (R := DualBasis.retraction m k S)
    DualBasis.represents_retraction rfl rfl hP hQ hW
    (fun x p _ => hgP.arc x p) (fun x p _ => hgQ.arc x p) hAP hAQ hdegP hdegQ hnP hnQ FP FQ
    (fun z => (hgP.left z).symm) htopP (fun z => (hgQ.left z).symm) htopQ hs hG hH hMP hMQ
    hcf hca hcb hcc hce
    (fun x y p q => hasDegree_real hst hS₂ hWst h₁ h₂ hs hcert.isTab_f hgf x y p q)
    (fun x y p q => hasDegree_real hst hS₂ hWst h₁ h₁ hs hcert.isTab_a hga x y p q)
    (fun x y p q => hasDegree_real hst hS₂ hWst h₁ h₂ hs hcert.isTab_b hgb x y p q)
    (fun x y p q => hasDegree_real hst' hT hWst' h₂ h₁ hs hcert.isTab_c hgc x y p q)
    (fun x y p q => hasDegree_real hst' hT hWst' h₂ h₂ hs hcert.isTab_e hge x y p q)

namespace DDWindow

/-- Tables `f`, `a`, `b`, `c`, `e` that join two words of a window with the upward points `up`
above. -/
structure IsWordCertificate (w : ℕ) (up : List Bool) (st st' : List Cross) (f a b c e : Tab) :
    Prop where
  cert : IsCertificate w (upBelowAll w st up) (up.map fun b => !b) (gensOf w st) (gensOf w st')
    (crossTab w up st) (crossTab w up st') f a b c e
  graded_f : isGradedTab w up st st' 1 0 (-1) (gensOf w st) (gensOf w st') f = true
  graded_a : isGradedTab w up st st 1 1 1 (gensOf w st) (gensOf w st) a = true
  graded_b : isGradedTab w up st st' 1 0 1 (gensOf w st) (gensOf w st') b = true
  graded_c : isGradedTab w up st' st 0 1 1 (gensOf w st') (gensOf w st) c = true
  graded_e : isGradedTab w up st' st' 0 0 1 (gensOf w st') (gensOf w st') e = true
  commutes_f : commutesNear w (upBelowAll w st up) (up.map fun b => !b) (gensOf w st)
    (gensOf w st') f = true
  commutes_a : commutesNear w (upBelowAll w st up) (up.map fun b => !b) (gensOf w st)
    (gensOf w st) a = true
  commutes_b : commutesNear w (upBelowAll w st up) (up.map fun b => !b) (gensOf w st)
    (gensOf w st') b = true
  commutes_c : commutesNear w (upBelowAll w st up) (up.map fun b => !b) (gensOf w st')
    (gensOf w st) c = true
  commutes_e : commutesNear w (upBelowAll w st up) (up.map fun b => !b) (gensOf w st')
    (gensOf w st') e = true

end DDWindow

/-- Words of crossings of a window with a graded certificate are equivalent. -/
theorem isEquivalentAlong_crossingWord (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w)
    (hst' : ∀ x ∈ st', 1 ≤ x.2 ∧ x.2 + 1 ≤ w) (hw : o + w ≤ m)
    (htopPoint : ∀ t, 1 ≤ t → t ≤ w → topPoint st t = topPoint st' t)
    (eT : upwardBelow (shiftWord o st') S = upwardBelow (shiftWord o st) S)
    (hcert : IsWordCertificate w (upAt o w S) st st' f a b c e) :
    (crossingWord m k S (shiftWord o st)).IsEquivalentAlong (crossingWordArcs (shiftWord o st))
      ((crossingWord m k S (shiftWord o st')).retarget eT) := by
  have hW := crossingWordArcs_eq_of_topPoint (o := o) hst hst' htopPoint
  have hfit := shiftWord_fits hst hw
  have hfit' := shiftWord_fits hst' hw
  have hs : Frame.Sees o w (upwardBelow (shiftWord o st) S) m S
      (upBelowAll w st (upAt o w S)) ((upAt o w S).map fun b => !b) :=
    ⟨hw, (upAt_upwardBelow hst).symm, (upAt_compl hw).symm⟩
  have hlenP : 2 ^ st.length ≤ 2 ^ st.length + 2 ^ st'.length := Nat.le_add_right _ _
  have hlenQ : 2 ^ st'.length ≤ 2 ^ st.length + 2 ^ st'.length := Nat.le_add_left _ _
  set FP := wordFrame (k := k) (S := S) hw st hst
  set FQ := wordFrame (k := k) (S := S) hw st' hst'
  have hspec := wordFrame_spec (k := k) (S := S) hw st hst
  have hspec' := wordFrame_spec (k := k) (S := S) hw st' hst'
  exact isEquivalentAlong_of_frames (crossingWord m k S (shiftWord o st')) eT FP FQ hcert.cert
    (crossingWord_isDABimodule hfit) (crossingWord_isDABimodule hfit')
    (crossingWordArcs_isOrientedMatching hfit) rfl hW hst hst' rfl rfl
    (crossingWord_alexander hfit) (crossingWord_alexander hfit')
    (crossingWord_hasDegree hfit) (hW ▸ crossingWord_hasDegree hfit')
    (fun x as y h => crossingWord_length _ x as y (by simpa using lt_of_le_of_lt hlenP h))
    (fun x as y h => crossingWord_length _ x as y (by simpa using lt_of_le_of_lt hlenQ h))
    (isGradedFrame_crossingWord hst FP (congrFun hspec.1) (congrFun hspec.2.2))
    (hW ▸ isGradedFrame_crossingWord hst' FQ (congrFun hspec'.1) (congrFun hspec'.2.2))
    (congrFun hspec.2.1) (congrFun hspec'.2.1) hs (nodup_gensOf st) (nodup_gensOf st')
    (wordMatrix_crossingWord hw st hst hlenP) (wordMatrix_crossingWord hw st' hst' hlenQ)
    (Frame.farPart_mul_real_of_commutesNear hs (nodup_gensOf _) hcert.cert.isTab_f
      hcert.commutes_f)
    (Frame.farPart_mul_real_of_commutesNear hs (nodup_gensOf _) hcert.cert.isTab_a
      hcert.commutes_a)
    (Frame.farPart_mul_real_of_commutesNear hs (nodup_gensOf _) hcert.cert.isTab_b
      hcert.commutes_b)
    (Frame.farPart_mul_real_of_commutesNear hs (nodup_gensOf _) hcert.cert.isTab_c
      hcert.commutes_c)
    (Frame.farPart_mul_real_of_commutesNear hs (nodup_gensOf _) hcert.cert.isTab_e
      hcert.commutes_e)
    hcert.graded_f hcert.graded_a hcert.graded_b hcert.graded_c hcert.graded_e

end BorderedKnot
