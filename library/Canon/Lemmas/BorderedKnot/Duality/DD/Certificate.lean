/-
Equivalences from certificates in a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.PointLetters
import Canon.Lemmas.BorderedKnot.Duality.DD.Support
import Canon.Lemmas.BorderedKnot.Invariance.CrossingWordGradings

/-!
# Certificates in a window

Five tables of a window, a map between two carriers and the blocks of a null homotopy of its
cone, are a certificate when their terms are realisable and their equations hold modulo two in the
window.  If outside the window the matrices of the carriers commute with the tables, a
certificate of the right degrees makes the carriers equivalent.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DDWindow.IsCertificate.isEquivalentAlong`: a certificate gives an equivalence.
-/

open scoped TensorProduct

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra DAOperations DD Duality

/-- Tables `f`, `a`, `b`, `c`, `e` of a window, between carriers with generators `G`, `H` and
matrices `C`, `D`: a map and the blocks of a null homotopy of its cone. -/
structure IsCertificate (w : ℕ) (upA upB : List Bool) (G H : List Gen) (C D f a b c e : Tab) :
    Prop where
  isTab_C : isTab w upA upB G G C = true
  isTab_D : isTab w upA upB H H D = true
  isTab_f : isTab w upA upB G H f = true
  isTab_a : isTab w upA upB G G a = true
  isTab_b : isTab w upA upB G H b = true
  isTab_c : isTab w upA upB H G c = true
  isTab_e : isTab w upA upB H H e = true
  free_f : isFreeTab w upB G H f = true
  free_a : isFreeTab w upB G G a = true
  free_b : isFreeTab w upB G H b = true
  free_c : isFreeTab w upB H G c = true
  free_e : isFreeTab w upB H H e = true
  eq_f : isZero (addTab G.length (diffTab w upA upB G H f) (addTab G.length
    (mulTab w upA upB G H C f) (mulTab w upA upB G H f D))) = true
  eq_a : isZero (addTab G.length (diffTab w upA upB G G a) (addTab G.length (idTab w G)
    (addTab G.length (addTab G.length (mulTab w upA upB G G C a) (mulTab w upA upB G G f c))
      (mulTab w upA upB G G a C)))) = true
  eq_b : isZero (addTab G.length (diffTab w upA upB G H b) (addTab G.length
    (addTab G.length (mulTab w upA upB G H C b) (mulTab w upA upB G H f e))
    (addTab G.length (mulTab w upA upB G H a f) (mulTab w upA upB G H b D)))) = true
  eq_c : isZero (addTab H.length (diffTab w upA upB H G c) (addTab H.length
    (mulTab w upA upB H G D c) (mulTab w upA upB H G c C))) = true
  eq_e : isZero (addTab H.length (diffTab w upA upB H H e) (addTab H.length (idTab w H)
    (addTab H.length (mulTab w upA upB H H D e) (addTab H.length (mulTab w upA upB H H c f)
      (mulTab w upA upB H H e D))))) = true

namespace Frame

variable {m k o w : ℕ} {S S₂ : Finset ℕ} {G H : List Gen} {Z Z' : Type*}

/-- Generators with one number that agree outside the window are equal. -/
theorem eq_of_num_eq (P : Frame m k o w G Z) {g h : Z}
    (hso : SameOutside o w (P.top g).1 (P.top h).1) (hn : P.num g = P.num h) : g = h := by
  have hc : P.code g = P.code h := by rw [← P.genNum_num, ← P.genNum_num, hn]
  refine P.ext _ _ (congrArg Gen.corners hc) (Subtype.ext (Finset.ext fun a => ?_))
  by_cases ha : a < o ∨ o + w < a
  · exact hso a ha
  · have hb := congrArg (fun c : Gen => bit c.top (a - o)) hc
    simp only [code, bit_bitsAt, Nat.add_sub_cancel' (show o ≤ a by omega),
      show a - o ≤ w by omega, true_and] at hb
    exact decide_eq_decide.1 hb

variable {X : DAOperations m k S₂ m k S}

/-- The identity is seen in the window. -/
theorem real_idTab (P : Frame m k o w G X.Gen) (hbot : ∀ z, P.bot z = X.left z)
    (htop : ∀ z, P.top z = X.right z) :
    (P.real P (idTab w G) : TensorBlock X X) = idTensor X := by
  classical
  refine Matrix.ext fun g h => ?_
  by_cases hgh : g = h
  · subst hgh
    refine Eq.trans ?_ (if_pos rfl).symm
    rw [real]
    split_ifs with hso
    · rw [idTab, rowAt_map_range _ (P.num_lt g)]
      simp [termValue, place_zero, hbot, htop]
    · exact absurd (fun _ _ => Iff.rfl) hso
  · refine Eq.trans ?_ (if_neg hgh).symm
    rw [real]
    split_ifs with hso
    · rw [idTab, rowAt_map_range _ (P.num_lt g)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, termValue]
      exact if_neg fun e => hgh (P.eq_of_num_eq hso e.symm)
    · rfl

open Classical in
/-- A product with a matrix that is the window's one plus a part commuting with the other
factor. -/
theorem mul_add_mul {P : Frame m k o w G Z} {Q : Frame m k o w H Z'} [Fintype Z] [Fintype Z']
    {upA upB : List Bool} (hs : Sees o w S₂ m S upA upB) (hG : G.Nodup) (hH : H.Nodup)
    {C D f : Tab} (hC : isTab w upA upB G G C = true) (hD : isTab w upA upB H H D = true)
    (hf : isTab w upA upB G H f = true) {M : Matrix Z Z (Coef m k S₂ S)}
    {N : Matrix Z' Z' (Coef m k S₂ S)}
    (hM : M = P.farPart + P.real P C) (hN : N = Q.farPart + Q.real Q D)
    (hcomm : (P.farPart : Matrix Z Z (Coef m k S₂ S)) * (P.real Q f : Matrix Z Z' (Coef m k S₂ S)) +
      P.real Q f * (Q.farPart : Matrix Z' Z' (Coef m k S₂ S)) = 0) :
    M * (P.real Q f : Matrix Z Z' (Coef m k S₂ S)) + P.real Q f * N =
      (P.real Q (mulTab w upA upB G H C f) + P.real Q (mulTab w upA upB G H f D) :
        Matrix Z Z' (Coef m k S₂ S)) := by
  rw [hM, hN, Matrix.add_mul, Matrix.mul_add, real_mul_real hs hG hC hf, real_mul_real hs hH hf hD]
  calc _ = (P.farPart * P.real Q f + P.real Q f * Q.farPart) +
        (P.real Q (mulTab w upA upB G H C f) + P.real Q (mulTab w upA upB G H f D)) := by abel
    _ = _ := by rw [hcomm, zero_add]

end Frame

variable {m k o w n : ℕ} {S S₂ : Finset ℕ} {upA upB : List Bool} {G H : List Gen}
  {P Q : DAOperations m k S₂ m k S} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {grP : P.Gen → ℕ ⊕ ℕ → ℚ}
  {grQ : Q.Gen → ℕ ⊕ ℕ → ℚ} {R : Retraction m k S (DualBasis m k S)}

/-- A certificate of the right degrees gives an equivalence. -/
theorem IsCertificate.isEquivalentAlong {C D f a b c e : Tab}
    (hcert : IsCertificate w upA upB G H C D f a b c e)
    (hR : Represents R DualBasis.cut DualBasis.elem) (hstart : R.start = DualBasis.start)
    (hstop : R.stop = DualBasis.stop) (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hW : IsOrientedMatching m S₂ m S W)
    (harcP : ∀ x, ∀ p ∈ boundaryPoints m m, grP x (W p) = grP x p)
    (harcQ : ∀ x, ∀ p ∈ boundaryPoints m m, grQ x (W p) = grQ x p)
    (hAP : ∀ x, P.alexander x = (∑ p ∈ boundaryPoints m m, grP x p) / 2)
    (hAQ : ∀ x, Q.alexander x = (∑ p ∈ boundaryPoints m m, grQ x p) / 2)
    (hdegP : ∀ x as y q, coeff (P.op x as y) q ≠ 0 →
      HasDegree P W grP (-1) x (inputWeight as) (wordDegree as) y q)
    (hdegQ : ∀ x as y q, coeff (Q.op x as y) q ≠ 0 →
      HasDegree Q W grQ (-1) x (inputWeight as) (wordDegree as) y q)
    (hnP : ∀ x as y, n < as.length → P.op x as y = 0)
    (hnQ : ∀ x as y, n < as.length → Q.op x as y = 0)
    (FP : Frame m k o w G P.Gen) (FQ : Frame m k o w H Q.Gen)
    (hbotP : ∀ z, FP.bot z = P.left z) (htopP : ∀ z, FP.top z = P.right z)
    (hbotQ : ∀ z, FQ.bot z = Q.left z) (htopQ : ∀ z, FQ.top z = Q.right z)
    (hs : Frame.Sees o w S₂ m S upA upB) (hG : G.Nodup) (hH : H.Nodup)
    (hMP : wordMatrix P n = FP.farPart + FP.real FP C)
    (hMQ : wordMatrix Q n = FQ.farPart + FQ.real FQ D)
    (hcf : (FP.farPart : TensorBlock P P) * (FP.real FQ f : TensorBlock P Q) +
      FP.real FQ f * (FQ.farPart : TensorBlock Q Q) = 0)
    (hca : (FP.farPart : TensorBlock P P) * (FP.real FP a : TensorBlock P P) +
      FP.real FP a * (FP.farPart : TensorBlock P P) = 0)
    (hcb : (FP.farPart : TensorBlock P P) * (FP.real FQ b : TensorBlock P Q) +
      FP.real FQ b * (FQ.farPart : TensorBlock Q Q) = 0)
    (hcc : (FQ.farPart : TensorBlock Q Q) * (FQ.real FP c : TensorBlock Q P) +
      FQ.real FP c * (FP.farPart : TensorBlock P P) = 0)
    (hce : (FQ.farPart : TensorBlock Q Q) * (FQ.real FQ e : TensorBlock Q Q) +
      FQ.real FQ e * (FQ.farPart : TensorBlock Q Q) = 0)
    (hfdeg : ∀ x y p q, coeff (sliceTensor p ((FP.real FQ f : TensorBlock P Q) x y)) q ≠ 0 →
      HasDegree (coneOf P Q 0) W (Sum.elim grP grQ) (-1) (.inl x) p.totalWeight (-p.maslov)
        (.inr y) q)
    (hadeg : ∀ x y p q, coeff (sliceTensor p ((FP.real FP a : TensorBlock P P) x y)) q ≠ 0 →
      HasDegree (coneOf P Q 0) W (Sum.elim grP grQ) 1 (.inl x) p.totalWeight (-p.maslov)
        (.inl y) q)
    (hbdeg : ∀ x y p q, coeff (sliceTensor p ((FP.real FQ b : TensorBlock P Q) x y)) q ≠ 0 →
      HasDegree (coneOf P Q 0) W (Sum.elim grP grQ) 1 (.inl x) p.totalWeight (-p.maslov)
        (.inr y) q)
    (hcdeg : ∀ x y p q, coeff (sliceTensor p ((FQ.real FP c : TensorBlock Q P) x y)) q ≠ 0 →
      HasDegree (coneOf P Q 0) W (Sum.elim grP grQ) 1 (.inr x) p.totalWeight (-p.maslov)
        (.inl y) q)
    (hedeg : ∀ x y p q, coeff (sliceTensor p ((FQ.real FQ e : TensorBlock Q Q) x y)) q ≠ 0 →
      HasDegree (coneOf P Q 0) W (Sum.elim grP grQ) 1 (.inr x) p.totalWeight (-p.maslov)
        (.inr y) q) :
    IsEquivalentAlong W P Q := by
  classical
  refine isEquivalentAlong_of_blocks hR hstart hstop hP hQ hW
    (gr := Sum.elim grP grQ) ?_ ?_ (hasDegree_cone hdegP hdegQ)
    (fun x as y h _ => cone_length hnP hnQ x as y h)
    (f := FP.real FQ f) (a := FP.real FP a) (b := FP.real FQ b) (c := FQ.real FP c)
    (e := FQ.real FQ e)
    (Frame.isSupportedBlock_real hstart hstop FP FQ htopP htopQ hs hcert.isTab_f hcert.free_f)
    (Frame.isSupportedBlock_real hstart hstop FP FP htopP htopP hs hcert.isTab_a hcert.free_a)
    (Frame.isSupportedBlock_real hstart hstop FP FQ htopP htopQ hs hcert.isTab_b hcert.free_b)
    (Frame.isSupportedBlock_real hstart hstop FQ FP htopQ htopP hs hcert.isTab_c hcert.free_c)
    (Frame.isSupportedBlock_real hstart hstop FQ FQ htopQ htopQ hs hcert.isTab_e hcert.free_e)
    hfdeg hadeg hbdeg hcdeg hedeg ?_ ?_ ?_ ?_ ?_
  · rintro (x | x) p hp
    exacts [harcP x p hp, harcQ x p hp]
  · rintro (x | x)
    exacts [hAP x, hAQ x]
  · intro x y
    have key : (FP.real FQ f : TensorBlock P Q).map dTensor + (wordMatrix P n * FP.real FQ f +
        FP.real FQ f * wordMatrix Q n) = 0 := by
      rw [Frame.map_dTensor_real hs hcert.isTab_f, Frame.mul_add_mul hs hG hH hcert.isTab_C
        hcert.isTab_D hcert.isTab_f hMP hMQ hcf]
      simp only [← Frame.real_add_real (P := FP) (Q := FQ) le_rfl]
      exact Frame.real_eq_zero hcert.eq_f
    simpa only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply] using congr_fun₂ key x y
  · intro x y
    have key : (FP.real FP a : TensorBlock P P).map dTensor + (idTensor P +
        ((wordMatrix P n * FP.real FP a + FP.real FQ f * FQ.real FP c) +
          FP.real FP a * wordMatrix P n)) = 0 := by
      rw [add_right_comm (wordMatrix P n * _), Frame.mul_add_mul hs hG hG hcert.isTab_C
        hcert.isTab_C hcert.isTab_a hMP hMP hca,
        Frame.real_mul_real hs hH hcert.isTab_f hcert.isTab_c,
        Frame.map_dTensor_real hs hcert.isTab_a, ← FP.real_idTab hbotP htopP]
      rw [← Frame.real_eq_zero (P := FP) (Q := FP) hcert.eq_a]
      simp only [Frame.real_add_real le_rfl]
      abel
    simpa only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply] using congr_fun₂ key x y
  · intro x y
    have key : (FP.real FQ b : TensorBlock P Q).map dTensor +
        ((wordMatrix P n * FP.real FQ b + FP.real FQ f * FQ.real FQ e) +
          (FP.real FP a * FP.real FQ f + FP.real FQ b * wordMatrix Q n)) = 0 := by
      rw [add_comm (FP.real FP a * _) (FP.real FQ b * wordMatrix Q n),
        add_add_add_comm, Frame.mul_add_mul hs hG hH hcert.isTab_C
        hcert.isTab_D hcert.isTab_b hMP hMQ hcb, Frame.map_dTensor_real hs hcert.isTab_b,
        Frame.real_mul_real hs hG hcert.isTab_a hcert.isTab_f,
        Frame.real_mul_real hs hH hcert.isTab_f hcert.isTab_e]
      rw [← Frame.real_eq_zero (P := FP) (Q := FQ) hcert.eq_b]
      simp only [Frame.real_add_real le_rfl]
      abel
    simpa only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply] using congr_fun₂ key x y
  · intro x y
    have key : (FQ.real FP c : TensorBlock Q P).map dTensor + (wordMatrix Q n * FQ.real FP c +
        FQ.real FP c * wordMatrix P n) = 0 := by
      rw [Frame.map_dTensor_real hs hcert.isTab_c, Frame.mul_add_mul hs hH hG hcert.isTab_D
        hcert.isTab_C hcert.isTab_c hMQ hMP hcc]
      simp only [← Frame.real_add_real (P := FQ) (Q := FP) le_rfl]
      exact Frame.real_eq_zero hcert.eq_c
    simpa only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply] using congr_fun₂ key x y
  · intro x y
    have key : (FQ.real FQ e : TensorBlock Q Q).map dTensor + (idTensor Q +
        (wordMatrix Q n * FQ.real FQ e + (FQ.real FP c * FP.real FQ f +
          FQ.real FQ e * wordMatrix Q n))) = 0 := by
      rw [add_left_comm (wordMatrix Q n * _), Frame.mul_add_mul hs hH hH hcert.isTab_D
        hcert.isTab_D hcert.isTab_e hMQ hMQ hce, Frame.map_dTensor_real hs hcert.isTab_e,
        Frame.real_mul_real hs hG hcert.isTab_c hcert.isTab_f, ← FQ.real_idTab hbotQ htopQ]
      rw [← Frame.real_eq_zero (P := FQ) (Q := FQ) hcert.eq_e]
      simp only [Frame.real_add_real le_rfl]
      abel
    simpa only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply] using congr_fun₂ key x y

end BorderedKnot.DDWindow
