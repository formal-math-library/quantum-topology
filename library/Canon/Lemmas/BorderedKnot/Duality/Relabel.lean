/-
Bimodules with the same operations on letters.
-/
import Canon.Lemmas.BorderedKnot.CancellationModule
import Canon.Lemmas.BorderedKnot.Duality.Isomorphism
import Canon.Lemmas.BorderedKnot.Duality.Retraction
import Canon.Lemmas.BorderedKnot.Invariance.CrossingWordGradings

/-!
# Bimodules with the same operations on letters

Two bimodules whose generators correspond with the same states and gradings and whose operations
agree on lists of letters are equivalent: their matrices over the tensor product with the
canonical bimodule agree, so the correspondence is an isomorphism of these.  Only the lists whose
partners have a product that is not zero matter, and only these need to be of bounded length.
It is enough that the restrictions of the operations to the dual basis agree.

## Main results

* `BorderedKnot.Duality.isEquivalentAlong_of_wordMatrix_eq`: the equivalence.
* `BorderedKnot.Duality.isEquivalentAlong_of_kappa`: the case of equal values on the dual basis.
* `BorderedKnot.Duality.isEquivalentAlong_of_wordMap_ne_zero`: the case of equal operations.
* `BorderedKnot.Duality.isEquivalentAlong_of_letters`: the case of operations of bounded length.
-/

open scoped TensorProduct

namespace BorderedKnot.Duality

open SliceAlgebra DAOperations DD

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The coordinates of the identity over the tensor product. -/
theorem of_coeff_idTensor {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {x y : X.Gen}
    {p : DualElement m₁ k₁ S₁} {b : PureElement m₂ k₂ S₂}
    (h : coeff (sliceTensor p (idTensor X x y)) b ≠ 0) :
    x = y ∧ p = PureElement.idem (X.right x).compl ∧ b = PureElement.idem (X.left x) := by
  simp only [idTensor] at h
  split_ifs at h with hxy
  swap
  · exact absurd (by simp [coeff_eq]) h
  rw [sliceTensor_tmul] at h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1
    (show coeff (basisElem (PureElement.idem (X.right x).compl)) p *
        coeff (basisElem (PureElement.idem (X.left x))) b ≠ 0 from
      fun e => h (((coeffAt b).map_smul _ _).trans e))
  exact ⟨hxy, (Option.some.inj (coeff_ofOption_eq_one (o := some _) h1).2).symm,
    (Option.some.inj (coeff_ofOption_eq_one (o := some _) h2).2).symm⟩

/-- The identity over the tensor product is idempotent. -/
theorem idTensor_mul_idTensor (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    idTensor X * idTensor X = idTensor X := by
  classical
  have key : ∀ {m k : ℕ} {S : Finset ℕ} (e : IdemState m k),
      (basisElem (PureElement.idem e) * basisElem (PureElement.idem e) : SliceAlgebra m k S) =
        basisElem (PureElement.idem e) := fun e => idem_mul_of_left fun p hp => by
    rw [← Option.some.inj (coeff_ofOption_eq_one (o := some (PureElement.idem e)) hp).2]
    rfl
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single x (fun z _ hz => by
    simp [idTensor, Ne.symm hz]) (by simp)]
  by_cases h : x = y
  · subst h
    simp [idTensor, Algebra.TensorProduct.tmul_mul_tmul, key]
  · simp [idTensor, h]

/-- The matrix of a bimodule is unchanged by the identity on either side. -/
theorem idTensor_mul_wordMatrix {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (hX : X.IsDABimodule)
    (n : ℕ) : idTensor X * wordMatrix X n = wordMatrix X n ∧
      wordMatrix X n * idTensor X = wordMatrix X n := by
  classical
  constructor <;> ext x y <;> rw [Matrix.mul_apply]
  · rw [Finset.sum_eq_single x (fun z _ hz => by simp [idTensor, Ne.symm hz]) (by simp)]
    simp only [idTensor, if_true, wordMatrix, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    · exact (hX.idem_mul_op x w y).1
    · exact idem_mul_of_left fun p hp => by
        rw [coeff_partnersAt] at hp
        exact by_contra fun e => hp (if_neg e)
  · rw [Finset.sum_eq_single y (fun z _ hz => by simp [idTensor, hz]) (by simp)]
    simp only [idTensor, if_true, wordMatrix, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hop : X.op x w y = 0
    · simp [hop]
    have hc := hX.incoming x w y hop
    congr 1
    · exact (hX.idem_mul_op x w y).2
    · refine mul_idem_of_right fun p hp => ?_
      rw [coeff_partnersAt] at hp
      split_ifs at hp with hl
      swap
      · exact absurd rfl hp
      rcases eq_or_ne w [] with rfl | h0
      · have hxy : X.right x = X.right y := hc
        rw [wordMap, List.map_nil, List.prod_nil, one_def, coeff_eq, map_sum,
          Finsupp.finsetSum_apply] at hp
        obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
        rw [toFinsupp_basisElem] at hs
        obtain rfl : PureElement.idem s = p :=
          by_contra fun hn => hs (Finsupp.single_eq_of_ne (Ne.symm hn))
        rw [← hxy]
        exact hl
      · exact (ends_of_coeff_wordMap hc h0 hp).2

/-- Bimodules with corresponding generators and the same matrices over the tensor product with
the canonical bimodule are equivalent. -/
theorem isEquivalentAlong_of_wordMatrix_eq (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    {grP : P.Gen → ℕ ⊕ ℕ → ℚ} {grQ : Q.Gen → ℕ ⊕ ℕ → ℚ}
    (harcP : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grP x (W p) = grP x p)
    (harcQ : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grQ x (W p) = grQ x p)
    (hAP : ∀ x, P.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, grP x p) / 2)
    (hAQ : ∀ x, Q.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, grQ x p) / 2)
    (hdegP : ∀ x as y b, coeff (P.op x as y) b ≠ 0 →
      HasDegree P W grP (-1) x (inputWeight as) (wordDegree as) y b)
    (hdegQ : ∀ x as y b, coeff (Q.op x as y) b ≠ 0 →
      HasDegree Q W grQ (-1) x (inputWeight as) (wordDegree as) y b)
    {n : ℕ} (hnP : ∀ x as y, P.op x as y ≠ 0 → wordMap as ≠ 0 → as.length ≤ n)
    (hnQ : ∀ x as y, Q.op x as y ≠ 0 → wordMap as ≠ 0 → as.length ≤ n)
    (s : P.Gen ≃ Q.Gen) (hleft : ∀ x, Q.left (s x) = P.left x)
    (hright : ∀ x, Q.right (s x) = P.right x) (hmaslov : ∀ x, Q.maslov (s x) = P.maslov x)
    (hgr : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grQ (s x) p = grP x p)
    (hword : wordMatrix P n = (wordMatrix Q n).submatrix s s) :
    P.IsEquivalentAlong W Q := by
  classical
  let R := DualBasis.retraction m₁ k₁ S₁
  let f : TensorBlock P Q := (idTensor Q).submatrix s (Equiv.refl Q.Gen)
  let g : TensorBlock Q P := (idTensor Q).submatrix (Equiv.refl Q.Gen) s
  have hid : (idTensor Q).submatrix s s = idTensor P := by
    ext x y
    simp only [Matrix.submatrix_apply, idTensor]
    by_cases h : x = y
    · subst h
      simp [hleft, hright]
    · simp [h]
  obtain ⟨h1, h2⟩ := idTensor_mul_wordMatrix hQ n
  have hterm : ∀ (z : Q.Gen) (e : ℤ) (p : DualElement m₁ k₁ S₁) (b : PureElement m₂ k₂ S₂)
      (u v : (coneOf P Q 0).Gen), (coneOf P Q 0).left u = Q.left z →
      (coneOf P Q 0).left v = Q.left z →
      (coneOf P Q 0).maslov v = (coneOf P Q 0).maslov u + e →
      (∀ q ∈ boundaryPoints m₂ m₁, Sum.elim grP grQ u q = Sum.elim grP grQ v q) →
      p = PureElement.idem (Q.right z).compl → b = PureElement.idem (Q.left z) →
      HasDegree (coneOf P Q 0) W (Sum.elim grP grQ) e u p.totalWeight (-p.maslov) v b := by
    rintro z e p b u v hu hv hm hg rfl rfl
    refine ⟨hu.symm, hv.symm, ?_, fun q hq => ?_⟩
    · rw [(PureElement.idem_gradings _).1, (PureElement.idem_gradings _).1, hm]
      ring
    · rw [hg q hq, funext (PureElement.idem_gradings (Q.left z)).2.2,
        funext (PureElement.idem_gradings (Q.right z).compl).2.2]
      have z₁ : ∀ r : ℕ ⊕ ℕ, Sum.elim (0 : ℕ → ℕ) (fun _ => 0) r = 0 := by rintro (r | r) <;> rfl
      have z₂ : ∀ r : ℕ ⊕ ℕ, Sum.elim (fun _ => 0) (0 : ℕ → ℕ) r = 0 := by rintro (r | r) <;> rfl
      simp [arcWeight, z₁, z₂]
  have hsupp : ∀ (z : Q.Gen) (p : DualElement m₁ k₁ S₁) (u v : IdemState m₁ k₁),
      u = Q.right z → v = Q.right z → p = PureElement.idem (Q.right z).compl →
      ∃ ξ : DualBasis m₁ k₁ S₁, ξ.elem = p ∧ R.start ξ = u ∧ R.stop ξ = v := by
    rintro z p u v rfl rfl rfl
    refine ⟨⟨Q.right z, Q.right z, _, rfl, rfl, [],
      isWord_of_letters rfl (fun a ha => absurd ha List.not_mem_nil), ?_⟩, rfl, rfl, rfl⟩
    have := coeff_partnersAt (Q.right z) ([] : List (PureElement m₁ k₁ S₁))
      (PureElement.idem (Q.right z).compl)
    rw [if_pos (show (PureElement.idem (Q.right z).compl : DualElement m₁ k₁ S₁).left =
      (Q.right z).compl from rfl), partnersAt, wordMap, List.map_nil, List.prod_nil, mul_one]
      at this
    change coeff _ (PureElement.idem (Q.right z).compl) ≠ 0
    rw [wordMap, List.map_nil, List.prod_nil, ← this, coeff_eq, toFinsupp_basisElem,
      Finsupp.single_eq_same]
    exact one_ne_zero
  have hne : ∀ {a : SliceAlgebra m₂ k₂ S₂}, a ≠ 0 → ∃ b, coeff a b ≠ 0 := fun h => by
    by_contra hn
    push Not at hn
    exact h (toFinsupp.injective (Finsupp.ext fun b => by simpa [coeff_eq] using hn b))
  refine isEquivalentAlong_of_iso (R := R) DualBasis.represents_retraction rfl rfl hP hQ hW
    (gr := Sum.elim grP grQ) ?_ ?_ (hasDegree_cone hdegP hdegQ) (n := n) ?_ (f := f) (g := g)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (x | x) <;> [exact harcP x; exact harcQ x]
  · rintro (x | x) <;> [exact hAP x; exact hAQ x]
  · rintro (x | x) w (y | y) h hw
    exacts [hnP x w y h hw, absurd rfl h, absurd rfl h, hnQ x w y h hw]
  · intro x y p h
    obtain ⟨b, hb⟩ := hne h
    obtain ⟨e, hp, -⟩ := of_coeff_idTensor (X := Q) (x := s x) (y := y) hb
    exact hsupp (s x) p _ _ (hright x).symm (congrArg Q.right e).symm hp
  · intro x y p h
    obtain ⟨b, hb⟩ := hne h
    obtain ⟨e, hp, -⟩ := of_coeff_idTensor (X := Q) (x := x) (y := s y) hb
    exact hsupp x p _ _ rfl ((hright y).symm.trans (congrArg Q.right e).symm) hp
  · intro x y p b h
    obtain ⟨e, hp, hb⟩ := of_coeff_idTensor (X := Q) (x := s x) (y := y) h
    subst e
    refine hterm (s x) _ p b _ _ (hleft x).symm rfl ?_ (fun q hq => (hgr x q hq).symm) hp hb
    change Q.maslov (s x) = P.maslov x + 1 + -1
    rw [hmaslov]
    ring
  · intro x y p b h
    obtain ⟨e, hp, hb⟩ := of_coeff_idTensor (X := Q) (x := x) (y := s y) h
    subst e
    refine hterm (s y) _ p b _ _ rfl (hleft y).symm ?_ (fun q hq => hgr y q hq) hp hb
    change P.maslov y + 1 = Q.maslov (s y) + 1
    rw [hmaslov]
  · intro x y
    have e : wordMatrix P n * f + f * wordMatrix Q n = 0 := by
      rw [hword, show f = (idTensor Q).submatrix s id from rfl, Matrix.submatrix_mul_equiv,
        h2]
      nth_rw 2 [← Matrix.submatrix_id_id (wordMatrix Q n)]
      rw [← Matrix.submatrix_mul (idTensor Q) _ s id id Function.bijective_id, h1]
      exact Matrix.ext fun _ _ => ZModModule.add_self _
    rw [show (wordMatrix P n * f) x y + (f * wordMatrix Q n) x y = 0 from congrFun₂ e x y,
      add_zero]
    simp only [f, Matrix.submatrix_apply, idTensor]
    split_ifs
    · rw [dTensor_tmul, differential_idem, differential_idem, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, add_zero]
    · simp
  · intro x y
    have e : wordMatrix Q n * g + g * wordMatrix P n = 0 := by
      rw [hword, show g = (idTensor Q).submatrix id s from rfl]
      nth_rw 1 [← Matrix.submatrix_id_id (wordMatrix Q n)]
      rw [← Matrix.submatrix_mul (wordMatrix Q n) _ id id s Function.bijective_id, h2,
        Matrix.submatrix_mul_equiv, h1]
      exact Matrix.ext fun _ _ => ZModModule.add_self _
    rw [show (wordMatrix Q n * g) x y + (g * wordMatrix P n) x y = 0 from congrFun₂ e x y,
      add_zero]
    simp only [g, Matrix.submatrix_apply, idTensor]
    split_ifs
    · rw [dTensor_tmul, differential_idem, differential_idem, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, add_zero]
    · simp
  · rw [show f = (idTensor Q).submatrix s id from rfl, show g = (idTensor Q).submatrix id s
      from rfl, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, idTensor_mul_idTensor,
      hid]
  · rw [show f = (idTensor Q).submatrix s id from rfl, show g = (idTensor Q).submatrix id s
      from rfl, Matrix.submatrix_mul_equiv, idTensor_mul_idTensor, Matrix.submatrix_id_id]

/-- A tensor is fixed by its coordinates. -/
theorem ext_sliceTensor {m k m' k' : ℕ} {S S' : Finset ℕ} {a b : Tensor m k S m' k' S'}
    (h : ∀ p, sliceTensor p a = sliceTensor p b) : a = b := by
  classical
  let e : Tensor m k S m' k' S' ≃ₗ[ZMod 2] (PureElement m' k' S' →₀ SliceAlgebra m k S) :=
    (TensorProduct.congr (LinearEquiv.refl (ZMod 2) _) toFinsupp).trans
      (TensorProduct.finsuppScalarRight (ZMod 2) (ZMod 2) _ _)
  have key : ∀ x p, e x p = sliceTensor p x := fun x p => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul u v => simp [e, coeff_eq]
  exact e.injective (Finsupp.ext fun p => by rw [key, key]; exact h p)

/-- Bimodules with corresponding generators and the same values on the dual basis are
equivalent. -/
theorem isEquivalentAlong_of_kappa (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    {grP : P.Gen → ℕ ⊕ ℕ → ℚ} {grQ : Q.Gen → ℕ ⊕ ℕ → ℚ}
    (harcP : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grP x (W p) = grP x p)
    (harcQ : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grQ x (W p) = grQ x p)
    (hAP : ∀ x, P.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, grP x p) / 2)
    (hAQ : ∀ x, Q.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, grQ x p) / 2)
    (hdegP : ∀ x as y b, coeff (P.op x as y) b ≠ 0 →
      HasDegree P W grP (-1) x (inputWeight as) (wordDegree as) y b)
    (hdegQ : ∀ x as y b, coeff (Q.op x as y) b ≠ 0 →
      HasDegree Q W grQ (-1) x (inputWeight as) (wordDegree as) y b)
    {n : ℕ} (hnP : ∀ x as y, P.op x as y ≠ 0 → wordMap as ≠ 0 → as.length ≤ n)
    (hnQ : ∀ x as y, Q.op x as y ≠ 0 → wordMap as ≠ 0 → as.length ≤ n)
    (s : P.Gen ≃ Q.Gen) (hleft : ∀ x, Q.left (s x) = P.left x)
    (hright : ∀ x, Q.right (s x) = P.right x) (hmaslov : ∀ x, Q.maslov (s x) = P.maslov x)
    (hgr : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grQ (s x) p = grP x p)
    (hk : ∀ x ξ y, (DualBasis.retraction m₁ k₁ S₁).start ξ = P.right x →
      (DualBasis.retraction m₁ k₁ S₁).stop ξ = P.right y →
        kappa (DualBasis.retraction m₁ k₁ S₁) P.op x ξ y =
          kappa (DualBasis.retraction m₁ k₁ S₁) Q.op (s x) ξ (s y)) :
    P.IsEquivalentAlong W Q :=
  isEquivalentAlong_of_wordMatrix_eq hP hQ hW harcP harcQ hAP hAQ hdegP hdegQ hnP hnQ s hleft hright hmaslov hgr <| by
    refine Matrix.ext fun x y => ext_sliceTensor fun p => ?_
    have hval : ∀ ξ : DualBasis m₁ k₁ S₁,
        (DualBasis.retraction m₁ k₁ S₁).start ξ = P.right x →
          (DualBasis.retraction m₁ k₁ S₁).stop ξ = P.right y →
            sliceTensor ξ.elem (wordMatrix P n x y) =
              sliceTensor ξ.elem ((wordMatrix Q n).submatrix s s x y) := fun ξ hx hy => by
      rw [Matrix.submatrix_apply,
        sliceTensor_wordMatrix DualBasis.represents_retraction hP.incoming hnP hx hy,
        sliceTensor_wordMatrix DualBasis.represents_retraction hQ.incoming hnQ
          (hx.trans (hright x).symm) (hy.trans (hright y).symm), hk x ξ y hx hy]
    by_cases h : sliceTensor p (wordMatrix P n x y) = 0
    · by_cases h' : sliceTensor p ((wordMatrix Q n).submatrix s s x y) = 0
      · rw [h, h']
      obtain ⟨ξ, rfl, hx, hy⟩ := isSupported_wordMatrix (R := DualBasis.retraction m₁ k₁ S₁)
        rfl rfl hQ.incoming n (s x) (s y) p h'
      exact hval ξ (hx.trans (hright x)) (hy.trans (hright y))
    · obtain ⟨ξ, rfl, hx, hy⟩ := isSupported_wordMatrix (R := DualBasis.retraction m₁ k₁ S₁)
        rfl rfl hP.incoming n x y p h
      exact hval ξ hx hy

/-- Bimodules with corresponding generators and the same operations on the lists whose partners
have a product that is not zero are equivalent. -/
theorem isEquivalentAlong_of_wordMap_ne_zero (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    {grP : P.Gen → ℕ ⊕ ℕ → ℚ} {grQ : Q.Gen → ℕ ⊕ ℕ → ℚ}
    (harcP : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grP x (W p) = grP x p)
    (harcQ : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grQ x (W p) = grQ x p)
    (hAP : ∀ x, P.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, grP x p) / 2)
    (hAQ : ∀ x, Q.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, grQ x p) / 2)
    (hdegP : ∀ x as y b, coeff (P.op x as y) b ≠ 0 →
      HasDegree P W grP (-1) x (inputWeight as) (wordDegree as) y b)
    (hdegQ : ∀ x as y b, coeff (Q.op x as y) b ≠ 0 →
      HasDegree Q W grQ (-1) x (inputWeight as) (wordDegree as) y b)
    {n : ℕ} (hnP : ∀ x as y, P.op x as y ≠ 0 → wordMap as ≠ 0 → as.length ≤ n)
    (hnQ : ∀ x as y, Q.op x as y ≠ 0 → wordMap as ≠ 0 → as.length ≤ n)
    (s : P.Gen ≃ Q.Gen) (hleft : ∀ x, Q.left (s x) = P.left x)
    (hright : ∀ x, Q.right (s x) = P.right x) (hmaslov : ∀ x, Q.maslov (s x) = P.maslov x)
    (hgr : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grQ (s x) p = grP x p)
    (hop : ∀ x w y, wordMap w ≠ 0 → P.op x w y = Q.op (s x) w (s y)) :
    P.IsEquivalentAlong W Q :=
  isEquivalentAlong_of_wordMatrix_eq hP hQ hW harcP harcQ hAP hAQ hdegP hdegQ hnP hnQ s hleft hright hmaslov hgr <| by
    refine Matrix.ext fun x y => ?_
    simp only [Matrix.submatrix_apply, wordMatrix, hright]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hne : wordMap w = 0
    · simp [partnersAt, hne]
    · rw [hop x w y hne]

/-- Bimodules with corresponding generators and the same operations on letters are equivalent. -/
theorem isEquivalentAlong_of_letters (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    {grP : P.Gen → ℕ ⊕ ℕ → ℚ} {grQ : Q.Gen → ℕ ⊕ ℕ → ℚ}
    (harcP : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grP x (W p) = grP x p)
    (harcQ : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grQ x (W p) = grQ x p)
    (hAP : ∀ x, P.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, grP x p) / 2)
    (hAQ : ∀ x, Q.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, grQ x p) / 2)
    (hdegP : ∀ x as y b, coeff (P.op x as y) b ≠ 0 →
      HasDegree P W grP (-1) x (inputWeight as) (wordDegree as) y b)
    (hdegQ : ∀ x as y b, coeff (Q.op x as y) b ≠ 0 →
      HasDegree Q W grQ (-1) x (inputWeight as) (wordDegree as) y b)
    {n : ℕ} (hnP : ∀ x as y, n < as.length → P.op x as y = 0)
    (hnQ : ∀ x as y, n < as.length → Q.op x as y = 0)
    (s : P.Gen ≃ Q.Gen) (hleft : ∀ x, Q.left (s x) = P.left x)
    (hright : ∀ x, Q.right (s x) = P.right x) (hmaslov : ∀ x, Q.maslov (s x) = P.maslov x)
    (hgr : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grQ (s x) p = grP x p)
    (hop : ∀ x w y, (∀ a ∈ w, a.IsLetter) → P.op x w y = Q.op (s x) w (s y)) :
    P.IsEquivalentAlong W Q :=
  isEquivalentAlong_of_wordMap_ne_zero hP hQ hW harcP harcQ hAP hAQ hdegP hdegQ
    (fun x as y h _ => not_lt.1 fun e => h (hnP x as y e))
    (fun x as y h _ => not_lt.1 fun e => h (hnQ x as y e)) s hleft hright hmaslov hgr
    fun x w y h => hop x w y (forall_isLetter_of_wordMap_ne_zero h)

end BorderedKnot.Duality
