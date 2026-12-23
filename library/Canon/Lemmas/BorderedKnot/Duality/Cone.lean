/-
The laws of cones and of their null homotopies from words.
-/
import Canon.Lemmas.BorderedKnot.Duality.Graded
import Canon.Lemmas.BorderedKnot.Duality.Normalise
import Canon.Lemmas.BorderedKnot.Invariance.Equivalence

/-!
# Cones and null homotopies in the calculus of families

A family on words whose boundary and commutator with `P` and `Q` cancel makes their cone a
bimodule, and a family on words whose defect with the identity vanishes makes three copies of
the cone a bimodule.  With the degrees of the families both are graded.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.laws_coneOf`: the cone of a map.
* `BorderedKnot.Duality.laws_threeCopies`: three copies joined by a null homotopy.
-/

namespace BorderedKnot.Duality

open SliceAlgebra DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- The family of the identity. -/
noncomputable def unitFamily (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    Family X.Gen m₂ k₂ S₂ m₁ k₁ S₁ :=
  haveI := Classical.decEq X.Gen
  fun x as y => if as = [] ∧ x = y then basisElem (PureElement.idem (X.left x)) else 0

/-- The part of a family from the first summand to the second. -/
def crossPart {P Q : Type*} (φ : Family (P ⊕ Q) m₂ k₂ S₂ m₁ k₁ S₁) (x : P)
    (as : List (PureElement m₁ k₁ S₁)) (y : Q) : SliceAlgebra m₂ k₂ S₂ :=
  φ (.inl x) as (.inr y)

/-- A value with a term is not zero. -/
theorem ne_zero_of_coeff {a : SliceAlgebra m₂ k₂ S₂} {b : PureElement m₂ k₂ S₂}
    (h : coeff a b ≠ 0) : a ≠ 0 := fun e => h (by simp [e, coeff_eq])

/-- An element with a value has a term. -/
theorem exists_coeff_ne_zero {a : SliceAlgebra m₂ k₂ S₂} (h : a ≠ 0) : ∃ b, coeff a b ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (toFinsupp.injective (Finsupp.ext fun b => by simpa [coeff_eq] using hn b))

/-- The only term of an idempotent. -/
theorem eq_of_coeff_idem {z : IdemState m₂ k₂} {b : PureElement m₂ k₂ S₂}
    (h : coeff (basisElem (PureElement.idem z)) b ≠ 0) : b = PureElement.idem z := by
  by_contra e
  exact h (Finsupp.single_eq_of_ne e)

section Unit

variable {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The identity is on words. -/
theorem isWord_unitFamily {x y : X.Gen} {as : List (PureElement m₁ k₁ S₁)}
    (h : unitFamily X x as y ≠ 0) : IsWord (X.right x) as (X.right y) := by
  classical
  simp only [unitFamily] at h
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := hc
    exact ⟨rfl, fun a ha => absurd ha List.not_mem_nil⟩
  · exact absurd rfl h

/-- The identity is a cycle. -/
theorem boundary_unitFamily : boundary (unitFamily X) = 0 := by
  classical
  funext x as y
  have h : evalAt (unitFamily X) x y (Coefficients.barD mulCoef diffCoef as) = 0 := by
    refine (linearCombination_congr (f' := fun _ => 0) fun l hl => ?_).trans
      (by simp [Finsupp.linearCombination_apply])
    refine if_neg fun hl' => ?_
    obtain rfl := hl'.1
    rcases Finset.mem_union.1 (Finsupp.support_add hl) with h | h
    · obtain ⟨p, a, r, j, b, -, hb, -⟩ := exists_of_mem_dList h
      simp at hb
    · obtain ⟨p, a, b, r, c, -, hc, -⟩ := exists_of_mem_pList h
      simp at hc
  simp only [boundary, h, add_zero, Pi.zero_apply]
  rw [unitFamily]
  split_ifs <;> simp [differential_idem]

/-- The identity followed by a family with the same outgoing states. -/
theorem unitFamily_compose {φ : Family X.Gen m₂ k₂ S₂ m₁ k₁ S₁}
    (h : ∀ x as y b, coeff (φ x as y) b ≠ 0 → b.left = X.left x) :
    compose (unitFamily X) φ = φ := by
  classical
  funext x as y
  rw [compose, Coefficients.splitSum_of_fst _ _ fun a u v => Finset.sum_eq_zero fun z _ => by
    simp [unitFamily]]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [unitFamily, hz.symm]) (by simp)]
  simp only [unitFamily, and_self, if_true]
  exact idem_mul_of_left (h x as y)

/-- A family followed by the identity. -/
theorem compose_unitFamily {φ : Family X.Gen m₂ k₂ S₂ m₁ k₁ S₁}
    (h : ∀ x as y b, coeff (φ x as y) b ≠ 0 → b.right = X.left y) :
    compose φ (unitFamily X) = φ := by
  classical
  funext x as y
  rw [compose, Coefficients.splitSum_of_snd _ _ fun u a v => Finset.sum_eq_zero fun z _ => by
    simp [unitFamily]]
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [unitFamily, hz]) (by simp)]
  simp only [unitFamily, and_self, if_true]
  exact mul_idem_of_right (h x as y)

/-- The identity commutes with the operations. -/
theorem twist_unitFamily (hX : X.IsDABimodule) : twist X.op (unitFamily X) = 0 := by
  rw [twist, compose_unitFamily fun x as y b hb => (hX.outgoing x as y b hb).2,
    unitFamily_compose fun x as y b hb => (hX.outgoing x as y b hb).1, family_add_self]

/-- The identity has degree zero. -/
theorem hasDegree_unitFamily {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (gr : X.Gen → ℕ ⊕ ℕ → ℚ) {x y : X.Gen}
    {as : List (PureElement m₁ k₁ S₁)} {b : PureElement m₂ k₂ S₂}
    (hb : coeff (unitFamily X x as y) b ≠ 0) :
    HasDegree X W gr 0 x (inputWeight as) (wordDegree as) y b := by
  classical
  simp only [unitFamily] at hb
  split_ifs at hb with hc
  · obtain ⟨rfl, rfl⟩ := hc
    obtain rfl := eq_of_coeff_idem hb
    obtain ⟨hM, -, hw⟩ := PureElement.idem_gradings (X.left x) (S := S₂)
    refine ⟨rfl, rfl, by simp [wordDegree, hM], fun p _ => ?_⟩
    rw [show inputWeight ([] : List (PureElement m₁ k₁ S₁)) = 0 from funext fun _ => rfl,
      show (PureElement.idem (X.left x) : PureElement m₂ k₂ S₂).totalWeight = 0 from funext hw]
  · exact absurd rfl hb

end Unit

section Cone

variable {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The cone of zero with an off-diagonal family added. -/
theorem coneOf_op_eq {φ : Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁}
    (hφ : ∀ x as y, φ x as y ≠ 0 → x.isLeft ∧ y.isRight) :
    (coneOf P Q (crossPart φ)).op = (coneOf P Q 0).op + φ := by
  funext x as y
  have h0 : ¬ (x.isLeft ∧ y.isRight) → φ x as y = 0 := fun h => by_contra fun e => h (hφ x as y e)
  rcases x with x | x <;> rcases y with y | y
  · exact ((congrArg (P.op x as y + ·) (h0 (by simp))).trans (add_zero _)).symm
  · exact (zero_add _).symm
  · exact ((zero_add _).trans (h0 (by simp))).symm
  · exact ((congrArg (Q.op x as y + ·) (h0 (by simp))).trans (add_zero _)).symm

/-- An off-diagonal family squares to zero. -/
theorem compose_cross_self {φ : Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁}
    (hφ : ∀ x as y, φ x as y ≠ 0 → x.isLeft ∧ y.isRight) : compose φ φ = 0 := by
  funext x as y
  refine (splitSum_congr_of_append (f' := fun _ _ => 0) as fun u v _ => ?_).trans
    (Coefficients.splitSum_zero as)
  refine Finset.sum_eq_zero fun z _ => ?_
  by_contra hne
  have h1 := (hφ x u z (left_ne_zero_of_mul hne)).2
  have h2 := (hφ z v y (right_ne_zero_of_mul hne)).1
  rcases z with z | z <;> simp at h1 h2

/-- A composite in a cone, summed over the two parts. -/
theorem compose_coneOf (φ ψ : Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁)
    (x y : (coneOf P Q 0).Gen) (as : List (PureElement m₁ k₁ S₁)) :
    compose φ ψ x as y = Coefficients.splitSum (fun u v =>
      (∑ z : P.Gen, φ x u (.inl z) * ψ (.inl z) v y) +
        ∑ z : Q.Gen, φ x u (.inr z) * ψ (.inr z) v y) as :=
  Coefficients.splitSum_congr as fun u v =>
    Fintype.sum_sum_type fun z => φ x u z * ψ z v y

/-- The structure equation of the cone of zero. -/
theorem relation_coneOf_zero (hP : P.IsDABimodule) (hQ : Q.IsDABimodule) :
    boundary (coneOf P Q 0).op + compose (coneOf P Q 0).op (coneOf P Q 0).op = 0 := by
  funext x as y
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, compose_coneOf]
  change _ = (0 : SliceAlgebra m₂ k₂ S₂)
  rcases x with x | x <;> rcases y with y | y
  · have := hP.structure_eq x as y
    rw [relation_eq] at this
    simpa [boundary, compose, evalAt, coneOf] using this
  · simp [boundary, evalAt, coneOf, Finsupp.linearCombination_apply]
  · simp [boundary, evalAt, coneOf, Finsupp.linearCombination_apply]
  · have := hQ.structure_eq x as y
    rw [relation_eq] at this
    simpa [boundary, compose, evalAt, coneOf] using this

/-- The unit laws and incoming states of the cone of zero. -/
theorem units_coneOf_zero (hP : P.IsDABimodule) (hQ : Q.IsDABimodule) :
    (∀ x as y, (coneOf P Q 0).op x as y ≠ 0 →
      Composable ((coneOf P Q 0).right x) as ((coneOf P Q 0).right y)) ∧
    (∀ x, (coneOf P Q 0).op x [PureElement.idem ((coneOf P Q 0).right x)] x =
      basisElem (PureElement.idem ((coneOf P Q 0).left x))) ∧
    (∀ x y, x ≠ y → (coneOf P Q 0).op x [PureElement.idem ((coneOf P Q 0).right x)] y = 0) ∧
    (∀ x as y, 2 ≤ as.length → (∃ s, PureElement.idem s ∈ as) →
      (coneOf P Q 0).op x as y = 0) ∧
    ∀ x as y b, coeff ((coneOf P Q 0).op x as y) b ≠ 0 →
      b.left = (coneOf P Q 0).left x ∧ b.right = (coneOf P Q 0).left y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | x) as (y | y) h
    exacts [hP.incoming x as y h, absurd rfl h, absurd rfl h, hQ.incoming x as y h]
  · rintro (x | x)
    exacts [hP.unit_self x, hQ.unit_self x]
  · rintro (x | x) (y | y) h
    exacts [hP.unit_other x y (fun e => h (e ▸ rfl)), rfl, rfl,
      hQ.unit_other x y (fun e => h (e ▸ rfl))]
  · rintro (x | x) as (y | y) h1 h2
    exacts [hP.unit_among x as y h1 h2, rfl, rfl, hQ.unit_among x as y h1 h2]
  · rintro (x | x) as (y | y) b h
    exacts [hP.outgoing x as y b h, absurd rfl (ne_zero_of_coeff h),
      absurd rfl (ne_zero_of_coeff h), hQ.outgoing x as y b h]

variable {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {gr : (coneOf P Q 0).Gen → ℕ ⊕ ℕ → ℚ}

/-- A map on words whose boundary cancels its commutator gives a cone that is a graded
bimodule. -/
theorem laws_coneOf (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, (coneOf P Q 0).alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (hdeg : ∀ x as y b, coeff ((coneOf P Q 0).op x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b)
    {φ : Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁}
    (hφ : ∀ x as y, φ x as y ≠ 0 → x.isLeft ∧ y.isRight)
    (hword : ∀ x as y, φ x as y ≠ 0 →
      IsWord ((coneOf P Q 0).right x) as ((coneOf P Q 0).right y))
    (hφdeg : ∀ x as y b, coeff (φ x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b)
    (hdef : ∀ x as y, IsWord ((coneOf P Q 0).right x) as ((coneOf P Q 0).right y) →
      (boundary φ + twist (coneOf P Q 0).op φ) x as y = 0) :
    (coneOf P Q (crossPart φ)).IsDABimodule ∧ (coneOf P Q (crossPart φ)).IsGradedBy W ∧
      ∀ x as y b, coeff ((coneOf P Q (crossPart φ)).op x as y) b ≠ 0 →
        HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b := by
  obtain ⟨hin, hself, hother, hamong, hout⟩ := units_coneOf_zero hP hQ
  have hop := coneOf_op_eq hφ
  have hidem : ∀ x as y, (∃ s, PureElement.idem s ∈ as) → φ x as y = 0 :=
    fun x as y ⟨s, hs⟩ => by_contra fun e =>
      (hword x as y e).2 _ hs (PureElement.size_eq_zero_iff.2 rfl)
  have hcone : ∀ x as y b, coeff ((coneOf P Q (crossPart φ)).op x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b := by
    intro x as y b hb
    rw [hop] at hb
    rcases coeff_add_ne_zero hb with hb | hb
    exacts [hdeg x as y b hb, hφdeg x as y b hb]
  have hdeg' : ∀ x as y b, coeff ((coneOf P Q (crossPart φ)).op x as y) b ≠ 0 →
      HasDegree (coneOf P Q (crossPart φ)) W gr (-1) x (inputWeight as) (wordDegree as) y b :=
    fun x as y b hb => ⟨(hcone x as y b hb).left, (hcone x as y b hb).right,
      (hcone x as y b hb).maslov, (hcone x as y b hb).balance⟩
  obtain ⟨hM, hAl, hAd⟩ :=
    laws_of_hasDegree (X := coneOf P Q (crossPart φ)) (gr := gr) hW harc hA hdeg'
  refine ⟨⟨fun x as y b hb => ⟨(hdeg' x as y b hb).left, (hdeg' x as y b hb).right⟩, ?_, ?_, ?_,
    ?_, hM, hAl, ?_⟩, hAd, hcone⟩
  · intro x as y h
    rw [hop] at h
    by_cases h0 : (coneOf P Q 0).op x as y = 0
    · exact (hword x as y fun e => h ((congr_arg₂ (· + ·) h0 e).trans (add_zero _))).1
    · exact hin x as y h0
  · intro x
    rw [hop]
    exact (congr_arg₂ (· + ·) (hself x) (hidem x _ x ⟨_, List.mem_singleton_self _⟩)).trans
      (add_zero _)
  · intro x y h
    rw [hop]
    exact (congr_arg₂ (· + ·) (hother x y h) (hidem x _ y ⟨_, List.mem_singleton_self _⟩)).trans
      (add_zero _)
  · intro x as y h1 h2
    rw [hop]
    exact (congr_arg₂ (· + ·) (hamong x as y h1 h2) (hidem x as y h2)).trans (add_zero _)
  · intro x as y
    suffices key : ∀ x as y, (boundary ((coneOf P Q 0).op + φ) +
        compose ((coneOf P Q 0).op + φ) ((coneOf P Q 0).op + φ)) x as y = 0 by
      rw [relation_eq]
      rw [← hop] at key
      exact key x as y
    clear x as y
    intro x as y
    have hall := defect_eq_zero_of_words (X := coneOf P Q 0) (F := φ) (c := 0) hin hself hother
      hamong hword (fun x as y b hb => ⟨(hφdeg x as y b hb).left, (hφdeg x as y b hb).right⟩)
      (fun x as y h => absurd rfl h) (fun x as y h => by rw [zero_add]; exact hdef x as y h)
      x as y
    rw [boundary_add, add_compose, compose_add, compose_add,
      compose_cross_self hφ]
    have h0 := congrFun (congrFun (congrFun (relation_coneOf_zero hP hQ) x) as) y
    simp only [twist, Pi.add_apply, Pi.zero_apply, zero_add, add_zero] at hall h0 ⊢
    calc _ = ((boundary (coneOf P Q 0).op x as y) +
          compose (coneOf P Q 0).op (coneOf P Q 0).op x as y) +
          (boundary φ x as y + (compose (coneOf P Q 0).op φ x as y +
            compose φ (coneOf P Q 0).op x as y)) := by abel
      _ = 0 := by rw [h0, hall, add_zero]

end Cone

section Copies

variable {C : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
  {gr : C.Gen → ℕ ⊕ ℕ → ℚ} {H : Family C.Gen m₂ k₂ S₂ m₁ k₁ S₁}

/-- The operations from one copy to another. -/
noncomputable def layer (C : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
    (H : Family C.Gen m₂ k₂ S₂ m₁ k₁ S₁) (i j : Fin 3) : Family C.Gen m₂ k₂ S₂ m₁ k₁ S₁ :=
  fun x as y => (threeCopies C H).op (x, i) as (y, j)

/-- The operations between the copies. -/
theorem layer_eq (i j : Fin 3) : layer C H i j =
    if i = j then C.op else if (i : ℕ) + 1 = j then unitFamily C
    else if i = 0 ∧ j = 2 then H else 0 := by
  classical
  funext x as y
  show (threeCopies C H).op (x, i) as (y, j) = _
  simp only [threeCopies]
  split_ifs <;> simp_all [unitFamily]

/-- The boundary of the operations of three copies. -/
theorem boundary_threeCopies (x y : C.Gen) (i j : Fin 3) (as : List (PureElement m₁ k₁ S₁)) :
    boundary (threeCopies C H).op (x, i) as (y, j) = boundary (layer C H i j) x as y :=
  rfl

/-- The square of the operations of three copies. -/
theorem compose_threeCopies (x y : C.Gen) (i j : Fin 3) (as : List (PureElement m₁ k₁ S₁)) :
    compose (threeCopies C H).op (threeCopies C H).op (x, i) as (y, j) =
      (∑ l : Fin 3, compose (layer C H i l) (layer C H l j)) x as y := by
  simp only [Finset.sum_apply, compose, ← Coefficients.splitSum_sum]
  refine Coefficients.splitSum_congr as fun u v => ?_
  exact (Fintype.sum_prod_type _).trans Finset.sum_comm

/-- A null homotopy on words gives three copies that are a graded bimodule. -/
theorem laws_threeCopies (hC : C.IsDABimodule) (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, C.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (hdeg : ∀ x as y b, coeff (C.op x as y) b ≠ 0 →
      HasDegree C W gr (-1) x (inputWeight as) (wordDegree as) y b)
    (hword : ∀ x as y, H x as y ≠ 0 → IsWord (C.right x) as (C.right y))
    (hHdeg : ∀ x as y b, coeff (H x as y) b ≠ 0 →
      HasDegree C W gr 1 x (inputWeight as) (wordDegree as) y b)
    (hdef : ∀ x as y, IsWord (C.right x) as (C.right y) →
      (unitFamily C + boundary H + twist C.op H) x as y = 0) :
    (threeCopies C H).IsDABimodule ∧ (threeCopies C H).IsGradedBy W := by
  classical
  have hidem : ∀ x as y, (∃ s, PureElement.idem s ∈ as) → H x as y = 0 :=
    fun x as y ⟨s, hs⟩ => by_contra fun e =>
      (hword x as y e).2 _ hs (PureElement.size_eq_zero_iff.2 rfl)
  have hdeg' : ∀ g as h b, coeff ((threeCopies C H).op g as h) b ≠ 0 →
      HasDegree (threeCopies C H) W (fun g => gr g.1) (-1) g (inputWeight as) (wordDegree as) h
        b := by
    rintro ⟨x, i⟩ as ⟨y, j⟩ b hb
    have hb' : coeff (layer C H i j x as y) b ≠ 0 := hb
    rw [layer_eq] at hb'
    have main : ∀ e : ℤ, HasDegree C W gr e x (inputWeight as) (wordDegree as) y b →
        e + ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = -1 →
        HasDegree (threeCopies C H) W (fun g => gr g.1) (-1)
          (x, i) (inputWeight as) (wordDegree as) (y, j) b := fun e hd he =>
      ⟨hd.left, hd.right, by
        have := hd.maslov
        change b.maslov + (C.maslov y + (2 - ((j : ℕ) : ℤ))) =
          C.maslov x + (2 - ((i : ℕ) : ℤ)) + wordDegree as + -1
        omega, hd.balance⟩
    split_ifs at hb' with h1 h2 h3
    · exact main (-1) (hdeg x as y b hb') (by rw [h1]; simp)
    · exact main 0 (hasDegree_unitFamily gr hb') (by omega)
    · exact main 1 (hHdeg x as y b hb') (by obtain ⟨rfl, rfl⟩ := h3; rfl)
    · exact absurd rfl (ne_zero_of_coeff hb')
  obtain ⟨hM, hAl, hAd⟩ := laws_of_hasDegree (X := threeCopies C H) hW (fun g => harc g.1)
    (fun g => hA g.1) hdeg'
  refine ⟨⟨fun g as h b hb => ⟨(hdeg' g as h b hb).left, (hdeg' g as h b hb).right⟩, ?_, ?_, ?_,
    ?_, hM, hAl, ?_⟩, hAd⟩
  · rintro ⟨x, i⟩ as ⟨y, j⟩ h
    have h' : layer C H i j x as y ≠ 0 := h
    rw [layer_eq] at h'
    split_ifs at h'
    exacts [hC.incoming x as y h', (isWord_unitFamily h').1, (hword x as y h').1, absurd rfl h']
  · intro g
    exact (threeCopies_op_self g.1 g.1 _ g.2).trans (hC.unit_self g.1)
  · rintro ⟨x, i⟩ ⟨y, j⟩ h
    show layer C H i j x [PureElement.idem (C.right x)] y = 0
    rw [layer_eq]
    split_ifs with h1 h2 h3
    · subst h1
      exact hC.unit_other x y fun e => h (e ▸ rfl)
    · simp [unitFamily]
    · exact hidem x _ y ⟨_, List.mem_singleton_self _⟩
    · rfl
  · rintro ⟨x, i⟩ as ⟨y, j⟩ h1 h2
    show layer C H i j x as y = 0
    rw [layer_eq]
    split_ifs
    · exact hC.unit_among x as y h1 h2
    · exact if_neg fun e => by simp [e.1] at h1
    · exact hidem x as y h2
    · rfl
  · rintro ⟨x, i⟩ as ⟨y, j⟩
    have hC2 : boundary C.op + compose C.op C.op = 0 := by
      funext x as y
      exact (relation_eq C x y as).symm.trans (hC.structure_eq x as y)
    have hC1 : compose C.op (unitFamily C) + compose (unitFamily C) C.op = 0 :=
      twist_unitFamily hC
    have hH : unitFamily C + boundary H + (compose C.op H + compose H C.op) = 0 := by
      funext x as y
      exact defect_eq_zero_of_words (X := C) hC.incoming hC.unit_self hC.unit_other hC.unit_among
        hword (fun x as y b hb => ⟨(hHdeg x as y b hb).left, (hHdeg x as y b hb).right⟩)
        (fun x as y h => isWord_unitFamily h) hdef x as y
    have hzero : ∀ φ : Family C.Gen m₂ k₂ S₂ m₁ k₁ S₁, compose 0 φ = 0 ∧ compose φ 0 = 0 :=
      fun φ => ⟨by funext x as y; simp [compose], by funext x as y; simp [compose]⟩
    have hb0 : boundary (0 : Family C.Gen m₂ k₂ S₂ m₁ k₁ S₁) = 0 := by
      funext x as y
      simp [boundary, evalAt, Finsupp.linearCombination_apply]
    have key : boundary (layer C H i j) +
        ∑ l : Fin 3, compose (layer C H i l) (layer C H l j) = 0 := by
      rw [Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [layer_eq, (hzero _).1, (hzero _).2, hb0, boundary_unitFamily, hC2, hC1]
      all_goals
        rw [← hH]
        rw [compose_unitFamily fun x as y b hb => (hasDegree_unitFamily (W := W) gr hb).right]
        abel
    exact (relation_eq _ _ _ _).trans ((congr_arg₂ (· + ·) (boundary_threeCopies x y i j as)
      (compose_threeCopies x y i j as)).trans (congrFun (congrFun (congrFun key x) as) y))

end Copies

end BorderedKnot.Duality
