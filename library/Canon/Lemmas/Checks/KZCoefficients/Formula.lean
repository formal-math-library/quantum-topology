import Canon.Lemmas.Checks.KZCoefficients.Convergent
import Canon.Lemmas.Checks.KZCoefficients.Regularisation
import Canon.Lemmas.KZAssociator.Eval
import Canon.Lemmas.KZAssociator.Values
import Canon.Lemmas.StrandChord.KZValues
import Canon.StrandChord.KZAssociator

/-!
# The Knizhnik–Zamolodchikov associator through multiple zeta values

The formula of Le and Murakami: every term of the Knizhnik–Zamolodchikov associator is an explicit
combination of words, with multiple zeta values and binomial coefficients as coefficients.  The
coefficients at the words that begin with `A` and end in `B` are found from the solution normalised
at `0`; they determine the associator, because it does not change when central elements are
subtracted from its two variables.

## Main results

* `Checks.KZCoefficients.component_phi`: the formula for the series in two variables.
* `Checks.KZCoefficients.component_kzAssociator`: the formula for the series of chord diagrams.
-/

namespace Checks.KZCoefficients

section Decomposition

/-- The word of a list of blocks with one block more. -/
theorem blockWord_cons (x : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    blockWord (x :: L) = List.replicate x.1 0 ++ (List.replicate x.2 1 ++ blockWord L) := by
  rw [blockWord, List.map_cons, List.flatten_cons, List.append_assoc]
  rfl

/-- A word that ends in `B` begins with two blocks, of which the first may be empty. -/
theorem exists_blocks_of_getLast {w : List (Fin 2)} (h : w.getLast? = some 1) :
    ∃ (p q : ℕ) (L : List (ℕ × ℕ)), 0 < q ∧ (∀ x ∈ L, 0 < x.1 ∧ 0 < x.2) ∧
      w = List.replicate p 0 ++ (List.replicate q 1 ++ blockWord L) := by
  induction w with
  | nil => simp at h
  | cons y w ih =>
    rcases w with _ | ⟨z, w⟩
    · have hy : y = 1 := by simpa using h
      exact ⟨0, 1, [], one_pos, by simp, by rw [hy]; rfl⟩
    · rw [List.getLast?_cons_cons] at h
      obtain ⟨p, q, L, hq, hL, hw⟩ := ih h
      rw [hw]
      have hy : y = 0 ∨ y = 1 := by
        fin_cases y
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hy with rfl | rfl
      · exact ⟨p + 1, q, L, hq, hL, rfl⟩
      · rcases Nat.eq_zero_or_pos p with rfl | hp
        · exact ⟨0, q + 1, L, q.succ_pos, hL, rfl⟩
        · refine ⟨0, 1, (p, q) :: L, one_pos, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨hp, hq⟩
            · exact hL x hx
          · rw [blockWord_cons]
            rfl

/-- A word that begins with `A` and ends in `B` is a product of blocks of positive lengths. -/
theorem exists_blockWord_eq {w : List (Fin 2)} (h0 : w.head? = some 0)
    (h1 : w.getLast? = some 1) :
    ∃ L : List (ℕ × ℕ), (∀ x ∈ L, 0 < x.1 ∧ 0 < x.2) ∧ blockWord L = w := by
  obtain ⟨p, q, L, hq, hL, hw⟩ := exists_blocks_of_getLast h1
  have hp : 0 < p := by
    refine Nat.pos_of_ne_zero fun hp => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [hw, hp] at h0
    simp [List.replicate_succ] at h0
  refine ⟨(p, q) :: L, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hp, hq⟩
    · exact hL x hx
  · rw [blockWord_cons, hw]

/-- The number of equal letters at the beginning of a word is determined by the word. -/
theorem replicate_append_inj {a : Fin 2} {p p' : ℕ} {u u' : List (Fin 2)}
    (hu : u.head? ≠ some a) (hu' : u'.head? ≠ some a)
    (h : List.replicate p a ++ u = List.replicate p' a ++ u') : p = p' ∧ u = u' := by
  induction p generalizing p' with
  | zero =>
    rcases p' with _ | p'
    · exact ⟨rfl, h⟩
    · rw [List.replicate_succ, List.cons_append] at h
      exact absurd (by rw [show u = _ from h]; rfl) hu
  | succ p ih =>
    rcases p' with _ | p'
    · rw [List.replicate_succ, List.cons_append] at h
      exact absurd (by rw [show u' = _ from h.symm]; rfl) hu'
    · rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append] at h
      obtain ⟨h1, h2⟩ := ih (List.cons.inj h).2
      exact ⟨by rw [h1], h2⟩

/-- A product of blocks of positive lengths does not begin with `B`. -/
theorem head_blockWord_ne {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, 0 < x.1 ∧ 0 < x.2) :
    (blockWord L).head? ≠ some 1 := by
  rcases L with _ | ⟨x, L⟩
  · simp [blockWord]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hL x (List.mem_cons_self ..)).1.ne'
    rw [blockWord_cons, hk, List.replicate_succ]
    simp

/-- A product of at least one block of positive lengths ends in `B`. -/
theorem getLast_blockWord {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, 0 < x.1 ∧ 0 < x.2) (hne : L ≠ []) :
    (blockWord L).getLast? = some 1 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x L ih =>
    rw [blockWord_cons, List.getLast?_append, List.getLast?_append]
    rcases L with _ | ⟨y, L⟩
    · simp [blockWord, List.getLast?_replicate, (hL x (List.mem_cons_self ..)).2.ne']
    · rw [ih (fun z hz => hL z (List.mem_cons_of_mem x hz)) (List.cons_ne_nil _ _)]
      rfl

/-- The blocks of positive lengths are determined by their product. -/
theorem blockWord_inj {L L' : List (ℕ × ℕ)} (hL : ∀ x ∈ L, 0 < x.1 ∧ 0 < x.2)
    (hL' : ∀ x ∈ L', 0 < x.1 ∧ 0 < x.2) (h : blockWord L = blockWord L') : L = L' := by
  have hhead : ∀ (x : ℕ × ℕ) (M : List (ℕ × ℕ)), 0 < x.2 →
      (List.replicate x.2 (1 : Fin 2) ++ blockWord M).head? ≠ some 0 := by
    intro x M hx
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    rw [hk, List.replicate_succ]
    simp
  induction L generalizing L' with
  | nil =>
    rcases L' with _ | ⟨x, L'⟩
    · rfl
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hL' x (List.mem_cons_self ..)).1.ne'
      rw [blockWord_cons, hk, List.replicate_succ] at h
      exact absurd h (by simp [blockWord])
  | cons x L ih =>
    rcases L' with _ | ⟨y, L'⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hL x (List.mem_cons_self ..)).1.ne'
      rw [blockWord_cons, hk, List.replicate_succ] at h
      exact absurd h (by simp [blockWord])
    · have hx := hL x (List.mem_cons_self ..)
      have hy := hL' y (List.mem_cons_self ..)
      have hL1 := fun z hz => hL z (List.mem_cons_of_mem x hz)
      have hL1' := fun z hz => hL' z (List.mem_cons_of_mem y hz)
      rw [blockWord_cons, blockWord_cons] at h
      obtain ⟨h1, h2⟩ := replicate_append_inj (hhead x L hx.2) (hhead y L' hy.2) h
      obtain ⟨h3, h4⟩ := replicate_append_inj (head_blockWord_ne hL1) (head_blockWord_ne hL1') h2
      rw [ih hL1 hL1' h4, Prod.ext h1 h3]

end Decomposition

section Formula

open Finset KZAssociator MulOpposite

/-- The coefficient of the associator at a product of blocks of positive lengths is up to sign a
multiple zeta value. -/
theorem repr_kzPhi_blockWord {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, 0 < x.1 ∧ 0 < x.2) :
    (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) (blockWord L).length
        (kzPhi (letter 0) (letter 1))) (FreeMonoid.ofList (blockWord L)) =
      (-1) ^ (L.map Prod.snd).sum * (multipleZeta (blockIndex L) : ℂ) := by
  have hsum : ∑' n, wordSum (blockWord L) n = multipleZeta (blockIndex L) := by
    rw [← tsum_lastSum_reverse]
    exact tsum_congr fun n => wordSum_blockWord L hL n
  rcases L with _ | ⟨x, L⟩
  · have h1 : ∑' n, wordSum [] n = 1 := by
      rw [tsum_eq_single 0 fun n hn => by rw [wordSum, if_neg hn], wordSum, if_pos rfl]
    have h2 : blockWord [] = [] := rfl
    rw [← hsum, h2, h1, List.length_nil, component_zero_kzPhi]
    have h3 : (1 : FreeAlgebra ℂ (Fin 2)) = FreeAlgebra.basisFreeMonoid ℂ (Fin 2) 1 := by
      rw [FreeAlgebra.basisFreeMonoid_apply, map_one]
    rw [h3, Module.Basis.repr_self]
    refine Finsupp.single_eq_same.trans ?_
    simp
  · rw [← count_blockWord, ← hsum]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hL x (List.mem_cons_self ..)).1.ne'
    have hw : blockWord (x :: L) =
        0 :: (List.replicate k 0 ++ (List.replicate x.2 1 ++ blockWord L)) := by
      rw [blockWord_cons, hk, List.replicate_succ]
      rfl
    have hlast := getLast_blockWord hL (List.cons_ne_nil x L)
    rw [hw] at hlast ⊢
    obtain ⟨l, hl, h⟩ := hasSum_wordSum hlast
    rw [hl.tsum_eq, List.count_cons_of_ne (by decide)]
    exact h

/-- The composition of the two actions on `1`. -/
noncomputable def regularise : FreeAlgebra ℂ (Fin 2) →ₗ[ℂ] FreeAlgebra ℂ (Fin 2) where
  toFun x := unop (rightAction (leftAction x 1)) 1
  map_add' x y := by
    rw [map_add, LinearMap.add_apply, map_add, unop_add, LinearMap.add_apply]
  map_smul' c x := by
    rw [map_smul, LinearMap.smul_apply, map_smul, unop_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- The composition of the two actions fixes the terms of the associator. -/
theorem regularise_kzPhi (d : ℕ) :
    regularise (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
      (kzPhi (letter 0) (letter 1))) =
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
      (kzPhi (letter 0) (letter 1)) := by
  change unop (rightAction (leftAction _ 1)) 1 = _
  rw [leftAction_kzPhi, rightAction_kzPhi]

/-- The composition of the two actions on a product of blocks. -/
theorem regularise_blockProd {l : ℕ} (p q : Fin l → ℕ) :
    regularise (blockProd p q) = ∑ r ∈ Fintype.piFinset fun i => range (p i + 1),
      ∑ s ∈ Fintype.piFinset fun i => range (q i + 1),
        ((∏ i, ((-1) ^ r i * ((p i).choose (r i) : ℂ))) *
          ∏ i, ((-1) ^ s i * ((q i).choose (s i) : ℂ))) •
          (FreeAlgebra.ι ℂ 1 ^ (∑ i, s i) * blockProd (fun i => p i - r i) (fun i => q i - s i) *
            FreeAlgebra.ι ℂ 0 ^ ∑ i, r i) := by
  change unop (rightAction (leftAction _ 1)) 1 = _
  rw [leftAction_blockProd, map_sum, unop_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul, unop_smul, LinearMap.smul_apply, rightAction_blockProd_mul, smul_sum]
  exact sum_congr rfl fun s _ => smul_smul _ _ _

/-- A product of blocks as a word. -/
theorem basis_blockWord {l : ℕ} (p q : Fin l → ℕ) :
    FreeAlgebra.basisFreeMonoid ℂ (Fin 2)
      (FreeMonoid.ofList (blockWord (List.ofFn fun i => (p i, q i)))) = blockProd p q := by
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_ofList, blockWord, List.map_flatten,
    List.prod_flatten, blockProd, List.map_ofFn, List.map_ofFn, List.map_ofFn]
  congr 2
  funext i
  simp

/-- A noncommutative polynomial that is homogeneous is the sum of its terms. -/
theorem eq_sum_repr {d : ℕ} {x : FreeAlgebra ℂ (Fin 2)}
    (hx : x ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d) :
    x = ∑ w ∈ (finite_words (Fin 2) d).toFinset,
      (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr x w •
        FreeAlgebra.basisFreeMonoid ℂ (Fin 2) w := by
  refine eq_of_forall_dual_eq fun ℓ => ?_
  rw [apply_eq_sum_repr hx, map_sum]
  exact sum_congr rfl fun w _ => by rw [map_smul, smul_eq_mul]

/-- The composition of the two actions kills the words that are no products of blocks. -/
theorem regularise_eq_zero {w : List (Fin 2)}
    (h : ¬∃ L : List (ℕ × ℕ), (∀ x ∈ L, 0 < x.1 ∧ 0 < x.2) ∧ blockWord L = w) :
    regularise (FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.ofList w)) = 0 := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, y, rfl⟩
  · exact absurd ⟨[], by simp, rfl⟩ h
  have hy : y = 0 ∨ y = 1 := by
    fin_cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hy with rfl | rfl
  · have h1 : FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.ofList (u.concat 0)) =
        FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.ofList u) * FreeAlgebra.ι ℂ 0 := by
      rw [List.concat_eq_append, FreeMonoid.ofList_append, ← FreeAlgebra.basisFreeMonoid_mul,
        FreeMonoid.ofList_singleton, FreeAlgebra.basisFreeMonoid_apply _ _ (FreeMonoid.of 0),
        FreeMonoid.lift_eval_of]
    rw [h1]
    change unop (rightAction (leftAction _ 1)) 1 = 0
    rw [leftAction_mul_zero, map_zero, unop_zero, LinearMap.zero_apply]
  · obtain ⟨x, v, hv⟩ : ∃ x v, u.concat 1 = x :: v := by
      rcases u with _ | ⟨x, u⟩
      · exact ⟨1, [], rfl⟩
      · exact ⟨x, u.concat 1, rfl⟩
    have hlast : (u.concat 1).getLast? = some (1 : Fin 2) := by simp
    have hx : x = 1 := by
      by_contra hx
      have hx0 : x = 0 := by
        fin_cases x
        · rfl
        · exact absurd rfl hx
      exact h (exists_blockWord_eq (by rw [hv, hx0]; rfl) hlast)
    have h1 : FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.ofList (u.concat 1)) =
        FreeAlgebra.ι ℂ 1 * FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.ofList v) := by
      rw [hv, hx, FreeMonoid.ofList_cons, ← FreeAlgebra.basisFreeMonoid_mul,
        FreeAlgebra.basisFreeMonoid_apply _ _ (FreeMonoid.of 1), FreeMonoid.lift_eval_of]
    rw [h1]
    exact rightAction_leftAction_one_mul _

/-- The length of a product of blocks. -/
theorem length_blockWord (L : List (ℕ × ℕ)) :
    (blockWord L).length = (L.map fun x => x.1 + x.2).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [blockWord_cons, List.length_append, List.length_append, ih, List.length_replicate,
      List.length_replicate, List.map_cons, List.sum_cons, add_assoc]

/-- The signs in the formula for the associator. -/
theorem sign_eq {l : ℕ} (p q r s : Fin l → ℕ) (hs : ∀ i, s i ≤ q i) :
    (-1 : ℂ) ^ (∑ i, q i) * ((∏ i, ((-1) ^ r i * ((p i).choose (r i) : ℂ))) *
      ∏ i, ((-1) ^ s i * ((q i).choose (s i) : ℂ))) =
    (-1) ^ (∑ i, (r i + (q i - s i))) * ∏ i, ((p i).choose (r i) * (q i).choose (s i) : ℂ) := by
  have h1 : ∑ i, q i = ∑ i, (q i - s i) + ∑ i, s i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.sub_add_cancel (hs i)).symm
  have h2 : (-1 : ℂ) ^ (∑ i, s i) * (-1) ^ (∑ i, s i) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, sum_add_distrib, h1, pow_add, pow_add]
  linear_combination (-1 : ℂ) ^ (∑ i, (q i - s i)) * (-1) ^ (∑ i, r i) *
    (∏ i, ((p i).choose (r i) : ℂ)) * (∏ i, ((q i).choose (s i) : ℂ)) * h2

section Term

variable {E : Type*} [Ring E] [Algebra ℂ E]

/-- The term of degree `d` of the series of Le and Murakami at two elements `x` and `y` of an
algebra.  The sum runs over all multi-indices `p` and `q` of the same length `l` with positive
entries and total sum `d`, and over all `r ≤ p` and `s ≤ q`.  The summand is the multiple zeta value
with the exponents `1, …, 1, p i + 1`, where `1` stands `q i - 1` times, for `i` from the last to
the first, times `(-1) ^ (|r| + |q - s|)` and the binomial coefficients of `p` over `r` and of `q`
over `s`, times the word `y ^ |s|`, then `x ^ (p i - r i) y ^ (q i - s i)` for all `i`, then
`x ^ |r|`. -/
noncomputable def zetaTerm (x y : E) (d : ℕ) : E :=
  ∑ l ∈ range (d + 1), ∑ p ∈ Fintype.piFinset fun _ : Fin l => Icc 1 d,
    ∑ q ∈ Fintype.piFinset fun _ : Fin l => Icc 1 d,
      if ∑ i, (p i + q i) = d then
        (multipleZeta (List.ofFn fun i =>
          List.replicate (q i - 1) 1 ++ [p i + 1]).reverse.flatten : ℂ) •
          ∑ r ∈ Fintype.piFinset fun i => range (p i + 1),
            ∑ s ∈ Fintype.piFinset fun i => range (q i + 1),
              ((-1) ^ (∑ i, (r i + (q i - s i))) *
                ∏ i, ((p i).choose (r i) * (q i).choose (s i) : ℂ)) •
                (y ^ (∑ i, s i) * (List.ofFn fun i => x ^ (p i - r i) * y ^ (q i - s i)).prod *
                  x ^ ∑ i, r i)
      else 0

/-- The terms of the series of Le and Murakami are natural. -/
theorem map_zetaTerm {E' : Type*} [Ring E'] [Algebra ℂ E'] (f : E →ₐ[ℂ] E') (x y : E) (d : ℕ) :
    f (zetaTerm x y d) = zetaTerm (f x) (f y) d := by
  simp only [zetaTerm, map_sum, apply_ite f, map_smul, map_mul, map_pow, map_list_prod,
    List.map_ofFn, Function.comp_def, map_zero]

end Term

/-- **The Knizhnik–Zamolodchikov associator through multiple zeta values.**  The terms of the
associator in the variables `A` and `B` are those of the series of Le and Murakami. -/
theorem component_phi (d : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d KZ.phi =
      zetaTerm (FreeAlgebra.ι ℂ 0) (FreeAlgebra.ι ℂ 1) d := by
  classical
  rw [phi_eq_kzPhi]
  set φ := GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
    (kzPhi (letter 0) (letter 1)) with hφ
  have h1 : φ = ∑ w ∈ (finite_words (Fin 2) d).toFinset,
      (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr φ w •
        regularise (FreeAlgebra.basisFreeMonoid ℂ (Fin 2) w) := by
    conv_lhs => rw [hφ, ← regularise_kzPhi, ← hφ,
      eq_sum_repr (x := φ) (GradedCompletion.component_mem d _), map_sum]
    exact sum_congr rfl fun w _ => map_smul _ _ _
  have hpos : ∀ {l : ℕ} {p q : Fin l → ℕ}, (p ∈ Fintype.piFinset fun _ : Fin l => Icc 1 d) →
      (q ∈ Fintype.piFinset fun _ : Fin l => Icc 1 d) →
      ∀ x ∈ List.ofFn fun i => (p i, q i), 0 < x.1 ∧ 0 < x.2 := by
    intro l p q hp hq x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨(mem_Icc.1 (Fintype.mem_piFinset.1 hp i)).1, (mem_Icc.1 (Fintype.mem_piFinset.1 hq i)).1⟩
  have hlen : ∀ {l : ℕ} {p q : Fin l → ℕ}, ∑ i, (p i + q i) = d →
      (blockWord (List.ofFn fun i => (p i, q i))).length = d := by
    intro l p q h
    rw [length_blockWord, List.map_ofFn, List.sum_ofFn]
    exact h
  rw [h1]
  refine (Eq.trans ?_ (sum_of_injOn
    (s := (range (d + 1)).sigma fun l =>
      ((Fintype.piFinset fun _ : Fin l => Icc 1 d) ×ˢ
        (Fintype.piFinset fun _ : Fin l => Icc 1 d)).filter fun x => ∑ i, (x.1 i + x.2 i) = d)
    (f := fun t => (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr φ
      (FreeMonoid.ofList (blockWord (List.ofFn fun i => (t.2.1 i, t.2.2 i)))) •
        regularise (blockProd t.2.1 t.2.2))
    (fun t => FreeMonoid.ofList (blockWord (List.ofFn fun i => (t.2.1 i, t.2.2 i))))
    ?_ ?_ ?_ ?_)).symm
  · rw [sum_sigma]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    split_ifs with h
    · have h2 := repr_kzPhi_blockWord (hpos hp hq)
      rw [hlen h, ← hφ, blockIndex, List.map_ofFn, List.map_ofFn, List.sum_ofFn] at h2
      rw [h2, regularise_blockProd, smul_sum, smul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [smul_sum, smul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [smul_smul, smul_smul, ← sign_eq p q r s fun i =>
        Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hs i))]
      congr 1
      simp only [Function.comp_def]
      ring
    · rfl
  · rintro ⟨l, p, q⟩ ht ⟨l', p', q'⟩ ht' h
    have ht := mem_filter.1 (mem_sigma.1 ht).2
    have ht' := mem_filter.1 (mem_sigma.1 ht').2
    have h2 := blockWord_inj (hpos (mem_product.1 ht.1).1 (mem_product.1 ht.1).2)
      (hpos (mem_product.1 ht'.1).1 (mem_product.1 ht'.1).2) h
    have h3 := List.ofFn_inj'.1 h2
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h3
    have h5 := eq_of_heq h4
    have h6 : p = p' := funext fun i => congrArg Prod.fst (congrFun h5 i)
    have h7 : q = q' := funext fun i => congrArg Prod.snd (congrFun h5 i)
    rw [h6, h7]
  · rintro ⟨l, p, q⟩ ht
    have ht := mem_filter.1 (mem_sigma.1 ht).2
    exact (Set.Finite.mem_toFinset _).2 (hlen ht.2)
  · intro w hw hne
    have hw1 : w ∈ {w : FreeMonoid (Fin 2) | w.length = d} := (Set.Finite.mem_toFinset _).1 hw
    have hw' : w.length = d := hw1
    have h2 := regularise_eq_zero (w := FreeMonoid.toList w) ?_
    · exact (congrArg _ h2).trans (smul_zero _)
    · rintro ⟨L, hL, hLw⟩
      have hofFn : (List.ofFn fun i : Fin L.length => ((L.get i).1, (L.get i).2)) = L :=
        List.ofFn_get L
      have hsum : ∑ i : Fin L.length, ((L.get i).1 + (L.get i).2) = d := by
        have h3 : (blockWord L).length = d := by rw [hLw]; exact hw'
        rw [length_blockWord] at h3
        conv_lhs at h3 => rw [← hofFn]
        rwa [List.map_ofFn, List.sum_ofFn] at h3
      have hmem : ∀ i : Fin L.length, 0 < (L.get i).1 ∧ 0 < (L.get i).2 := fun i =>
        hL _ (List.get_mem L i)
      have hle : ∀ i : Fin L.length, (L.get i).1 + (L.get i).2 ≤ d := fun i => by
        rw [← hsum]
        exact single_le_sum (f := fun i : Fin L.length => (L.get i).1 + (L.get i).2)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
      refine hne ⟨⟨L.length, fun i => (L.get i).1, fun i => (L.get i).2⟩, ?_, ?_⟩
      · refine mem_sigma.2 ⟨mem_range.2 ?_, mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, hsum⟩⟩
        · have h4 : ∑ _i : Fin L.length, 1 ≤ ∑ i : Fin L.length, ((L.get i).1 + (L.get i).2) :=
            sum_le_sum fun i _ => by have := hmem i; omega
          rw [hsum] at h4
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h4
          exact Nat.lt_succ_of_le h4
        · exact Fintype.mem_piFinset.2 fun i => mem_Icc.2
            ⟨(hmem i).1, (Nat.le_add_right _ _).trans (hle i)⟩
        · exact Fintype.mem_piFinset.2 fun i => mem_Icc.2
            ⟨(hmem i).2, (Nat.le_add_left _ _).trans (hle i)⟩
      · change FreeMonoid.ofList (blockWord (List.ofFn fun i : Fin L.length =>
          ((L.get i).1, (L.get i).2))) = w
        rw [hofFn, hLw]
        rfl
  · rintro ⟨l, p, q⟩ _
    exact congrArg _ (congrArg _ (basis_blockWord p q).symm)

/-- The terms of the Knizhnik–Zamolodchikov Drinfeld associator of chord diagrams on three strands
are those of the series of Le and Murakami at the diagrams with one chord, divided by powers of
`2 π i`. -/
theorem component_kzAssociator (d : ℕ) :
    GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℂ (Fin 3)) d
      StrandChord.kzAssociator =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ d •
        zetaTerm (StrandChord.ChordAlgebra.of ℂ (Fin 3) (StrandChord.Diagram.chord 0 1))
          (StrandChord.ChordAlgebra.of ℂ (Fin 3) (StrandChord.Diagram.chord 1 2)) d := by
  rw [StrandChord.kzAssociator, StrandChord.CompletedChordAlgebra.evalChords,
    GradedCompletion.component_map, lift_smul_of_mem_gradedPart _ _ _
      (GradedCompletion.component_mem d _), component_phi, map_zetaTerm, FreeAlgebra.lift_ι_apply,
    FreeAlgebra.lift_ι_apply]
  rfl

end Formula

end Checks.KZCoefficients
