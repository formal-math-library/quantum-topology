import Canon.GroupTheory.Coxeter.ReducedWord

noncomputable section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Conjugate simple reflections `s_i`, `s_j` are joined by a path of edges with `m` odd.
Original citation: Bourbaki, Groupes et algèbres de Lie.
See more: Franzsen–Howlett–Mühlherr, Reflections in abstract Coxeter groups, arXiv:math/0506573,
Definition 3 and Lemma 9. -/
theorem reflTransGen_odd_of_isConj {i j : B} (h : IsConj (cs.simple i) (cs.simple j)) :
    Relation.ReflTransGen (fun k l ↦ Odd (M k l)) i j := by
  classical
  let C : B → Prop := fun k ↦ Relation.ReflTransGen (fun k l ↦ Odd (M k l)) i k
  let f : B → ℤˣ := fun k ↦ if C k then -1 else 1
  have hf : M.IsLiftable f := by
    intro k l
    by_cases hk : C k <;> by_cases hl : C l
    · simp [f, hk, hl]
    · have he : Even (M k l) := Nat.not_odd_iff_even.mp fun ho ↦ hl (hk.tail ho)
      simp [f, hk, hl, he.neg_one_pow]
    · have he : Even (M k l) := Nat.not_odd_iff_even.mp fun ho ↦
        hk (hl.tail (by rwa [M.symmetric]))
      simp [f, hk, hl, he.neg_one_pow]
    · simp [f, hk, hl]
  let φ : W →* ℤˣ := cs.lift ⟨f, hf⟩
  have hi : φ (cs.simple i) = -1 := by
    simp [φ, cs.lift_apply_simple, f, C, Relation.ReflTransGen.refl]
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  have hj : φ (cs.simple j) = -1 := by
    rw [← hc, map_mul, map_mul, map_inv, hi, mul_comm (φ c), mul_assoc, mul_inv_cancel, mul_one]
  by_contra hn
  have : φ (cs.simple j) = 1 := by simp [φ, cs.lift_apply_simple, f, C, hn]
  rw [hj] at this
  exact absurd this (by decide)

/-- Along a word `ω`, `U_{s_1} ∘ ⋯ ∘ U_{s_k}` sends `(ε, t)` to
`(ε (-1)^{#t in ris ω}, π(ω) t π(ω)⁻¹)`.
See more: Lusztig, *Hecke algebras with unequal parameters*: the word formula is of the proof of 1.6,
not of Proposition 1.5. -/
theorem reflectionCocycleMap_foldr [DecidableEq W] (ω : List B) (ε : ℤˣ) (t : cs.reflections) :
    (ω.map cs.reflectionCocycleMap).foldr (· ∘ ·) id (ε, t) =
      (ε * (-1) ^ (cs.rightInvSeq ω).count t.1,
        ⟨cs.wordProd ω * t.1 * (cs.wordProd ω)⁻¹, by
          simpa [reflections] using (show cs.IsReflection t.1 from t.2).conj (cs.wordProd ω)⟩) := by
  induction ω with
  | nil =>
    ext
    · simp only [List.map_nil, List.foldr_nil, id_eq, rightInvSeq_nil, List.count_nil, pow_zero,
        mul_one]
    · simp only [List.map_nil, List.foldr_nil, id_eq, wordProd_nil, one_mul, inv_one, mul_one]
  | cons i ω ih =>
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply] at ih ⊢
    rw [ih]
    simp only [reflectionCocycleMap, rightInvSeq, List.count_cons, wordProd_cons]
    ext
    · have hiff : cs.wordProd ω * t.1 * (cs.wordProd ω)⁻¹ = cs.simple i ↔
          (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω = t.1 := by
        constructor
        · intro h; rw [← h]; group
        · intro h; rw [← h]; group
      by_cases h : (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω = t.1
      · simp [hiff.mpr h, h, pow_succ]
      · simp [mt hiff.mp h, h]
    · simp [mul_assoc]

omit [Group W] in
/-- `alternatingWord i i' (2(n + 1)) = i :: i' :: alternatingWord i i' (2n)`. -/
theorem alternatingWord_two_mul_succ (i i' : B) (n : ℕ) :
    alternatingWord i i' (2 * (n + 1)) = i :: i' :: alternatingWord i i' (2 * n) := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, alternatingWord_succ', alternatingWord_succ']
  simp only [Nat.not_even_bit1, ↓reduceIte, even_two, Even.mul_right]

omit [Group W] in
/-- The reverse of `alternatingWord i i' (2n)` is `alternatingWord i' i (2n)`. -/
theorem reverse_alternatingWord_two_mul (i i' : B) (n : ℕ) :
    (alternatingWord i i' (2 * n)).reverse = alternatingWord i' i (2 * n) := by
  induction n generalizing i i' with
  | zero => simp [alternatingWord]
  | succ n ih =>
    have h : alternatingWord i i' (2 * (n + 1)) = alternatingWord i i' (2 * n) ++ [i, i'] := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, alternatingWord_succ, alternatingWord_succ]
      simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.nil_append]
    rw [h, alternatingWord_two_mul_succ]
    simp [ih]

/-- `(U_i ∘ U_{i'})^[n]` is the composite of the `U` along `alternatingWord i i' (2n)`. -/
theorem iterate_reflectionCocycleMap (i i' : B) (n : ℕ) :
    (cs.reflectionCocycleMap i ∘ cs.reflectionCocycleMap i')^[n] =
      ((alternatingWord i i' (2 * n)).map cs.reflectionCocycleMap).foldr (· ∘ ·) id := by
  induction n with
  | zero => simp [alternatingWord]
  | succ n ih => rw [Function.iterate_succ', ih, alternatingWord_two_mul_succ]; rfl

/-- Each `t` occurs an even number of times in the right inversion sequence of the braid word
`alternatingWord i i' (2 m_{ii'})` (its left inversion sequence has period `m_{ii'}`). -/
theorem even_count_rightInvSeq_braid [DecidableEq W] (i i' : B) (t : W) :
    Even ((cs.rightInvSeq (alternatingWord i i' (2 * M i i'))).count t) := by
  rw [← List.count_reverse, ← leftInvSeq_reverse, reverse_alternatingWord_two_mul]
  set L := cs.leftInvSeq (alternatingWord i' i (2 * M i i')) with hL
  have hlen : L.length = 2 * M i i' := by simp [L]
  have hper : L.drop (M i i') = L.take (M i i') := by
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro k h1 h2
      simp only [List.getElem_drop, List.getElem_take, hL]
      simp only [List.length_drop, hlen] at h1
      rw [cs.getElem_leftInvSeq_alternatingWord i' i (M i i') (M i i' + k) (by omega),
        cs.getElem_leftInvSeq_alternatingWord i' i (M i i') k (by omega),
        prod_alternatingWord_eq_mul_pow, prod_alternatingWord_eq_mul_pow]
      have e1 : ¬ Even (2 * (M i i' + k) + 1) := by
        simp only [Nat.not_even_bit1, not_false_eq_true]
      have e2 : ¬ Even (2 * k + 1) := by simp only [Nat.not_even_bit1, not_false_eq_true]
      rw [if_neg e1, if_neg e2, show (2 * (M i i' + k) + 1) / 2 = M i i' + k by omega,
        show (2 * k + 1) / 2 = k by omega, pow_add, cs.simple_mul_simple_pow, one_mul]
  rw [← List.take_append_drop (M i i') L, List.count_append, hper]
  exact ⟨_, rfl⟩

/-- The maps `U_s` satisfy the Coxeter relations `(U_s U_{s'})^{m_{ss'}} = 1`.
See more: Lusztig, *Hecke algebras with unequal parameters*, Proposition 1.5, p. 12. -/
theorem reflectionCocycleMap_braid (i i' : B) :
    (cs.reflectionCocycleMap i ∘ cs.reflectionCocycleMap i')^[M i i'] = id := by
  classical
  rw [iterate_reflectionCocycleMap]
  funext r
  obtain ⟨ε, t⟩ := r
  rw [reflectionCocycleMap_foldr]
  have hπ : cs.wordProd (alternatingWord i i' (2 * M i i')) = 1 := by
    rw [prod_alternatingWord_eq_mul_pow]
    simp [cs.simple_mul_simple_pow]
  obtain ⟨c, hc⟩ := even_count_rightInvSeq_braid cs i i' t.1
  ext
  · simp [hc, ← two_mul, pow_mul]
  · simp [hπ]

/-- `U_s` is an involution (the braid relation at `i = i'`, `m_ii = 1`).
See more: Lusztig, *Hecke algebras with unequal parameters*, Proposition 1.5, p. 12. -/
theorem reflectionCocycleMap_involutive (i : B) :
    Function.Involutive (cs.reflectionCocycleMap i) := by
  intro r
  simpa only [CoxeterMatrix.diagonal, Function.iterate_one, Function.comp_apply, id_eq] using
    congrFun (cs.reflectionCocycleMap_braid i i) r

/-- `U_s` as a permutation of `ℤˣ × T`.
Ours, on no node: the carrier of `U_s` is `reflectionCocycleMap`, bundled here through its
involutivity. -/
def reflectionCocyclePerm (i : B) : Equiv.Perm (ℤˣ × cs.reflections) :=
  (cs.reflectionCocycleMap_involutive i).toPerm _

/-- The permutations `U_s` satisfy the Coxeter relations, so they lift to `W`.
See more: Lusztig, *Hecke algebras with unequal parameters*, Proposition 1.5, p. 12. -/
theorem isLiftable_reflectionCocyclePerm : M.IsLiftable cs.reflectionCocyclePerm := by
  intro i i'
  apply Equiv.ext
  intro r
  rw [Equiv.Perm.coe_pow]
  simpa [reflectionCocyclePerm] using congrFun (cs.reflectionCocycleMap_braid i i') r

/-- Lusztig's `w ↦ U_w`: the homomorphism `W → Perm (ℤˣ × T)` lifting `U_s`.
See more: Lusztig, *Hecke algebras with unequal parameters*, Proposition 1.5, p. 12.
Catalogue: rt-prop-existence-permutation-homomorphism-u-w-r. -/
def reflectionCocycleHom : W →* Equiv.Perm (ℤˣ × cs.reflections) :=
  cs.lift ⟨cs.reflectionCocyclePerm, cs.isLiftable_reflectionCocyclePerm⟩

/-- `U_{s_i}` is `reflectionCocycleMap i`. -/
theorem reflectionCocycleHom_simple (i : B) :
    ⇑(cs.reflectionCocycleHom (cs.simple i)) = cs.reflectionCocycleMap i := by
  simp [reflectionCocycleHom, cs.lift_apply_simple, reflectionCocyclePerm]

/-- `U_{π ω}` is the composite of the `U_{s_i}` along `ω`. -/
theorem reflectionCocycleHom_wordProd (ω : List B) :
    ⇑(cs.reflectionCocycleHom (cs.wordProd ω)) =
      (ω.map cs.reflectionCocycleMap).foldr (· ∘ ·) id := by
  induction ω with
  | nil =>
    simp only [wordProd_nil, map_one, Equiv.Perm.coe_one, List.map_nil, List.foldr_nil]
  | cons i ω ih =>
    rw [wordProd_cons, map_mul, Equiv.Perm.coe_mul, ih, reflectionCocycleHom_simple]; rfl

/-- The sign part of `U_w (ε, t)` is `ε` times that of `U_w (1, t)`. -/
theorem reflectionCocycleHom_fst (w : W) (ε : ℤˣ) (t : cs.reflections) :
    (cs.reflectionCocycleHom w (ε, t)).1 = ε * (cs.reflectionCocycleHom w (1, t)).1 := by
  classical
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced w
  rw [reflectionCocycleHom_wordProd, reflectionCocycleMap_foldr, reflectionCocycleMap_foldr]
  simp only [one_mul]

/-- The reflection part of `U_w (ε, t)` is `w t w⁻¹`. -/
theorem reflectionCocycleHom_snd (w : W) (ε : ℤˣ) (t : cs.reflections) :
    (cs.reflectionCocycleHom w (ε, t)).2.1 = w * t.1 * w⁻¹ := by
  classical
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced w
  rw [reflectionCocycleHom_wordProd, reflectionCocycleMap_foldr]

/-- If `t` is not in the right inversion sequence of `ω`, the sign of `U_{π ω} (1, t)` is `1`. -/
theorem reflectionCocycleHom_fst_of_not_mem (ω : List B) (t : cs.reflections)
    (h : t.1 ∉ cs.rightInvSeq ω) : (cs.reflectionCocycleHom (cs.wordProd ω) (1, t)).1 = 1 := by
  classical
  rw [reflectionCocycleHom_wordProd, reflectionCocycleMap_foldr]
  simp [List.count_eq_zero_of_not_mem h]

/-- `η(t, t) = -1` for a reflection `t`. Ours as stated: it is not printed on p. 12;
`η` first appears in the proof of 1.6, as the sign of `U(w⁻¹)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, proof of 1.6 (for `η`). -/
theorem reflectionCocycleHom_fst_self (t : cs.reflections) :
    (cs.reflectionCocycleHom t.1 (1, t)).1 = -1 := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨u, i, rfl⟩ := id ht
  set σ := (cs.reflectionCocycleHom u⁻¹ (1, ⟨_, ht⟩)).1
  let si : cs.reflections := ⟨cs.simple i, cs.isReflection_simple i⟩
  have e1 : cs.reflectionCocycleHom u⁻¹ (1, ⟨_, ht⟩) = (σ, si) :=
    Prod.ext rfl (Subtype.ext (by rw [reflectionCocycleHom_snd]; simp [si, mul_assoc]))
  have e2 : cs.reflectionCocycleHom (cs.simple i) (σ, si) = (-σ, si) := by
    rw [reflectionCocycleHom_simple]
    ext
    · simp [reflectionCocycleMap, si]
    · simp [reflectionCocycleMap, si]
  have hone : σ * (cs.reflectionCocycleHom u (1, si)).1 = 1 := by
    have := congrArg Prod.fst (congrFun (congrArg DFunLike.coe
      (map_mul cs.reflectionCocycleHom u u⁻¹)) (1, ⟨_, ht⟩))
    rw [mul_inv_cancel, map_one, Equiv.Perm.mul_apply, e1, reflectionCocycleHom_fst] at this
    simpa only [Equiv.Perm.coe_one, id_eq] using this.symm
  have hmul : cs.reflectionCocycleHom (u * cs.simple i * u⁻¹) =
      cs.reflectionCocycleHom u * cs.reflectionCocycleHom (cs.simple i) *
        cs.reflectionCocycleHom u⁻¹ := by
    simp [map_mul]
  rw [hmul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e1, e2, reflectionCocycleHom_fst]
  rw [neg_mul, hone]

/-- The strong exchange condition: every right inversion of `π ω` lies in the right inversion
sequence of `ω`, for any word `ω` (for `ω` reduced, the converse of Mathlib's
`isRightInversion_of_mem_rightInvSeq`).
Original citation: Björner, Brenti, Combinatorics of Coxeter Groups.
See more: Marberg, MATH 6150F: Coxeter systems and Iwahori-Hecke algebras, Lecture 9, §5, Theorem
(strong exchange condition). -/
theorem mem_rightInvSeq_of_isRightInversion {ω : List B} {t : W}
    (ht : cs.IsRightInversion (cs.wordProd ω) t) : t ∈ cs.rightInvSeq ω := by
  by_contra hnot
  let tt : cs.reflections := ⟨t, ht.1⟩
  have h1 : (cs.reflectionCocycleHom (cs.wordProd ω) (1, tt)).1 = 1 :=
    cs.reflectionCocycleHom_fst_of_not_mem ω tt hnot
  have hself : cs.reflectionCocycleHom t (1, tt) = (-1, tt) :=
    Prod.ext (cs.reflectionCocycleHom_fst_self tt) (Subtype.ext (by
      rw [reflectionCocycleHom_snd]; simp [tt, ht.1.inv, ht.1.mul_self]))
  have h2 : (cs.reflectionCocycleHom (cs.wordProd ω * t) (1, tt)).1 = -1 := by
    rw [map_mul, Equiv.Perm.mul_apply, hself, reflectionCocycleHom_fst, h1]
    simp only [mul_one]
  obtain ⟨ω', hω', he⟩ := cs.exists_isReduced (cs.wordProd ω * t)
  have hmem : t ∈ cs.rightInvSeq ω' := by
    by_contra hn
    have h3 := cs.reflectionCocycleHom_fst_of_not_mem ω' tt hn
    rw [← he, h2] at h3
    exact absurd h3 (by decide)
  have hlt := (cs.isRightInversion_of_mem_rightInvSeq hω' hmem).2
  rw [← he, mul_assoc, ht.1.mul_self, mul_one] at hlt
  exact absurd ht.2 (by omega)

/-- The exchange condition: if `ℓ(π(ω) s_i) < ℓ(π(ω))` (any word `ω`; Humphreys takes it
reduced), then `π(ω) s_i` is `π(ω)` with one letter deleted.
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Marberg, MATH 6150F: Coxeter systems and Iwahori-Hecke algebras, Lecture 9, §5, Theorem
(strong exchange condition), case t simple; Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353,
1.1.2 Remark. -/
theorem exists_eraseIdx_of_isRightDescent {ω : List B} {i : B}
    (hd : cs.IsRightDescent (cs.wordProd ω) i) :
    ∃ j < ω.length, cs.wordProd ω * cs.simple i = cs.wordProd (ω.eraseIdx j) := by
  have ht : cs.IsRightInversion (cs.wordProd ω) (cs.simple i) := ⟨cs.isReflection_simple i, hd⟩
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (cs.mem_rightInvSeq_of_isRightInversion ht)
  refine ⟨j, by simpa only [length_rightInvSeq] using hj, ?_⟩
  rw [← hje, ← List.getD_eq_getElem _ 1 hj, wordProd_mul_getD_rightInvSeq]

/-- Humphreys §7.2, the up–up half: `ℓ(sw) = ℓ(wt) = ℓ(w) + 1` and `ℓ(swt) = ℓ(w)` imply
`sw = wt`.
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Lusztig, Hecke algebras with unequal parameters, arXiv:math/0208154, Proposition 1.10. -/
theorem simple_mul_eq_mul_simple_of_length {w : W} {i j : B}
    (h1 : cs.length (cs.simple i * w) = cs.length w + 1)
    (h2 : cs.length (w * cs.simple j) = cs.length w + 1)
    (h3 : cs.length (cs.simple i * w * cs.simple j) = cs.length w) :
    cs.simple i * w = w * cs.simple j := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hd : cs.IsRightDescent (cs.wordProd (i :: ω)) j := by
    simp [IsRightDescent, wordProd_cons, h3, h1]
  obtain ⟨k, hk, he⟩ := cs.exists_eraseIdx_of_isRightDescent hd
  rcases k with _ | k
  · simp [wordProd_cons] at he
    calc cs.simple i * cs.wordProd ω
        = cs.simple i * cs.wordProd ω * cs.simple j * cs.simple j := by
          simp only [simple_mul_simple_cancel_right]
      _ = cs.wordProd ω * cs.simple j := by rw [he]
  · exfalso
    simp only [List.eraseIdx_cons_succ, wordProd_cons, mul_assoc] at he
    have he' : cs.wordProd ω * cs.simple j = cs.wordProd (ω.eraseIdx k) := by
      simpa only [simple_mul_simple_cancel_left] using congrArg (cs.simple i * ·) he
    have hlen := cs.length_wordProd_le (ω.eraseIdx k)
    have : k < ω.length := by
      simpa only [List.length_cons, Order.lt_add_one_iff, Order.add_one_le_iff] using hk
    rw [← he', h2, hω.eq, List.length_eraseIdx_of_lt this] at hlen
    omega

/-- Humphreys §7.2, the down–down half: `ℓ(sw) = ℓ(wt) = ℓ(w) − 1` and `ℓ(swt) = ℓ(w)` imply
`sw = wt` (the up–up half at `w' = sw`).
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Lusztig, Hecke algebras with unequal parameters, arXiv:math/0208154, Proposition 1.10. -/
theorem simple_mul_eq_mul_simple_of_length_sub {w : W} {i j : B}
    (h1 : cs.length (cs.simple i * w) + 1 = cs.length w)
    (h2 : cs.length (w * cs.simple j) + 1 = cs.length w)
    (h3 : cs.length (cs.simple i * w * cs.simple j) = cs.length w) :
    cs.simple i * w = w * cs.simple j := by
  have e1 : cs.simple i * (cs.simple i * w) = w := by
    rw [← mul_assoc, simple_mul_simple_self, one_mul]
  have e := cs.simple_mul_eq_mul_simple_of_length (w := cs.simple i * w) (i := i) (j := j)
    (by rw [e1]; omega) (by rw [h3]; omega) (by rw [e1]; omega)
  rw [e1] at e
  calc cs.simple i * w = cs.simple i * (cs.simple i * w * cs.simple j) := by rw [← e]
    _ = w * cs.simple j := by rw [← mul_assoc, ← mul_assoc, simple_mul_simple_self, one_mul]

/-- Humphreys §7.2, to the letter: `ℓ(swt) = ℓ(w)` and `ℓ(sw) = ℓ(wt)` imply `sw = wt`.
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Lusztig, Hecke algebras with unequal parameters, arXiv:math/0208154, Proposition 1.10. -/
theorem simple_mul_eq_mul_simple {w : W} {i j : B}
    (h3 : cs.length (cs.simple i * w * cs.simple j) = cs.length w)
    (h : cs.length (cs.simple i * w) = cs.length (w * cs.simple j)) :
    cs.simple i * w = w * cs.simple j := by
  rcases cs.length_simple_mul w i with h1 | h1
  · exact cs.simple_mul_eq_mul_simple_of_length h1 (by omega) h3
  · exact cs.simple_mul_eq_mul_simple_of_length_sub h1 (by omega) h3

end CoxeterSystem
