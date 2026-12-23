/-
Tests for the words and the idempotents of the divided-power 1-morphisms of the Kac–Moody
2-categories.
-/
import Canon.KacMoody.DividedPower.Idempotent
import Canon.Lemmas.Bicategory.NilHecke
import Canon.Lemmas.KacMoody.DivPowIdempotent
import Canon.Lemmas.KLR.NilHeckeBothEnds
import Canon.Lemmas.KacMoody.DividedPowerIdempotent
import Canon.Lemmas.KacMoody.DividedPowerOrder
import Canon.Lemmas.KacMoody.HalfLiftIdempotent
import Canon.Lemmas.KacMoody.RankOne

/-!
# Tests for the word and the idempotent of a divided-power 1-morphism

The tests are about the notions of `Canon/KacMoody/DividedPower/Idempotent.lean`, for a signed
sequence with divided powers `w`.

* The 1-morphisms `KacMoody.U.word` and `KacMoody.A.word`: the empty sequence gives the
  identity, the one-letter sequences `(+, i, 1)` and `(-, i, 1)` give `E_i 1_λ` and `F_i 1_λ`,
  a concatenation gives the composite in which the sequence on the right acts first, the
  letter `(ε, i, a)` gives a word of `a` equal letters, and two sequences give the same
  1-morphism exactly when their plain signed sequences agree.
* The idempotent `KacMoody.U.divIdem` and its general form `KacMoody.divIdem` in any presented
  2-category: it is the identity when all exponents are at most `1`; for the second divided
  power of `E_i` it is the crossing followed by a dot on the first strand, which is an
  idempotent by the nil Hecke relations; for the second and third divided powers of `F_i` it
  carries the signs `-1` and `-1`.
* Idempotency: when the diagonal of `Q` is zero, `e_w` is an idempotent of degree zero in `U`
  and in `A`, for every signed sequence with divided powers `w`.
* Decomposition: when `Q i i = 0`, the 1-morphism `E_i E_i 1_λ` is the direct sum of two copies
  of the image of `e_{+i, 2}`, in `U` and in every presented 2-category whose relations contain
  the common ones, and in `A` it is the direct sum of two copies of the image of `b_2`.
* Horizontal products: the idempotent of a concatenation is the horizontal product of the
  idempotents of the two sequences, formula (3.56) of Khovanov and Lauda; for `E_i^(2) E_j 1_λ`
  and `E_j E_i^(2) 1_λ` it is `e_{+i, 2}` on the strands of `E_i E_i`, next to the identity of
  `E_j`.
* The third divided power: `e_{+i, 3}` is the crossing of all three strands followed by two
  dots on the first strand and one dot on the second, and when `Q i i = 0` the other reduced
  word of the crossing of all three strands gives the same 2-morphism of `U`.
* The idempotent is not always zero: for `sl₂`, the idempotent of `E 1_{-1}` is not zero.
* The idempotent `KacMoody.A.divIdem` of Rouquier's 2-category and its general form
  `KacMoody.divPowIdem`: it is the identity without divided powers; for the second divided
  power of `E_i` it is `b_2`, the dot on the first strand followed by the crossing `τ_ii`, which
  the crossing kills from behind and absorbs in front, the reverse of what happens to the
  product in the other order; for the second divided power of `F_i` it is the dot on the second
  downward strand followed by the crossing of the downward strands, with no sign; for the third
  divided power of `E_i` it is two dots and one dot followed by the crossing of all three
  strands; the idempotent of a product of divided powers is the horizontal product of the
  idempotents of the factors. For one letter `(+, i, n)` it is the staircase of dots followed
  by the crossing of all the strands, which absorbs it, and it is the idempotent `b_n` of the
  category `B` drawn on upward strands (`KacMoody.B.divIdem`); for one letter `(-, i, n)` it is
  the mate of the crossing of all the strands of `E_i ^ n` followed by the staircase of dots,
  under the duality between `E_i ^ n` and `F_i ^ n`. It is an idempotent of degree zero, and
  its image is isomorphic to the image of the idempotent `e_w` of Khovanov and Lauda for every
  sequence `w`. For `sl₂`, the idempotent of `E 1_{-1}` in `A` is not zero.
-/

namespace KacMoody.DividedPower

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Words

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The empty sequence gives the identity 1-morphism of `U`. -/
theorem U_word_nil (lam : X) (hw : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    U.word k α h Q c [] lam lam hw = 𝟙 (U.obj k α h Q c lam) :=
  rfl

/-- The one-letter sequence `(+, i, 1)` gives `E_i 1_λ` in `U`. -/
theorem U_word_E (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i) :
    U.word k α h Q c [(1, i, 1)] lam (lam + α i) hw = U.E k α h Q c i lam (lam + α i) rfl :=
  rfl

/-- The one-letter sequence `(-, i, 1)` gives `F_i 1_λ` in `U`. -/
theorem U_word_F (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i) :
    U.word k α h Q c [(-1, i, 1)] lam (lam - α i) hw = U.F k α h Q c i lam (lam - α i) rfl :=
  rfl

/-- The 1-morphism of a concatenation is the composite: the sequence on the right acts
first. -/
theorem U_word_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    U.word k α h Q c (w ++ w') lam nu hww' =
      U.word k α h Q c w' lam mu hw' ≫ U.word k α h Q c w mu nu hw := by
  apply Subtype.ext
  change plainWord (w ++ w') = plainWord w ++ plainWord w'
  simp [plainWord]

/-- The word of the divided power `E_{ε i}^{(a)} 1_λ` in `U` is the letter `(ε, i)` repeated
`a` times. -/
theorem U_word_val_single (ε : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, a)] = mu) :
    (U.word k α h Q c [(ε, i, a)] lam mu hw).1 = List.replicate a (ε, i) := by
  simp [U.word, divHom, plainWord]

/-- The empty sequence gives the identity 1-morphism of `A`. -/
theorem A_word_nil (lam : X) (hw : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    A.word k α h Q [] lam lam hw = 𝟙 (A.obj k α h Q lam) :=
  rfl

/-- The one-letter sequence `(+, i, 1)` gives `E_i 1_λ` in `A`. -/
theorem A_word_E (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i) :
    A.word k α h Q [(1, i, 1)] lam (lam + α i) hw = A.E k α h Q i lam (lam + α i) rfl :=
  rfl

/-- The one-letter sequence `(-, i, 1)` gives `F_i 1_λ` in `A`. -/
theorem A_word_F (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i) :
    A.word k α h Q [(-1, i, 1)] lam (lam - α i) hw = A.F k α h Q i lam (lam - α i) rfl :=
  rfl

/-- In `A`, the 1-morphism of a concatenation is the composite: the sequence on the right acts
first. -/
theorem A_word_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    A.word k α h Q (w ++ w') lam nu hww' =
      A.word k α h Q w' lam mu hw' ≫ A.word k α h Q w mu nu hw := by
  apply Subtype.ext
  change plainWord (w ++ w') = plainWord w ++ plainWord w'
  simp [plainWord]

/-- The word of the divided power `E_{ε i}^{(a)} 1_λ` in `A` is the letter `(ε, i)` repeated
`a` times. -/
theorem A_word_val_single (ε : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, a)] = mu) :
    (A.word k α h Q [(ε, i, a)] lam mu hw).1 = List.replicate a (ε, i) := by
  simp [A.word, divHom, plainWord]

end Words

section Idempotents

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The diagram of the idempotent of a sequence without divided powers is empty. -/
theorem seqIdem_eq_one (lam : X) (w : List (ℤˣ × I × ℕ)) (hw : ∀ s ∈ w, s.2.2 ≤ 1)
    (u : List (Letter I)) :
    seqIdem k α lam w u = (1 : PreCell k (Letter I) (Gen I X Ex)) := by
  induction w generalizing u with
  | nil => rfl
  | cons s w ih =>
    have hs : s.2.2 = 0 ∨ s.2.2 = 1 := by
      have := hw s (by simp)
      omega
    rw [seqIdem, ih (fun t ht => hw t (by simp [ht])), mul_one]
    rcases hs with hs | hs <;>
      simp [blockIdem, longCross, stairDots, hs, List.range_succ]

/-- The diagram of the idempotent of the second divided power of `E_i`: the crossing of the
two strands followed by a dot on the first strand. -/
theorem seqIdem_up_two (lam : X) (i : I) :
    seqIdem k α lam [(1, i, 2)] [] =
      (gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.dot i) [(1, i)] :
        PreCell k (Letter I) (Gen I X Ex)) := by
  simp [seqIdem, blockIdem, longCross, stairDots, strandCross, strandDot, plainWord,
    List.range_succ]

/-- The idempotent of a signed sequence without divided powers (all exponents at most `1`) is
the identity, in every 2-category presented with these generators. -/
theorem divIdem_eq_id (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (KacMoody.divIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ divHom w lam
          mu hw) = 𝟙 _ :=
  cell_congr (seqIdem_eq_one lam w hw1 [])

/-- The crossing of the two strands of `E_i E_i 1_λ` is a span of diagrams from the plain
sequence of `(+, i, 2)` to itself. -/
theorem cross_mem_cells (i : I) (lam : X) :
    gen k α lam [] (Gen.cross i i) [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(1, i, 2)]) (plainWord [(1, i, 2)]) := by
  have h := gen_cross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i i []
  simpa [plainWord] using h

/-- The dot on the first strand of `E_i E_i 1_λ` is a span of diagrams from the plain sequence
of `(+, i, 2)` to itself. -/
theorem dot_fst_mem_cells (i : I) (lam : X) :
    gen k α lam [] (Gen.dot i) [(1, i)] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(1, i, 2)]) (plainWord [(1, i, 2)]) := by
  have h := gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i [(1, i)]
  simpa [plainWord] using h

/-- The dot on the second strand of `E_i E_i 1_λ` is a span of diagrams from the plain sequence
of `(+, i, 2)` to itself. -/
theorem dot_snd_mem_cells (i : I) (lam : X) :
    gen k α lam [(1, i)] (Gen.dot i) [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(1, i, 2)]) (plainWord [(1, i, 2)]) := by
  have h := gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [(1, i)] i []
  simpa [plainWord] using h

/-- The idempotent `e_{+i, 2}` of the second divided power of `E_i` is the crossing of the two
strands followed by a dot on the first strand. -/
theorem divIdem_up_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    (KacMoody.divIdem [(1, i, 2)] lam mu hw : (divHom [(1, i, 2)] lam mu hw :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
          (Gen.cod codEx) R) ⟶
        (PresentedBicategory.mk mu)) ⟶ divHom [(1, i, 2)] lam mu hw) =
      cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
          (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) ≫
        cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
          (gen k α lam [] (Gen.dot i) [(1, i)]) (dot_fst_mem_cells i lam) := by
  exact cell_congr (seqIdem_up_two lam i)

/-- The crossing of two downward strands followed by a dot on the first of them is a span of
diagrams from the plain sequence of `(-, i, 2)` to itself. -/
theorem down_two_mem_cells (i : I) (lam : X) :
    strandCross k α lam (-1) i [] [] * strandDot k α lam (-1) i [] [(-1, i)] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(-1, i, 2)]) (plainWord [(-1, i, 2)]) := by
  have h1 := strandCross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (-1) i [] []
  have h2 := strandDot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (-1) i [] [(-1, i)]
  have h3 := mul_mem_cells h1 h2
  simpa [plainWord] using h3

/-- The idempotent `e_{-i, 2}` of the second divided power of `F_i` is minus the crossing of
the two downward strands followed by a dot on the first of them: the sign is
`(-1) ^ (2 (2 - 1) / 2)`. -/
theorem divIdem_down_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = mu) :
    (KacMoody.divIdem [(-1, i, 2)] lam mu hw : (divHom [(-1, i, 2)] lam mu hw :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
          (Gen.cod codEx) R) ⟶
        (PresentedBicategory.mk mu)) ⟶ divHom [(-1, i, 2)] lam mu hw) =
      -cell (divHom [(-1, i, 2)] lam mu hw) (divHom [(-1, i, 2)] lam mu hw)
        (strandCross k α lam (-1) i [] [] * strandDot k α lam (-1) i [] [(-1, i)])
        (down_two_mem_cells i lam) := by
  have h : seqIdem k α lam [(-1, i, 2)] [] =
      ((-1 : k) • (strandCross k α lam (-1) i [] [] * strandDot k α lam (-1) i [] [(-1, i)]) :
        PreCell k (Letter I) (Gen I X Ex)) := by
    simp [seqIdem, blockIdem, longCross, stairDots, plainWord, List.range_succ]
  exact (cell_congr h).trans
    ((cell_smul (f := divHom [(-1, i, 2)] lam mu hw) (g := divHom [(-1, i, 2)] lam mu hw)
      (-1 : k) (down_two_mem_cells i lam)).trans (neg_one_smul k _))

/-- The nil Hecke relation on `E_i E_i 1_λ`, in every 2-category whose relations contain the
common ones: a dot on the first strand followed by the crossing is the crossing followed by a
dot on the second strand, plus the identity. -/
theorem dot_fst_comp_cross {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    (cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.dot i) [(1, i)]) (dot_fst_mem_cells i lam) :
      (divHom [(1, i, 2)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ divHom [(1, i, 2)] lam mu
            hw) ≫
      cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) =
    cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) ≫
      cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [(1, i)] (Gen.dot i) []) (dot_snd_mem_cells i lam) + 𝟙 _ := by
  have hpw : plainWord [(1, i, 2)] = [((1 : ℤˣ), i), (1, i)] := by simp [plainWord]
  have h4 : gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [] -
      gen k α lam [] (Gen.cross i i) [] * gen k α lam [(1, i)] (Gen.dot i) [] - 1 ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (plainWord [(1, i, 2)]) (plainWord [(1, i, 2)]) := by
    have hρ : gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [] -
        gen k α lam [] (Gen.cross i i) [] * gen k α lam [(1, i)] (Gen.dot i) [] - 1 ∈
        coreRel (Ex := Ex) k α Q lam [(1, i), (1, i)] [(1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    rw [hpw]
    exact mem_ideal_of_mem (hR _ _ _ hρ) (coreRel_subset_cells Q lam _ _ hρ)
  rw [← sub_eq_zero, ← sub_sub, id_eq_cell]
  exact cell_eq_zero_iff.2 h4

/-- The second nil Hecke relation on `E_i E_i 1_λ`: a dot on the second strand followed by the
crossing is the crossing followed by a dot on the first strand, minus the identity. -/
theorem dot_snd_comp_cross {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    (cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [(1, i)] (Gen.dot i) []) (dot_snd_mem_cells i lam) :
      (divHom [(1, i, 2)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ divHom [(1, i, 2)] lam mu
            hw) ≫
      cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) =
    cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) ≫
      cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.dot i) [(1, i)]) (dot_fst_mem_cells i lam) - 𝟙 _ := by
  have hpw : plainWord [(1, i, 2)] = [((1 : ℤˣ), i), (1, i)] := by simp [plainWord]
  have h5 : gen k α lam [(1, i)] (Gen.dot i) [] * gen k α lam [] (Gen.cross i i) [] -
      gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.dot i) [(1, i)] + 1 ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (plainWord [(1, i, 2)]) (plainWord [(1, i, 2)]) := by
    have hρ : gen k α lam [(1, i)] (Gen.dot i) [] * gen k α lam [] (Gen.cross i i) [] -
        gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.dot i) [(1, i)] + 1 ∈
        coreRel (Ex := Ex) k α Q lam [(1, i), (1, i)] [(1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))
    rw [hpw]
    exact mem_ideal_of_mem (hR _ _ _ hρ) (coreRel_subset_cells Q lam _ _ hρ)
  rw [← sub_eq_zero, sub_sub_eq_add_sub, add_sub_right_comm, id_eq_cell]
  exact cell_eq_zero_iff.2 h5

/-- The square of the crossing of the two strands of `E_i E_i 1_λ` is zero when `Q i i = 0`, in
every 2-category whose relations contain the common ones. -/
theorem cross_comp_cross {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (hQ : Q i i = 0) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    (cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) :
      (divHom [(1, i, 2)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ divHom [(1, i, 2)] lam mu
            hw) ≫
      cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) = 0 := by
  have hpw : plainWord [(1, i, 2)] = [((1 : ℤˣ), i), (1, i)] := by simp [plainWord]
  have h1 : gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) [] ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (plainWord [(1, i, 2)]) (plainWord [(1, i, 2)]) := by
    have hρ : gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) [] -
        KLRAlgebra.evalTwo (Q i i) 1 (gen k α lam [(1, i)] (Gen.dot i) [])
          (gen k α lam [] (Gen.dot i) [(1, i)]) ∈
        coreRel (Ex := Ex) k α Q lam [(1, i), (1, i)] [(1, i), (1, i)] :=
      Or.inl ⟨i, i, rfl, rfl, rfl⟩
    have h := mem_ideal_of_mem (reg := Gen.reg regEx) (dom := Gen.dom domEx)
      (cod := Gen.cod codEx) (hR _ _ _ hρ) (coreRel_subset_cells Q lam _ _ hρ)
    rw [hpw]
    simpa [hQ, KLRAlgebra.evalTwo] using h
  exact cell_eq_zero_iff.2 h1

/-- The idempotent `e_{+i, 2}` is an idempotent in every 2-category whose relations contain the
common ones, when `Q i i = 0`: by the nil Hecke relations, the crossing, a dot on the first
strand and the crossing again compose to the crossing. -/
theorem divIdem_up_two_idem {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (hQ : Q i i = 0) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    (KacMoody.divIdem [(1, i, 2)] lam mu hw : (divHom [(1, i, 2)] lam mu hw :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
          (Gen.cod codEx) R) ⟶
        (PresentedBicategory.mk mu)) ⟶ divHom [(1, i, 2)] lam mu hw) ≫ KacMoody.divIdem [(1, i, 2)]
            lam mu hw =
      KacMoody.divIdem [(1, i, 2)] lam mu hw := by
  rw [divIdem_up_two]
  exact nilHecke_idem _ _ _ (dot_fst_comp_cross hR i lam mu hw)
    (cross_comp_cross hR i hQ lam mu hw)

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- The square of `E_i` is two copies of its second divided power. When `Q i i = 0`, in every
2-category whose relations contain the common ones, `E_i E_i 1_λ` is the direct sum of two
copies of the image of the idempotent `e_{+i, 2}`, in the idempotent completion of the category
of formal direct sums of 1-morphisms: the case `m = 2` of the decomposition of `E_i^m 1_λ` into
`m!` copies of `E_i^{(m)} 1_λ`, without the grading. -/
theorem divIdem_up_two_biprod {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (hQ : Q i i = 0) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    ∃ he : (KacMoody.divIdem [(1, i, 2)] lam mu hw : (divHom [(1, i, 2)] lam mu hw :
          (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
            (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶
            divHom [(1, i, 2)] lam mu hw) ≫ KacMoody.divIdem [(1, i, 2)] lam mu hw =
        KacMoody.divIdem [(1, i, 2)] lam mu hw,
      Nonempty (karOfIdem (divHom [(1, i, 2)] lam mu hw) (𝟙 _) (Category.id_comp _) ≅
        karOfIdem (divHom [(1, i, 2)] lam mu hw) (KacMoody.divIdem [(1, i, 2)] lam mu hw) he ⊞
          karOfIdem (divHom [(1, i, 2)] lam mu hw) (KacMoody.divIdem [(1, i, 2)] lam mu hw)
            he) := by
  have he := divIdem_up_two_idem (regEx := regEx) (domEx := domEx) (codEx := codEx) hR i hQ lam
    mu hw
  refine ⟨he, ?_⟩
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
    (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    divHom [(1, i, 2)] lam mu hw with hf
  set t : f ⟶ f := cell f f (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) with ht
  set x : f ⟶ f := cell f f (gen k α lam [] (Gen.dot i) [(1, i)]) (dot_fst_mem_cells i lam)
    with hx
  set y : f ⟶ f := cell f f (gen k α lam [(1, i)] (Gen.dot i) []) (dot_snd_mem_cells i lam)
    with hy
  have h1 : x ≫ t = t ≫ y + 𝟙 f := dot_fst_comp_cross hR i lam mu hw
  have h2 : y ≫ t = t ≫ x - 𝟙 f := dot_snd_comp_cross hR i lam mu hw
  have h3 : t ≫ t = 0 := cross_comp_cross hR i hQ lam mu hw
  have hd : KacMoody.divIdem [(1, i, 2)] lam mu hw = t ≫ x := divIdem_up_two i lam mu hw
  obtain ⟨hb1, hb2⟩ := nilHecke_factor t x y h1 h2 h3
  have he₁ : (t ≫ x) ≫ t ≫ x = t ≫ x := nilHecke_idem t x y h1 h3
  have he₂ : (𝟙 f - t ≫ x) ≫ (𝟙 f - t ≫ x) = 𝟙 f - t ≫ x := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.id_comp, Category.comp_id, he₁]
    abel
  have h12 : (t ≫ x) ≫ (𝟙 f - t ≫ x) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, he₁, sub_self]
  have h21 : (𝟙 f - t ≫ x) ≫ t ≫ x = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, he₁, sub_self]
  have hsum : t ≫ x + (𝟙 f - t ≫ x) = 𝟙 f := by abel
  have key : Nonempty (karOfIdem f (𝟙 f) (Category.id_comp _) ≅
      karOfIdem f (t ≫ x) he₁ ⊞ karOfIdem f (t ≫ x) he₁) :=
    ⟨karOfIdemAddIso f (Category.id_comp _) he₁ he₂ h12 h21 hsum ≪≫
      Limits.biprod.mapIso (Iso.refl _) (karOfIdemIso he₂ he₁ (-(y ≫ t ≫ x)) t hb2 hb1)⟩
  revert he
  rw [hd]
  exact fun _ => key

/-- The diagram of the idempotent of a product of divided powers is empty when the sequence has
no divided powers. -/
theorem divPowSeq_eq_one (lam : X) (w : List (ℤˣ × I × ℕ)) (hw : ∀ s ∈ w, s.2.2 ≤ 1)
    (u : List (Letter I)) :
    divPowSeq k α lam w u = (1 : PreCell k (Letter I) (Gen I X Ex)) := by
  induction w generalizing u with
  | nil => rfl
  | cons s w ih =>
    have hs : s.2.2 = 0 ∨ s.2.2 = 1 := by
      have := hw s (by simp)
      omega
    rw [divPowSeq, ih (fun t ht => hw t (by simp [ht])), mul_one]
    rcases Int.units_eq_one_or s.1 with h1 | h1 <;> rcases hs with hs | hs <;>
      simp [divPowBlock, longCross, stairDots, mateLongCross, mateStairDots, h1, hs,
        List.range_succ]

/-- The idempotent of a product of divided powers is the identity for a signed sequence
without divided powers (all exponents at most `1`), in every 2-category presented with these
generators. -/
theorem divPowIdem_eq_id (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divPowIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ divHom w lam
          mu hw) = 𝟙 _ :=
  cell_congr (divPowSeq_eq_one lam w hw1 [])

/-- The diagram of the idempotent `b_2` of the second divided power of `E_i`: a dot on the
first strand followed by the crossing of the two strands. -/
theorem divPowSeq_up_two (lam : X) (i : I) :
    divPowSeq k α lam [(1, i, 2)] [] =
      (gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [] :
        PreCell k (Letter I) (Gen I X Ex)) := by
  simp [divPowSeq, divPowBlock, longCross, stairDots, strandCross, strandDot, plainWord,
    List.range_succ]

/-- The idempotent `b_2` of the second divided power of `E_i` is a dot on the first strand
followed by the crossing of the two strands, in every 2-category presented with these
generators. -/
theorem divPowIdem_up_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    (divPowIdem [(1, i, 2)] lam mu hw : (divHom [(1, i, 2)] lam mu hw :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
          (Gen.cod codEx) R) ⟶
        (PresentedBicategory.mk mu)) ⟶ divHom [(1, i, 2)] lam mu hw) =
      cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
          (gen k α lam [] (Gen.dot i) [(1, i)]) (dot_fst_mem_cells i lam) ≫
        cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
          (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) := by
  exact cell_congr (divPowSeq_up_two lam i)

/-- The crossing kills the idempotent `b_2` from behind: the dot on the first strand, the
crossing and the crossing again compose to zero when `Q i i = 0`, in every 2-category whose
relations contain the common ones. -/
theorem divPowIdem_up_two_comp_cross {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (hQ : Q i i = 0) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    (divPowIdem [(1, i, 2)] lam mu hw : (divHom [(1, i, 2)] lam mu hw :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
          (Gen.cod codEx) R) ⟶
        (PresentedBicategory.mk mu)) ⟶ divHom [(1, i, 2)] lam mu hw) ≫
      cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) = 0 := by
  rw [divPowIdem_up_two, Category.assoc, cross_comp_cross hR i hQ lam mu hw, Limits.comp_zero]

/-- The idempotent `b_2` absorbs the crossing that stands before it: the crossing, the dot on
the first strand and the crossing again compose to the crossing when `Q i i = 0`, in every
2-category whose relations contain the common ones. -/
theorem cross_comp_divPowIdem_up_two {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (hQ : Q i i = 0) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    (cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) :
      (divHom [(1, i, 2)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ divHom [(1, i, 2)] lam mu
            hw) ≫ divPowIdem [(1, i, 2)] lam mu hw =
      cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
        (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) := by
  rw [divPowIdem_up_two, dot_fst_comp_cross hR i lam mu hw, Preadditive.comp_add,
    ← Category.assoc, cross_comp_cross hR i hQ lam mu hw, Limits.zero_comp, zero_add,
    Category.comp_id]

/-- A dot on the second of two downward strands followed by the crossing of the two strands is
a span of diagrams from the plain sequence of `(-, i, 2)` to itself. -/
theorem dot_snd_mul_cross_down_mem_cells (i : I) (lam : X) :
    strandDot k α lam (-1) i [(-1, i)] [] * strandCross k α lam (-1) i [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(-1, i, 2)]) (plainWord [(-1, i, 2)]) := by
  have h1 := strandCross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (-1) i [] []
  have h2 := strandDot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (-1) i [(-1, i)] []
  have h3 := mul_mem_cells h2 h1
  simpa [plainWord] using h3

/-- The diagram of the idempotent of the second divided power of `F_i`: a dot on the second
downward strand followed by the crossing of the two downward strands, with no sign. -/
theorem divPowSeq_down_two (lam : X) (i : I) :
    (divPowSeq k α lam [(-1, i, 2)] [] : PreCell k (Letter I) (Gen I X Ex)) =
      strandDot k α lam (-1) i [(-1, i)] [] * strandCross k α lam (-1) i [] [] := by
  simp [divPowSeq, divPowBlock, mateLongCross, mateStairDots, plainWord, List.range_succ]

/-- The idempotent of the second divided power of `F_i` is a dot on the second downward strand
followed by the crossing of the two downward strands, with no sign, in every 2-category
presented with these generators. -/
theorem divPowIdem_down_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = mu) :
    (divPowIdem [(-1, i, 2)] lam mu hw : (divHom [(-1, i, 2)] lam mu hw :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
          (Gen.cod codEx) R) ⟶
        (PresentedBicategory.mk mu)) ⟶ divHom [(-1, i, 2)] lam mu hw) =
      cell (divHom [(-1, i, 2)] lam mu hw) (divHom [(-1, i, 2)] lam mu hw)
        (strandDot k α lam (-1) i [(-1, i)] [] * strandCross k α lam (-1) i [] [])
        (dot_snd_mul_cross_down_mem_cells i lam) :=
  cell_congr (divPowSeq_down_two lam i)

end Idempotents

section PlainWord

omit [AddCommGroup X] in
/-- A letter with the divided power `a` gives `a` equal letters. -/
theorem plainWord_singleton (ε : ℤˣ) (i : I) (a : ℕ) :
    plainWord [(ε, i, a)] = List.replicate a (ε, i) := by
  simp [plainWord]

omit [AddCommGroup X] in
/-- The plain signed sequence of a concatenation is the concatenation. -/
theorem plainWord_append (w w' : List (ℤˣ × I × ℕ)) :
    plainWord (w ++ w') = plainWord w ++ plainWord w' := by
  simp [plainWord]

omit [AddCommGroup X] in
/-- A signed sequence, read with all divided powers equal to one, is its own plain sequence. -/
theorem plainWord_map_one (v : List (Letter I)) :
    plainWord (v.map fun l => (l.1, l.2, 1)) = v := by
  induction v with
  | nil => rfl
  | cons l v ih =>
    have h : plainWord ((l.1, l.2, 1) :: v.map fun l => (l.1, l.2, 1)) =
        l :: plainWord (v.map fun l => (l.1, l.2, 1)) := by
      simp [plainWord]
    rw [List.map_cons, h, ih]

/-- `E_1^(2) E_2` has the plain signed sequence `E_1 E_1 E_2`, which is not that of
`E_1 E_2 E_1`. -/
theorem plainWord_example :
    plainWord [((1 : ℤˣ), (1 : ℕ), 2), (1, 2, 1)] = [(1, 1), (1, 1), (1, 2)] ∧
      plainWord [((1 : ℤˣ), (1 : ℕ), 2), (1, 2, 1)] ≠
        plainWord [((1 : ℤˣ), (1 : ℕ), 1), (1, 2, 1), (1, 1, 1)] := by
  constructor
  · simp [plainWord]
  · simp [plainWord]

end PlainWord

section Diagrams

variable (k : Type w) [CommRing k] (α : I → X) (Ex : Type w')

/-- The diagram of `e_{+i, 2}`: the crossing of the two upward strands followed by a dot on the
left strand. -/
theorem blockIdem_one_two_eq (lam : X) (i : I) (u v : List (Letter I)) :
    (blockIdem k α lam 1 i 2 u v : PreCell k (Letter I) (Gen I X Ex)) =
      strandCross k α lam 1 i u v * strandDot k α lam 1 i u ((1, i) :: v) := by
  simp [blockIdem, longCross, stairDots, List.range_succ]

/-- The diagram of `e_{-i, 2}`: minus the crossing of the two downward strands followed by a dot
on the left downward strand. -/
theorem blockIdem_neg_one_two_eq (lam : X) (i : I) (u v : List (Letter I)) :
    (blockIdem k α lam (-1) i 2 u v : PreCell k (Letter I) (Gen I X Ex)) =
      -(strandCross k α lam (-1) i u v * strandDot k α lam (-1) i u ((-1, i) :: v)) := by
  simp [blockIdem, longCross, stairDots, List.range_succ]

/-- The diagram of `e_{-i, 3}` carries the sign `-1`: the crossings `T₀ T₁ T₀` of neighbouring
downward strands, followed by two dots on the first strand and one on the second. -/
theorem blockIdem_neg_one_three_eq (lam : X) (i : I) (u v : List (Letter I)) :
    (blockIdem k α lam (-1) i 3 u v : PreCell k (Letter I) (Gen I X Ex)) =
      -(strandCross k α lam (-1) i u ((-1, i) :: v) *
          strandCross k α lam (-1) i (u ++ [(-1, i)]) v *
          strandCross k α lam (-1) i u ((-1, i) :: v) *
          (strandDot k α lam (-1) i u ((-1, i) :: (-1, i) :: v) ^ 2 *
            strandDot k α lam (-1) i (u ++ [(-1, i)]) ((-1, i) :: v))) := by
  have h3 : ((-1 : k) ^ 3) = -1 := by norm_num
  simp [blockIdem, longCross, stairDots, List.range_succ, Nat.choose, mul_assoc, h3]

end Diagrams

section Generators

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- For the empty sequence, `e_w` is the identity of the identity 1-morphism. -/
theorem divIdem_nil (lam : X) (hw : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    (KacMoody.divIdem [] lam lam hw : (divHom [] lam lam hw : (PresentedBicategory.mk lam :
        PresentedBicategory k
      (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk lam) ⟶ _)
          = 𝟙 _ :=
  rfl

/-- The 2-morphism `e_{+i, 2}` on `E_i E_i 1_λ` is the generating crossing followed by the
generating dot on the strand `E_i 1_{λ + α_i}`, the one written on the left, in any 2-category
presented with the generators. -/
theorem divIdem_up_two_eq_cross_comp_dot (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), i, 2)] = lam + α i + α i) :
    (KacMoody.divIdem [(1, i, 2)] lam (lam + α i + α i) hw :
      (divHom [(1, i, 2)] lam (lam + α i + α i) hw : (PresentedBicategory.mk lam :
          PresentedBicategory k (act α)
        (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk (lam + α i + α
            i)) ⟶ _) =
      (Presented.cross i i lam : (Presented.E i lam ≫ Presented.E i (lam + α i) :
        (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
            (Gen.cod codEx) R) ⟶
        (PresentedBicategory.mk (lam + α i + α i))) ⟶ Presented.E i lam ≫ Presented.E i (lam + α i))
            ≫
        (Presented.E i lam ◁ Presented.dot i (lam + α i)) :=
  divIdem_two_eq i lam hw

end Generators

section Generated

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- Two sequences give the same 1-morphism of `U` exactly when their plain signed sequences
agree. -/
theorem U_word_eq_word_iff (w w' : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) :
    U.word k α h Q c w lam mu hw = U.word k α h Q c w' lam mu hw' ↔ plainWord w = plainWord w' :=
  ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩

/-- Two sequences give the same 1-morphism of `A` exactly when their plain signed sequences
agree. -/
theorem A_word_eq_word_iff (w w' : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) :
    A.word k α h Q w lam mu hw = A.word k α h Q w' lam mu hw' ↔ plainWord w = plainWord w' :=
  ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩

/-- In `U`, the 2-morphism `e_{+i, 2}` on `E_i E_i 1_λ` is the crossing followed by a dot on the
strand `E_i 1_{λ + α_i}`. -/
theorem U_divIdem_up_two_eq_cross_comp_dot (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), i, 2)] = lam + α i + α i) :
    U.divIdem k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw =
      (U.cross k α h Q c i i lam : U.E k α h Q c i lam (lam + α i) rfl ≫ U.E k α h Q c i (lam + α i)
          (lam + α i + α i) rfl ⟶
        U.E k α h Q c i lam (lam + α i) rfl ≫ U.E k α h Q c i (lam + α i) (lam + α i + α i) rfl) ≫
        (U.E k α h Q c i lam (lam + α i) rfl ◁ U.dot k α h Q c i (lam + α i)) :=
  divIdem_two_eq i lam hw

/-- In `A`, the idempotent of the second divided power of `E_i` on `E_i E_i 1_λ` is `b_2`: the
dot on the strand `E_i 1_{λ + α_i}`, the one written on the left, followed by the crossing
`τ_ii`. -/
theorem A_divIdem_up_two_eq_dot_comp_cross (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), i, 2)] = lam + α i + α i) :
    A.divIdem k α h Q [(1, i, 2)] lam (lam + α i + α i) hw =
      (A.E k α h Q i lam (lam + α i) rfl ◁ A.dot k α h Q i (lam + α i) :
        A.E k α h Q i lam (lam + α i) rfl ≫ A.E k α h Q i (lam + α i) (lam + α i + α i) rfl ⟶
          A.E k α h Q i lam (lam + α i) rfl ≫ A.E k α h Q i (lam + α i) (lam + α i + α i) rfl) ≫
        A.cross k α h Q i i lam :=
  divPowIdem_two_eq i lam hw

end Generated

section InU

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- Without divided powers (all exponents at most `1`) the idempotent `e_w` of `U` is the
identity, and so is its general form in every 2-category presented with these generators. -/
theorem U_divIdem_eq_id (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    U.divIdem k α h Q c w lam mu hw = 𝟙 (U.word k α h Q c w lam mu hw) ∧
      KacMoody.divIdem (k := k) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
        w lam mu hw = 𝟙 _ :=
  ⟨divIdem_eq_id w hw1 lam mu hw, divIdem_eq_id w hw1 lam mu hw⟩

/-- The idempotent `e_{+i, 2}` of the second divided power of `E_i` in `U` is the class of the
diagram with the crossing of the two strands followed by a dot on the first strand, and so is
its general form in every 2-category presented with these generators. -/
theorem U_divIdem_up_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    U.divIdem k α h Q c [(1, i, 2)] lam mu hw =
        (cell _ _ (gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.dot i) [(1, i)])
          (mul_mem_cells (cross_mem_cells i lam) (dot_fst_mem_cells i lam)) :
          U.word k α h Q c [(1, i, 2)] lam mu hw ⟶ U.word k α h Q c [(1, i, 2)] lam mu hw) ∧
      KacMoody.divIdem (k := k) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
          [(1, i, 2)] lam mu hw =
        cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
            (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) ≫
          cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
            (gen k α lam [] (Gen.dot i) [(1, i)]) (dot_fst_mem_cells i lam) :=
  ⟨cell_congr (seqIdem_up_two lam i), divIdem_up_two i lam mu hw⟩

/-- The idempotent `e_{-i, 2}` of the second divided power of `F_i` in `U` is the class of minus
the diagram with the crossing of the two downward strands followed by a dot on the first of
them, the sign being `(-1) ^ (2 (2 - 1) / 2)`, and so is its general form in every 2-category
presented with these generators. -/
theorem U_divIdem_down_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = mu) :
    U.divIdem k α h Q c [(-1, i, 2)] lam mu hw =
        (cell _ _ (-(strandCross k α lam (-1) i [] [] * strandDot k α lam (-1) i [] [(-1, i)]))
          (Submodule.neg_mem _ (down_two_mem_cells i lam)) :
          U.word k α h Q c [(-1, i, 2)] lam mu hw ⟶ U.word k α h Q c [(-1, i, 2)] lam mu hw) ∧
      KacMoody.divIdem (k := k) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
          [(-1, i, 2)] lam mu hw =
        -cell (divHom [(-1, i, 2)] lam mu hw) (divHom [(-1, i, 2)] lam mu hw)
          (strandCross k α lam (-1) i [] [] * strandDot k α lam (-1) i [] [(-1, i)])
          (down_two_mem_cells i lam) :=
  ⟨cell_congr (by
      simp [seqIdem, blockIdem, longCross, stairDots, plainWord, List.range_succ]),
    divIdem_down_two i lam mu hw⟩

end InU

section Idempotency

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

include hQ0 in
/-- In `U`, the 2-morphism `e_w` is an idempotent for every signed sequence with divided powers:
on a block of upward strands by the nil Hecke relations, and on a block of downward strands
because turning the strands around reverses the order of composition and of the strands, which
changes the sign of the crossings. -/
theorem U_divIdem_comp_self (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    U.divIdem k α h Q c w lam mu hw ≫ U.divIdem k α h Q c w lam mu hw =
      U.divIdem k α h Q c w lam mu hw :=
  divIdem_comp_self Q (fun _ _ _ => Set.subset_union_left) hQ0 w lam mu hw

/-- In `U`, the 2-morphism `e_w` has degree zero for every signed sequence with divided
powers. -/
theorem U_divIdem_mem_deg (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    U.divIdem k α h Q c w lam mu hw ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg (U.word k α h Q c w lam mu hw)
        (U.word k α h Q c w lam mu hw) 0 :=
  divIdem_mem_grading_deg C (leftDeg C h) hα _ w lam mu hw

include hQ0 in
/-- In `A`, the 2-morphism of a product of divided powers is an idempotent for every signed
sequence with divided powers, when the diagonal of `Q` is zero: on a block of upward strands by
the nil Hecke relations, on a block of downward strands by their mates. -/
theorem A_divIdem_comp_self (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    A.divIdem k α h Q w lam mu hw ≫ A.divIdem k α h Q w lam mu hw =
      A.divIdem k α h Q w lam mu hw :=
  divPowIdem_comp_self Q (fun _ _ _ => Set.subset_union_left) hQ0 w lam mu hw

/-- In `A` with its grading, the 2-morphism of a product of divided powers has degree zero for
every signed sequence with divided powers: the dots of a staircase and the crossings of a block
have opposite degrees. -/
theorem A_divIdem_mem_deg (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    A.divIdem k α h Q w lam mu hw ∈
      (A.grading k α h Q C hα hQ0 hQ).deg (A.word k α h Q w lam mu hw)
        (A.word k α h Q w lam mu hw) 0 :=
  divPowIdem_mem_grading_deg C (invDeg C h) hα _ w lam mu hw

end Idempotency

section Horizontal

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The diagram of the idempotent of a concatenation: the diagram of the first sequence, with
the plain word of the second sequence written after it, times the diagram of the second
sequence standing after the plain word of the first. -/
theorem seqIdem_append (lam : X) (w w' : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    (seqIdem k α lam (w ++ w') u : PreCell k (Letter I) (Gen I X Ex)) =
      whisk k [] (plainWord w') (seqIdem k α (wordAct (act α) (plainWord w') lam) w u) *
        seqIdem k α lam w' (u ++ plainWord w) := by
  induction w generalizing u with
  | nil => simp [seqIdem, plainWord]
  | cons s w ih =>
    have hpw : plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    rw [List.cons_append, seqIdem, seqIdem, ih, map_mul,
      whisk_blockIdem (lam := lam) s.1 s.2.1 s.2.2 [] (plainWord w') u (plainWord w) rfl,
      plainWord_append, hpw, List.nil_append, List.append_assoc, mul_assoc]

/-- The 1-morphism of a concatenation is the composite, in every 2-category presented with
these generators: the sequence on the right acts first. -/
theorem divHom_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    (divHom (w ++ w') lam nu hww' : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk nu) =
      divHom w' lam mu hw' ≫ divHom w mu nu hw := by
  apply Subtype.ext
  change plainWord (w ++ w') = plainWord w ++ plainWord w'
  simp [plainWord]

/-- The 2-morphism `e_w` of a concatenation is the horizontal product of the 2-morphisms of the
two sequences, in every 2-category presented with these generators. -/
theorem divIdem_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    (KacMoody.divIdem (w ++ w') lam nu hww' : (divHom (w ++ w') lam nu hww' :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
        (Gen.cod codEx) R) ⟶ PresentedBicategory.mk nu) ⟶ divHom (w ++ w') lam nu hww') =
      eqToHom (divHom_append w w' lam mu nu hw' hw hww') ≫
        (KacMoody.divIdem w' lam mu hw' ▷ divHom w mu nu hw ≫
          divHom w' lam mu hw' ◁ KacMoody.divIdem w mu nu hw) ≫
        eqToHom (divHom_append w w' lam mu nu hw' hw hww').symm := by
  rw [← whisker_exchange]
  unfold KacMoody.divIdem
  rw [whiskerLeft_cell, cell_whiskerRight, eqToHom_eq_cell, eqToHom_eq_cell]
  erw [cell_comp_cell]
  refine cell_congr ?_
  have hmu : wordAct (act α) (plainWord w') lam = mu := (wordAct_plainWord α w' lam).trans hw'
  subst hmu
  change seqIdem k α lam (w ++ w') [] =
    1 * (whisk k [] (plainWord w') (seqIdem k α (wordAct (act α) (plainWord w') lam) w []) *
      whisk k (plainWord w) [] (seqIdem k α lam w' []) * 1)
  rw [seqIdem_append, one_mul, mul_one, whisk_seqIdem, List.nil_append, List.append_nil]

/-- The diagram of the idempotent of a product of divided powers of a concatenation: the
diagram of the first sequence, with the plain word of the second sequence written after it,
times the diagram of the second sequence standing after the plain word of the first. -/
theorem divPowSeq_append (lam : X) (w w' : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    (divPowSeq k α lam (w ++ w') u : PreCell k (Letter I) (Gen I X Ex)) =
      whisk k [] (plainWord w') (divPowSeq k α (wordAct (act α) (plainWord w') lam) w u) *
        divPowSeq k α lam w' (u ++ plainWord w) := by
  induction w generalizing u with
  | nil => simp [divPowSeq, plainWord]
  | cons s w ih =>
    have hpw : plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    rw [List.cons_append, divPowSeq, divPowSeq, ih, map_mul,
      whisk_divPowBlock (lam := lam) s.1 s.2.1 s.2.2 [] (plainWord w') u (plainWord w) rfl,
      plainWord_append, hpw, List.nil_append, List.append_assoc, mul_assoc]

/-- The idempotent of a product of divided powers of a concatenation is the horizontal product
of the idempotents of the two sequences, in every 2-category presented with these
generators. -/
theorem divPowIdem_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    (divPowIdem (w ++ w') lam nu hww' : (divHom (w ++ w') lam nu hww' :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
        (Gen.cod codEx) R) ⟶ PresentedBicategory.mk nu) ⟶ divHom (w ++ w') lam nu hww') =
      eqToHom (divHom_append w w' lam mu nu hw' hw hww') ≫
        (divPowIdem w' lam mu hw' ▷ divHom w mu nu hw ≫
          divHom w' lam mu hw' ◁ divPowIdem w mu nu hw) ≫
        eqToHom (divHom_append w w' lam mu nu hw' hw hww').symm := by
  rw [← whisker_exchange]
  unfold divPowIdem
  rw [whiskerLeft_cell, cell_whiskerRight, eqToHom_eq_cell, eqToHom_eq_cell]
  erw [cell_comp_cell]
  refine cell_congr ?_
  have hmu : wordAct (act α) (plainWord w') lam = mu := (wordAct_plainWord α w' lam).trans hw'
  subst hmu
  change divPowSeq k α lam (w ++ w') [] =
    1 * (whisk k [] (plainWord w') (divPowSeq k α (wordAct (act α) (plainWord w') lam) w []) *
      whisk k (plainWord w) [] (divPowSeq k α lam w' []) * 1)
  rw [divPowSeq_append, one_mul, mul_one, whisk_divPowSeq, List.nil_append, List.append_nil]

/-- Two dots on the first strand and one dot on the second strand of `E_i E_i E_i 1_λ` followed
by the crossings of all three strands are a span of diagrams from the plain sequence of
`(+, i, 3)` to itself. -/
theorem stair_up_three_mem_cells (i : I) (lam : X) :
    gen k α lam [] (Gen.dot i) [(1, i), (1, i)] ^ 2 *
          gen k α lam [(1, i)] (Gen.dot i) [(1, i)] *
        (gen k α lam [] (Gen.cross i i) [(1, i)] * gen k α lam [(1, i)] (Gen.cross i i) [] *
          gen k α lam [] (Gen.cross i i) [(1, i)]) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(1, i, 3)]) (plainWord [(1, i, 3)]) := by
  have hp : plainWord [((1 : ℤˣ), i, 3)] = [(1, i), (1, i), (1, i)] := by simp [plainWord]
  have h0 := gen_cross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i i [(1, i)]
  have h1 := gen_cross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [(1, i)] i i []
  have x0 := gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i [(1, i), (1, i)]
  have x1 := gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [(1, i)] i [(1, i)]
  rw [hp]
  simp only [List.nil_append, List.append_nil, List.cons_append] at h0 h1 x0 x1
  exact mul_mem_cells (mul_mem_cells (pow_mem_cells x0 2) x1)
    (mul_mem_cells (mul_mem_cells h0 h1) h0)

/-- The crossings of all three strands of `E_i E_i E_i 1_λ` followed by two dots on the first
strand and one dot on the second are a span of diagrams from the plain sequence of `(+, i, 3)`
to itself. -/
theorem up_three_mem_cells (i : I) (lam : X) :
    gen k α lam [] (Gen.cross i i) [(1, i)] * gen k α lam [(1, i)] (Gen.cross i i) [] *
        gen k α lam [] (Gen.cross i i) [(1, i)] *
        (gen k α lam [] (Gen.dot i) [(1, i), (1, i)] ^ 2 *
          gen k α lam [(1, i)] (Gen.dot i) [(1, i)]) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(1, i, 3)]) (plainWord [(1, i, 3)]) := by
  have hp : plainWord [((1 : ℤˣ), i, 3)] = [(1, i), (1, i), (1, i)] := by simp [plainWord]
  have h0 := gen_cross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i i [(1, i)]
  have h1 := gen_cross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [(1, i)] i i []
  have x0 := gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i [(1, i), (1, i)]
  have x1 := gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [(1, i)] i [(1, i)]
  rw [hp]
  simp only [List.nil_append, List.append_nil, List.cons_append] at h0 h1 x0 x1
  exact mul_mem_cells (mul_mem_cells (mul_mem_cells h0 h1) h0)
    (mul_mem_cells (pow_mem_cells x0 2) x1)

/-- The crossings of all three strands of `E_i E_i E_i 1_λ` written with the other reduced word
of the longest permutation of three strands, the crossings of the strands `1, 2`, then `0, 1`,
then `1, 2`, followed by two dots on the first strand and one dot on the second, are a span of
diagrams from the plain sequence of `(+, i, 3)` to itself. -/
theorem up_three_other_word_mem_cells (i : I) (lam : X) :
    gen k α lam [(1, i)] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) [(1, i)] *
        gen k α lam [(1, i)] (Gen.cross i i) [] *
        (gen k α lam [] (Gen.dot i) [(1, i), (1, i)] ^ 2 *
          gen k α lam [(1, i)] (Gen.dot i) [(1, i)]) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(1, i, 3)]) (plainWord [(1, i, 3)]) := by
  have hp : plainWord [((1 : ℤˣ), i, 3)] = [(1, i), (1, i), (1, i)] := by simp [plainWord]
  have h0 := gen_cross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i i [(1, i)]
  have h1 := gen_cross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [(1, i)] i i []
  have x0 := gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i [(1, i), (1, i)]
  have x1 := gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [(1, i)] i [(1, i)]
  rw [hp]
  simp only [List.nil_append, List.append_nil, List.cons_append] at h0 h1 x0 x1
  exact mul_mem_cells (mul_mem_cells (mul_mem_cells h1 h0) h1)
    (mul_mem_cells (pow_mem_cells x0 2) x1)

end Horizontal

section HorizontalInU

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the idempotent of a concatenation is the horizontal product of the idempotents of
the two sequences, formula (3.56) of Khovanov and Lauda: `e_{w w'}` is `e_{w'}` on `E_{ŵ'} 1_λ`
next to `e_w` on `E_ŵ 1_μ`. The two outer 2-morphisms are identities of one and the same word,
written once as the word of `w ++ w'` and once as the composite of `U_word_append`. -/
theorem U_divIdem_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    U.divIdem k α h Q c (w ++ w') lam nu hww' =
      eqToHom (U_word_append k α h Q c w w' lam mu nu hw' hw hww') ≫
        (U.divIdem k α h Q c w' lam mu hw' ▷ U.word k α h Q c w mu nu hw ≫
          U.word k α h Q c w' lam mu hw' ◁ U.divIdem k α h Q c w mu nu hw) ≫
        eqToHom (U_word_append k α h Q c w w' lam mu nu hw' hw hww').symm :=
  divIdem_append w w' lam mu nu hw' hw hww'

/-- In `U`, the idempotent of `E_i^(2) E_j 1_λ` is `e_{+i, 2}` on the two strands `E_i E_i`
next to the identity of `E_j 1_λ`: the block of a divided power stands on its own strands. -/
theorem U_divIdem_up_two_E (i j : I) (lam mu : X)
    (hw : lam + α j + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2), (1, j, 1)] = mu) :
    U.divIdem k α h Q c [(1, i, 2), (1, j, 1)] lam mu hw' =
      U.E k α h Q c j lam (lam + α j) rfl ◁ U.divIdem k α h Q c [(1, i, 2)] (lam + α j) mu hw := by
  have h1 : wordAct (act α) (plainWord [((1 : ℤˣ), j, 1)]) lam = lam + α j := by
    simp [plainWord, wordAct, act]
  have h2 := seqIdem_append (k := k) (α := α) (Ex := LeftGen I X) lam [(1, i, 2)] [(1, j, 1)] []
  rw [h1, seqIdem_eq_one lam [(1, j, 1)] (by simp), mul_one] at h2
  exact cell_congr h2

/-- In `U`, the idempotent of `E_j E_i^(2) 1_λ` is the identity of `E_j` next to `e_{+i, 2}` on
the two strands `E_i E_i 1_λ`. -/
theorem U_divIdem_E_up_two (i j : I) (lam nu mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = nu) (hj : nu + α j = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, j, 1), (1, i, 2)] = mu) :
    U.divIdem k α h Q c [(1, j, 1), (1, i, 2)] lam mu hw' =
      U.divIdem k α h Q c [(1, i, 2)] lam nu hw ▷ U.E k α h Q c j nu mu hj := by
  have h2 : seqIdem k α lam [(1, j, 1), (1, i, 2)] [] =
      whisk k [(1, j)] [] (seqIdem k α lam [(1, i, 2)] [] :
        PreCell k (Letter I) (Gen I X (LeftGen I X))) := by
    rw [whisk_seqIdem]
    simp [seqIdem, blockIdem, longCross, stairDots, List.range_succ]
  exact cell_congr h2

/-- The idempotent `e_{+i, 3}` of the third divided power of `E_i` in `U`: the crossing of all
three strands, written as the crossings of the strands `0, 1`, then `1, 2`, then `0, 1` counted
from the left, followed by two dots on the strand `0` and one dot on the strand `1`. -/
theorem U_divIdem_up_three (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 3)] = mu) :
    U.divIdem k α h Q c [(1, i, 3)] lam mu hw =
      (cell _ _ (gen k α lam [] (Gen.cross i i) [(1, i)] *
          gen k α lam [(1, i)] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) [(1, i)] *
          (gen k α lam [] (Gen.dot i) [(1, i), (1, i)] ^ 2 *
            gen k α lam [(1, i)] (Gen.dot i) [(1, i)]))
        (up_three_mem_cells i lam) :
        U.word k α h Q c [(1, i, 3)] lam mu hw ⟶ U.word k α h Q c [(1, i, 3)] lam mu hw) := by
  refine cell_congr ?_
  simp [seqIdem, blockIdem, longCross, stairDots, strandCross, strandDot, plainWord,
    List.range_succ, mul_assoc]

/-- The idempotent `e_{+i, 3}` of `U` does not depend on the reduced word chosen for the
crossing of all the strands: when `Q i i = 0`, the braid relation of three strands of colour
`i` gives the same 2-morphism from the other reduced word of the longest permutation of three
strands, the crossings of the strands `1, 2`, then `0, 1`, then `1, 2`. -/
theorem U_divIdem_up_three_eq_other_word (i : I) (hQ : Q i i = 0) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 3)] = mu) :
    U.divIdem k α h Q c [(1, i, 3)] lam mu hw =
      (cell _ _ (gen k α lam [(1, i)] (Gen.cross i i) [] *
          gen k α lam [] (Gen.cross i i) [(1, i)] * gen k α lam [(1, i)] (Gen.cross i i) [] *
          (gen k α lam [] (Gen.dot i) [(1, i), (1, i)] ^ 2 *
            gen k α lam [(1, i)] (Gen.dot i) [(1, i)]))
        (up_three_other_word_mem_cells i lam) :
        U.word k α h Q c [(1, i, 3)] lam mu hw ⟶ U.word k α h Q c [(1, i, 3)] lam mu hw) := by
  rw [U_divIdem_up_three]
  refine cell_eq_cell_iff.2 ?_
  have hb := braid_mem_ideal (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) Q
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (fun _ _ _ => Set.subset_union_left) hQ lam [] []
  have x0 := gen_dot_mem_cells (k := k) (α := α) (regEx := leftReg (I := I) (X := X))
    (domEx := leftDom) (codEx := leftCod) lam [] i [(1, i), (1, i)]
  have x1 := gen_dot_mem_cells (k := k) (α := α) (regEx := leftReg (I := I) (X := X))
    (domEx := leftDom) (codEx := leftCod) lam [(1, i)] i [(1, i)]
  simp only [List.nil_append, List.append_nil, List.cons_append] at hb x0 x1
  have hm := mul_mem_ideal_of_mem_cells hb (mul_mem_cells (pow_mem_cells x0 2) x1)
  rw [sub_mul] at hm
  exact hm

end HorizontalInU

section Nonzero

/-- The idempotent `e_w` is not always the zero 2-morphism, which is an idempotent of degree
zero as well: in the 2-category `U` of `sl₂` (one index, weights `ℤ`, simple root `2`, simple
coroot the identity) over a nontrivial ring, the idempotent of the sequence `(+, 1)` on
`E 1_{-1}` is not zero. -/
theorem U_divIdem_ne_zero (k : Type w) [CommRing k] [Nontrivial k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) (c₀ : kˣ)
    (hw : (-1 : ℤ) + QuantumGroup.Udot.wtDiv (fun _ : Unit => (2 : ℤ)) [(1, (), 1)] = 1) :
    U.divIdem k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) Q (fun _ _ => c₀)
      [(1, (), 1)] (-1) 1 hw ≠ 0 := by
  intro h0
  have h1 := (U_divIdem_eq_id (k := k) (α := fun _ : Unit => (2 : ℤ)) (regEx := leftReg)
    (domEx := leftDom) (codEx := leftCod)
    (R := fun lam x y => coreRel k (fun _ : Unit => (2 : ℤ)) Q lam x y ∪
      extendedRel k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => c₀) lam x
        y)
    (fun _ => AddMonoidHom.id ℤ) Q (fun _ _ => c₀)
    [(1, (), 1)] (by simp) (-1) 1 hw).1
  have h2 := RankOne.characterU_id_E Q c₀ (0 : k)
  rw [h0] at h1
  have h3 : 𝟙 (U.E k RankOne.root RankOne.coroot Q (fun _ _ => c₀) () (-1)
      (-1 + RankOne.root ()) rfl) = 0 := h1.symm
  rw [h3, map_zero] at h2
  exact zero_ne_one h2

end Nonzero

section InA

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- Without divided powers (all exponents at most `1`) the idempotent of `A` is the identity:
`E_i^{(1)} = E_i`, `F_i^{(1)} = F_i` and `E_i^{(0)}` is the identity. -/
theorem A_divIdem_eq_id (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    A.divIdem k α h Q w lam mu hw = 𝟙 (A.word k α h Q w lam mu hw) :=
  divPowIdem_eq_id w hw1 lam mu hw

/-- The idempotent of the second divided power of `E_i` in `A` is the class of the diagram of
`b_2`, a dot on the first strand followed by the crossing of the two strands. -/
theorem A_divIdem_up_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    A.divIdem k α h Q [(1, i, 2)] lam mu hw =
      (cell _ _ (gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [])
        (mul_mem_cells (dot_fst_mem_cells i lam) (cross_mem_cells i lam)) :
        A.word k α h Q [(1, i, 2)] lam mu hw ⟶ A.word k α h Q [(1, i, 2)] lam mu hw) :=
  cell_congr (divPowSeq_up_two lam i)

/-- The order of the two factors of `b_2` in `A`, when `Q i i = 0`: the crossing `τ_ii` kills
the idempotent of the second divided power of `E_i` from behind and is absorbed by it in front.
For the product in the other order, the crossing followed by the dot, it is the other way
round. -/
theorem A_divIdem_up_two_comp_cross (i : I) (hQ : Q i i = 0) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), i, 2)] = lam + α i + α i) :
    A.divIdem k α h Q [(1, i, 2)] lam (lam + α i + α i) hw ≫
          (A.cross k α h Q i i lam :
            A.E k α h Q i lam (lam + α i) rfl ≫ A.E k α h Q i (lam + α i) (lam + α i + α i) rfl ⟶
              A.E k α h Q i lam (lam + α i) rfl ≫
                A.E k α h Q i (lam + α i) (lam + α i + α i) rfl) = 0 ∧
      (A.cross k α h Q i i lam :
            A.E k α h Q i lam (lam + α i) rfl ≫ A.E k α h Q i (lam + α i) (lam + α i + α i) rfl ⟶
              A.E k α h Q i lam (lam + α i) rfl ≫
                A.E k α h Q i (lam + α i) (lam + α i + α i) rfl) ≫
          A.divIdem k α h Q [(1, i, 2)] lam (lam + α i + α i) hw =
        A.cross k α h Q i i lam := by
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have hc : (A.cross k α h Q i i lam :
      A.E k α h Q i lam (lam + α i) rfl ≫ A.E k α h Q i (lam + α i) (lam + α i + α i) rfl ⟶
        A.E k α h Q i lam (lam + α i) rfl ≫ A.E k α h Q i (lam + α i) (lam + α i + α i) rfl) =
      cell (divHom [(1, i, 2)] lam (lam + α i + α i) hw)
        (divHom [(1, i, 2)] lam (lam + α i + α i) hw)
        (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) := by
    unfold A.cross
    exact dif_pos _
  rw [hc]
  exact ⟨divPowIdem_up_two_comp_cross hR i hQ lam _ hw,
    cross_comp_divPowIdem_up_two hR i hQ lam _ hw⟩

/-- The idempotent of the second divided power of `F_i` in `A` is a dot on the second downward
strand followed by the crossing of the two downward strands, with no sign: the mate of the
crossing followed by a dot on the first upward strand. -/
theorem A_divIdem_down_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = mu) :
    A.divIdem k α h Q [(-1, i, 2)] lam mu hw =
      (cell _ _ (strandDot k α lam (-1) i [(-1, i)] [] * strandCross k α lam (-1) i [] [])
        (dot_snd_mul_cross_down_mem_cells i lam) :
        A.word k α h Q [(-1, i, 2)] lam mu hw ⟶ A.word k α h Q [(-1, i, 2)] lam mu hw) :=
  divPowIdem_down_two i lam mu hw

/-- The idempotent of the second divided power of `E_i` in `A` and the diagram it is the class
of: the dot on the first strand comes before the crossing. -/
theorem A_divIdem_up_two_diagram {Ex : Type w'} (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    A.divIdem k α h Q [(1, i, 2)] lam mu hw =
        (cell _ _ (gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [])
          (mul_mem_cells (dot_fst_mem_cells i lam) (cross_mem_cells i lam)) :
          A.word k α h Q [(1, i, 2)] lam mu hw ⟶ A.word k α h Q [(1, i, 2)] lam mu hw) ∧
      (divPowSeq k α lam [(1, i, 2)] [] : PreCell k (Letter I) (Gen I X Ex)) =
        gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [] :=
  ⟨A_divIdem_up_two k α h Q i lam mu hw, divPowSeq_up_two lam i⟩

/-- The idempotent of the second divided power of `F_i` in `A` and the diagram it is the class
of: the dot on the second downward strand comes before the crossing of the two strands. -/
theorem A_divIdem_down_two_diagram {Ex : Type w'} (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = mu) :
    A.divIdem k α h Q [(-1, i, 2)] lam mu hw =
        (cell _ _ (strandDot k α lam (-1) i [(-1, i)] [] * strandCross k α lam (-1) i [] [])
          (dot_snd_mul_cross_down_mem_cells i lam) :
          A.word k α h Q [(-1, i, 2)] lam mu hw ⟶ A.word k α h Q [(-1, i, 2)] lam mu hw) ∧
      (divPowSeq k α lam [(-1, i, 2)] [] : PreCell k (Letter I) (Gen I X Ex)) =
        strandDot k α lam (-1) i [(-1, i)] [] * strandCross k α lam (-1) i [] [] :=
  ⟨A_divIdem_down_two k α h Q i lam mu hw, divPowSeq_down_two lam i⟩

/-- In `A`, the idempotent of a concatenation is the horizontal product of the idempotents of
the two sequences: the idempotent of `w'` on its strands next to the idempotent of `w` on its
strands, so that each divided power of a product is cut out on its own block. The two outer
2-morphisms are identities of one and the same word, written once as the word of `w ++ w'` and
once as the composite of `A_word_append`. -/
theorem A_divIdem_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    A.divIdem k α h Q (w ++ w') lam nu hww' =
      eqToHom (A_word_append k α h Q w w' lam mu nu hw' hw hww') ≫
        (A.divIdem k α h Q w' lam mu hw' ▷ A.word k α h Q w mu nu hw ≫
          A.word k α h Q w' lam mu hw' ◁ A.divIdem k α h Q w mu nu hw) ≫
        eqToHom (A_word_append k α h Q w w' lam mu nu hw' hw hww').symm :=
  divPowIdem_append w w' lam mu nu hw' hw hww'

/-- The idempotent of the third divided power of `E_i` in `A` is `b_3`: two dots on the strand
`0` and one dot on the strand `1`, counted from the left, followed by the crossing of all three
strands, written as the crossings of the strands `0, 1`, then `1, 2`, then `0, 1`. -/
theorem A_divIdem_up_three (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 3)] = mu) :
    A.divIdem k α h Q [(1, i, 3)] lam mu hw =
      (cell _ _ (gen k α lam [] (Gen.dot i) [(1, i), (1, i)] ^ 2 *
            gen k α lam [(1, i)] (Gen.dot i) [(1, i)] *
          (gen k α lam [] (Gen.cross i i) [(1, i)] *
            gen k α lam [(1, i)] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) [(1, i)]))
        (stair_up_three_mem_cells i lam) :
        A.word k α h Q [(1, i, 3)] lam mu hw ⟶ A.word k α h Q [(1, i, 3)] lam mu hw) := by
  refine cell_congr ?_
  simp [divPowSeq, divPowBlock, longCross, stairDots, strandCross, strandDot, plainWord,
    List.range_succ, mul_assoc]

/-- The idempotent of `A` on one block of upward strands is `b_n`. For the letter `(+, i, n)`
it is the staircase of dots `S` followed by the crossing `L` of all the strands, and when
`Q i i = 0` the crossing absorbs it, `L ≫ b_n = L`, which singles out this order of the two
factors: the product in the other order is absorbed by the crossing standing after it. -/
theorem A_divIdem_single_up (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    let f := A.word k α h Q [(1, i, n)] lam mu hw
    let L : f ⟶ f := cell f f (longCross k α lam 1 i n [] [])
      (longCross_mem_cells_single 1 i n lam)
    let S : f ⟶ f := cell f f (stairDots k α lam 1 i n [] [])
      (stairDots_mem_cells_single 1 i n lam)
    A.divIdem k α h Q [(1, i, n)] lam mu hw = S ≫ L ∧
      (Q i i = 0 → L ≫ A.divIdem k α h Q [(1, i, n)] lam mu hw = L ∧ (L ≫ S) ≫ L = L) := by
  intro f L S
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have hid : A.divIdem k α h Q [(1, i, n)] lam mu hw = S ≫ L :=
    cell_congr (by simp [divPowSeq, divPowBlock, plainWord])
  refine ⟨hid, fun hQ0 => ?_⟩
  have hLSL : L ≫ S ≫ L = (if (1 : ℤˣ) = 1 then (1 : k) else (-1) ^ n.choose 2) • L :=
    long_comp_stair_comp_long Q hR 1 i hQ0 n lam mu hw
  rw [if_pos rfl, one_smul] at hLSL
  exact ⟨by rw [hid, hLSL], by rw [Category.assoc, hLSL]⟩

/-- The idempotent of `A` on one block of upward strands is the idempotent `b_n` of Rouquier's
category `B`. When the diagonal of `Q` is zero and `Q_ts(u, v) = Q_st(v, u)`, the arrows of `B`
are drawn on upward strands in `A`, and the 2-morphism of `A` drawn for `b_n`
(`KacMoody.B.divIdem`) is the idempotent of the letter `(+, s, n)`, whose 1-morphism is the one
drawn for `E_s^n`. -/
theorem A_divIdem_single_up_eq_up (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (s : I) (n : ℕ) (lam mu : X)
    (hf : wordAct (act α) (upWord (B.power k Q s n).1) lam = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, n)] = mu) :
    ∃ hF : B.upHom (regEx := invReg h) (domEx := invDom h) (codEx := invCod h)
          (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
          (B.power k Q s n) lam mu hf = A.word k α h Q [(1, s, n)] lam mu hw,
      B.up hQ0 hQs (fun _ _ _ => Set.subset_union_left) lam mu hf hf (B.divIdem k Q s n) =
        eqToHom hF ≫ A.divIdem k α h Q [(1, s, n)] lam mu hw ≫ eqToHom hF.symm :=
  ⟨B.upHom_power _ s n lam mu hf hw,
    B.up_divIdem hQ0 hQs (fun _ _ _ => Set.subset_union_left) s n lam mu hf hw⟩

/-- The idempotent of `A` on one block of upward strands and Rouquier's numbering of the
strands, in which `X_1` and `T_1` act at the right end of `E_i^n`. Let `Q i i = 0` and let `b` be
`T_{w[1,n]} X_1^{n-1} ⋯ X_{n-1}` read in that numbering. Then `b` squares to
`(-1) ^ (n (n - 1) / 2)` times itself, so it is an idempotent only after multiplication by that
sign, and the idempotent `c` so corrected and the idempotent `e` of `A` satisfy `e c = c` and
`c e = e`: the two cut out isomorphic objects, and either choice gives the same divided
power. -/
theorem A_divIdem_right_numbering (i : I) (hQ : Q i i = 0) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    let f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg (invReg h))
        (Gen.dom (invDom h)) (Gen.cod (invCod h))
        fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) ⟶
      PresentedBicategory.mk mu := A.word k α h Q [(1, i, n)] lam mu hw
    let X' := fun r => blockDot f 1 i [] [] n (n - 1 - r)
    let T' := fun r => blockCross f 1 i [] [] n (n - 2 - r)
    let b : End f := KLRAlgebra.nilLong T' n * KLRAlgebra.nilStair X' n
    let c : End f := (-1 : End f) ^ n.choose 2 * b
    let e : End f := A.divIdem k α h Q [(1, i, n)] lam mu hw
    b * b = (-1 : End f) ^ n.choose 2 * b ∧ c * c = c ∧ e * c = c ∧ c * e = e := by
  intro f X' T' b c e
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have hf : f.1 = ([] : List (Letter I)) ++ List.replicate n (1, i) ++ [] := by
    simp [f, A.word, divHom, plainWord]
  have hN : KLRAlgebra.IsNilHecke (blockDot f 1 i [] [] n) (blockCross f 1 i [] [] n) n :=
    isNilHecke_blockUp f i [] [] n Q hR hQ hf
  have he : e = KLRAlgebra.nilLong (blockCross f 1 i [] [] n) n *
      KLRAlgebra.nilStair (blockDot f 1 i [] [] n) n := by
    have hS : stairDots k α lam 1 i n [] [] ∈ cells k (act α) (Gen.reg (invReg h))
        (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam f.1 f.1 := by
      rw [hf]; exact stairDots_mem_cells _ _ _ _ _ _
    have hL : longCross k α lam 1 i n [] [] ∈ cells k (act α) (Gen.reg (invReg h))
        (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam f.1 f.1 := by
      rw [hf]; exact longCross_mem_cells _ _ _ _ _ _
    rw [← toEnd_stairDots f 1 i [] [] n hf, ← toEnd_longCross f 1 i [] [] n hf,
      ← toEnd_mul f hS hL]
    exact (cell_congr (by simp [divPowSeq, divPowBlock, plainWord])).trans
      (toEnd_of_mem f (mul_mem_cells hS hL)).symm
  have hc : c = KLRAlgebra.nilLong (fun r => -blockCross f 1 i [] [] n (n - 2 - r)) n *
      KLRAlgebra.nilStair X' n := by
    show (-1 : End f) ^ n.choose 2 * b = _
    rw [nilLong_neg, mul_assoc]
  have hsq : c * c = c := by
    rw [hc]
    exact hN.flip.long_mul_stair_mul_self
  have hσ : (-1 : End f) ^ n.choose 2 * (-1 : End f) ^ n.choose 2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine ⟨?_, hsq, ?_, ?_⟩
  · have hb : b = (-1 : End f) ^ n.choose 2 * c := by rw [← mul_assoc, hσ, one_mul]
    calc b * b = ((-1 : End f) ^ n.choose 2 * (-1 : End f) ^ n.choose 2) * (c * c) := by
          rw [hb, mul_assoc, ← mul_assoc c, ((Commute.neg_one_right c).pow_right _).eq, mul_assoc,
            mul_assoc, mul_assoc, mul_assoc]
      _ = (-1 : End f) ^ n.choose 2 * b := by
          rw [hσ, one_mul, hsq]
  · rw [he, hc]
    exact hN.long_mul_stair_absorb_flip.1
  · rw [he, hc]
    exact hN.long_mul_stair_absorb_flip.2

/-- The idempotent of `A` on one block of downward strands and Rouquier's numbering of the
strands, in which `X_1` and `T_1` act at the left end of `F_i^n`. Let `Q i i = 0` and let `b` be
`T_{w[1,n]} X_1^{n-1} ⋯ X_{n-1}` read in that numbering, the dots acting first. Then `b` squares
to `(-1) ^ (n (n - 1) / 2)` times itself, and the idempotent `c` obtained from it by that sign and
the idempotent `e` of `A` satisfy `e c = c` and `c e = e`, as for the strands of `E_i^n`. -/
theorem A_divIdem_left_numbering (i : I) (hQ : Q i i = 0) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    let f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg (invReg h))
        (Gen.dom (invDom h)) (Gen.cod (invCod h))
        fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) ⟶
      PresentedBicategory.mk mu := A.word k α h Q [(-1, i, n)] lam mu hw
    let b : End f := KLRAlgebra.nilLong (blockCross f (-1) i [] [] n) n *
      KLRAlgebra.nilStair (blockDot f (-1) i [] [] n) n
    let c : End f := (-1 : End f) ^ n.choose 2 * b
    let e : End f := A.divIdem k α h Q [(-1, i, n)] lam mu hw
    b * b = (-1 : End f) ^ n.choose 2 * b ∧ c * c = c ∧ e * c = c ∧ c * e = e := by
  intro f b c e
  have hf : f.1 = ([] : List (Letter I)) ++ List.replicate n (-1, i) ++ [] := by
    simp [f, A.word, divHom, plainWord]
  have hN : KLRAlgebra.IsNilHecke (blockDot f (-1) i [] [] n)
      (fun r => -blockCross f (-1) i [] [] n r) n := by
    obtain ⟨nu, rfl⟩ : ∃ nu, wtUp α i nu n = lam := ⟨lam - n • α i, by rw [wtUp_eq]; abel⟩
    obtain rfl : nu = mu := by
      rw [← hw, wtUp_eq]; simp [QuantumGroup.Udot.wtDiv]
    have key := isNilHecke_Fb (regEx := invReg h) (domEx := invDom h) (codEx := invCod h)
      (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) Q
      (fun _ _ _ => Set.subset_union_left) i nu n hQ
    rwa [Fb_eq_divHom i nu n hw] at key
  have he : e = KLRAlgebra.nilLong (fun r => - -blockCross f (-1) i [] [] n (n - 2 - r)) n *
      KLRAlgebra.nilStair (fun r => blockDot f (-1) i [] [] n (n - 1 - r)) n := by
    have hS : mateStairDots k α lam i n [] [] ∈ cells k (act α) (Gen.reg (invReg h))
        (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam f.1 f.1 := by
      rw [hf]; exact mateStairDots_mem_cells _ _ _ _ _
    have hL : mateLongCross k α lam i n [] [] ∈ cells k (act α) (Gen.reg (invReg h))
        (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam f.1 f.1 := by
      rw [hf]; exact mateLongCross_mem_cells _ _ _ _ _
    simp only [neg_neg]
    rw [← toEnd_mateStairDots f i [] [] n hf, ← toEnd_mateLongCross f i [] [] n hf,
      ← toEnd_mul f hS hL]
    exact (cell_congr (by simp [divPowSeq, divPowBlock, plainWord])).trans
      (toEnd_of_mem f (mul_mem_cells hS hL)).symm
  have hc : c = KLRAlgebra.nilLong (fun r => -blockCross f (-1) i [] [] n r) n *
      KLRAlgebra.nilStair (blockDot f (-1) i [] [] n) n := by
    show (-1 : End f) ^ n.choose 2 * b = _
    rw [nilLong_neg, mul_assoc]
  have hsq : c * c = c := by
    rw [hc]
    exact hN.long_mul_stair_mul_self
  have hσ : (-1 : End f) ^ n.choose 2 * (-1 : End f) ^ n.choose 2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine ⟨?_, hsq, ?_, ?_⟩
  · have hb : b = (-1 : End f) ^ n.choose 2 * c := by rw [← mul_assoc, hσ, one_mul]
    calc b * b = ((-1 : End f) ^ n.choose 2 * (-1 : End f) ^ n.choose 2) * (c * c) := by
          rw [hb, mul_assoc, ← mul_assoc c, ((Commute.neg_one_right c).pow_right _).eq, mul_assoc,
            mul_assoc, mul_assoc, mul_assoc]
      _ = (-1 : End f) ^ n.choose 2 * b := by
          rw [hσ, one_mul, hsq]
  · rw [he, hc]
    exact hN.long_mul_stair_absorb_flip.2
  · rw [he, hc]
    exact hN.long_mul_stair_absorb_flip.1

/-- The idempotent of `A` on one block of downward strands is the mate of `b'_n`. Let
`Q i i = 0`. The duality between `E_i ^ n 1_λ` and `F_i ^ n`, composed of the dualities of the
letters, carries the 2-endomorphism `b'_n` of `E_i ^ n 1_λ`, the crossing of all the strands
followed by the staircase of dots, to the idempotent of the letter `(-, i, n)`, whose
1-morphism is `F_i ^ n`. -/
theorem A_divIdem_single_down (i : I) (hQ : Q i i = 0) (n : ℕ) (lam : X)
    (hw : wtUp α i lam n + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = lam) :
    ∃ hF : Fb α (invReg h) (invDom h) (invCod h)
          (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) i lam n =
        A.word k α h Q [(-1, i, n)] (wtUp α i lam n) lam hw,
      conjugateEquiv (adjB Q (fun _ _ _ => Set.subset_union_left) i lam n)
          (adjB Q (fun _ _ _ => Set.subset_union_left) i lam n)
          (toEnd (Eb α (invReg h) (invDom h) (invCod h)
              (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) i lam n)
            (longCross k α lam 1 i n [] [] * stairDots k α lam 1 i n [] [])) =
        eqToHom hF ≫ A.divIdem k α h Q [(-1, i, n)] (wtUp α i lam n) lam hw ≫
          eqToHom hF.symm :=
  ⟨Fb_eq_divHom i lam n hw,
    conjugateEquiv_toEnd_longCross_mul_stairDots Q (fun _ _ _ => Set.subset_union_left) i lam n
      hQ hw⟩

/-- The image of the idempotent of `A` is the image of the idempotent `e_w` of Khovanov and
Lauda. When the diagonal of `Q` is zero, both 2-morphisms are idempotents, and they cut
isomorphic objects out of `E_ŵ 1_λ` in the idempotent completion of the category of
1-morphisms, for every signed sequence with divided powers `w`. -/
theorem A_divIdem_iso_divIdem (hQ0 : ∀ i, Q i i = 0) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    ∃ (he : A.divIdem k α h Q w lam mu hw ≫ A.divIdem k α h Q w lam mu hw =
          A.divIdem k α h Q w lam mu hw)
      (he' : (KacMoody.divIdem w lam mu hw :
            A.word k α h Q w lam mu hw ⟶ A.word k α h Q w lam mu hw) ≫
          KacMoody.divIdem w lam mu hw = KacMoody.divIdem w lam mu hw),
      Nonempty (karOfIdem (A.word k α h Q w lam mu hw) (A.divIdem k α h Q w lam mu hw) he ≅
        karOfIdem (A.word k α h Q w lam mu hw) (KacMoody.divIdem w lam mu hw) he') := by
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  exact ⟨divPowIdem_comp_self Q hR hQ0 w lam mu hw, divIdem_comp_self Q hR hQ0 w lam mu hw,
    ⟨karOfIdemIso _ _ (divPowOut w lam mu hw) (divPowIn w lam mu hw)
      (divPowOut_comp_divPowIn Q hR hQ0 w lam mu hw)
      (divPowIn_comp_divPowOut Q hR hQ0 w lam mu hw)⟩⟩

/-- The idempotent of `A` is not always the zero 2-morphism, which is an idempotent as well:
in Rouquier's 2-category of `sl₂` (one index, weights `ℤ`, simple root `2`, simple coroot the
identity) over a nontrivial ring, the idempotent of the sequence `(+, 1)` on `E 1_{-1}` is not
zero. -/
theorem A_divIdem_ne_zero (k : Type w) [CommRing k] [Nontrivial k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k)
    (hw : (-1 : ℤ) + QuantumGroup.Udot.wtDiv (fun _ : Unit => (2 : ℤ)) [(1, (), 1)] = 1) :
    A.divIdem k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) Q
      [(1, (), 1)] (-1) 1 hw ≠ 0 := by
  intro h0
  have h1 := A_divIdem_eq_id k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) Q
    [(1, (), 1)] (by simp) (-1) 1 hw
  have h2 := RankOne.characterA_id_E Q (0 : k)
  rw [h0] at h1
  have h3 : 𝟙 (A.E k RankOne.root RankOne.coroot Q () (-1) (-1 + RankOne.root ()) rfl) = 0 :=
    h1.symm
  rw [h3, map_zero] at h2
  exact zero_ne_one h2

end InA

section Decomposition

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In `U`, when `Q i i = 0`, the 1-morphism `E_i E_i 1_λ` is the direct sum of two copies of
the image of the idempotent `e_{+i, 2}`, in the idempotent completion of the category of
formal direct sums of 1-morphisms: the case `m = 2`, without the grading, of the decomposition
of `E_i^m 1_λ` into copies of the divided power `E_i^{(m)} 1_λ`. -/
theorem U_divIdem_up_two_biprod (i : I) (hQ : Q i i = 0) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    ∃ he : U.divIdem k α h Q c [(1, i, 2)] lam mu hw ≫ U.divIdem k α h Q c [(1, i, 2)] lam mu hw =
        U.divIdem k α h Q c [(1, i, 2)] lam mu hw,
      Nonempty (karOfIdem (U.word k α h Q c [(1, i, 2)] lam mu hw) (𝟙 _) (Category.id_comp _) ≅
        karOfIdem (U.word k α h Q c [(1, i, 2)] lam mu hw)
            (U.divIdem k α h Q c [(1, i, 2)] lam mu hw) he ⊞
          karOfIdem (U.word k α h Q c [(1, i, 2)] lam mu hw)
            (U.divIdem k α h Q c [(1, i, 2)] lam mu hw) he) :=
  divIdem_up_two_biprod (fun _ _ _ => Set.subset_union_left) i hQ lam mu hw

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- Lemma 4.1 of the source for two strands, `E_s^2 ≃ 2 · E_s^{(2)}`: in `A`, when the diagonal
of `Q` is zero, the 1-morphism `E_i E_i 1_λ` is the direct sum of two copies of the image of
the idempotent `b_2`, in the idempotent completion of the category of formal direct sums of
1-morphisms. -/
theorem A_divIdem_up_two_biprod (hQ0 : ∀ i, Q i i = 0) (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    ∃ he : A.divIdem k α h Q [(1, i, 2)] lam mu hw ≫ A.divIdem k α h Q [(1, i, 2)] lam mu hw =
        A.divIdem k α h Q [(1, i, 2)] lam mu hw,
      Nonempty (karOfIdem (A.word k α h Q [(1, i, 2)] lam mu hw) (𝟙 _) (Category.id_comp _) ≅
        karOfIdem (A.word k α h Q [(1, i, 2)] lam mu hw)
            (A.divIdem k α h Q [(1, i, 2)] lam mu hw) he ⊞
          karOfIdem (A.word k α h Q [(1, i, 2)] lam mu hw)
            (A.divIdem k α h Q [(1, i, 2)] lam mu hw) he) := by
  obtain ⟨he, he', ⟨iso⟩⟩ := A_divIdem_iso_divIdem k α h Q hQ0 [(1, i, 2)] lam mu hw
  have key : ∃ he' : (KacMoody.divIdem [(1, i, 2)] lam mu hw :
        A.word k α h Q [(1, i, 2)] lam mu hw ⟶ A.word k α h Q [(1, i, 2)] lam mu hw) ≫
          KacMoody.divIdem [(1, i, 2)] lam mu hw = KacMoody.divIdem [(1, i, 2)] lam mu hw,
      Nonempty (karOfIdem (A.word k α h Q [(1, i, 2)] lam mu hw) (𝟙 _) (Category.id_comp _) ≅
        karOfIdem (A.word k α h Q [(1, i, 2)] lam mu hw)
            (KacMoody.divIdem [(1, i, 2)] lam mu hw) he' ⊞
          karOfIdem (A.word k α h Q [(1, i, 2)] lam mu hw)
            (KacMoody.divIdem [(1, i, 2)] lam mu hw) he') :=
    divIdem_up_two_biprod (fun _ _ _ => Set.subset_union_left) i (hQ0 i) lam mu hw
  obtain ⟨_, ⟨key⟩⟩ := key
  exact ⟨he, ⟨key ≪≫ Limits.biprod.mapIso iso.symm iso.symm⟩⟩

end Decomposition

end KacMoody.DividedPower
