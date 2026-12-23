/-
Tests for the idempotents `e_{±i, m}` and the divided powers `E_{±i}^(m) 1_λ` of the 2-category
of Khovanov and Lauda.
-/
import Canon.KacMoody.DividedPower.Letter
import Canon.KacMoody.DividedPower.Sanity

/-!
# Tests for the idempotents `e_{±i, m}` and the divided powers `E_{±i}^(m) 1_λ`

The tests are about the notions of `Canon/KacMoody/DividedPower/Letter.lean`; they use the tests
of `Canon/KacMoody/DividedPower/Sanity.lean` and
`Canon/KacMoody/DividedPower/Idempotent/Sanity.lean`.

* The idempotent `KacMoody.U.letterIdem`: it is the idempotent `KacMoody.U.divIdem` of the
  sequence with one letter; for `m ≤ 1` it is the identity; `e_{+i, 2}` is the crossing followed
  by a dot on the first strand, `e_{-i, 2}` is minus the same diagram on downward strands, and
  `e_{+i, 3}` is the crossing of all three strands followed by two dots on the first strand and
  one on the second. When `Q i i = 0` the dots and the crossings of the upward strands, and the
  dots and the opposites of the crossings of the downward strands, satisfy the relations of the
  nil Hecke ring, and `e_{±i, m}` is the product `x₁^{m-1} ⋯ x_{m-1} ∂_{w₀}` in them; hence it is
  an idempotent, and it has degree zero. For `sl₂` the idempotent of `E 1_{-1}` is not zero.
* The divided power `KacMoody.U.dividedPower`: it is the object `KacMoody.U.divPowObj` without
  further shift; the shift of `E_{ε i}^(m) 1_λ` is `-d_i m (m - 1) / 2`, which is `-d_i` for
  `m = 2` and `-3 d_i` for `m = 3`; its 1-morphism is the word of `m` letters `(ε, i)`, which is
  `E_i 1_{λ + α_i} ∘ E_i 1_λ` for `m = 2`, and its idempotent is `e_{ε i, m}`; without divided
  powers the idempotent is the identity and there is no shift. The classes of the powers are
  multiples of those of the divided powers: `[E_i^n 1_λ] = [n]_i ! [E_i^(n) 1_λ]` and
  `[F_i^n 1_λ] = [n]_i ! [F_i^(n) 1_λ]` for every `n`, also at the parameters of Khovanov and
  Lauda over a field. For `sl₂` the 1-morphism `E 1_{-1}` is not a zero object.
-/

namespace KacMoody.DividedPower

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

variable {I : Type u} {X : Type v} [AddCommGroup X]

section LetterIdem

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The idempotent `e_{ε i, m}` of `U` is the idempotent `e_w` of the sequence `w` with the
single letter `(ε, i, m)`, and so is its general form in every 2-category presented with these
generators. -/
theorem U_letterIdem_eq_divIdem (ε : ℤˣ) (i : I) (m : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, m)] = mu) :
    U.letterIdem k α h Q c ε i m lam mu hw = U.divIdem k α h Q c [(ε, i, m)] lam mu hw ∧
      KacMoody.letterIdem (k := k) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
        ε i m lam mu hw = KacMoody.divIdem [(ε, i, m)] lam mu hw :=
  ⟨cell_congr (by
      simp only [seqIdem, blockIdem, plainWord, List.flatMap_nil, mul_one,
        Nat.choose_two_right]),
    cell_congr (by
      simp only [seqIdem, blockIdem, plainWord, List.flatMap_nil, mul_one,
        Nat.choose_two_right])⟩

/-- For `m ≤ 1` the idempotent `e_{ε i, m}` of `U` is the identity of `E_{ε i}^m 1_λ`. -/
theorem U_letterIdem_of_le_one (ε : ℤˣ) (i : I) (m : ℕ) (hm : m ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, m)] = mu) :
    U.letterIdem k α h Q c ε i m lam mu hw = 𝟙 (U.word k α h Q c [(ε, i, m)] lam mu hw) :=
  (U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) h Q c ε i m lam mu
      hw).1.trans (divIdem_eq_id [(ε, i, m)] (by simpa using hm) lam mu hw)

/-- The idempotent `e_{+i, 2}` of `U` is the class of the diagram with the crossing of the two
upward strands followed by a dot on the first strand, and so is its general form in every
2-category presented with these generators. -/
theorem U_letterIdem_up_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    U.letterIdem k α h Q c 1 i 2 lam mu hw =
        (cell _ _ (gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.dot i) [(1, i)])
          (mul_mem_cells (cross_mem_cells i lam) (dot_fst_mem_cells i lam)) :
          U.word k α h Q c [(1, i, 2)] lam mu hw ⟶ U.word k α h Q c [(1, i, 2)] lam mu hw) ∧
      KacMoody.letterIdem (k := k) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
          1 i 2 lam mu hw =
        cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
            (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) ≫
          cell (divHom [(1, i, 2)] lam mu hw) (divHom [(1, i, 2)] lam mu hw)
            (gen k α lam [] (Gen.dot i) [(1, i)]) (dot_fst_mem_cells i lam) :=
  ⟨cell_congr (by
      simp [longCross, stairDots, strandCross, strandDot, List.range_succ]),
    cell_congr (by
      simp [longCross, stairDots, strandCross, strandDot, List.range_succ])⟩

/-- The idempotent `e_{-i, 2}` of `U` is the class of minus the diagram with the crossing of the
two downward strands followed by a dot on the first of them, the sign being
`(-1) ^ (2 (2 - 1) / 2)`, and so is its general form in every 2-category presented with these
generators. -/
theorem U_letterIdem_down_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = mu) :
    U.letterIdem k α h Q c (-1) i 2 lam mu hw =
        (cell _ _ (-(strandCross k α lam (-1) i [] [] * strandDot k α lam (-1) i [] [(-1, i)]))
          (Submodule.neg_mem _ (down_two_mem_cells i lam)) :
          U.word k α h Q c [(-1, i, 2)] lam mu hw ⟶ U.word k α h Q c [(-1, i, 2)] lam mu hw) ∧
      KacMoody.letterIdem (k := k) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
          (-1) i 2 lam mu hw =
        -cell (divHom [(-1, i, 2)] lam mu hw) (divHom [(-1, i, 2)] lam mu hw)
          (strandCross k α lam (-1) i [] [] * strandDot k α lam (-1) i [] [(-1, i)])
          (down_two_mem_cells i lam) := by
  refine ⟨cell_congr (by simp [longCross, stairDots, List.range_succ]), ?_⟩
  have h0 : ((if (-1 : ℤˣ) = 1 then (1 : k) else (-1) ^ (2 * (2 - 1) / 2)) •
        (longCross k α lam (-1) i 2 [] [] * stairDots k α lam (-1) i 2 [] []) :
          PreCell k (Letter I) (Gen I X Ex)) =
        (-1 : k) • (strandCross k α lam (-1) i [] [] * strandDot k α lam (-1) i [] [(-1, i)]) := by
    simp [longCross, stairDots, List.range_succ]
  exact (cell_congr h0).trans
    ((cell_smul (f := divHom [(-1, i, 2)] lam mu hw) (g := divHom [(-1, i, 2)] lam mu hw)
      (-1 : k) (down_two_mem_cells i lam)).trans (neg_one_smul k _))

/-- The idempotent `e_{+i, 3}` of `U`: the crossing of all three upward strands, written as the
crossings of the strands `0, 1`, then `1, 2`, then `0, 1` counted from the left, followed by two
dots on the strand `0` and one dot on the strand `1`. -/
theorem U_letterIdem_up_three (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 3)] = mu) :
    U.letterIdem k α h Q c 1 i 3 lam mu hw =
      (cell _ _ (gen k α lam [] (Gen.cross i i) [(1, i)] *
          gen k α lam [(1, i)] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) [(1, i)] *
          (gen k α lam [] (Gen.dot i) [(1, i), (1, i)] ^ 2 *
            gen k α lam [(1, i)] (Gen.dot i) [(1, i)]))
        (up_three_mem_cells i lam) :
        U.word k α h Q c [(1, i, 3)] lam mu hw ⟶ U.word k α h Q c [(1, i, 3)] lam mu hw) :=
  cell_congr (by
    simp [longCross, stairDots, strandCross, strandDot, List.range_succ, mul_assoc])

end LetterIdem

section NilHecke

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

include hQ0 in
/-- The action of the nil Hecke ring on `E_{+i}^m 1_λ`: when the diagonal of `Q` is zero, the
dots `x_r` on the strands and the crossings `∂_r` of neighbouring strands of the 1-morphism
`f = E_{+i}^m 1_λ` of `U` satisfy the relations of the nil Hecke ring of `m` strands, and
`e_{+i, m}` is the product `x₀^{m-1} x₁^{m-2} ⋯ x_{m-2} ∂_{w₀}` in the ring of 2-endomorphisms of
`f`, with the strands counted from `0`. -/
theorem U_letterIdem_up_eq_nilStair_mul_nilLong (i : I) (m : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, m)] = mu) :
    let f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)) ⟶
          PresentedBicategory.mk mu := U.word k α h Q c [(1, i, m)] lam mu hw
    KLRAlgebra.IsNilHecke (blockDot f 1 i [] [] m) (blockCross f 1 i [] [] m) m ∧
      (U.letterIdem k α h Q c 1 i m lam mu hw : End f) =
        KLRAlgebra.nilStair (blockDot f 1 i [] [] m) m *
          KLRAlgebra.nilLong (blockCross f 1 i [] [] m) m :=
  ⟨isNilHecke_blockUp _ i [] [] m Q (fun _ _ _ => Set.subset_union_left) (hQ0 i)
      (divHom_single_val i m lam mu hw),
    (U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) h Q c 1 i m lam mu
        hw).1.trans (divIdem_single_up i m lam mu hw)⟩

include hQ0 in
/-- The action of the nil Hecke ring on `E_{-i}^m 1_λ`: when the diagonal of `Q` is zero, the
dots `x_r` on the strands and the opposites `∂_r` of the crossings of neighbouring strands of
the 1-morphism `f = E_{-i}^m 1_λ` of `U` satisfy the relations of the nil Hecke ring of `m`
strands, and `e_{-i, m}` is the product `x₀^{m-1} x₁^{m-2} ⋯ x_{m-2} ∂_{w₀}` in the ring of
2-endomorphisms of `f`, with the strands counted from `0`. -/
theorem U_letterIdem_down_eq_nilStair_mul_nilLong (i : I) (m : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, m)] = mu) :
    let f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)) ⟶
          PresentedBicategory.mk mu := U.word k α h Q c [(-1, i, m)] lam mu hw
    KLRAlgebra.IsNilHecke (blockDot f (-1) i [] [] m)
        (fun r => -blockCross f (-1) i [] [] m r) m ∧
      (U.letterIdem k α h Q c (-1) i m lam mu hw : End f) =
        KLRAlgebra.nilStair (blockDot f (-1) i [] [] m) m *
          KLRAlgebra.nilLong (fun r => -blockCross f (-1) i [] [] m r) m :=
  ⟨isNilHecke_divHom_down i m lam mu hw Q (fun _ _ _ => Set.subset_union_left) hQ0,
    (U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) h Q c (-1) i m lam
        mu hw).1.trans (divIdem_single_down i m lam mu hw)⟩

include hQ0 in
/-- When the diagonal of `Q` is zero, the 2-morphism `e_{ε i, m}` of `U` is an idempotent, for
both signs and every `m`. -/
theorem U_letterIdem_comp_self (ε : ℤˣ) (i : I) (m : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, m)] = mu) :
    U.letterIdem k α h Q c ε i m lam mu hw ≫ U.letterIdem k α h Q c ε i m lam mu hw =
      U.letterIdem k α h Q c ε i m lam mu hw := by
  rw [(U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) h Q c ε i m lam mu
      hw).1]
  exact U.divIdem_comp_self k α h Q c hQ0 [(ε, i, m)] lam mu hw

/-- For the grading of `U`, the 2-morphism `e_{ε i, m}` has degree zero, for both signs and
every `m`: the crossing of all the strands has degree `-m (m - 1) d_i` and the staircase of dots
the opposite degree. -/
theorem U_letterIdem_mem_deg (ε : ℤˣ) (i : I) (m : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, m)] = mu) :
    U.letterIdem k α h Q c ε i m lam mu hw ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg (U.word k α h Q c [(ε, i, m)] lam mu hw)
        (U.word k α h Q c [(ε, i, m)] lam mu hw) 0 := by
  rw [(U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) h Q c ε i m lam mu
      hw).1]
  exact U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(ε, i, m)] lam mu hw

end NilHecke

section Nonzero

/-- The 2-morphism `e_{+i, m}` is not always zero: in the 2-category `U` of `sl₂` (one index,
weights `ℤ`, simple root `2`, simple coroot the identity) over a nontrivial ring, the idempotent
`e_{+, 1}` of `E 1_{-1}` is not zero. -/
theorem U_letterIdem_ne_zero (k : Type w) [CommRing k] [Nontrivial k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) (c₀ : kˣ)
    (hw : (-1 : ℤ) + QuantumGroup.Udot.wtDiv (fun _ : Unit => (2 : ℤ)) [(1, (), 1)] = 1) :
    U.letterIdem k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) Q (fun _ _ => c₀)
      1 () 1 (-1) 1 hw ≠ 0 := by
  rw [(U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
    (R := fun lam x y => coreRel k (fun _ : Unit => (2 : ℤ)) Q lam x y ∪
      extendedRel k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => c₀) lam x
        y)
    (fun _ => AddMonoidHom.id ℤ) Q (fun _ _ => c₀) 1 () 1 (-1) 1 hw).1]
  exact U_divIdem_ne_zero k Q c₀ hw

end Nonzero

section Classes

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]

/-- The class `[P]` of an object `P` of the category of 1-morphisms from `a` to `b` of a
2-category, completed by formal finite direct sums and images of idempotents: a morphism from
`a` to `b` of the split Grothendieck category. -/
noncomputable abbrev classOfObj {a b : B} (P : Idempotents.Karoubi (Mat_ (a ⟶ b))) :
    (SplitGrothendieck.mk a : SplitGrothendieck B) ⟶ SplitGrothendieck.mk b :=
  KTheory.SplitK0.of P

end Classes

section DividedPower

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The integer `a (1 - a) / 2` is the opposite of the binomial coefficient `a (a - 1) / 2`. -/
theorem mul_one_sub_div_two (a : ℕ) : (a : ℤ) * (1 - (a : ℤ)) / 2 = -(a.choose 2 : ℤ) := by
  have h1 : a * (a - 1) = 2 * a.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
  have h2 : (a : ℤ) * (1 - (a : ℤ)) = 2 * -(a.choose 2 : ℤ) := by
    rcases a with _ | b
    · simp
    · have h3 : ((b + 1 : ℕ) : ℤ) * (b : ℤ) = 2 * ((b + 1).choose 2 : ℤ) := by
        exact_mod_cast h1
      push_cast at h3 ⊢
      linarith
  rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- The sum of the grading shifts `d_i a (1 - a) / 2` of the letters of a divided power sequence
is the grading shift `divShift` of the sequence. -/
theorem sum_shift_eq_divShift (s : List (ℤˣ × I × ℕ)) :
    (s.map fun t => (C.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum =
      divShift C s := by
  unfold divShift
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [mul_one_sub_div_two, mul_neg]

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The divided power `E_s 1_λ` is the divided-power 1-morphism `U.divPowObj` of the sequence `s`
without further shift. -/
theorem U_dividedPower_eq_divObj (s : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α s = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.dividedPower k α h Q c C hα hQ0 hQ s lam mu hw =
      U.divPowObj k α h Q c C hα hQ0 hQ s lam mu hw 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  suffices H : ∀ (t : ℤ),
      (s.map fun t => (C.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum = t →
      U.dividedPower k α h Q c C hα hQ0 hQ s lam mu hw =
        (karOfIdem (Shifted.Hom.mk (U.word k α h Q c s lam mu hw) t :
            Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c mu)))
          ⟨U.divIdem k α h Q c s lam mu hw, Grading.mem_of_eq (sub_self _).symm
            (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ s lam mu hw)⟩
          (Subtype.ext (U.divIdem_comp_self k α h Q c hQ0 s lam mu hw)) :
          Idempotents.Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) :
            Shifted (U k α h Q c)) ⟶ Shifted.mk (U.obj k α h Q c mu)))) from
    H _ (by rw [sum_shift_eq_divShift, add_zero])
  intro t ht
  subst ht
  rfl

/-- The grading shift of the divided power `E_{ε i}^(m) 1_λ` is `-d_i m (m - 1) / 2`. -/
theorem U_dividedPower_shift_single (ε : ℤˣ) (i : I) (m : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, m)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ((U.dividedPower k α h Q c C hα hQ0 hQ [(ε, i, m)] lam mu hw).X.X PUnit.unit).shift =
      -((C.d i : ℤ) * (m.choose 2 : ℤ)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  change ([(ε, i, m)].map fun t : ℤˣ × I × ℕ =>
    (C.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum = _
  rw [sum_shift_eq_divShift]
  simp [divShift]

/-- The grading shift of the second divided power `E_{ε i}^(2) 1_λ` is `-d_i`. -/
theorem U_dividedPower_shift_two (ε : ℤˣ) (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, 2)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ((U.dividedPower k α h Q c C hα hQ0 hQ [(ε, i, 2)] lam mu hw).X.X PUnit.unit).shift =
      -(C.d i : ℤ) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact (U_dividedPower_shift_single k α h Q c C hα hQ0 hQ ε i 2 lam mu hw).trans (by simp)

/-- The grading shift of the third divided power `E_{ε i}^(3) 1_λ` is `-3 d_i`. -/
theorem U_dividedPower_shift_three (ε : ℤˣ) (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, 3)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ((U.dividedPower k α h Q c C hα hQ0 hQ [(ε, i, 3)] lam mu hw).X.X PUnit.unit).shift =
      -(3 * (C.d i : ℤ)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact (U_dividedPower_shift_single k α h Q c C hα hQ0 hQ ε i 3 lam mu hw).trans
    (by simp [Nat.choose]; ring)

/-- The 1-morphism of the divided power `E_{ε i}^(m) 1_λ` is the word of `m` letters `(ε, i)`,
the `m`-fold composite of `E_{ε i}`. -/
theorem U_dividedPower_hom_single (ε : ℤˣ) (i : I) (m : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, m)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ((U.dividedPower k α h Q c C hα hQ0 hQ [(ε, i, m)] lam mu hw).X.X PUnit.unit).hom.1 =
      List.replicate m (ε, i) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact U_word_val_single k α h Q c ε i m lam mu hw

/-- The 1-morphism of the second divided power `E_i^(2) 1_λ` is the composite of `E_i 1_λ` and
`E_i 1_{λ + α_i}`. -/
theorem U_dividedPower_hom_up_two (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ((U.dividedPower k α h Q c C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw).X.X
        PUnit.unit).hom =
      U.E k α h Q c i lam (lam + α i) rfl ≫ U.E k α h Q c i (lam + α i) (lam + α i + α i) rfl :=
  rfl

/-- The idempotent of the divided power `E_{ε i}^(m) 1_λ` is `e_{ε i, m}`. -/
theorem U_dividedPower_p_single (ε : ℤˣ) (i : I) (m : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, m)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ((U.dividedPower k α h Q c C hα hQ0 hQ [(ε, i, m)] lam mu hw).p PUnit.unit PUnit.unit).1 =
      U.letterIdem k α h Q c ε i m lam mu hw :=
  (U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) h Q c ε i m lam mu
      hw).1.symm

/-- Without divided powers (all exponents at most `1`) the object `E_s 1_λ` is the 1-morphism
of the sequence itself: its idempotent is the identity and it is not shifted. -/
theorem U_dividedPower_of_le_one (s : List (ℤˣ × I × ℕ)) (hs : ∀ t ∈ s, t.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α s = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (U.dividedPower k α h Q c C hα hQ0 hQ s lam mu hw).p = 𝟙 _ ∧
      ((U.dividedPower k α h Q c C hα hQ0 hQ s lam mu hw).X.X PUnit.unit).shift = 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine ⟨?_, ?_⟩
  · have h1 : U.divIdem k α h Q c s lam mu hw = 𝟙 _ := divIdem_eq_id s hs lam mu hw
    let F : (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (U.obj k α h Q c mu) :=
      Shifted.Hom.mk (U.word k α h Q c s lam mu hw)
        (s.map fun t => (C.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum
    have h2 : (⟨U.divIdem k α h Q c s lam mu hw, Grading.mem_of_eq (sub_self _).symm
        (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ s lam mu hw)⟩ : F ⟶ F) = 𝟙 F :=
      Subtype.ext h1
    exact (congrArg matOfMap h2).trans (matOfMap_id F)
  · change (s.map fun t : ℤˣ × I × ℕ =>
      (C.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum = 0
    rw [sum_shift_eq_divShift, divShift_eq_zero C s hs]

/-- The class of the divided power `E_s 1_λ` in the split Grothendieck category of the shifted
1-morphisms of `U` is the class `U.divClass` of the sequence `s`. -/
theorem U_dividedPower_class (s : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α s = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    classOfObj (U.dividedPower k α h Q c C hα hQ0 hQ s lam mu hw) =
      U.divClass k α h Q c C hα hQ0 hQ s lam mu hw := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  unfold classOfObj
  rw [U_dividedPower_eq_divObj]
  exact (U_divClass_eq_of_divObj k α h Q c C hα hQ0 hQ s lam mu hw).symm

/-- The composite of divided powers: the class of `E_{s s'} 1_λ` is the product of the classes
of `E_{s'} 1_λ` and `E_s 1_μ`, where `μ` is the weight at which `E_{s'} 1_λ` ends; the sequence
on the right acts first. -/
theorem U_dividedPower_append (s s' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hs' : lam + QuantumGroup.Udot.wtDiv α s' = mu) (hs : mu + QuantumGroup.Udot.wtDiv α s = nu)
    (hss' : lam + QuantumGroup.Udot.wtDiv α (s ++ s') = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    classOfObj (U.dividedPower k α h Q c C hα hQ0 hQ (s ++ s') lam nu hss') =
      classOfObj (U.dividedPower k α h Q c C hα hQ0 hQ s' lam mu hs') ≫
        classOfObj (U.dividedPower k α h Q c C hα hQ0 hQ s mu nu hs) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U_dividedPower_class, U_dividedPower_class, U_dividedPower_class]
  exact U_divClass_append k α h Q c C hα hQ0 hQ s s' lam mu nu hs' hs hss'

/-- The `n`-th power of `E_i` is the `n`-th divided power taken `[n]_i !` times, for every `n`:
the class of the sequence of `n` letters `E_i`, the 1-morphism `E_i^n 1_λ`, is
`[n]_i ! [E_i^(n) 1_λ]`, where `[n]_i !` is the product over `j < n` of the quantum integers
`[j + 1]_i = T ^ (-j d_i) + T ^ ((2 - j) d_i) + ⋯ + T ^ (j d_i)`. -/
theorem U_dividedPower_replicate_E (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    classOfObj (U.dividedPower k α h Q c C hα hQ0 hQ (List.replicate n (1, i, 1)) lam mu hw') =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) •
        classOfObj (U.dividedPower k α h Q c C hα hQ0 hQ [(1, i, n)] lam mu hw) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U_dividedPower_class, U_dividedPower_class]
  exact U_divClass_replicate_E k α h Q c C hα hQ0 hQ i n lam mu hw' hw

/-- The `n`-th power of `F_i` is the `n`-th divided power taken `[n]_i !` times, for every `n`:
the class of the sequence of `n` letters `F_i`, the 1-morphism `F_i^n 1_λ`, is
`[n]_i ! [F_i^(n) 1_λ]`. -/
theorem U_dividedPower_replicate_F (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    classOfObj (U.dividedPower k α h Q c C hα hQ0 hQ (List.replicate n (-1, i, 1)) lam mu hw') =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) •
        classOfObj (U.dividedPower k α h Q c C hα hQ0 hQ [(-1, i, n)] lam mu hw) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U_dividedPower_class, U_dividedPower_class]
  exact U_divClass_replicate_F k α h Q c C hα hQ0 hQ i n lam mu hw' hw

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- The square of `E_i` is the direct sum of two shifts of the second divided power:
`E_i E_i 1_λ` is isomorphic to `E_i^(2) 1_λ {d_i} ⊕ E_i^(2) 1_λ {-d_i}`, the shifted divided
powers being the objects `U.divPowObj`. This fixes the sign of the grading shift. -/
theorem U_dividedPower_E_E_iso (i : I) (lam : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, i, 1)] = lam + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.dividedPower k α h Q c C hα hQ0 hQ [(1, i, 1), (1, i, 1)] lam (lam + α i + α i)
        hw' ≅
      U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw (C.d i : ℤ) ⊞
        U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw (-(C.d i : ℤ))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U_dividedPower_eq_divObj]
  exact U_divObj_E_E_iso k α h Q c C hα hQ0 hQ i lam hw' hw

end DividedPower

section KhovanovLauda

variable (k : Type w) [Field k] (α : I → X) (h : I → X →+ ℤ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)

variable [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)]

/-- At the parameters of Khovanov and Lauda (a field `k`, their matrix `Q` for the Cartan datum
and all bubble parameters `1`), for every `n` the class of `E_i^n 1_λ` is
`[n]_i ! [E_i^(n) 1_λ]`, the relation `E_i^n 1_λ ≅ (E_i^(n) 1_λ)^{⊕ [n]_i !}` on classes. -/
theorem U_dividedPower_standardDatum_replicate_E (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    classOfObj (U.dividedPower k α h (standardDatum k C) (fun _ _ => 1) C hα
        (fun _ => if_pos rfl) Fact.out (List.replicate n (1, i, 1)) lam mu hw') =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) •
        classOfObj (U.dividedPower k α h (standardDatum k C) (fun _ _ => 1) C hα
          (fun _ => if_pos rfl) Fact.out [(1, i, n)] lam mu hw) :=
  U_dividedPower_replicate_E k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
    Fact.out i n lam mu hw' hw

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field (one index, weights `ℤ`,
simple root `2`, simple coroot the identity, their matrix `Q`, bubble parameter `1`), the
divided power `E^(1) 1_{-1} = E 1_{-1}` is not a zero object. -/
theorem U_dividedPower_sl2_E_not_isZero :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    ¬ Limits.IsZero (U.dividedPower k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out [(1, (), 1)] (-1) 1 (by simp [QuantumGroup.Udot.wtDiv])) := by
  let _ := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out
  intro h0
  exact U_divObj_sl2_E_not_isZero k (Eq.mp (congrArg Limits.IsZero
    (U_dividedPower_eq_divObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out [(1, (), 1)] (-1) 1 _)) h0)

end KhovanovLauda

end KacMoody.DividedPower
