/-
Tests for the categorified divided powers of the 2-category of Lauda for quantum `sl₂`.
-/
import Canon.KacMoody.DividedPower.RankOne
import Canon.KacMoody.DividedPower.Letter.Sanity

/-!
# Tests for the categorified divided powers `E^(a) 1_n` and `F^(a) 1_n` for `sl₂`

The tests are about `KacMoody.U.sl2DividedPowers` of `Canon/KacMoody/DividedPower/RankOne.lean`.

* The pair is the pair of the divided powers `KacMoody.U.dividedPower` of Khovanov and Lauda for
  the sequences with the single letters `(+, a)` and `(-, a)`, for the Cartan datum of `sl₂`.
* The 1-morphisms are the words of `a` letters `E` and of `a` letters `F`, the grading shift is
  `-a (a - 1) / 2` (`-1` for `a = 2` and `-3` for `a = 3`), and the idempotents are the
  2-morphisms `e_{+, a}` and `e_{-, a}` of `KacMoody.U.letterIdem`; for `a = 2` the first is the
  crossing followed by a dot on the first strand and the second is the opposite of that diagram
  in downward strands.
* For `a ≤ 1` the divided powers are `1_n`, `E 1_n` and `F 1_n` themselves: no shift and the
  identity as idempotent.
* `E^a 1_n` and `F^a 1_n` are the sums of `[a]!` shifted copies of `E^(a) 1_n` and `F^(a) 1_n`,
  on classes in the split Grothendieck category.
* Over a nontrivial ring `E^(1) 1_{-1}` and `F^(1) 1_1` are not zero objects.
-/

namespace KacMoody.DividedPower.RankOneTests

universe w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

variable (k : Type w) [CommRing k] (c : ℤ → Unit → kˣ)
  [Fact (IsBubbleCompatible RankOne.root RankOne.coroot (fun _ _ => 0) c)]

/-- The pair of the categorified divided powers of `sl₂` is the pair of the divided powers of
Khovanov and Lauda for the sequences with the single letters `(+, a)` and `(-, a)`, for the
Cartan datum of `sl₂`. -/
theorem U_sl2DividedPowers_eq_dividedPower (n : ℤ) (a : ℕ) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    U.sl2DividedPowers k c n a =
      (U.dividedPower k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
          (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
          [(1, (), a)] n (n + 2 * a) (sl2_add_wtDiv_E n a),
        U.dividedPower k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
          (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
          [(-1, (), a)] n (n - 2 * a) (sl2_add_wtDiv_F n a)) := by
  let _ := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
    (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hs : ∀ ε : ℤˣ, ([(ε, (), a)].map fun t : ℤˣ × Unit × ℕ =>
      (sl2CartanDatum.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum =
        sl2DivShift a := by
    intro ε
    simp [sl2CartanDatum, sl2DivShift]
  have H : ∀ (ε : ℤˣ) (mu : ℤ) (hw : n + QuantumGroup.Udot.wtDiv RankOne.root [(ε, (), a)] = mu)
      (t : ℤ), ([(ε, (), a)].map fun t : ℤˣ × Unit × ℕ =>
        (sl2CartanDatum.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum = t →
      U.dividedPower k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
          (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
          [(ε, (), a)] n mu hw =
        (karOfIdem (Shifted.Hom.mk (U.word k RankOne.root RankOne.coroot (fun _ _ => 0) c
            [(ε, (), a)] n mu hw) t :
            Shifted.Hom (Shifted.mk (U.obj k RankOne.root RankOne.coroot (fun _ _ => 0) c n))
              (Shifted.mk (U.obj k RankOne.root RankOne.coroot (fun _ _ => 0) c mu)))
          ⟨U.divIdem k RankOne.root RankOne.coroot (fun _ _ => 0) c [(ε, (), a)] n mu hw,
            Grading.mem_of_eq (sub_self _).symm
              (U.divIdem_mem_deg k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
                (fun _ _ => rfl) (fun _ => rfl)
                (fun i j hij => absurd (Subsingleton.elim i j) hij) [(ε, (), a)] n mu hw)⟩
          (Subtype.ext (U.divIdem_comp_self k RankOne.root RankOne.coroot (fun _ _ => 0) c
            (fun _ => rfl) [(ε, (), a)] n mu hw)) :
          Idempotents.Karoubi (Mat_ ((Shifted.mk
            (U.obj k RankOne.root RankOne.coroot (fun _ _ => 0) c n) :
            Shifted (U k RankOne.root RankOne.coroot (fun _ _ => 0) c)) ⟶
              Shifted.mk (U.obj k RankOne.root RankOne.coroot (fun _ _ => 0) c mu)))) := by
    intro ε mu hw t ht
    subst ht
    rfl
  exact Prod.ext (H 1 _ (sl2_add_wtDiv_E n a) _ (hs 1)).symm
    (H (-1) _ (sl2_add_wtDiv_F n a) _ (hs (-1))).symm

/-- In the grading in which the shifts are counted the root of `sl₂` has square length `2`, so
that a dot has degree `2` and a crossing degree `-2`, as in the 2-category of Lauda. -/
theorem sl2CartanDatum_pairing : sl2CartanDatum.d () = 1 ∧ sl2CartanDatum.pairing () () = 2 :=
  ⟨rfl, rfl⟩

/-- The grading shift of `E^(a) 1_n` and of `F^(a) 1_n` is `-a (a - 1) / 2`. -/
theorem U_sl2DividedPowers_shift (n : ℤ) (a : ℕ) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ((U.sl2DividedPowers k c n a).1.X.X PUnit.unit).shift = -(a.choose 2 : ℤ) ∧
      ((U.sl2DividedPowers k c n a).2.X.X PUnit.unit).shift = -(a.choose 2 : ℤ) :=
  ⟨mul_one_sub_div_two a, mul_one_sub_div_two a⟩

/-- The grading shift of the second divided powers `E^(2) 1_n` and `F^(2) 1_n` is `-1`. -/
theorem U_sl2DividedPowers_shift_two (n : ℤ) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ((U.sl2DividedPowers k c n 2).1.X.X PUnit.unit).shift = -1 ∧
      ((U.sl2DividedPowers k c n 2).2.X.X PUnit.unit).shift = -1 :=
  ⟨rfl, rfl⟩

/-- The grading shift of the third divided powers `E^(3) 1_n` and `F^(3) 1_n` is `-3`. -/
theorem U_sl2DividedPowers_shift_three (n : ℤ) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ((U.sl2DividedPowers k c n 3).1.X.X PUnit.unit).shift = -3 ∧
      ((U.sl2DividedPowers k c n 3).2.X.X PUnit.unit).shift = -3 :=
  ⟨rfl, rfl⟩

/-- The 1-morphism of `E^(a) 1_n` is the word of `a` letters `E`, the `a`-th power `E^a 1_n`,
and the 1-morphism of `F^(a) 1_n` is the word of `a` letters `F`. -/
theorem U_sl2DividedPowers_hom (n : ℤ) (a : ℕ) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ((U.sl2DividedPowers k c n a).1.X.X PUnit.unit).hom.1 = List.replicate a (1, ()) ∧
      ((U.sl2DividedPowers k c n a).2.X.X PUnit.unit).hom.1 = List.replicate a (-1, ()) :=
  ⟨U_word_val_single k RankOne.root RankOne.coroot (fun _ _ => 0) c 1 () a n _
      (sl2_add_wtDiv_E n a),
    U_word_val_single k RankOne.root RankOne.coroot (fun _ _ => 0) c (-1) () a n _
      (sl2_add_wtDiv_F n a)⟩

/-- The idempotents of `E^(a) 1_n` and of `F^(a) 1_n` are the 2-morphisms `e_{+, a}` and
`e_{-, a}` by which the idempotent `x₁^{a-1} ⋯ x_{a-1} ∂_{w₀}` of the nil Hecke ring acts. -/
theorem U_sl2DividedPowers_p (n : ℤ) (a : ℕ) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ((U.sl2DividedPowers k c n a).1.p PUnit.unit PUnit.unit).1 =
        U.letterIdem k RankOne.root RankOne.coroot (fun _ _ => 0) c 1 () a n (n + 2 * a)
          (sl2_add_wtDiv_E n a) ∧
      ((U.sl2DividedPowers k c n a).2.p PUnit.unit PUnit.unit).1 =
        U.letterIdem k RankOne.root RankOne.coroot (fun _ _ => 0) c (-1) () a n (n - 2 * a)
          (sl2_add_wtDiv_F n a) :=
  ⟨(U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := fun lam x y => coreRel k RankOne.root (fun _ _ => 0) lam x y ∪
        extendedRel k RankOne.root RankOne.coroot c lam x y) RankOne.coroot
      (fun _ _ => 0) c 1 () a n _ _).1.symm,
    (U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := fun lam x y => coreRel k RankOne.root (fun _ _ => 0) lam x y ∪
        extendedRel k RankOne.root RankOne.coroot c lam x y) RankOne.coroot
      (fun _ _ => 0) c (-1) () a n _ _).1.symm⟩

/-- The idempotent `e_{w₀}` of `E^(2) 1_n` is the crossing of the two strands followed by a dot
on the first strand. -/
theorem U_sl2DividedPowers_p_two (n : ℤ) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ((U.sl2DividedPowers k c n 2).1.p PUnit.unit PUnit.unit).1 =
      (cell _ _ (gen k RankOne.root n [] (Gen.cross () ()) [] *
          gen k RankOne.root n [] (Gen.dot ()) [(1, ())])
        (mul_mem_cells (cross_mem_cells () n) (dot_fst_mem_cells () n)) :
        U.word k RankOne.root RankOne.coroot (fun _ _ => 0) c [(1, (), 2)] n (n + 2 * (2 : ℕ))
            (sl2_add_wtDiv_E n 2) ⟶
          U.word k RankOne.root RankOne.coroot (fun _ _ => 0) c [(1, (), 2)] n (n + 2 * (2 : ℕ))
            (sl2_add_wtDiv_E n 2)) :=
  (U_sl2DividedPowers_p k c n 2).1.trans
    (U_letterIdem_up_two (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := fun lam x y => coreRel k RankOne.root (fun _ _ => 0) lam x y ∪
        extendedRel k RankOne.root RankOne.coroot c lam x y) RankOne.coroot
      (fun _ _ => 0) c () n _ _).1

/-- The idempotent of `F^(2) 1_n` is the opposite of the crossing of the two downward strands
followed by a dot on the first strand. -/
theorem U_sl2DividedPowers_p_two_down (n : ℤ) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ((U.sl2DividedPowers k c n 2).2.p PUnit.unit PUnit.unit).1 =
      (cell _ _ (-(strandCross k RankOne.root n (-1) () [] [] *
          strandDot k RankOne.root n (-1) () [] [(-1, ())]))
        (Submodule.neg_mem _ (down_two_mem_cells () n)) :
        U.word k RankOne.root RankOne.coroot (fun _ _ => 0) c [(-1, (), 2)] n (n - 2 * (2 : ℕ))
            (sl2_add_wtDiv_F n 2) ⟶
          U.word k RankOne.root RankOne.coroot (fun _ _ => 0) c [(-1, (), 2)] n (n - 2 * (2 : ℕ))
            (sl2_add_wtDiv_F n 2)) :=
  (U_sl2DividedPowers_p k c n 2).2.trans
    (U_letterIdem_down_two (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := fun lam x y => coreRel k RankOne.root (fun _ _ => 0) lam x y ∪
        extendedRel k RankOne.root RankOne.coroot c lam x y) RankOne.coroot
      (fun _ _ => 0) c () n _ _).1

/-- For `a ≤ 1` the divided powers are the 1-morphisms `1_n`, `E 1_n` and `F 1_n` themselves:
the idempotents are identities and there is no grading shift. -/
theorem U_sl2DividedPowers_of_le_one (n : ℤ) (a : ℕ) (ha : a ≤ 1) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ((U.sl2DividedPowers k c n a).1.p = 𝟙 _ ∧
        ((U.sl2DividedPowers k c n a).1.X.X PUnit.unit).shift = 0) ∧
      (U.sl2DividedPowers k c n a).2.p = 𝟙 _ ∧
        ((U.sl2DividedPowers k c n a).2.X.X PUnit.unit).shift = 0 := by
  let _ := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hs : sl2DivShift a = 0 := by
    interval_cases a <;> rfl
  have hp : ∀ (ε : ℤˣ) (mu : ℤ)
      (hw : n + QuantumGroup.Udot.wtDiv RankOne.root [(ε, (), a)] = mu),
      U.divIdem k RankOne.root RankOne.coroot (fun _ _ => 0) c [(ε, (), a)] n mu hw = 𝟙 _ :=
    fun ε mu hw => divIdem_eq_id [(ε, (), a)] (by simpa using ha) n mu hw
  refine ⟨⟨?_, hs⟩, ?_, hs⟩
  · let F : (Shifted.mk (U.obj k RankOne.root RankOne.coroot (fun _ _ => 0) c n) :
          Shifted (U k RankOne.root RankOne.coroot (fun _ _ => 0) c)) ⟶
        Shifted.mk (U.obj k RankOne.root RankOne.coroot (fun _ _ => 0) c (n + 2 * a)) :=
      Shifted.Hom.mk (U.word k RankOne.root RankOne.coroot (fun _ _ => 0) c [(1, (), a)] n
        (n + 2 * a) (sl2_add_wtDiv_E n a)) (sl2DivShift a)
    have h2 : (⟨U.divIdem k RankOne.root RankOne.coroot (fun _ _ => 0) c [(1, (), a)] n
        (n + 2 * a) (sl2_add_wtDiv_E n a), Grading.mem_of_eq (sub_self _).symm
        (U.divIdem_mem_deg k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
          (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
          [(1, (), a)] n (n + 2 * a) (sl2_add_wtDiv_E n a))⟩ : F ⟶ F) = 𝟙 F :=
      Subtype.ext (hp 1 _ _)
    exact (congrArg matOfMap h2).trans (matOfMap_id F)
  · let F : (Shifted.mk (U.obj k RankOne.root RankOne.coroot (fun _ _ => 0) c n) :
          Shifted (U k RankOne.root RankOne.coroot (fun _ _ => 0) c)) ⟶
        Shifted.mk (U.obj k RankOne.root RankOne.coroot (fun _ _ => 0) c (n - 2 * a)) :=
      Shifted.Hom.mk (U.word k RankOne.root RankOne.coroot (fun _ _ => 0) c [(-1, (), a)] n
        (n - 2 * a) (sl2_add_wtDiv_F n a)) (sl2DivShift a)
    have h2 : (⟨U.divIdem k RankOne.root RankOne.coroot (fun _ _ => 0) c [(-1, (), a)] n
        (n - 2 * a) (sl2_add_wtDiv_F n a), Grading.mem_of_eq (sub_self _).symm
        (U.divIdem_mem_deg k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
          (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
          [(-1, (), a)] n (n - 2 * a) (sl2_add_wtDiv_F n a))⟩ : F ⟶ F) = 𝟙 F :=
      Subtype.ext (hp (-1) _ _)
    exact (congrArg matOfMap h2).trans (matOfMap_id F)

/-- The powers are sums of shifted divided powers: the class of `E^a 1_n` is `[a]!` times the
class of `E^(a) 1_n` and the class of `F^a 1_n` is `[a]!` times the class of `F^(a) 1_n`, in the
split Grothendieck category, where `[a]!` is the product over `j < a` of the quantum integers
`[j + 1] = T ^ (-j) + T ^ (2 - j) + ⋯ + T ^ j`. The powers are the divided powers of the
sequences of `a` letters with exponent `1`. -/
theorem U_sl2DividedPowers_class (n : ℤ) (a : ℕ)
    (hE : n + QuantumGroup.Udot.wtDiv RankOne.root (List.replicate a (1, (), 1)) = n + 2 * a)
    (hF : n + QuantumGroup.Udot.wtDiv RankOne.root (List.replicate a (-1, (), 1)) = n - 2 * a) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    classOfObj (U.dividedPower k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
          (List.replicate a (1, (), 1)) n (n + 2 * a) hE) =
        (∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1),
          (LaurentPolynomial.T (2 * (s : ℤ) - (j : ℤ)) : LaurentPolynomial ℤ)) •
          classOfObj (U.sl2DividedPowers k c n a).1 ∧
      classOfObj (U.dividedPower k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
          (List.replicate a (-1, (), 1)) n (n - 2 * a) hF) =
        (∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1),
          (LaurentPolynomial.T (2 * (s : ℤ) - (j : ℤ)) : LaurentPolynomial ℤ)) •
          classOfObj (U.sl2DividedPowers k c n a).2 := by
  let _ := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  rw [U_sl2DividedPowers_eq_dividedPower]
  have h1 := U_dividedPower_replicate_E k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    () a n (n + 2 * a) hE (sl2_add_wtDiv_E n a)
  have h2 := U_dividedPower_replicate_F k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    () a n (n - 2 * a) hF (sl2_add_wtDiv_F n a)
  have hd : (sl2CartanDatum.d () : ℤ) = 1 := rfl
  simp only [hd, mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-- Over a nontrivial ring, with a constant bubble parameter, `E^(1) 1_{-1} = E 1_{-1}` and
`F^(1) 1_1 = F 1_1` are not zero objects: the two-dimensional representation of `sl₂` gives the
value `1` to their idempotents, which are identities. -/
theorem U_sl2DividedPowers_not_isZero [Nontrivial k] (c₀ : kˣ) :
    letI := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => c₀)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ¬ Limits.IsZero (U.sl2DividedPowers k (fun _ _ => c₀) (-1) 1).1 ∧
      ¬ Limits.IsZero (U.sl2DividedPowers k (fun _ _ => c₀) 1 1).2 := by
  let _ := U.grading k RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => c₀)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
  constructor
  · intro h0
    have h1 : 𝟙 (U.sl2DividedPowers k (fun _ _ => c₀) (-1) 1).1 = 0 := h0.eq_of_src _ _
    have h2 := congrArg (fun f => RankOne.characterU (fun _ _ => 0) c₀ 0 _ _
      (f.f PUnit.unit PUnit.unit).1) h1
    have h3 : RankOne.characterU (fun _ _ => 0) c₀ (0 : k) _ _
        (U.divIdem k RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => c₀) [(1, (), 1)]
          (-1) (-1 + 2 * (1 : ℕ)) (sl2_add_wtDiv_E (-1) 1)) =
        RankOne.characterU (fun _ _ => 0) c₀ (0 : k) _ _ 0 := h2
    have h4 : U.divIdem k RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => c₀)
        [(1, (), 1)] (-1) (-1 + 2 * (1 : ℕ)) (sl2_add_wtDiv_E (-1) 1) = 𝟙 _ :=
      divIdem_eq_id _ (by simp) _ _ _
    rw [map_zero, h4] at h3
    exact one_ne_zero ((character_id (RankOne.charHom_U (fun _ _ => 0) c₀ 0)
      (show Supported (act RankOne.root) RankOne.support (-1 : ℤ) [(1, ())] from
        RankOne.supported_E)).symm.trans h3)
  · intro h0
    have h1 : 𝟙 (U.sl2DividedPowers k (fun _ _ => c₀) 1 1).2 = 0 := h0.eq_of_src _ _
    have h2 := congrArg (fun f => RankOne.characterU (fun _ _ => 0) c₀ 0 _ _
      (f.f PUnit.unit PUnit.unit).1) h1
    have h3 : RankOne.characterU (fun _ _ => 0) c₀ (0 : k) _ _
        (U.divIdem k RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => c₀) [(-1, (), 1)]
          1 (1 - 2 * (1 : ℕ)) (sl2_add_wtDiv_F 1 1)) =
        RankOne.characterU (fun _ _ => 0) c₀ (0 : k) _ _ 0 := h2
    have h4 : U.divIdem k RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => c₀)
        [(-1, (), 1)] 1 (1 - 2 * (1 : ℕ)) (sl2_add_wtDiv_F 1 1) = 𝟙 _ :=
      divIdem_eq_id _ (by simp) _ _ _
    rw [map_zero, h4] at h3
    exact one_ne_zero ((character_id (RankOne.charHom_U (fun _ _ => 0) c₀ 0)
      (show Supported (act RankOne.root) RankOne.support (1 : ℤ) [(-1, ())] from
        ⟨Or.inl rfl, Or.inr rfl⟩)).symm.trans h3)

end KacMoody.DividedPower.RankOneTests
