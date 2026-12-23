/-
Tests for the relations of the 2-category of Khovanov and Lauda as a relation datum.
-/
import Canon.KacMoody.KhovanovLaudaRelations
import Canon.KacMoody.Bubble.Sanity
import Canon.KacMoody.StandardDatum.Sanity
import Canon.KacMoody.Grading
import Canon.Lemmas.KacMoody.StandardDatum
import Canon.Lemmas.KacMoody.Brundan.InvSeries
import Canon.Lemmas.KacMoody.RankOne
import Canon.Lemmas.KacMoody.TwoColour
import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for the relations of Khovanov and Lauda

* The 2-category `KacMoody.U`: for a root datum, `⟨h_i, α_j⟩ = a_ij`, the relations
  `KacMoody.khovanovLaudaRel` are exactly the relations that present `KacMoody.U` for the matrix
  `KacMoody.standardDatum` of the Cartan datum and the bubble parameters one, the union of
  `KacMoody.coreRel` and `KacMoody.extendedRel`. The bubbles `KacMoody.cwOfDegree` and
  `KacMoody.ccwOfDegree` are the spans of diagrams `KacMoody.cwBubble` and `KacMoody.ccwBubble`
  of these relations, and their classes in `U` are the bubbles `KacMoody.U.fakeBubbles`. So
  every relator is a span of diagrams between its two words and vanishes in `U`.
* Degrees: every relator is homogeneous for the degrees of Khovanov and Lauda, and the bubbles
  `cw_n`, `ccw_n` have degree `2 d_i n`.
* Bubbles: with a number of dots that is not negative they are the dotted bubbles; the fake
  bubbles of degree zero are the identity; the infinite Grassmannian relation holds in the
  degrees with a fake bubble.
* Values: the pairs of `KacMoody.dotSplits t` are the pairs of natural numbers with sum `t`;
  the bubble relations in the regions with `λ_i = 1, 2`; the curl with a clockwise loop for
  `λ_i > 0`, `λ_i = 0` and `λ_i = -1`, and with a counterclockwise loop for `λ_i < -2` and
  `λ_i = -2`; the relation on `E_i F_i` for `λ_i ≤ 0` and `λ_i = 1`, and on `F_i E_i` for
  `λ_i = -1`; the nilHecke relations on two strands of one colour; the double crossing and the
  two triple crossings in type `B₂`; the triple crossing for orthogonal or equal colours in
  type `A₃`.
* The law of a root datum: without the law `⟨h_i, α_j⟩ = a_ij` the family is empty, and the
  relation `ψ ; ψ = 0` on two strands of one colour is a member exactly under the law; for a
  root datum of type `B₂` with the weights `ℤ × ℤ` the double crossing relation is a member;
  with the rows of the Cartan matrix as simple roots, in place of its columns, the family is
  empty.
* `sl₂` and `sl₂ × sl₂`: the scalars of the two-dimensional representation of `sl₂`, and of the
  tensor product of the two-dimensional representations of the factors of `sl₂ × sl₂`, satisfy
  every relator between words that stay in the weights of the representation. So the 2-category
  presented by the relations for `sl₂` is not trivial: the identity of `E 1_{-1}` and the dot on
  it are not zero. The bubble of degree zero in the region `1` is not set equal to zero.
-/

namespace KacMoody.KhovanovLaudaRelations

universe u v w

open PresentedBicategory CategoryTheory QuantumGroup

section Series

/-- The recursive inverse series of the relations of `KacMoody.U`, with constant term one, has
the coefficients of Mathlib's inverse power series. -/
theorem invSeries_one_eq_inverseCoeff {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
    (q : ℕ → B) (n : ℕ) : invSeries k 1 q (n + 1) n = inverseCoeff q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | j
    · rw [invSeries_one_zero, map_one, Bubble.inverseCoeff_zero]
    · rw [invSeries_succ_self_right 1 1 (one_mul 1) q (Nat.succ_ne_zero j), one_smul,
        Bubble.inverseCoeff_succ]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun a ha => by
        rw [ih a (Finset.mem_range.1 ha)])

/-- The members of `KacMoody.dotSplits t` are the pairs of natural numbers with sum `t`. -/
theorem mem_dotSplits (t : ℤ) (f : ℕ × ℕ) : f ∈ dotSplits t ↔ (f.1 : ℤ) + f.2 = t := by
  rw [dotSplits]
  split_ifs with ht
  · rw [Finset.mem_antidiagonal]
    omega
  · simp only [Finset.notMem_empty, false_iff]
    omega

/-- A sum over the pairs with a prescribed integer total, by its first index. -/
theorem sum_dotSplits {M : Type*} [AddCommMonoid M] (t : ℤ) (F : ℕ → ℕ → M) :
    ∑ f ∈ dotSplits t, F f.1 f.2 =
      ∑ a ∈ Finset.range (t + 1).toNat, F a ((t + 1).toNat - 1 - a) := by
  rw [dotSplits]
  by_cases ht : 0 ≤ t
  · rw [if_pos ht, Finset.Nat.sum_antidiagonal_eq_sum_range_succ F,
      show (t + 1).toNat = t.toNat + 1 by omega]
    exact Finset.sum_congr rfl fun a _ => by rw [Nat.add_sub_cancel]
  · rw [if_neg ht, Finset.sum_empty, show (t + 1).toNat = 0 by omega, Finset.range_zero,
      Finset.sum_empty]

/-- A sum over the pairs with a prescribed integer total, by its second index. -/
theorem sum_dotSplits_swap {M : Type*} [AddCommMonoid M] (t : ℤ) (F : ℕ → ℕ → M) :
    ∑ f ∈ dotSplits t, F f.1 f.2 =
      ∑ b ∈ Finset.range (t + 1).toNat, F ((t + 1).toNat - 1 - b) b := by
  rw [← sum_dotSplits t fun a b => F b a, dotSplits]
  split_ifs
  · exact (Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => F p.1 p.2)).symm
  · rfl

/-- A sum over the triples with a prescribed integer total, by its first two indices. -/
theorem sum_dotSplits_antidiagonal {M : Type*} [AddCommMonoid M] (t : ℤ) (F : ℕ → ℕ → ℕ → M) :
    ∑ f ∈ dotSplits t, ∑ g ∈ Finset.antidiagonal f.2, F f.1 g.1 g.2 =
      ∑ a ∈ Finset.range (t + 1).toNat, ∑ b ∈ Finset.range ((t + 1).toNat - a),
        F a b ((t + 1).toNat - 1 - a - b) := by
  rw [sum_dotSplits t fun a s => ∑ g ∈ Finset.antidiagonal s, F a g.1 g.2]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a < (t + 1).toNat := Finset.mem_range.1 ha
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (F a),
    show ((t + 1).toNat - 1 - a).succ = (t + 1).toNat - a by omega]

end Series

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (C : CartanDatum I)

section Link

/-- The bubble `cw_n(i, λ)` is the span of diagrams `KacMoody.cwBubble` of the relations of
`KacMoody.U`, with the bubble parameters one. -/
theorem cwOfDegree_eq_cwBubble (lam : X) (i : I) (n : ℕ) :
    cwOfDegree k α h lam i n = cwBubble k α h (fun _ _ => 1) lam i n := by
  rw [cwOfDegree, cwBubble]
  split_ifs
  · rfl
  · rw [Units.val_one, invSeries_one_eq_inverseCoeff]

/-- The bubble `ccw_n(i, λ)` is the span of diagrams `KacMoody.ccwBubble` of the relations of
`KacMoody.U`, with the bubble parameters one. -/
theorem ccwOfDegree_eq_ccwBubble (lam : X) (i : I) (n : ℕ) :
    ccwOfDegree k α h lam i n = ccwBubble k α h (fun _ _ => 1) lam i n := by
  rw [ccwOfDegree, ccwBubble]
  split_ifs
  · rfl
  · rw [inv_one, Units.val_one, invSeries_one_eq_inverseCoeff]

/-- The sum of the clockwise curl relation, in the form of `KacMoody.extendedRel`. -/
theorem sum_curl_cw (lam : X) (i : I) :
    ∑ f ∈ dotSplits (-h i lam), gen k α lam [] (Gen.dot i) [] ^ f.1 *
        whisk k [(1, i)] [] (cwOfDegree k α h lam i f.2) =
      ∑ f ∈ Finset.range (1 - h i lam).toNat,
        gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
          whisk k [(1, i)] [] (cwBubble k α h (fun _ _ => 1) lam i f) := by
  rw [sum_dotSplits_swap (-h i lam) fun a b => gen k α lam [] (Gen.dot i) [] ^ a *
    whisk k [(1, i)] [] (cwOfDegree k α h lam i b), show -h i lam + 1 = 1 - h i lam by ring]
  exact Finset.sum_congr rfl fun f _ => by rw [cwOfDegree_eq_cwBubble]

/-- The sum of the counterclockwise curl relation, in the form of `KacMoody.extendedRel`. -/
theorem sum_curl_ccw (hα : ∀ i, h i (α i) = 2) (lam : X) (i : I) :
    ∑ f ∈ dotSplits (h i lam + 2),
        whisk k [] [(1, i)] (ccwOfDegree k α h (lam + α i) i f.2) *
          gen k α lam [] (Gen.dot i) [] ^ f.1 =
      ∑ g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat,
        whisk k [] [(1, i)] (ccwBubble k α h (fun _ _ => 1) (act α (1, i) lam) i g) *
          gen k α lam [] (Gen.dot i) [] ^ ((h i (act α (1, i) lam) + 1).toNat - 1 - g) := by
  rw [sum_dotSplits_swap (h i lam + 2) fun a b =>
    whisk k [] [(1, i)] (ccwOfDegree k α h (lam + α i) i b) * gen k α lam [] (Gen.dot i) [] ^ a,
    act_one, map_add, hα]
  exact Finset.sum_congr rfl fun f _ => by rw [ccwOfDegree_eq_ccwBubble]

/-- The sum of the relation on `E_i F_i`, in the form of `KacMoody.extendedRel`. -/
theorem sum_decomp_EF (lam : X) (i : I) :
    ∑ f ∈ dotSplits (h i lam - 1), ∑ g ∈ Finset.antidiagonal f.2,
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ f.1 * gen k α lam [] (Gen.counit i) [] *
          ccwOfDegree k α h lam i g.1 * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ g.2 =
      ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
          ccwBubble k α h (fun _ _ => 1) lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) := by
  rw [sum_dotSplits_antidiagonal (h i lam - 1) fun a b c =>
    gen k α lam [] (Gen.dot i) [(-1, i)] ^ a * gen k α lam [] (Gen.counit i) [] *
      ccwOfDegree k α h lam i b * gen k α lam [] (Gen.lunit i) [] *
      gen k α lam [] (Gen.dot i) [(-1, i)] ^ c, sub_add_cancel]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [ccwOfDegree_eq_ccwBubble]

/-- The sum of the relation on `F_i E_i`, in the form of `KacMoody.extendedRel`. -/
theorem sum_decomp_FE (lam : X) (i : I) :
    ∑ f ∈ dotSplits (-h i lam - 1), ∑ g ∈ Finset.antidiagonal f.2,
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ f.1 * gen k α lam [] (Gen.lcounit i) [] *
          cwOfDegree k α h lam i g.1 * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g.2 =
      ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
          cwBubble k α h (fun _ _ => 1) lam i g₂ * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) := by
  rw [sum_dotSplits_antidiagonal (-h i lam - 1) fun a b c =>
    gen k α lam [(-1, i)] (Gen.dot i) [] ^ a * gen k α lam [] (Gen.lcounit i) [] *
      cwOfDegree k α h lam i b * gen k α lam [] (Gen.unit i) [] *
      gen k α lam [(-1, i)] (Gen.dot i) [] ^ c, sub_add_cancel]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [cwOfDegree_eq_cwBubble]

/-- The divided difference of `Q i j` vanishes unless `i ≠ j` and `a_ij ≠ 0`. -/
theorem divDiff_standardDatum_of_not {A : Type*} [Semiring A] [Algebra k A] {i j : I}
    (hc : ¬(i ≠ j ∧ C.cartan i j ≠ 0)) (x y z : A) :
    KLRAlgebra.divDiff (standardDatum k C i j) 1 x y z = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [StandardDatumTest.standardDatum_self]
    simp [KLRAlgebra.divDiff]
  · exact StandardDatumTest.divDiff_standardDatum_of_cartan_eq_zero k C hij
      (not_not.1 fun h0 => hc ⟨hij, h0⟩) 1 x y z

/-- For a root datum, with `⟨h_i, α_j⟩ = a_ij`, the relations of Khovanov and Lauda are the
relations that present the 2-category `KacMoody.U` for the matrix `KacMoody.standardDatum` of the
Cartan datum and the bubble parameters one: the common relations `KacMoody.coreRel` together with
the relations `KacMoody.extendedRel`. -/
theorem khovanovLaudaRel_eq_coreRel_union_extendedRel (hα : ∀ i j, h i (α j) = C.cartan i j)
    (lam : X) (x y : List (Letter I)) :
    khovanovLaudaRel k α h C lam x y =
      coreRel k α (standardDatum k C) lam x y ∪
        extendedRel k α h (fun _ _ => 1) lam x y := by
  have hα' : ∀ i, h i (α i) = 2 := fun i => (hα i i).trans (C.cartan_diag i)
  ext ρ
  constructor
  · rintro ⟨-, ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, h0, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, h0, rfl, rfl, rfl⟩ |
      ⟨i, j, l, hc, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, h0, rfl, rfl, rfl⟩⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩)))))))))
    · exact Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, by rw [Units.val_one, map_one]⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, by rw [inv_one, Units.val_one, map_one]⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by rw [sum_curl_cw]⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by rw [sum_curl_ccw k α h hα']⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by rw [sum_decomp_EF]⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (⟨i, rfl, rfl, by rw [sum_decomp_FE]⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))))
    · exact Or.inl (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))
    · exact Or.inl (Or.inl ⟨i, i, rfl, rfl, by rw [StandardDatumTest.standardDatum_self, KLRAlgebra.evalTwo_zero, sub_zero]⟩)
    · exact Or.inl (Or.inl ⟨i, j, rfl, rfl, by
        rw [StandardDatumTest.standardDatum_of_cartan_eq_zero k C hij.symm
          ((StandardDatumTest.cartan_eq_zero_comm C i j).1 h0), KLRAlgebra.evalTwo_one]⟩)
    · exact Or.inl (Or.inl ⟨i, j, rfl, rfl, by
        rw [StandardDatumTest.standardDatum_of_cartan_ne_zero k C hij.symm
          (mt (StandardDatumTest.cartan_eq_zero_comm C i j).2 h0), evalTwo_pow_add_pow]
        exact congrArg _ (add_comm _ _)⟩)
    · by_cases hil : i = l
      · subst hil
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, by rw [divDiff_standardDatum_of_not k C (fun e => (hc.resolve_left (not_not.2 rfl)).elim (fun e' => e.1 e') fun e' => e.2 e'), sub_zero]⟩)))))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hil, rfl, rfl, rfl⟩))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, by rw [StandardDatumTest.standardDatum_of_cartan_ne_zero k C hij h0, divDiff_pow_add_pow]⟩)))))))
  · intro hρ
    refine And.intro hα ?_
    revert hρ
    rintro ((⟨i, j, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩) |
      (⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩))
    · by_cases hij : i = j
      · subst hij
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by rw [StandardDatumTest.standardDatum_self, KLRAlgebra.evalTwo_zero, sub_zero]⟩))))))))))))))))))))
      · by_cases h0 : C.cartan i j = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, h0, rfl, rfl, by
          rw [StandardDatumTest.standardDatum_of_cartan_eq_zero k C (Ne.symm hij)
            ((StandardDatumTest.cartan_eq_zero_comm C i j).1 h0),
            KLRAlgebra.evalTwo_one]⟩)))))))))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, h0, rfl, rfl, by
          rw [StandardDatumTest.standardDatum_of_cartan_ne_zero k C (Ne.symm hij)
            (mt (StandardDatumTest.cartan_eq_zero_comm C i j).2 h0), evalTwo_pow_add_pow]
          exact congrArg _ (add_comm _ _)⟩))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, Or.inl hil, rfl, rfl, rfl⟩)))))))))))))))))))))))
    · by_cases hc : i ≠ j ∧ C.cartan i j ≠ 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i, j, hc.1, hc.2, rfl, rfl, by rw [StandardDatumTest.standardDatum_of_cartan_ne_zero k C hc.1 hc.2, divDiff_pow_add_pow]⟩))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, i, Or.inr (by by_contra e; exact hc ⟨fun e' => e (Or.inl e'), fun e' => e (Or.inr e')⟩), rfl, rfl, by rw [divDiff_standardDatum_of_not k C hc, sub_zero]⟩)))))))))))))))))))))))
    · exact Or.inl ⟨i, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, by rw [Units.val_one, map_one]⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, by rw [inv_one, Units.val_one, map_one]⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by rw [sum_curl_cw]⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by rw [sum_curl_ccw k α h hα']⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by rw [sum_decomp_EF]⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by rw [sum_decomp_FE]⟩)))))))))))

end Link

section Consequences

/-- For a root datum, every relation of Khovanov and Lauda is a span of diagrams between its two
words, for the sources and targets of the generating 2-morphisms of `KacMoody.U`: none is
ignored by a presentation. -/
theorem khovanovLaudaRel_subset_cells (lam : X)
    (x y : List (Letter I)) {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ khovanovLaudaRel k α h C lam x y) :
    ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y := by
  have hα : ∀ i j, h i (α j) = C.cartan i j := hρ.1
  rw [khovanovLaudaRel_eq_coreRel_union_extendedRel k α h C hα] at hρ
  exact hρ.elim (coreRel_subset_cells _ lam x y) (extendedRel_subset_cells h _ lam x y)

/-- For a root datum, the relations of Khovanov and Lauda hold in `KacMoody.U` for the matrix of
the Cartan datum and the bubble parameters one: the class of every relator between the words of
two 1-morphisms is zero. -/
theorem khovanovLaudaRel_eq_zero_in_U
    [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)]
    {a b : U k α h (standardDatum k C) fun _ _ => 1} (f g : a ⟶ b)
    (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hρ : ρ ∈ khovanovLaudaRel k α h C a.as f.1 g.1) :
    ∃ hm : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        a.as f.1 g.1, cell f g ρ hm = (0 : f ⟶ g) := by
  have hα : ∀ i j, h i (α j) = C.cartan i j := hρ.1
  have hm := khovanovLaudaRel_subset_cells k α h C a.as f.1 g.1 hρ
  rw [khovanovLaudaRel_eq_coreRel_union_extendedRel k α h C hα] at hρ
  exact ⟨hm, cell_eq_zero_iff.2 (mem_ideal_of_mem hρ hm)⟩

/-- For a root datum of type `(I, ·)`, with `⟨h_i, α_j⟩ = a_ij`, every relation of Khovanov and
Lauda is homogeneous for their grading: a dot on `E_i` has degree `i · i = 2 d_i`, a crossing of
`E_i` and `E_j` has degree `-(i · j)`, the cups and caps `η_{i,λ}` and `ε'_{i,λ}` have degree
`d_i (1 + λ_i)`, and `ε_{i,λ}` and `η'_{i,λ}` have degree `d_i (1 - λ_i)`. -/
theorem khovanovLaudaRel_homogeneous (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X)
    (x y : List (Letter I)) {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ khovanovLaudaRel k α h C lam x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n := by
  rw [khovanovLaudaRel_eq_coreRel_union_extendedRel k α h C hα] at hρ
  exact hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C (standardDatum_isWeightedHomogeneous k C))
      (StandardDatumTest.standardDatum_self k C) lam x y)
    (extendedRel_homogeneous hα _ lam x y)

/-- The bubbles `cw_n(i, λ)` and `ccw_n(i, λ)`, fake or not, have degree `2 d_i n`. -/
theorem ofDegree_mem_homogeneousPart (lam : X) (i : I) (n : ℕ) :
    cwOfDegree k α h lam i n ∈
        PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) (2 * (C.d i : ℤ) * n) ∧
      ccwOfDegree k α h lam i n ∈
        PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) (2 * (C.d i : ℤ) * n) := by
  rw [cwOfDegree_eq_cwBubble, ccwOfDegree_eq_ccwBubble]
  exact ⟨cwBubble_mem_homogeneousPart _ lam i n, ccwBubble_mem_homogeneousPart _ lam i n⟩

end Consequences

section Bubbles

/-- When the number of dots is not negative, `cw_n(i, λ)` is the clockwise bubble with
`λ_i - 1 + n` dots and `ccw_n(i, λ)` is the counterclockwise bubble with `-λ_i - 1 + n` dots. -/
theorem ofDegree_of_nonneg (lam : X) (i : I) (n : ℕ) :
    (0 ≤ h i lam - 1 + n →
        cwOfDegree k α h lam i n = bubbleCW k α lam i (h i lam - 1 + n).toNat) ∧
      (0 ≤ -h i lam - 1 + n →
        ccwOfDegree k α h lam i n = bubbleCCW k α lam i (-h i lam - 1 + n).toNat) :=
  ⟨fun hn => if_pos hn, fun hn => if_pos hn⟩

/-- The fake bubbles of degree zero are the identity: `cw_0(i, λ) = 1` when `λ_i ≤ 0`, and
`ccw_0(i, λ) = 1` when `λ_i ≥ 0`; both when `λ_i = 0`. -/
theorem ofDegree_zero (lam : X) (i : I) :
    (h i lam ≤ 0 → cwOfDegree k α h lam i 0 = 1) ∧
      (0 ≤ h i lam → ccwOfDegree k α h lam i 0 = 1) := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · rw [cwOfDegree, if_neg (by rw [Nat.cast_zero]; omega), Bubble.inverseCoeff_zero]
  · rw [ccwOfDegree, if_neg (by rw [Nat.cast_zero]; omega), Bubble.inverseCoeff_zero]

/-- The infinite Grassmannian relation in the degrees with a fake clockwise bubble: in a region
with `λ_i = -d ≤ 0` and for `1 ≤ t ≤ d`, the sum of the `cw_f(i, λ) ; ccw_{t-f}(i, λ)` over
`f < t`, in which the `ccw` are dotted bubbles, plus `cw_t(i, λ)` is zero. -/
theorem cwOfDegree_add_sum (lam : X) (i : I) (d : ℕ) (hd : h i lam = -d) (t : ℕ) (ht : 1 ≤ t)
    (htd : t ≤ d) :
    cwOfDegree k α h lam i t +
      ∑ f ∈ Finset.range t, cwOfDegree k α h lam i f * ccwOfDegree k α h lam i (t - f) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have e : ∀ f ∈ Finset.range (j + 1),
      cwOfDegree k α h lam i f * ccwOfDegree k α h lam i (j + 1 - f) =
        invSeries k 1 (fun g => bubbleCCW k α lam i (-h i lam - 1 + g).toNat) (f + 1) f *
          bubbleCCW k α lam i (-h i lam - 1 + ((j + 1 - f : ℕ) : ℤ)).toNat := fun f hf => by
    have hf' : f < j + 1 := Finset.mem_range.1 hf
    rw [cwOfDegree, if_neg (by omega), ccwOfDegree, if_pos (by omega),
      invSeries_one_eq_inverseCoeff]
  rw [Finset.sum_congr rfl e, cwOfDegree, if_neg (by omega), ← invSeries_one_eq_inverseCoeff (k := k),
    invSeries_succ_self k 1 _ (Nat.succ_ne_zero j), one_smul]
  exact neg_add_cancel _

/-- The infinite Grassmannian relation in the degrees with a fake counterclockwise bubble: in a
region with `λ_i = d ≥ 0` and for `1 ≤ t ≤ d`, the sum of the `ccw_f(i, λ) ; cw_{t-f}(i, λ)` over
`f < t`, in which the `cw` are dotted bubbles, plus `ccw_t(i, λ)` is zero. -/
theorem ccwOfDegree_add_sum (lam : X) (i : I) (d : ℕ) (hd : h i lam = d) (t : ℕ) (ht : 1 ≤ t)
    (htd : t ≤ d) :
    ccwOfDegree k α h lam i t +
      ∑ f ∈ Finset.range t, ccwOfDegree k α h lam i f * cwOfDegree k α h lam i (t - f) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have e : ∀ f ∈ Finset.range (j + 1),
      ccwOfDegree k α h lam i f * cwOfDegree k α h lam i (j + 1 - f) =
        invSeries k 1 (fun g => bubbleCW k α lam i (h i lam - 1 + g).toNat) (f + 1) f *
          bubbleCW k α lam i (h i lam - 1 + ((j + 1 - f : ℕ) : ℤ)).toNat := fun f hf => by
    have hf' : f < j + 1 := Finset.mem_range.1 hf
    rw [ccwOfDegree, if_neg (by omega), cwOfDegree, if_pos (by omega),
      invSeries_one_eq_inverseCoeff]
  rw [Finset.sum_congr rfl e, ccwOfDegree, if_neg (by omega),
    ← invSeries_one_eq_inverseCoeff (k := k),
    invSeries_succ_self k 1 _ (Nat.succ_ne_zero j), one_smul]
  exact neg_add_cancel _

/-- In `KacMoody.U` for the matrix of the Cartan datum and the bubble parameters one, the classes
of the bubbles `cw_n(i, λ)` and `ccw_n(i, λ)` are the bubbles of degree `2 d_i n` of
`KacMoody.U.fakeBubbles`. -/
theorem U_fakeBubbles_eq_cell_ofDegree (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsBubbleCompatible α h Q fun _ _ => 1)] (i : I) (lam : X) (n : ℕ) :
    U.fakeBubbles k α h Q (fun _ _ => 1) i lam n =
      (cell (𝟙 (U.obj k α h Q (fun _ _ => 1) lam)) (𝟙 (U.obj k α h Q (fun _ _ => 1) lam))
          (cwOfDegree k α h lam i n)
          (cwOfDegree_eq_cwBubble k α h lam i n ▸ cwBubble_mem_cells h _ lam i n),
        cell (𝟙 (U.obj k α h Q (fun _ _ => 1) lam)) (𝟙 (U.obj k α h Q (fun _ _ => 1) lam))
          (ccwOfDegree k α h lam i n)
          (ccwOfDegree_eq_ccwBubble k α h lam i n ▸ ccwBubble_mem_cells h _ lam i n)) := by
  rw [Bubble.U_fakeBubbles_eq_bubble]
  exact Prod.ext
    (cell_congr (by rw [inv_one, Units.val_one, one_smul, cwOfDegree_eq_cwBubble]))
    (cell_congr (by rw [Units.val_one, one_smul, ccwOfDegree_eq_ccwBubble]))

end Bubbles

section Values

/-- In a region with `λ_i = 1` the clockwise bubble of colour `i` without dots is set equal to
the identity, and in a region with `λ_i = 2` it is set equal to zero. -/
theorem bubbleCW_zero_mem (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i : I) :
    (h i lam = 1 → bubbleCW k α lam i 0 - 1 ∈ khovanovLaudaRel k α h C lam [] []) ∧
      (h i lam = 2 → bubbleCW k α lam i 0 ∈ khovanovLaudaRel k α h C lam [] []) := by
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · exact And.intro hα <|
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, 0, by rw [hl]; rfl, rfl, rfl, rfl⟩)))))
  · exact And.intro hα <|
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, 0, by rw [hl]; decide, rfl, rfl, rfl⟩))))

/-- In a region with `λ_i > 0` the sum of the relation for the curl with a clockwise loop is
empty: the curl is set equal to zero. -/
theorem curl_cw_mem_of_pos (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i : I)
    (hl : 0 < h i lam) :
    gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
        gen k α lam [(1, i)] (Gen.counit i) [] ∈
      khovanovLaudaRel k α h C lam [(1, i)] [(1, i)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨i, rfl, rfl, ?_⟩))))))))
  rw [dotSplits, if_neg (by omega), Finset.sum_empty, add_zero]

/-- In a region with `λ_i = 0` the sum of the relation for the curl with a clockwise loop is the
strand without dots next to the fake bubble `cw_0 = 1`: the curl is set equal to minus the
identity. -/
theorem curl_cw_add_one_mem (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i : I)
    (hl : h i lam = 0) :
    gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
        gen k α lam [(1, i)] (Gen.counit i) [] + 1 ∈
      khovanovLaudaRel k α h C lam [(1, i)] [(1, i)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨i, rfl, rfl, ?_⟩))))))))
  rw [dotSplits, hl, neg_zero, if_pos le_rfl, Int.toNat_zero, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, pow_zero, one_mul, (ofDegree_zero k α h lam i).1 hl.le, map_one]

/-- In a region with `λ_i = -1` the relation for the curl with a clockwise loop involves the fake
bubble `cw_1`, minus the counterclockwise bubble with one dot: the curl is set equal to that
bubble on the right of the strand minus the strand with one dot. -/
theorem curl_cw_fake_mem (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i : I)
    (hl : h i lam = -1) :
    gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
        gen k α lam [(1, i)] (Gen.counit i) [] +
      (gen k α lam [] (Gen.dot i) [] - whisk k [(1, i)] [] (bubbleCCW k α lam i 1)) ∈
      khovanovLaudaRel k α h C lam [(1, i)] [(1, i)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨i, rfl, rfl, ?_⟩))))))))
  have e0 : cwOfDegree k α h lam i 0 = 1 := (ofDegree_zero k α h lam i).1 (by omega)
  have e1 : cwOfDegree k α h lam i 1 = -bubbleCCW k α lam i 1 := by
    rw [cwOfDegree, if_neg (by rw [hl]; decide), Bubble.inverseCoeff_succ, Finset.sum_range_one,
      Bubble.inverseCoeff_zero, mul_one, hl]
    rfl
  rw [dotSplits, hl, neg_neg, if_pos (by decide), show (1 : ℤ).toNat = 1 from rfl,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
    Finset.sum_pair (by decide), pow_zero, one_mul, pow_one, e0, e1, map_neg, map_one, mul_one]
  abel

/-- In a region with `λ_i < -2` the sum of the relation for the curl with a counterclockwise loop
is empty: the curl is set equal to zero. -/
theorem curl_ccw_mem_of_lt (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i : I)
    (hl : h i lam < -2) :
    gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
        gen k α lam [] (Gen.lcounit i) [(1, i)] ∈
      khovanovLaudaRel k α h C lam [(1, i)] [(1, i)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨i, rfl, rfl, ?_⟩)))))))))
  rw [dotSplits, if_neg (by omega), Finset.sum_empty, sub_zero]

/-- In a region with `λ_i = -2` the region on the left of the strand has `(λ + α_i)_i = 0`, and
the sum of the relation for the curl with a counterclockwise loop is the fake bubble `ccw_0 = 1`
of that region next to the strand without dots: the curl is set equal to the identity. -/
theorem curl_ccw_sub_one_mem (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i : I)
    (hl : h i lam = -2) :
    gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
        gen k α lam [] (Gen.lcounit i) [(1, i)] - 1 ∈
      khovanovLaudaRel k α h C lam [(1, i)] [(1, i)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨i, rfl, rfl, ?_⟩)))))))))
  have h0 : h i (lam + α i) = 0 := by rw [map_add, hα i i, C.cartan_diag, hl]; rfl
  rw [dotSplits, hl, show (-2 : ℤ) + 2 = 0 from rfl, if_pos le_rfl, Int.toNat_zero,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, pow_zero, mul_one,
    (ofDegree_zero k α h (lam + α i) i).2 h0.ge, map_one]

/-- In a region with `λ_i ≤ 0` the sum of the relation on `E_i F_i` is empty: the identity of
`E_i F_i 1_λ` is set equal to minus the composite of the two sideways crossings. -/
theorem decomp_EF_mem_of_nonpos (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i : I)
    (hl : h i lam ≤ 0) :
    1 + sigma k α lam i i * sigma' k α lam i i ∈
      khovanovLaudaRel k α h C lam [(1, i), (-1, i)] [(1, i), (-1, i)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨i, rfl, rfl, ?_⟩))))))))))
  rw [dotSplits, if_neg (by omega), Finset.sum_empty, sub_zero]

/-- In a region with `λ_i = 1` the sum of the relation on `E_i F_i` has one term, the cap `ε`
followed by the fake bubble `ccw_0 = 1` and the cup `η'`, without dots. -/
theorem decomp_EF_mem_of_eq_one (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i : I)
    (hl : h i lam = 1) :
    1 + sigma k α lam i i * sigma' k α lam i i -
        gen k α lam [] (Gen.counit i) [] * gen k α lam [] (Gen.lunit i) [] ∈
      khovanovLaudaRel k α h C lam [(1, i), (-1, i)] [(1, i), (-1, i)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨i, rfl, rfl, ?_⟩))))))))))
  rw [dotSplits, hl, sub_self, if_pos le_rfl, Int.toNat_zero, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, pow_zero, one_mul,
    mul_one, (ofDegree_zero k α h lam i).2 (by omega), mul_one]

/-- In a region with `λ_i = -1` the sum of the relation on `F_i E_i` has one term, the cap `ε'`
followed by the fake bubble `cw_0 = 1` and the cup `η`, without dots. -/
theorem decomp_FE_mem_of_eq_neg_one (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i : I)
    (hl : h i lam = -1) :
    1 + sigma' k α lam i i * sigma k α lam i i -
        gen k α lam [] (Gen.lcounit i) [] * gen k α lam [] (Gen.unit i) [] ∈
      khovanovLaudaRel k α h C lam [(-1, i), (1, i)] [(-1, i), (1, i)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨i, rfl, rfl, ?_⟩)))))))))))
  rw [dotSplits, hl, show (- -1 : ℤ) - 1 = 0 from rfl, if_pos le_rfl, Int.toNat_zero,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, pow_zero, one_mul, mul_one, (ofDegree_zero k α h lam i).1 (by omega),
    mul_one]

/-- The nilHecke relations on two strands of one colour `i`, in every region: a dot passes
through the crossing at the cost of the identity, with `y₁ ; ψ₁ - ψ₁ ; y₂ = 1` and
`y₂ ; ψ₁ - ψ₁ ; y₁ = -1`, and the crossing squares to zero. -/
theorem nilHecke_mem (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i : I) :
    gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [] -
          gen k α lam [] (Gen.cross i i) [] * gen k α lam [(1, i)] (Gen.dot i) [] - 1 ∈
        khovanovLaudaRel k α h C lam [(1, i), (1, i)] [(1, i), (1, i)] ∧
      gen k α lam [(1, i)] (Gen.dot i) [] * gen k α lam [] (Gen.cross i i) [] -
          gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.dot i) [(1, i)] + 1 ∈
        khovanovLaudaRel k α h C lam [(1, i), (1, i)] [(1, i), (1, i)] ∧
      gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) [] ∈
        khovanovLaudaRel k α h C lam [(1, i), (1, i)] [(1, i), (1, i)] := by
  refine ⟨?_, ?_, ?_⟩
  · exact And.intro hα <|
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, rfl, rfl, rfl⟩))))))))))))))))))
  · exact And.intro hα <|
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, rfl, rfl, rfl⟩)))))))))))))))))))
  · exact And.intro hα <|
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, rfl, rfl, rfl⟩))))))))))))))))))))

/-- Type `B₂`, with `a_01 = -2` and `a_10 = -1`: two strands coloured `0, 1` that cross twice
give `Q_01(y₁, y₂)`, two dots on the first strand plus one dot on the second. -/
theorem typeB2_double_crossing_mem (α : Fin 2 → X) (h : Fin 2 → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = CartanDatum.typeB2.cartan i j) (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [] * gen k α lam [] (Gen.cross 1 0) [] -
        (gen k α lam [] (Gen.dot 0) [(1, 1)] ^ 2 + gen k α lam [(1, 0)] (Gen.dot 1) []) ∈
      khovanovLaudaRel k α h CartanDatum.typeB2 lam [(1, 0), (1, 1)] [(1, 0), (1, 1)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨0, 1, by decide, by decide, rfl, rfl, ?_⟩))))))))))))))))))))))
  rw [show (-CartanDatum.typeB2.cartan 0 1).toNat = 2 by decide,
    show (-CartanDatum.typeB2.cartan 1 0).toNat = 1 by decide, pow_one]

/-- Type `B₂`: on three strands coloured `0, 1, 0` the two ways of crossing all the strands
differ by `y₁ + y₃`, minus the value of `(Q_01(y₃, y₂) - Q_01(y₁, y₂)) / (y₁ - y₃)`. -/
theorem typeB2_braid_mem (α : Fin 2 → X) (h : Fin 2 → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = CartanDatum.typeB2.cartan i j) (lam : X) :
    gen k α lam [] (Gen.cross 0 1) [(1, 0)] * gen k α lam [(1, 1)] (Gen.cross 0 0) [] *
          gen k α lam [] (Gen.cross 1 0) [(1, 0)] -
        gen k α lam [(1, 0)] (Gen.cross 1 0) [] * gen k α lam [] (Gen.cross 0 0) [(1, 1)] *
          gen k α lam [(1, 0)] (Gen.cross 0 1) [] -
        (gen k α lam [(1, 0), (1, 1)] (Gen.dot 0) [] +
          gen k α lam [] (Gen.dot 0) [(1, 1), (1, 0)]) ∈
      khovanovLaudaRel k α h CartanDatum.typeB2 lam [(1, 0), (1, 1), (1, 0)]
        [(1, 0), (1, 1), (1, 0)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr ⟨0, 1, by decide, by decide, rfl, rfl, ?_⟩)))))))))))))))))))))))
  rw [show (-CartanDatum.typeB2.cartan 0 1).toNat = 2 by decide, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp

/-- Type `A₃`: on three strands coloured `0, 2, 0`, with `a_02 = 0`, the two ways of crossing all
the strands are set equal, as they are on three strands of one colour. -/
theorem typeA_braid_mem (α : Fin 3 → X) (h : Fin 3 → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = (CartanDatum.typeA 3).cartan i j) (lam : X) (j : Fin 3)
    (hj : j = 0 ∨ j = 2) :
    gen k α lam [] (Gen.cross 0 j) [(1, 0)] * gen k α lam [(1, j)] (Gen.cross 0 0) [] *
          gen k α lam [] (Gen.cross j 0) [(1, 0)] -
        gen k α lam [(1, 0)] (Gen.cross j 0) [] * gen k α lam [] (Gen.cross 0 0) [(1, j)] *
          gen k α lam [(1, 0)] (Gen.cross 0 j) [] ∈
      khovanovLaudaRel k α h (CartanDatum.typeA 3) lam [(1, 0), (1, j), (1, 0)]
        [(1, 0), (1, j), (1, 0)] := by
  refine And.intro hα <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨0, j, 0, Or.inr ?_, rfl, rfl, rfl⟩)))))))))))))))))))))))
  rcases hj with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by decide)

end Values

section Law

/-- Without the law `⟨h_i, α_j⟩ = a_ij` of a root datum the family of relations is empty. -/
theorem khovanovLaudaRel_eq_empty (hα : ¬ ∀ i j, h i (α j) = C.cartan i j) (lam : X)
    (x y : List (Letter I)) : khovanovLaudaRel k α h C lam x y = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hρ => hα hρ.1

/-- The relation `ψ ; ψ = 0` on two strands of one colour is a member of the family exactly when
`α` and `h` satisfy the law `⟨h_i, α_j⟩ = a_ij` of a root datum for the Cartan datum. -/
theorem cross_mul_cross_mem_iff (lam : X) (i : I) :
    gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) [] ∈
        khovanovLaudaRel k α h C lam [(1, i), (1, i)] [(1, i), (1, i)] ↔
      ∀ i j, h i (α j) = C.cartan i j :=
  ⟨fun hρ => hρ.1, fun hα => (nilHecke_mem k α h C hα lam i).2.2⟩

/-- The simple roots of the root datum of type `B₂` with the weights `ℤ × ℤ` and the two
coordinates for the pairings with the simple coroots: the columns `(2, -1)` and `(-2, 2)` of the
Cartan matrix. -/
def typeB2Root : Fin 2 → ℤ × ℤ :=
  ![(2, -1), (-2, 2)]

/-- The pairings with the simple coroots of the root datum of type `B₂` with the weights
`ℤ × ℤ`: the two coordinates. -/
def typeB2Coroot : Fin 2 → ℤ × ℤ →+ ℤ :=
  ![AddMonoidHom.fst ℤ ℤ, AddMonoidHom.snd ℤ ℤ]

/-- The law of a root datum for `typeB2Root` and `typeB2Coroot`: `⟨h_i, α_j⟩ = a_ij`, with
`a_01 = -2` and `a_10 = -1`. -/
theorem typeB2Coroot_typeB2Root (i j : Fin 2) :
    typeB2Coroot i (typeB2Root j) = CartanDatum.typeB2.cartan i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- For the root datum of type `B₂` with the weights `ℤ × ℤ`, whose Cartan matrix is not
symmetric, the relation `ψ ; ψ = Q_01(y₁, y₂)` for two strands coloured `0, 1` is a member of
the family in every region: two dots on the first strand plus one dot on the second. -/
theorem typeB2_datum_double_crossing_mem (lam : ℤ × ℤ) :
    gen k typeB2Root lam [] (Gen.cross 0 1) [] * gen k typeB2Root lam [] (Gen.cross 1 0) [] -
        (gen k typeB2Root lam [] (Gen.dot 0) [(1, 1)] ^ 2 +
          gen k typeB2Root lam [(1, 0)] (Gen.dot 1) []) ∈
      khovanovLaudaRel k typeB2Root typeB2Coroot CartanDatum.typeB2 lam [(1, 0), (1, 1)]
        [(1, 0), (1, 1)] :=
  typeB2_double_crossing_mem k typeB2Root typeB2Coroot typeB2Coroot_typeB2Root lam

/-- The law reads `⟨h_i, α_j⟩ = a_ij` and not `⟨h_i, α_j⟩ = a_ji`: with the rows `(2, -2)` and
`(-1, 2)` of the Cartan matrix of type `B₂` in place of its columns as simple roots, there is no
relation at all. -/
theorem typeB2_rows_eq_empty (lam : ℤ × ℤ) (x y : List (Letter (Fin 2))) :
    khovanovLaudaRel k ![((2 : ℤ), (-2 : ℤ)), (-1, 2)] typeB2Coroot CartanDatum.typeB2 lam x y =
      ∅ :=
  khovanovLaudaRel_eq_empty k _ _ _ (fun hα => absurd (hα 0 1) (by decide)) lam x y

end Law

section RankOne

open RankOne

variable {k}

/-- For `sl₂`, with the weights `ℤ`, the simple root `2` and `λ_i = λ`, the scalars of the
two-dimensional representation satisfy every relation of Khovanov and Lauda between words that
stay in the weights `-1` and `1`: a dot is any scalar `ξ`, a crossing is zero, and the cups and
caps are one. -/
theorem khovanovLaudaRel_rankOne (C : CartanDatum Unit) (ξ : k) (b : ℤ)
    (x y : List (Letter Unit)) {ρ : PreCell k (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ))}
    (hρ : ρ ∈ khovanovLaudaRel k root coroot C b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ (valLeft 1)) b ρ =
      0 := by
  rw [khovanovLaudaRel_eq_coreRel_union_extendedRel k root coroot C hρ.1] at hρ
  exact hρ.elim (fun hc => charHom_coreRel ξ _ _ _ _ b x y hc hx hy)
    (fun hl => charHom_extendedRel 1 ξ b x y hl hx hy)

/-- For `sl₂` over a non-trivial ring, the 2-category presented by the relations of Khovanov and
Lauda is not trivial: the identity 2-morphism of `E 1_{-1}` is not zero. -/
theorem presented_id_ne_zero [Nontrivial k] (C : CartanDatum Unit) :
    𝟙 (homMk [(1, ())] rfl : (mk (-1) : PresentedBicategory k (act root) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (khovanovLaudaRel k root coroot C)) ⟶ mk 1) ≠ 0 := by
  intro h0
  let a : PresentedBicategory k (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (khovanovLaudaRel k root coroot C) := mk (-1)
  let f : a ⟶ mk 1 := homMk [(1, ())] rfl
  have hf : Supported (act root) support a.as f.1 := supported_E
  have h1 := character_id (fun b x y ρ hρ _ hx hy =>
    khovanovLaudaRel_rankOne C (0 : k) b x y hρ hx hy) hf
  have h2 : (𝟙 f : f ⟶ f) = 0 := h0
  rw [h2, map_zero] at h1
  exact zero_ne_one h1

/-- For `sl₂` over a non-trivial ring, the dot on `E 1_{-1}` is not zero in the 2-category
presented by the relations of Khovanov and Lauda. -/
theorem presented_dot_ne_zero [Nontrivial k] (C : CartanDatum Unit) :
    cell (homMk [(1, ())] rfl : (mk (-1) : PresentedBicategory k (act root) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (khovanovLaudaRel k root coroot C)) ⟶ mk 1)
      (homMk [(1, ())] rfl) (gen k root (-1) [] (Gen.dot ()) [])
      (gen_dot_mem_cells (-1) [] () []) ≠ 0 := by
  intro h0
  let a : PresentedBicategory k (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (khovanovLaudaRel k root coroot C) := mk (-1)
  let f : a ⟶ mk 1 := homMk [(1, ())] rfl
  have hf : Supported (act root) support a.as f.1 := supported_E
  have h1 := character_cell (fun b x y ρ hρ _ hx hy =>
    khovanovLaudaRel_rankOne C (1 : k) b x y hρ hx hy) hf hf
    (m := gen k root (-1) [] (Gen.dot ()) []) (gen_dot_mem_cells (-1) [] () [])
  have h2 : cell f f (gen k root (-1) [] (Gen.dot ()) []) (gen_dot_mem_cells (-1) [] () []) = 0 :=
    h0
  rw [h2, map_zero] at h1
  simp [a, PresentedBicategory.as, gen, layerVal, Gen.dom, Gen.cod,
    Gen.dot, act, root, support, val] at h1

/-- For `sl₂` over a non-trivial ring, the clockwise bubble without dots in the region `1`,
which has degree zero, is not set equal to zero. -/
theorem bubbleCW_zero_notMem [Nontrivial k] (C : CartanDatum Unit) :
    bubbleCW k root 1 () 0 ∉ khovanovLaudaRel k root coroot C 1 [] [] := by
  have hc : ∀ z : ℤ, coroot () z = z := fun _ => rfl
  rintro ⟨-, ⟨_, hx, -, -⟩ | ⟨_, hx, -, -⟩ | ⟨_, hx, -, -⟩ | ⟨_, hx, -, -⟩ |
    ⟨i, m, hm, -, -, -⟩ | ⟨i, m, hm, -, -, hρ⟩ | ⟨i, m, hm, -, -, -⟩ | ⟨i, m, hm, -, -, -⟩ |
    ⟨_, hx, -, -⟩ | ⟨_, hx, -, -⟩ | ⟨_, hx, -, -⟩ | ⟨_, hx, -, -⟩ | ⟨_, hx, -, -⟩ |
    ⟨_, _, hx, -, -⟩ | ⟨_, _, _, hx, -, -⟩ | ⟨_, _, _, hx, -, -⟩ | ⟨_, _, _, hx, -, -⟩ |
    ⟨_, _, _, hx, -, -⟩ | ⟨_, hx, -, -⟩ | ⟨_, hx, -, -⟩ | ⟨_, hx, -, -⟩ |
    ⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, _, hx, -, -⟩ | ⟨_, _, _, _, hx, -, -⟩ |
    ⟨_, _, _, _, hx, -, -⟩⟩
  any_goals exact absurd hx (by simp)
  · rw [hc] at hm
    omega
  · rw [hc] at hm
    obtain rfl : m = 0 := by omega
    exact one_ne_zero (sub_eq_self.1 hρ.symm)
  · rw [hc] at hm
    omega
  · rw [hc] at hm
    omega

end RankOne

section TwoColour

open TwoColour

/-- For `sl₂ × sl₂`, with the weights `ℤ × ℤ`, the scalars of the tensor product of the
two-dimensional representations of the two factors satisfy every relation of Khovanov and Lauda
between words that stay in the four weights `(±1, ±1)`: a dot of colour `i` is any scalar `ξ i`,
the crossings of the two colours are any scalars `s i j` with product one, and the cups and caps
are one. This model sees the relations between strands of different colours. -/
theorem khovanovLaudaRel_twoColour {k : Type w} [Field k] (C : CartanDatum Bool)
    (hC : C.cartan false true = 0) (ξ : Bool → k) (s : Bool → Bool → k)
    (hs : s false true * s true false = 1) (b : ℤ × ℤ) (x y : List (Letter Bool))
    {ρ : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (LeftGen Bool (ℤ × ℤ)))}
    (hρ : ρ ∈ khovanovLaudaRel k root coroot C b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support
      (val ξ s (valLeft fun _ _ => 1)) b ρ = 0 := by
  have hC' : C.cartan true false = 0 := by
    have h1 := C.symm false true
    rw [hC, mul_zero] at h1
    have h2 := C.d_pos true
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · omega
    · exact h3
  have hQ : standardDatum k C = Q (1 : k) := by
    funext i j
    cases i <;> cases j <;> simp [standardDatum, Q, hC, hC']
  rw [khovanovLaudaRel_eq_coreRel_union_extendedRel k root coroot C hρ.1, hQ] at hρ
  exact hρ.elim (fun hc => charHom_coreRel ξ s 1 hs _ _ _ b x y hc hx hy)
    (fun hl => charHom_extendedRel ξ s 1 hs (fun _ _ => 1)
      (fun _ i j => by split_ifs <;> simp) b x y hl hx hy)

end TwoColour

end KacMoody.KhovanovLaudaRelations
