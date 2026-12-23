/-
Lines as hooks: the levels of the associated graded homology.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.LineHooks
import Canon.Lemmas.Homology.DifferentialModule
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation

/-!
# Levels of a staircase with vanishing second moment

The signed count `S i` of the generators of level at most `i` of a staircase is `0` or `1`, and
summation by parts writes the second moment as the sum of `(2 * i + 1) * ((1 - S i) - [i < 0])`,
each term of which is non-negative.  So a vanishing second moment makes `S` the step at zero: the
levels other than zero have signed count zero.  A level whose homology has dimension at most one
and whose number of generators is even has none.

## Main results

* `FarFloer.Cosmetic.levelSum_eq_zero_of_second_moment`
* `FarFloer.Cosmetic.eq_zero_of_mem_levelSupport`
-/

noncomputable section

open scoped Manifold DirectSum
open Metric (sphere)

open HeegaardFloer FloerAnalysis KnotFloer Module
open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.FloerAnalysis

namespace FarFloer.Cosmetic

/-- The odd numbers from `-2 * N + 1` to `2 * a - 1` sum to `a ^ 2 - N ^ 2`. -/
theorem sum_Ico_two_mul_add_one (N : ℕ) {a : ℤ} (ha : -(N : ℤ) ≤ a) :
    ∑ i ∈ Finset.Ico (-(N : ℤ)) a, (2 * i + 1) = a ^ 2 - (N : ℤ) ^ 2 := by
  induction a, ha using Int.leInduction with
  | base => simp
  | succ a ha ih =>
    rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one ha, ih]
    ring

variable {G : Type} [Fintype G] {M A : G → ℤ}

/-- **A vanishing second moment leaves the signed count at level zero.** -/
theorem levelSum_eq_zero_of_second_moment
    (hS : ∀ m, levelSum M A (· ≤ m) = 0 ∨ levelSum M A (· ≤ m) = 1)
    (h0 : ∑ x : G, ((M x).negOnePow : ℤ) = 1)
    (h2 : ∑ x : G, ((M x).negOnePow : ℤ) * A x ^ 2 = 0) {j : ℤ} (hj : j ≠ 0) :
    levelSum M A (· = j) = 0 := by
  classical
  set N : ℕ := Finset.univ.sup (fun x => (A x).natAbs) + j.natAbs + 1
  have hN : ∀ x, -(N : ℤ) ≤ A x ∧ A x ≤ N := fun x => by
    have : (A x).natAbs ≤ Finset.univ.sup fun x => (A x).natAbs :=
      Finset.le_sup (f := fun x => (A x).natAbs) (Finset.mem_univ x)
    omega
  have hgt : ∀ i, ∑ x : G, (if i < A x then ((M x).negOnePow : ℤ) else 0) =
      1 - levelSum M A (· ≤ i) := fun i => by
    rw [eq_sub_iff_add_eq, levelSum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans h0
    split_ifs <;> omega
  have hparts : ∑ i ∈ Finset.Ico (-(N : ℤ)) N,
      (2 * i + 1) * ((1 - levelSum M A (· ≤ i)) - if i < 0 then 1 else 0) = 0 := by
    have hrow : ∀ a : ℤ, -(N : ℤ) ≤ a → a ≤ N →
        ∑ i ∈ Finset.Ico (-(N : ℤ)) N, (if i < a then 2 * i + 1 else 0) =
          a ^ 2 - (N : ℤ) ^ 2 := fun a h h' => by
      rw [← Finset.sum_filter, show (Finset.Ico (-(N : ℤ)) N).filter (· < a) =
        Finset.Ico (-(N : ℤ)) a by ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega]
      exact sum_Ico_two_mul_add_one N h
    have hsum : ∑ i ∈ Finset.Ico (-(N : ℤ)) N, (2 * i + 1) * (1 - levelSum M A (· ≤ i)) =
        -(N : ℤ) ^ 2 := by
      simp only [← hgt, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      calc ∑ x : G, ∑ i ∈ Finset.Ico (-(N : ℤ)) N,
            (if i < A x then (2 * i + 1) * ((M x).negOnePow : ℤ) else 0)
          = ∑ x : G, (((M x).negOnePow : ℤ) * A x ^ 2 - ((M x).negOnePow : ℤ) * (N : ℤ) ^ 2) :=
            Finset.sum_congr rfl fun x _ => by
              rw [← mul_sub, ← hrow _ (hN x).1 (hN x).2, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        _ = -(N : ℤ) ^ 2 := by
              rw [Finset.sum_sub_distrib, h2, ← Finset.sum_mul, h0]
              ring
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib] at hsum ⊢
    rw [hsum, hrow 0 (by omega) (by omega)]
    ring
  have hterm : ∀ i ∈ Finset.Ico (-(N : ℤ)) N,
      0 ≤ (2 * i + 1) * ((1 - levelSum M A (· ≤ i)) - if i < 0 then 1 else 0) := fun i _ => by
    rcases hS i with h | h <;> rw [h] <;> split_ifs <;> omega
  have hstep : ∀ i ∈ Finset.Ico (-(N : ℤ)) N,
      levelSum M A (· ≤ i) = if i < 0 then 0 else 1 := fun i hi => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hparts i hi
    rcases mul_eq_zero.1 h with h | h
    · omega
    · split_ifs at h ⊢ <;> omega
  rw [levelSum_eq_sub, hstep j (Finset.mem_Ico.2 (by omega)),
    hstep (j - 1) (Finset.mem_Ico.2 (by omega))]
  split_ifs <;> omega

/-- Homology of dimension at most one of an even number of generators vanishes. -/
theorem finrank_differentialHomology_eq_zero {α : Type*} [Finite α]
    {δ : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)} (hd : δ ∘ₗ δ = 0) (heven : Even (Nat.card α))
    (hle : finrank (ZMod 2) (differentialHomology δ) ≤ 1) :
    finrank (ZMod 2) (differentialHomology δ) = 0 := by
  have := Fintype.ofFinite α
  have h : finrank (ZMod 2) (differentialHomology δ) +
      2 * finrank (ZMod 2) (LinearMap.range δ) = Fintype.card α :=
    (DifferentialModule.finrank_homology_add δ hd).trans (finrank_finsupp_self (ZMod 2))
  rw [Nat.card_eq_fintype_card] at heven
  obtain ⟨k, hk⟩ := heven
  omega

/-- A level without signed count has an even number of generators. -/
theorem even_natCard_of_levelSum_eq_zero {j : ℤ} (h : levelSum M A (· = j) = 0) :
    Even (Nat.card {x : G // A x = j}) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← ZMod.natCast_eq_zero_iff_even]
  have : ((levelSum M A (· = j) : ℤ) : ZMod 2) = 0 := by rw [h, Int.cast_zero]
  rw [← this, levelSum, Int.cast_sum, Finset.cast_card]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases Int.units_eq_one_or (M x).negOnePow with h' | h' <;> rw [h'] <;> decide

variable {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A staircase with vanishing second moment has its associated graded homology at level
zero.** -/
theorem eq_zero_of_mem_levelSupport (h : Surgery.IsStaircaseOf K D A M)
    (h2 : ∑ x : G, ((M x).negOnePow : ℤ) * A x ^ 2 = 0) {t : ℤ}
    (ht : t ∈ FloerAnalysis.Grid.levelSupport
      (Surgery.columnComplex D A M h.sq h.fil h.deg)) : t = 0 := by
  by_contra ht0
  set P := regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t}
  have := finite_point (A := A) (G := G) 0 t
  have hcard : Even (Nat.card (P : Set (G × ℤ))) := by
    let e : (P : Set (G × ℤ)) ≃ {x : G // A x = t} :=
      { toFun := fun p => ⟨(p : G × ℤ).1, by
          have h1 : (p : G × ℤ).2 = 0 := p.2.1
          have h2 : (p : G × ℤ).2 + A (p : G × ℤ).1 = t := p.2.2
          omega⟩
        invFun := fun x => ⟨(x.1, 0), rfl, show (0 : ℤ) + A x.1 = t by rw [zero_add]; exact x.2⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.1.symm)
        right_inv := fun x => rfl }
    rw [Nat.card_congr e]
    exact even_natCard_of_levelSum_eq_zero (levelSum_eq_zero_of_second_moment
      (levelSum_le_eq_zero_or_one h.sq h.fil h.shift h.deg h.hook h.sum_negOnePow)
      h.sum_negOnePow h2 ht0)
  have hd : projection D P P ∘ₗ projection D P P = 0 :=
    projection_comp_self h.sq fun p hp r hr y h1 h2 => by
      have := h.fil _ _ h1
      have := h.fil _ _ h2
      simp only [P, regionBasis, Set.mem_ofPred_eq] at hp hr ⊢
      omega
  have hzero : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t} = 0 :=
    finrank_differentialHomology_eq_zero hd hcard
      (finrank_homology_point_le_one h.sq h.fil h.shift h.hook t)
  obtain ⟨n, E, hE⟩ := h.model.1
  obtain ⟨m, rfl⟩ := hE.exists_add_two
  obtain ⟨d, hd'⟩ :=
    (FloerAnalysis.Grid.mem_levelSupport_iff_gridHomology h.model hE 0 t).1 ht
  obtain ⟨e⟩ := Surgery.nonempty_directSum_gridHomology_equiv_levelPiece
    (C := Surgery.columnComplex D A M h.sq h.fil h.deg) 0 hE.comp_eq (h.model.2 _ E hE 0) t
  have := finite_differentialHomology (levelComponent A A {t} (Surgery.columnDifferential D))
  have hsub : Subsingleton
      (differentialHomology (levelComponent A A {t} (Surgery.columnDifferential D))) :=
    Module.finrank_zero_iff.1 ((Surgery.finrank_levelPiece_columnComplex D A t).trans hzero)
  have : Subsingleton (⨁ i : ℤ, E.gridHomology (ZMod 2) (fun _ => 1) {0} i fun _ => (t : ℚ)) :=
    @Function.Injective.subsingleton _ _ _ e.injective hsub
  exact not_subsingleton_iff_nontrivial.2 hd'
    (DirectSum.of_injective (β := fun i : ℤ =>
      E.gridHomology (ZMod 2) (fun _ => 1) {0} i fun _ => (t : ℚ)) d).subsingleton

end FarFloer.Cosmetic

end
