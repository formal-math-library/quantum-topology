/-
The differential of observables at one scale, on products of series.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Defs
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.SecondOrder

/-!
# The differential at one scale and products

At one scale `Q + {A, -}_K + ħ Δ_K` is a derivation of the product of series of observables up to
`ħ` times the cross terms of the two factors at the kernel `K`.

## Main results

* `BVTheory.scaleDifferential_congr`: what a coefficient of the differential sees.
* `BVTheory.scaleDifferential_seriesObservableMul`: the Leibniz rule with cross terms.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {Q : FieldOp E} {K : Kernel E 2} {A J O X Y : Series E} {p q : ℤ}

/-- The coefficient at `ħ^i` of degree `m` sees orders up to `i` and degrees up to `m + 2`. -/
theorem scaleDifferential_congr {O' : Series E} {i m : ℕ}
    (h : ∀ j ≤ i, ∀ l ≤ m + 2, O j l = O' j l) :
    scaleDifferential Q K A O i m = scaleDifferential Q K A O' i m := by
  refine onSmooth_congr fun w _ => ?_
  simp only [regularisedBracket, seriesCross_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg Neg.neg ?_)) ?_
  · rw [h i le_rfl m (by omega)]
  · refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun a _ => ?_
    have hr' := Finset.mem_antidiagonal.mp hr
    have ha := Finset.mem_antidiagonal.mp a.2
    rw [h r.2 (by omega) (1 + a.1.2) (by omega)]
  · rcases i with _ | i
    · rfl
    · simp only [hbarShift]
      rw [h i (by omega) (2 + m) (by omega)]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] (hQ : IsFieldOperator 1 Q) (hK : IsSmoothKernel K)
  (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
  (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0)

include hK hKp in
/-- On series supported near a compact set the interaction may be replaced by one with compact
supports. -/
theorem exists_interaction_scaleDifferential (hA : IsInteraction A) {D : Set M}
    (hD : IsCompact D) : ∃ J : Series E, IsInteraction J ∧
      (∀ j, IsClassicalObservable Set.univ 0 (J j)) ∧
      ∀ {p : ℤ} (O : Series E), (∀ j, IsClassicalObservable Set.univ p (O j)) → ∀ i m,
        (∀ j ≤ i, ∀ l ≤ m + 2, distSupport (O j l) ⊆ Set.univ.pi fun _ => D) →
          scaleDifferential Q K J O i m = scaleDifferential Q K A O i m := by
  obtain ⟨J, hJ, hJm, hJc⟩ := exists_compact_interaction hK hKp hA hD
  refine ⟨J, hJ, fun j => isClassicalObservable_of_coeff fun l => (hJm j l).1,
    fun {p} O hO i m hs => ?_⟩
  let O' : Series E := fun j l => if j ≤ i ∧ l ≤ m + 2 then O j l else 0
  have hO' : ∀ j l, IsDistribution (O' j l) ∧ distSupport (O' j l) ⊆ Set.univ.pi fun _ => D :=
    fun j l => by
      simp only [O']
      split_ifs with h
      · exact ⟨(hO j).isDistribution l, hs j h.1 l h.2⟩
      · refine ⟨(Submodule.zero_mem (observableTerms E l (Set.univ : Set M) p)).1, ?_⟩
        rw [distSupport_zero]
        exact Set.empty_subset _
  have e : ∀ j ≤ i, ∀ l ≤ m + 2, O j l = O' j l := fun j hj l hl => (if_pos ⟨hj, hl⟩).symm
  rw [scaleDifferential_congr e, scaleDifferential_congr (A := A) e]
  exact onSmooth_congr fun w hw => by
    simp only [regularisedBracket, hJc O' hO' i m _ hw.parity]

variable (hX : ∀ j, IsClassicalObservable Set.univ p (X j))
  (hY : ∀ j, IsClassicalObservable Set.univ q (Y j))
include hQ hK hKp hKe hX hY

/-- The Leibniz rule with compact supports in place of the interaction. -/
theorem scaleDifferential_seriesObservableMul_compact (hJ : IsInteraction J)
    (hJc : ∀ j, IsClassicalObservable Set.univ 0 (J j)) (i : ℕ) :
    scaleDifferential Q K J (seriesObservableMul X Y) i =
      seriesObservableMul (scaleDifferential Q K J X) Y i +
        (-1 : ℝ) ^ p • seriesObservableMul X (scaleDifferential Q K J Y) i +
          (-1 : ℝ) ^ (p + q) •
            shiftSeq id (fun j => ∑ r ∈ antidiagonal j, observableCross K (X r.1) (Y r.2)) i := by
  have hD : ∀ {d : ℤ} {Z : Series E}, (∀ j, IsClassicalObservable Set.univ d (Z j)) → ∀ j,
      scaleDifferential Q K J Z j =
        observableDerivation Q (Z j) + (-1 : ℝ) ^ d • flowOperator K J Z j :=
    fun hZ j => funext fun m => scaleDifferential_eq hK hKp hKe hJ (fun a l => (hZ a).coeff l) j m
  have hLY := isClassicalObservable_flowOperator hK hKe hJc hY
  have hQ' : observableDerivation Q (seriesObservableMul X Y i) =
      seriesObservableMul (fun j => observableDerivation Q (X j)) Y i +
        (-1 : ℝ) ^ p • seriesObservableMul X (fun j => observableDerivation Q (Y j)) i := by
    simp only [seriesObservableMul, Finset.smul_sum, ← Finset.sum_add_distrib,
      ← observableDerivation_observableMul hQ (hX _) (hY _)]
    exact map_sum (AddMonoidHom.mk' (observableDerivation Q) (observableDerivation_add Q)) _ _
  have hL : seriesObservableMul (scaleDifferential Q K J X) Y i =
      seriesObservableMul (fun j => observableDerivation Q (X j)) Y i +
        (-1 : ℝ) ^ p • seriesObservableMul (flowOperator K J X) Y i := by
    simp only [seriesObservableMul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hD hX, observableMul_add_left, observableMul_smul_left]
  have hR : seriesObservableMul X (scaleDifferential Q K J Y) i =
      seriesObservableMul X (fun j => observableDerivation Q (Y j)) i +
        (-1 : ℝ) ^ q • seriesObservableMul X (flowOperator K J Y) i := by
    simp only [seriesObservableMul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hc : IsClassicalObservable Set.univ (q + 1) ((-1 : ℝ) ^ q • flowOperator K J Y r.2) :=
      isClassicalObservable_of_coeff fun m => Submodule.smul_mem _ _ ((hLY r.2).coeff m)
    rw [hD hY, (hX r.1).observableMul_add_right ((hY r.2).observableDerivation hQ) hc,
      observableMul_smul_right (hX r.1) _ (hLY r.2)]
  rw [hD (seriesObservableMul_mem hX hY), hQ',
    flowOperator_seriesObservableMul_signed hK hKe hJc hX hY i, hL, hR]
  have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := neg_one_zpow_mul_self q
  simp only [one_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) p q, smul_add, smul_smul, mul_assoc,
    hsq, mul_one]
  abel

/-- **The Leibniz rule at one scale**, with the cross terms of the two factors. -/
theorem scaleDifferential_seriesObservableMul (hA : IsInteraction A) (i m : ℕ) :
    scaleDifferential Q K A (seriesObservableMul X Y) i m =
      (seriesObservableMul (scaleDifferential Q K A X) Y i +
        (-1 : ℝ) ^ p • seriesObservableMul X (scaleDifferential Q K A Y) i +
          (-1 : ℝ) ^ (p + q) •
            shiftSeq id (fun j => ∑ r ∈ antidiagonal j,
              observableCross K (X r.1) (Y r.2)) i) m := by
  have hXY := seriesObservableMul_mem hX hY
  choose CX hCX hCXc hCXs using fun j => (hX j).hasCompactSupportIn
  choose CY hCY hCYc hCYs using fun j => (hY j).hasCompactSupportIn
  choose C hC hCc hCs using fun j => (hXY j).hasCompactSupportIn
  let S := Finset.range (i + 1) ×ˢ Finset.range (m + 3)
  obtain ⟨J, hJ, hJc, hJA⟩ := exists_interaction_scaleDifferential (Q := Q) hK hKp hA
    (D := ⋃ a ∈ S, CX a.1 a.2 ∪ CY a.1 a.2 ∪ C a.1 a.2)
    (S.isCompact_biUnion fun a _ => ((hCXc _ _).union (hCYc _ _)).union (hCc _ _))
  have hin : ∀ j ≤ i, ∀ l ≤ m + 2, CX j l ∪ CY j l ∪ C j l ⊆
      ⋃ a ∈ S, CX a.1 a.2 ∪ CY a.1 a.2 ∪ C a.1 a.2 := fun j hj l hl =>
    Set.subset_biUnion_of_mem (u := fun a : ℕ × ℕ => CX a.1 a.2 ∪ CY a.1 a.2 ∪ C a.1 a.2)
      (x := (j, l)) (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 hj),
        Finset.mem_range.2 (Nat.lt_succ_iff.2 hl)⟩)
  rw [← hJA _ hXY i m fun j hj l hl => (hCs j l).trans (Set.pi_mono fun _ _ =>
      Set.subset_union_right.trans (hin j hj l hl)),
    scaleDifferential_seriesObservableMul_compact hQ hK hKp hKe hX hY hJ hJc i]
  simp only [Pi.add_apply, Pi.smul_apply]
  refine congrArg (· + _) (congrArg₂ (· + ·) ?_ (congrArg ((-1 : ℝ) ^ p • ·) ?_))
  · exact seriesObservableMul_congr (fun j hj l hl => hJA _ hX j l fun j' hj' l' hl' =>
      (hCXs j' l').trans (Set.pi_mono fun _ _ => Set.subset_union_left.trans
        (Set.subset_union_left.trans (hin j' (hj'.trans hj) l' (by omega)))))
      fun _ _ _ _ => rfl
  · exact seriesObservableMul_congr (fun _ _ _ _ => rfl) fun j hj l hl =>
      hJA _ hY j l fun j' hj' l' hl' =>
        (hCYs j' l').trans (Set.pi_mono fun _ _ => Set.subset_union_right.trans
          (Set.subset_union_left.trans (hin j' (hj'.trans hj) l' (by omega))))

end BVTheory
