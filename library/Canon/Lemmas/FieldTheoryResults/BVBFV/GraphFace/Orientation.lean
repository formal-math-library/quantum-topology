/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterFace
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterStrata
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingBlocks
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingPair

/-!
# The sign of the coordinates of a face in the bulk

The coordinates of the configurations near a face where some bulk points come together are those of
these points and those of the other ones.  The sign of putting them in the order of the points
counts the pairs of another point and a point of the face that follows it.

## Main results

* `BVBFV.sortingSign_interiorClusterOrder`: the sign, from the number of these pairs.
* `BVBFV.faceSign_eq`: the same sign with the relative positions of the points of the face before
  all other coordinates.
-/

open Finset

namespace BVBFV

/-- The exchanges of two lists of factors of equal degrees. -/
theorem crossParity_map_finRange {α : Type*} [LinearOrder α] {a b : ℕ} (p q : ℤ) (f : Fin a → α)
    (g : Fin b → α) :
    crossParity ((List.finRange a).map fun i => (p, f i))
        ((List.finRange b).map fun i => (q, g i)) =
      p * q * ∑ i, ∑ c, if g c < f i then 1 else 0 := by
  have h : ∀ (x : α) (L : List (Fin b)),
      (((L.map fun i => (q, g i)).filter fun y => y.2 < x).map Prod.fst).sum =
        (L.map fun i => q * if g i < x then 1 else 0).sum := fun x L => by
    induction L with
    | nil => rfl
    | cons i L ih =>
      by_cases hi : g i < x <;> simp [hi] at ih ⊢ <;> simp [ih]
  simp only [crossParity, List.map_map, Function.comp_def, h, ← Fin.sum_univ_def, ← mul_sum,
    mul_assoc]

/-- A product of forms when two blocks of its arguments are exchanged. -/
theorem wedgeValue_append_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : List (HomForm E)) {p q : ℕ} (v : Fin p → E) (w : Fin q → E) :
    wedgeValue L (Fin.append v w) = (-1) ^ (p * q) * wedgeValue L (Fin.append w v) := by
  have key : ∀ {N : ℕ} (a : E [⋀^Fin N]→L[ℝ] ℝ) (h : N = q + p) (h' : N = p + q),
      a (Fin.append v w ∘ Fin.cast h') = (-1) ^ (p * q) * a (Fin.append w v ∘ Fin.cast h) := by
    rintro N a rfl h'
    exact (QuantisationTheory.BVBFV.apply_append_swap a w v).trans (by rw [mul_comm q p]; rfl)
  rw [wedgeValue, wedgeValue]
  by_cases h : degreeSum L = q + p
  · rw [dif_pos (h.trans (Nat.add_comm q p)), dif_pos h, key _ h]
  · rw [dif_neg fun h' => h (h'.trans (Nat.add_comm p q)), dif_neg h, mul_zero]

variable {n k m : ℕ}

/-- **The sign of the coordinates of a face in the bulk.** -/
theorem sortingSign_interiorClusterOrder (S : InteriorStratum k) :
    sortingSign (interiorClusterOrder (n := n) (m := m) S.points) =
      (-1) ^ ((n + 1) *
        (1 + (S.1.card - 2) * S.1ᶜ.card + #{p ∈ S.1ᶜ ×ˢ S.1 | p.1 < p.2})) := by
  set j := S.1.card - 2
  set o := S.1ᶜ.card
  set d : ℤ := (n : ℤ) + 1 with hd
  set u : Fin (j + 2) → ℕ := fun a => (S.points (Sum.inl a)).1 with hu
  set v : Fin o → ℕ := fun i => (S.points (Sum.inr i)).1 with hv
  have hum : StrictMono u := fun a b hab => by
    simp only [hu, InteriorStratum.points, finSumEquivOfFinset_inl]
    exact (S.1.orderEmbOfFin _).strictMono hab
  have hvm : StrictMono v := fun a b hab => by
    simp only [hv, InteriorStratum.points, finSumEquivOfFinset_inr]
    exact (S.1ᶜ.orderEmbOfFin _).strictMono hab
  have huv : ∀ a i, u a ≠ v i := fun a i h =>
    Sum.inl_ne_inr (S.points.injective (Fin.ext h))
  have hsort : ∀ {a : ℕ} {q : ℤ} {f : Fin a → ℕ}, Monotone f →
      sortingSign ((List.finRange a).map fun i => (q, f i)) = 1 := fun {a q f} hf =>
    sortingSign_eq_one (List.pairwise_map.2 ((List.pairwise_lt_finRange a).imp fun h => hf h.le))
  have e : interiorClusterOrder (n := n) (m := m) S.points =
      (List.finRange 1).map (fun _ => (d, u 1)) ++ ((List.finRange 1).map (fun _ => (d, u 0)) ++
        ((List.finRange o).map (fun i => (d, v i)) ++
          ((List.finRange m).map (fun i => ((n : ℤ), k + i.1)) ++
            (List.finRange j).map fun a => (d, u a.succ.succ)))) := by
    simp [interiorClusterOrder, hu, hv, hd]
    rfl
  rw [e]
  simp only [sortingSign_append, crossParity_append_right, crossParity_map_finRange]
  rw [hsort monotone_const, hsort monotone_const, hsort hvm.monotone,
    hsort fun a b h => Nat.add_le_add_left h k, hsort fun a b h => hum.monotone
      (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 h))]
  have hlt : ∀ (a : Fin (j + 2)) (i : Fin m), u a < k + i := fun a i => by
    have := (S.points (Sum.inl a)).2
    simp only [hu]
    omega
  have hlt' : ∀ (a : Fin o) (i : Fin m), v a < k + i := fun a i => by
    have := (S.points (Sum.inr a)).2
    simp only [hv]
    omega
  have h0 : ∀ c : Fin j, u 0 < u c.succ.succ := fun c => hum (Fin.succ_pos _)
  have h1 : ∀ c : Fin j, u 1 < u c.succ.succ := fun c =>
    hum (Fin.succ_lt_succ_iff.2 (Fin.succ_pos c))
  have h01 : u 0 < u 1 := hum (Fin.succ_pos 0)
  have hneg : ∀ a i, (if u a < v i then 1 else 0 : ℤ) = 1 - if v i < u a then 1 else 0 :=
    fun a i => by rcases lt_or_gt_of_ne (huv a i) with h | h <;> simp [h, h.not_gt]
  have hcount : (#{p ∈ S.1ᶜ ×ˢ S.1 | p.1 < p.2} : ℤ) =
      ∑ a, ∑ i, if v i < u a then 1 else 0 := by
    have h2 : ∀ (T : Finset (Fin k)) {a : ℕ} (h : T.card = a) (f : Fin k → ℤ),
        ∑ x ∈ T, f x = ∑ i, f (T.orderEmbOfFin h i) := fun T a h f => by
      conv_lhs => rw [← map_orderEmbOfFin_univ T h]
      exact sum_map _ _ _
    rw [card_filter, Nat.cast_sum, sum_product_right, h2 S.1 (Nat.sub_add_cancel S.2).symm]
    refine sum_congr rfl fun a _ => ?_
    rw [h2 S.1ᶜ rfl]
    refine sum_congr rfl fun i _ => ?_
    simp [hu, hv, InteriorStratum.points]
  set X₀ : ℤ := ∑ i, if v i < u 0 then 1 else 0
  set X₁ : ℤ := ∑ i, if v i < u 1 then 1 else 0
  set Y : ℤ := ∑ i, ∑ a : Fin j, if v i < u a.succ.succ then 1 else 0
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sum_comm] at hcount
  rw [← zpow_natCast, ← Int.negOnePow_def]
  simp only [hlt, (hlt _ _).not_gt, (hlt' _ _).not_gt, (h0 _).not_gt, (h1 _).not_gt, h01, hneg,
    if_true, if_false, sum_const_zero, mul_zero, zero_add, add_zero, one_mul, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self n
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  refine ⟨r * (m * j + (1 + o * j + X₀ + X₁ - Y)) - d * Y, ?_⟩
  have h2 : ((#{p ∈ S.1ᶜ ×ˢ S.1 | p.1 < p.2} : ℕ) : ℤ) = X₀ + (X₁ + Y) := hcount
  push_cast [h2]
  change n * d * (m * j) + d * d * (o * j - Y) + d * d * (1 * X₀) + (d * d * 1 + d * d * (1 * X₁)) -
    d * (1 + j * o + (X₀ + (X₁ + Y))) = _
  rw [← hd] at hr
  linear_combination (m * j + (1 + o * j + X₀ + X₁ - Y)) * hr +
    d * (1 + o * j + X₀ + X₁ - Y) * hd

/-- The sign of a face when the relative positions of its points come before all other
coordinates. -/
theorem faceSign_eq {s : Finset (Fin k)} (hs : 2 ≤ s.card) (m : ℕ) :
    (-(-1) ^ ((n + 1) * (s.card - 1 + #{p ∈ sᶜ ×ˢ s | p.1 < p.2})) *
        (-1) ^ (((s.card - 2) * (n + 1) + n) * ((sᶜ.card + 1) * (n + 1) + m * n)) : ℝ) =
      (-1) ^ (n * m + 1) * (((sortingSign (interiorClusterOrder (n := n) (m := m)
        (InteriorStratum.points ⟨s, hs⟩)) : ℤˣ) : ℤ) : ℝ) := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self n
  rw [sortingSign_interiorClusterOrder]
  simp only [hj, Nat.add_sub_cancel, Nat.add_succ_sub_one]
  push_cast
  rw [← mul_neg_one, ← pow_succ, ← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  rw [← Nat.even_add, ← Int.even_coe_nat]
  set o := sᶜ.card
  set i := #{p ∈ sᶜ ×ˢ s | p.1 < p.2}
  refine ⟨(n + 1) * (i + 1 + j + j * o) + 1 + r * (j * (o + 1) + (o + 1) + j * m + m), ?_⟩
  push_cast
  linear_combination (j * (o + 1) + (o + 1) + j * m + m : ℤ) * hr

end BVBFV
