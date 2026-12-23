/-
Strands of the sheet of the pair from curves near checked integer polygons.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairPassages
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetLoops

/-!
# Strands of the pair from polygons

Let closed curves run within `1/1000` of integer polygons, passing their vertices as near at the
break points, and let some edges of each polygon be passages through the bores, all others off the
bores.  The passages are then strands that generate what the bores add to the first homology of
the slab, as soon as their table of signed numbers is inverted by integers.  The conditions on the
polygons are decided by comparisons of integers.

## Main results

* `FarFloer.HaydenSundberg.exists_strands_of_polygons`.
-/

open Set Knot.PolygonChain

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **Strands from polygons.**  The curve `γ j` is near the edge `k` of the polygon `P j` between
the times `e j k` and `e j (k + 1)`; of the edges from `q j 0` to `q j (m j)`, one turn of the
polygon, those numbered `q j i` are passages and the others off the bores. -/
theorem exists_strands_of_polygons {Z : Set E3} (hZ : Z ⊆ {x | pairSheet.slabFun x < 2}) {N : ℕ}
    (hN : 0 < N) {n : ℕ} (P : Fin n → List Point) (γ : Fin n → ℝ → E3) (e : Fin n → ℕ → ℝ)
    (hγ : ∀ j, Continuous (γ j)) (hmid : ∀ j t, γ j t ∈ Z) (he : ∀ j, StrictMono (e j))
    (hclosed : ∀ j k, γ j (e j (k + (P j).length)) = γ j (e j k))
    (hnear : ∀ j k, ∀ t ∈ Icc (e j k) (e j (k + 1)), ∃ x ∈ segment ℝ
      (point (N : ℝ)⁻¹ ((P j).getD (k % (P j).length) (0, 0, 0)))
      (point (N : ℝ)⁻¹ ((P j).getD ((k + 1) % (P j).length) (0, 0, 0))), ‖γ j t - x‖ ≤ 1/1000)
    (hvert : ∀ j k,
      ‖γ j (e j k) - point (N : ℝ)⁻¹ ((P j).getD (k % (P j).length) (0, 0, 0))‖ ≤ 1/1000)
    {m : Fin n → ℕ} (q : Fin n → ℕ → ℕ)
    (hq : ∀ j, q j (m j) = q j 0 + (P j).length ∧ ∀ i : Fin (m j), q j i < q j ((i : ℕ) + 1))
    (bore : (j : Fin n) → Fin (m j) → Fin 2) (sgn : (j : Fin n) → Fin (m j) → ℤ)
    (hpass : ∀ j (i : Fin (m j)), IsPassage N (bore j i) (sgn j i)
      ((P j).getD (q j i % (P j).length) (0, 0, 0))
      ((P j).getD ((q j i + 1) % (P j).length) (0, 0, 0)))
    (hoff : ∀ j (i : Fin (m j)), ∀ k ∈ Finset.Ico (q j i + 1) (q j ((i : ℕ) + 1)), OffBores N
      ((P j).getD (k % (P j).length) (0, 0, 0)) ((P j).getD ((k + 1) % (P j).length) (0, 0, 0)))
    (coef : Fin 2 → Fin n → ℤ)
    (hinv : ∀ k l : Fin 2, ∑ j, coef l j * (∑ i, if bore j i = k then sgn j i else 0) =
      if k = l then 1 else 0) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (strand : σ → Fin 2) (p q rep : σ → E3)
      (src tgt : σ → σ) (w : Fin 2 → σ → ℤ),
      (∀ s, 0 < pairSheet.across (p s)) ∧ (∀ s, pairSheet.across (q s) < 0) ∧
      (∀ s, JoinedIn (Z ∩ pairSheet.bore (![2, 3] (strand s))) (p s) (q s)) ∧
      (∀ s, JoinedIn (Z ∩ pairSheet.core) (p s) (rep (src s))) ∧
      (∀ s, JoinedIn (Z ∩ pairSheet.core) (q s) (rep (tgt s))) ∧
      (∀ i j, ∑ s, (if strand s = i then w j s else 0) = if i = j then 1 else 0) ∧
      ∀ j l, ∑ s, (if src s = l then w j s else 0) = ∑ s, if tgt s = l then w j s else 0 := by
  refine pairSheet_isGood.exists_strands_of_loops hZ γ hγ hmid (fun j i => e j (q j i))
    (fun j i => e j (q j i + 1)) (fun j => ?_) bore sgn (fun j i => ?_) (fun j i t ht => ?_)
    (fun j i => ?_) (fun j i t ht k hk => ?_) coef hinv
  · show γ j (e j (q j (m j))) = γ j (e j (q j 0))
    rw [(hq j).1, hclosed]
  · exact (hpass j i).2.imp (fun h => h.1) fun h => h.1
  · rw [uIcc_of_le ((he j).monotone (Nat.le_succ _))] at ht
    obtain ⟨x, hx, hd⟩ := hnear j _ t ht
    exact (hpass j i).mem_bore hN hx hd
  · exact (hpass j i).across_sign hN (hvert j _) (hvert j _)
  · have hle : e j (q j i + 1) ≤ e j (q j ((i : ℕ) + 1)) := (he j).monotone ((hq j).2 i)
    rw [uIcc_of_le hle] at ht
    -- the edge on whose interval the time lies
    obtain ⟨l, hl, hl'⟩ : ∃ l ∈ Finset.Icc (q j i + 1) (q j ((i : ℕ) + 1)),
        e j l ≤ t ∧ (l < q j ((i : ℕ) + 1) → t < e j (l + 1)) := by
      classical
      obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image
        ((Finset.Icc (q j i + 1) (q j ((i : ℕ) + 1))).filter fun l => e j l ≤ t) id
        ⟨q j i + 1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, (hq j).2 i⟩, ht.1⟩⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, id_eq] at hl hmax
      refine ⟨l, Finset.mem_Icc.2 hl.1, hl.2, fun hlt => ?_⟩
      by_contra hn
      have := hmax (l + 1) ⟨⟨by omega, hlt⟩, not_lt.1 hn⟩
      omega
    rw [Finset.mem_Icc] at hl
    rcases hl.2.lt_or_eq with h | h
    · obtain ⟨x, hx, hd⟩ := hnear j l t ⟨hl'.1, (hl'.2 h).le⟩
      exact (hoff j i l (Finset.mem_Ico.2 ⟨hl.1, h⟩)).across_ne_zero hN hx hd k hk
    · -- at the start of the next passage the curve is beside the sheet
      have hte : t = e j (q j ((i : ℕ) + 1)) := le_antisymm ht.2 (h ▸ hl'.1)
      subst hte
      rcases (show (i : ℕ) + 1 < m j ∨ (i : ℕ) + 1 = m j by omega) with hi | hi
      · intro h0
        have := (hpass j ⟨(i : ℕ) + 1, hi⟩).across_sign hN (hvert j _) (hvert j _)
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this.1
      · intro h0
        have := (hpass j ⟨0, by omega⟩).across_sign hN (hvert j _) (hvert j _)
        rw [hi, (hq j).1, hclosed] at h0
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this.1

end FarFloer.HaydenSundberg

end
