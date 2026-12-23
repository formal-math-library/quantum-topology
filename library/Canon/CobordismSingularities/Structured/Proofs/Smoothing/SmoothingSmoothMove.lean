import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SliceFamily
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothingMove

/-!
# A smoothing is the graph of a smooth move

The images of the move of a smoothing are the doubles of the moved strata at one time, hence
smooth families, so every smoothing is the graph of a smooth move.

## Main results

* `exists_isSmoothMove_of_isSmoothing`: every smoothing is the graph of a smooth move.
-/

open Set Filter Function Bundle HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} {X : StructuredSingularityDatum n (k + 1)}
  {β : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l} {N : ℕ}
  {ε : ExtSimplex l → ℝ} {mv : Fin (k + 1) → ExtSimplex l × PointVector → PointVector}

/-- The image of the move of a smoothing is the double of the moved stratum at one time. -/
theorem IsSmoothingValue.moveImage_eq (hS : X.IsSmoothing β S)
    (h : IsSmoothingValue X β S N ε mv) (j : Fin (k + 1)) {r : ℕ} (hr : r ≤ N)
    {τ : PBordSimplex r (n - (j : ℕ)) n (fun d ↦ (morphismIndex n k d).len) l}
    {F : cornerBundle τ.M (k - (j : ℕ)) → (X.below.bundle j).Total}
    (hsym : IsWallSymmetric τ.M (k - (j : ℕ)))
    (hG : X.smoothedCylinder β S j =
      Set.range fun q ↦ ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q))
    {t : Fin n → ℝ} (hh : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2)
    (ht : ∀ s : ExtSimplex l,
      (t, s) ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l)) :
    moveImage X (fun s ↦ (β s).proj) N (valueMove mv) j =
      {q : (Fin N → ℝ) × (Fin l → ℝ) | ∃ y,
        ((y, t, (ExtSimplex.chart l).symm q.2) : Total r n l) ∈ τ.M ∧ q.1 = padTo r N y} := by
  set c := k - (j : ℕ) with hc
  ext ⟨y, v⟩
  set s := (ExtSimplex.chart l).symm v with hs
  have hmem : ∀ q, ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
      ((s, q), mv j (s, q)) ∈ S j := fun q hq ↦ (h.eq j).symm ▸ ⟨(s, q), hq, rfl⟩
  constructor
  · rintro ⟨e, he, hy⟩
    obtain ⟨z, hz, hz1, -⟩ := exists_mem_smoothedCylinder hS (hmem (foldSeq c e, 0) he) hh (ht s)
    rw [hG] at hz
    obtain ⟨x, rfl⟩ := hz
    have hx1 : extendZero r x.1.1.1 = (mv j (s, (foldSeq c e, 0))).1 := congrArg Prod.fst hz1
    have hx2 : x.1.1.2 = (t, s) := congrArg Prod.snd hz1
    let y' : Fin r → ℝ := fun p ↦ if (p : ℕ) < c ∧ e p < 0 then -(x.1.1.1 p) else x.1.1.1 p
    have hy' : extendZero r y' = extendZero N y := by
      rw [← hy]
      funext p
      have hp := congrFun hx1 p
      show _ = valueMove mv j s e p
      simp only [valueMove, ← hc, ← hp, extendZero, y']
      by_cases hpr : p < r
      · simp only [dif_pos hpr]
      · simp [dif_neg hpr]
    refine ⟨y', ?_, extendZero_injective N ?_⟩
    · rw [mem_iff_foldFin_mem hsym]
      have habs : (fun p : Fin r ↦ if (p : ℕ) < c then |y' p| else y' p) = x.1.1.1 := by
        funext p
        simp only [y']
        by_cases hp : (p : ℕ) < c
        · simp only [hp, if_true, true_and]
          split_ifs <;> simp [abs_of_nonneg (x.2.2 p hp)]
        · simp [hp]
      rw [habs, ← hx2]
      exact x.2.1.1
    · rw [extendZero_padTo_of_le hr]
      exact hy'.symm
  · rintro ⟨y', hy', hy⟩
    change y = padTo r N y' at hy
    subst hy
    have hx := (mem_iff_foldFin_mem hsym _).1 hy'
    set a : Fin r → ℝ := fun p ↦ if (p : ℕ) < c then |y' p| else y' p with ha
    obtain ⟨z, hcyl⟩ : ∃ z, ((((Total.toInf (a, (t, s)),
        (extendZero r (0 : Fin r → ℝ), (0 : Fin n → ℝ))), z)) :
          X.below.toStructuredShape.Graph j l) ∈ X.smoothedCylinder β S j := by
      rw [hG]
      exact ⟨_, ⟨((a, (t, s)), 0), ⟨hx, Submodule.zero_mem _⟩, fun p hp ↦ by
        show 0 ≤ a p
        simp only [a]
        rw [if_pos hp]
        exact abs_nonneg _⟩, rfl⟩
    obtain ⟨-, -, q, hq, -⟩ := hcyl
    change ((s, q), ((extendZero r a, extendZero r (0 : Fin r → ℝ)) : PointVector)) ∈ S j at hq
    rw [h.eq j] at hq
    obtain ⟨p₀, hqmem, hqe⟩ := hq
    obtain rfl : p₀ = (s, q) := congrArg Prod.fst hqe
    have hval : (mv j (s, q)).1 = extendZero r a := congrArg (fun w ↦ w.2.1) hqe
    set f := q.1 with hf
    have hf0 : ∀ p < c, 0 ≤ f p := fun p hp ↦ nonneg_of_mem_linkVectors hqmem hp
    let e : ℕ → ℝ := fun p ↦ if p < c ∧ extendZero r y' p < 0 then -(f p) else f p
    have hfe : foldSeq c e = f := by
      funext p
      simp only [foldSeq, e]
      by_cases hp : p < c
      · simp only [hp, if_true, true_and]
        split_ifs <;> simp [abs_of_nonneg (hf0 p hp)]
      · simp [hp]
    have he : e ∈ doublePoints X j (β s).proj := by
      rw [mem_doublePoints_iff, ← hc, hfe]
      exact (isRegularLink_last X j).zero_mem (u := q.2) hqmem
    refine ⟨e, he, ?_⟩
    show valueMove mv j s e = extendZero N (padTo r N y')
    rw [extendZero_padTo_of_le hr]
    funext p
    simp only [valueMove, ← hc, hfe, hf, (h.apply_zero hqmem).1, hval]
    by_cases hp : p < c
    · simp only [hp, true_and]
      have hap : extendZero r a p = |extendZero r y' p| := by
        simp only [extendZero]
        by_cases hpr : p < r
        · simp [hpr, a, hp]
        · simp [hpr]
      rw [hap]
      by_cases hlt : extendZero r y' p < 0
      · have hne : f p ≠ 0 := fun h0 ↦ by
          have := h.apply_eq_zero hqmem hp h0
          rw [hval, hap, abs_eq_zero] at this
          exact hlt.ne this
        rw [if_pos (show e p < 0 by
          simp only [e, hp, hlt, true_and, if_true]
          exact neg_lt_zero.2 (lt_of_le_of_ne (hf0 p hp) (Ne.symm hne))), abs_of_neg hlt, neg_neg]
      · rw [if_neg (show ¬ e p < 0 by
          simp only [e, hp, hlt, and_false, if_false]
          exact not_lt.2 (hf0 p hp)), abs_of_nonneg (not_lt.1 hlt)]
    · simp only [hp, false_and, if_false, extendZero]
      by_cases hpr : p < r
      · simp [hpr, a, hp]
      · simp [hpr]

/-- **Every smoothing is the graph of a smooth move.** -/
theorem exists_isSmoothMove_of_isSmoothing (hS : X.IsSmoothing β S) :
    ∃ N σ, IsSmoothMove X (fun s ↦ (β s).proj) N σ ∧
      S = moveGraph X (fun s ↦ (β s).proj) N σ := by
  obtain ⟨N₀, ε, mv, h₀⟩ := exists_isSmoothingValue hS
  choose r τ F hI hsym hhalf htr _ _ _ _ hG using fun j : Fin (k + 1) ↦ hS.exists_double j
  obtain ⟨t, hh, ht⟩ := exists_time_linkIntervalsOver n k l
  set N := max N₀ (Finset.univ.sup r)
  have h := h₀.mono (le_max_left N₀ (Finset.univ.sup r))
  refine ⟨N, valueMove mv, { h.isMove with image_smooth := fun j ↦ ?_ }, h.moveGraph_eq.symm⟩
  have hr : r j ≤ N := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  rw [h.moveImage_eq hS j hr (hsym j) (hG j) hh ht]
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  exact isSmoothFamilyOn_slice (Nat.le_of_succ_le X.length_le)
    (by have := X.length_le; omega) hr (τ j) (hI j) (hhalf j) (htr j) ht

end CobordismSingularities.StrataSmoothing
