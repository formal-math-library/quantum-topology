/-
Hat knot Floer homology of rank at most five.
-/
import Canon.Khovanov.Detection.Proofs.RankThree
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry

/-!
# Hat grid homology of total rank at most five

Let a knot have hat grid homology over two elements of dimension at most five and `z ^ 2` Conway
coefficient one up to sign, as the trefoils and the figure-eight knot.  The weights of the symmetric
Euler characteristic leave one possibility for the positive levels: only the level one carries
classes, and it has rank one.

## Main results

* `KnotFloer.eq_one_and_levelRank_eq_one`: the statement.
-/

open scoped Manifold DirectSum
open Metric GridConcordance FloerAnalysis.Grid

namespace KnotFloer

/-- The weights `χ` of the gradings of a symmetric Euler characteristic whose `z ^ 2` coefficient is
one up to sign, bounded by symmetric sizes `N` of total at most five: a positive grading with a size
that is not zero is one and has size one. -/
theorem eq_one_of_weights {χ : ℤ → ℤ} {N : ℤ → ℕ} {g : ℤ} (hg : 0 < g) (hNg : N g ≠ 0)
    (hbd : ∀ A, (χ A).natAbs ≤ N A ∧ (χ A - N A) % 2 = 0)
    (hN : ∀ s : Finset ℤ, ∑ A ∈ s, N A ≤ 5) (hs : ∀ A, χ (-A) = χ A) (hNs : ∀ A, N (-A) = N A)
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (h2 : ∀ s : Finset ℤ, (∀ A, A ∉ s → χ A = 0) → ∑ A ∈ s, χ A * A ^ 2 = 2 * δ) :
    g = 1 ∧ N g = 1 := by
  obtain ⟨bg, bg'⟩ := hbd g
  by_cases hA : ∃ A, 0 < A ∧ A ≠ g ∧ χ A ≠ 0
  · exfalso
    obtain ⟨A, hA0, hAg, hAχ⟩ := hA
    obtain ⟨bA, bA'⟩ := hbd A
    have e2 := h2 {g, -g, A, -A, 0} fun B hB => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hB
      by_contra hBχ
      have := (hbd B).1
      have h := hN {g, -g, A, -A, B, -B}
      repeat rw [Finset.sum_insert (by simp; omega)] at h
      rw [Finset.sum_singleton] at h
      simp only [hNs] at h
      omega
    have h := hN {g, -g, A, -A, 0}
    repeat rw [Finset.sum_insert (by simp; omega)] at h e2
    rw [Finset.sum_singleton] at h e2
    simp only [hs, hNs, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h e2
    have hχg : χ g = 1 ∨ χ g = -1 := by omega
    have hχA : χ A = 1 ∨ χ A = -1 := by omega
    rcases hAg.lt_or_gt with hlt | hlt <;> rcases hχg with h | h <;> rcases hχA with h' | h' <;>
      rw [h, h'] at e2 <;> rcases hδ with rfl | rfl <;> nlinarith
  · push Not at hA
    have e2 := h2 {g, -g, 0} fun B hB => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hB
      rcases lt_or_gt_of_ne hB.2.2 with h | h
      · exact (hs B).symm.trans (hA (-B) (by omega) (by omega))
      · exact hA B h hB.1
    have h := hN {g, -g, 0}
    repeat rw [Finset.sum_insert (by simp; omega)] at h e2
    rw [Finset.sum_singleton] at h e2
    simp only [hs, hNs, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h e2
    have hχ : χ g * g ^ 2 = δ := by linarith
    have hunit : IsUnit (χ g * g ^ 2) := hχ ▸ Int.isUnit_iff.2 hδ
    have h1 := Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left hunit)
    have h3 := Int.isUnit_iff.1
      ((isUnit_pow_iff two_ne_zero).1 (isUnit_of_mul_isUnit_right hunit))
    omega

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The rank of a hat complex of a knot at a level, through the hat grid homology of a diagram. -/
theorem levelRank_eq_sum {H : GridConcordance.FilteredComplex} (hH : IsHatKnotComplex K H) {n : ℕ}
    {G : Grid.Diagram n} (hG : G.Presents K) (S : Grid.SignAssignment n) (c : Fin n)
    {r : ℤ × ℤ → ℕ} (hr : ∀ b, r b =
      Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) S.sign {c} b.1 fun _ => (b.2 : ℚ)))
    {t : Finset (ℤ × ℤ)} (ht : ∀ b, r b ≠ 0 → b ∈ t) (a : ℤ) :
    levelRank H a = ∑ b ∈ t, if b.2 = a then r b else 0 := by
  have h : ∀ e, Module.finrank (ZMod 2) (GradedPieceHomology H.grading H.filtration H.d e a) =
      r (e, a) := fun e => by
    obtain ⟨φ⟩ := nonempty_hatPieceHomology_equiv_gridHomology c hG.comp_eq e a
    obtain ⟨ψ⟩ := nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent
      (gA := hatGrading G c) (lA := hatFiltration G c) (dA := GridConcordance.hatDifferential G c)
      (fun j x hx => differential_mem_hatGrading G c hx) (d_mem_grading H) (hH.2 n G hG c) e a
    rw [hr, G.gridHomology_eq_of_two_eq_zero (by decide) S.sign fun _ => 1]
    exact (ψ.symm.trans φ).finrank_eq
  rw [levelRank, finsum_congr h, ← Finset.sum_filter, finsum_eq_sum_of_support_subset
    (s := (t.filter fun b => b.2 = a).image Prod.fst) _ fun e he => ?_, Finset.sum_image]
  · exact Finset.sum_congr rfl fun b hb => by rw [← (Finset.mem_filter.1 hb).2]
  · intro b hb b' hb' hbb
    exact Prod.ext hbb ((Finset.mem_filter.1 hb).2.trans (Finset.mem_filter.1 hb').2.symm)
  · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(e, a), Finset.mem_filter.2 ⟨ht _ he, rfl⟩, rfl⟩)

/-- **Rank at most five, Conway coefficient one up to sign.**  If the hat grid homology of a knot
over two elements has dimension at most five and the `z ^ 2` coefficient is one or minus one, then a
positive level that carries classes is one and has rank one. -/
theorem eq_one_and_levelRank_eq_one {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {n : ℕ} {G : Grid.Diagram n} (hG : G.Presents K)
    (S : Grid.SignAssignment n) (c : Fin n) (h5 : Module.finrank (ZMod 2)
      (⨁ MA : ℤ × ℤ, G.gridHomology (ZMod 2) S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ≤ 5)
    (ha : IsUnit ((LinkPoly.conway D o).coeff 2)) {H : GridConcordance.FilteredComplex}
    (hH : IsHatKnotComplex K H) {a : ℤ} (ha0 : 0 < a) (hne : levelRank H a ≠ 0) :
    a = 1 ∧ levelRank H a = 1 := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℤ × ℤ → ℕ, ∀ b, r b =
    Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) S.sign {c} b.1 fun _ => (b.2 : ℚ)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t, ε, ht, hsum, hsym, -, h2⟩ := exists_classes hD hG S c hr
  rw [← hsum] at h5
  have hN := levelRank_eq_sum hH hG S c hr ht
  refine eq_one_of_weights (χ := fun A => ∑ b ∈ t, if b.2 = A then (b.1.negOnePow : ℤ) * r b else 0)
    (δ := (LinkPoly.conway D o).coeff 2 * ε) ha0 hne (fun A => ?_) (fun s => ?_) (fun A => hsym A)
    (levelRank_neg_of_isHatKnotComplex hH) (Int.isUnit_iff.1 (ha.mul ε.isUnit)) fun s hs => ?_
  · rw [hN]
    refine ⟨(Int.natAbs_sum_le t _).trans (Finset.sum_le_sum fun b _ => ?_), ?_⟩
    · split <;> simp [Int.natAbs_mul]
    · simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun b _ => ?_)
      split
      · rcases Int.units_eq_one_or b.1.negOnePow with h | h <;> simp [h]
        exact ⟨-(r b : ℤ), by ring⟩
      · simp
  · simp only [hN]
    refine le_trans (le_of_eq Finset.sum_comm) (le_trans (Finset.sum_le_sum fun b _ => ?_) h5)
    rw [Finset.sum_ite_eq]
    split <;> omega
  · rw [← mul_assoc, ← h2, ← Finset.sum_fiberwise_of_maps_to (t := s ∪ t.image Prod.snd)
      fun b hb => Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hb)]
    refine (Finset.sum_subset (Finset.subset_union_left (s₂ := t.image Prod.snd))
      fun A _ hA => by rw [hs A hA, zero_mul]).trans (Finset.sum_congr rfl fun A _ => ?_)
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    split <;> simp [*]

end KnotFloer
