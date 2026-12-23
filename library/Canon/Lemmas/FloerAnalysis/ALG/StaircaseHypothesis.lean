/-
When the subquotient complexes C{max(i, j - s) = 0} have one-dimensional homology.
-/
import Canon.Lemmas.FloerAnalysis.ALG.StaircaseCount
import Canon.Lemmas.Homology.DifferentialModule

/-!
# The hypothesis of the staircase lemmas

Each subquotient complex `C{max(i, j - s) = 0}` has one basis element for each generator.  When
the signed count of the generators is one, their number is odd and so is the dimension of each of
these homologies; hence a sum of `p` of them that is at most `p` has all terms one.  Beyond the
levels of the generators the complex is `C{i = 0}` or a translate of `C{j = 0}`.

## Main results

* `FloerAnalysis.odd_regionRank_max`, `FloerAnalysis.regionRank_max_eq_one_of_sum_le`,
  `FloerAnalysis.regionRank_max_eq_one`.
-/

namespace FloerAnalysis

open HeegaardFloer KnotFloer Finsupp Module

variable {G : Type*} [Fintype G] {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)}
  {A M : G → ℤ} (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hχ : ∑ x : G, ((M x).negOnePow : ℤ) = 1)

include hχ in
/-- A signed count one needs an odd number of generators. -/
theorem odd_card_of_sum_negOnePow : Odd (Fintype.card G) := by
  have h : ∀ x : G, (((M x).negOnePow : ℤ) : ZMod 2) = 1 := fun x => by
    rcases Int.units_eq_one_or (M x).negOnePow with h | h <;> rw [h] <;> decide
  have h' := congrArg (fun n : ℤ => (n : ZMod 2)) hχ
  simp only [Int.cast_sum, h, Finset.sum_const, nsmul_one, Int.cast_one, Finset.card_univ] at h'
  exact ZMod.natCast_eq_one_iff_odd.1 h'

include hD hfil hχ in
/-- The homology of `C{max(i, j - s) = 0}` has odd dimension. -/
theorem odd_regionRank_max (s : ℤ) :
    Odd (regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0}) := by
  let e : G ≃ (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} : Set (G × ℤ)) :=
    { toFun := fun x => ⟨(x, min 0 (s - A x)), by
        show max (min 0 (s - A x)) (min 0 (s - A x) + A x - s) = 0
        omega⟩
      invFun := fun p => (p : G × ℤ).1
      left_inv := fun x => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl (by
        have h : max (p : G × ℤ).2 ((p : G × ℤ).2 + A (p : G × ℤ).1 - s) = 0 := p.2
        show min 0 (s - A (p : G × ℤ).1) = (p : G × ℤ).2
        omega)) }
  let _ : Fintype (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} : Set (G × ℤ)) :=
    Fintype.ofEquiv _ e
  have h := DifferentialModule.finrank_homology_add
    (projection D (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0})
      (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0}))
    (projection_comp_self hD fun p hp r hr y h1 h2 => by
      have := hfil _ _ h1
      have := hfil _ _ h2
      simp only [regionBasis, Set.mem_ofPred_eq] at hp hr ⊢
      omega)
  rw [finrank_finsupp_self, ← Fintype.card_congr e] at h
  obtain ⟨r, hr⟩ := odd_card_of_sum_negOnePow hχ
  refine ⟨r - finrank (ZMod 2) (LinearMap.range (projection D
    (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0})
    (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0}))), ?_⟩
  change regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} + _ = _ at h
  omega

include hD hfil hχ in
/-- If the dimensions over a finite set of values of `s` add up to at most their number, each
is one. -/
theorem regionRank_max_eq_one_of_sum_le (S : Finset ℤ)
    (h : ∑ s ∈ S, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} ≤ S.card) {s : ℤ}
    (hs : s ∈ S) : regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1 := by
  have hpos : ∀ t ∈ S, 1 ≤ regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} :=
    fun t _ => (odd_regionRank_max hD hfil hχ t).pos
  have heq : ∑ t ∈ S, (1 : ℕ) = ∑ t ∈ S, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} :=
    le_antisymm (Finset.sum_le_sum hpos) (by simpa using h)
  exact ((Finset.sum_eq_sum_iff_of_le hpos).1 heq s hs).symm

omit [Fintype G] in
/-- Above the levels of the generators `C{max(i, j - s) = 0}` is `C{i = 0}`. -/
theorem regionRank_max_of_le {s : ℤ} (h : ∀ x, A x ≤ s) :
    regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = regionRank D A {p : ℤ × ℤ | p.1 = 0} := by
  have : regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
      (regionBasis A {p : ℤ × ℤ | p.1 = 0} : Set (G × ℤ)) := by
    ext ⟨x, a⟩
    simp only [regionBasis, Set.mem_ofPred_eq]
    have := h x
    omega
  rw [regionRank, regionRank, this]

/-- Below the levels of the generators `C{max(i, j - s) = 0}` is a translate of `C{j = 0}`. -/
theorem regionRank_max_of_ge
    (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b)) {s : ℤ}
    (h : ∀ x, s ≤ A x) :
    regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = regionRank D A {p : ℤ × ℤ | p.2 = 0} := by
  have hrow : ∀ t : ℤ, Finite (regionBasis A {p : ℤ × ℤ | p.2 = t} : Set (G × ℤ)) := fun t =>
    finite_region fun x a b (h1 : a + A x = t) (h2 : b + A x = t) => by omega
  have hrank : ∀ t : ℤ, regionRank D A {p : ℤ × ℤ | p.2 = t} =
      regionRank D A {p : ℤ × ℤ | p.2 = 0} := fun t => by
    induction t using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      have := hrow (n + 1)
      rw [← ih, ← regionRank_translate hU {p : ℤ × ℤ | p.2 = n + 1}]
      congr 1
      ext p
      simp only [Set.mem_ofPred_eq]
      omega
    | pred n ih =>
      have := hrow (-n)
      rw [← ih, ← regionRank_translate hU {p : ℤ × ℤ | p.2 = -n}]
      congr 1
      ext p
      simp only [Set.mem_ofPred_eq]
      omega
  have : regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
      (regionBasis A {p : ℤ × ℤ | p.2 = s} : Set (G × ℤ)) := by
    ext ⟨x, a⟩
    simp only [regionBasis, Set.mem_ofPred_eq]
    have := h x
    omega
  rw [← hrank s, regionRank, regionRank, this]

include hD hfil hχ in
/-- All the subquotient complexes `C{max(i, j - s) = 0}` have one-dimensional homology when
`C{i = 0}` and `C{j = 0}` have and the dimensions over a set containing every `s` strictly between
the least and the greatest level add up to at most the size of that set. -/
theorem regionRank_max_eq_one
    (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))
    (hi : regionRank D A {p : ℤ × ℤ | p.1 = 0} = 1)
    (hj : regionRank D A {p : ℤ × ℤ | p.2 = 0} = 1) (S : Finset ℤ)
    (hS : ∀ s, (∃ x, s < A x) → (∃ x, A x < s) → s ∈ S)
    (h : ∑ s ∈ S, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} ≤ S.card) (s : ℤ) :
    regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1 := by
  by_cases h1 : ∀ x, A x ≤ s
  · rw [regionRank_max_of_le h1, hi]
  by_cases h2 : ∀ x, s ≤ A x
  · rw [regionRank_max_of_ge hU h2, hj]
  push Not at h1 h2
  exact regionRank_max_eq_one_of_sum_le hD hfil hχ S h (hS s h1 h2)

end FloerAnalysis
