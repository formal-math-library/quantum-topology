import Canon.KhovanovRozansky.Rasmussen.CollapsedHHH
import Canon.KhovanovRozansky.Rasmussen.Sanity
import Canon.Lemmas.KhovanovRozansky.Rasmussen.SecondPage
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Markov
import Canon.Lemmas.Soergel.TwoStrandTrefoil
import Canon.Lemmas.Algebra.FinrankAdditive

/-!
# Tests for the triply graded homology with the `sl(n)` bigrading

* The collapse: the group of tridegree `(c, h, b)` is a summand of the collapsed homology in
  homological degree `b - e - h` and quantum degree `Q + n A`, with `Q = c + 2 h + m` and
  `A = e - m + 2 h`.
* The unknot, the closed braid of the empty word on one strand: the collapsed homology is a line
  in the bidegrees `(0, 2 k + 1 - n)` and `(-1, 2 k + 1 + n)` and zero elsewhere. These are the
  monomials `a⁻¹ q^(2k+1)` and `a q^(2k+1)` of `ℚ[x] ⊗ Λ[θ]`, with `x` of `q`-exponent `2`. In
  every quantum degree the dimension in homological degree `0` minus the dimension in
  homological degree `-1` is that of `ℚ[x]/(xⁿ)`, the `sl(n)` homology of the unknot.
* The unknot with one crossing of either sign, the closed braids of the generator on two strands
  and of its inverse: the collapsed homology is that of the unknot without crossings, the number
  of strands and the writhe making up for the shifts of the Rouquier complex.
* The trefoil, the closed braid of the cube of the generator on two strands: the dimension of the
  collapsed homology in every bidegree, for every `n`. It differs from that of the unknot, and
  for `n = 2` its graded Euler characteristic is the unnormalised Jones polynomial
  `q + q³ + q⁵ - q⁹` of the trefoil.
* For every braid word the collapsed homology is the second page of Rasmussen's spectral
  sequence, it does not change when a strand and a crossing are added, and it depends only on
  the link that the braid closes to.
-/

namespace KhovanovRozansky
namespace Rasmussen
namespace CollapsedSanity

open Sanity

/-! ### Fixtures -/

/-- The empty braid word on one strand; its closed braid is the unknot without crossings. -/
def unknotWord : List (Fin (1 - 1) × Bool) :=
  []

/-- The braid word of the generator on two strands; its closed braid is an unknot with one
positive crossing. -/
def crossingWord : List (Fin (2 - 1) × Bool) :=
  [(0, true)]

/-- The braid word of the inverse of the generator on two strands; its closed braid is an unknot
with one negative crossing. -/
def crossingInvWord : List (Fin (2 - 1) × Bool) :=
  [(0, false)]

/-- The braid word of the cube of the generator on two strands; its closed braid is a
trefoil. -/
def trefoilWord : List (Fin (2 - 1) × Bool) :=
  [(0, true), (0, true), (0, true)]

variable (n : ℕ)

/-! ### The collapse -/

/-- The collapsed homology written with any formulas for the internal and the homological
degree of the summands that agree with those of the definition. -/
theorem nonempty_collapsedHHH_equiv_directSum {m : ℕ} (w : List (Fin (m - 1) × Bool)) (i j : ℤ)
    (c b : ℤ → ℤ) (hc : ∀ h, c h = j - 2 * h - m - n * (writhe w - m + 2 * h))
    (hb : ∀ h, b h = i + writhe w + h) :
    Nonempty (collapsedHHH n w i j ≃ₗ[ℚ]
      DirectSum ℤ fun h => Soergel.HHH (Soergel.rouquierEH ℚ m w) (c h) h (b h)) := by
  obtain rfl : c = fun h => j - 2 * h - m - n * (writhe w - m + 2 * h) := funext hc
  obtain rfl : b = fun h => i + writhe w + h := funext hb
  exact ⟨LinearEquiv.refl _ _⟩

/-- Property. Every tridegree collapses to the bidegree that the rule of the source gives: the
triply graded homology group of internal degree `c`, Hochschild degree `h` and homological
degree `b` embeds into the collapsed homology of homological degree `b - e - h` and quantum
degree `Q + n A`, where `Q = c + 2 h + m` is its `q`-exponent, `A = e - m + 2 h` its
`a`-exponent and `e` the writhe. -/
theorem exists_injective_HHH_collapsedHHH {m : ℕ} (w : List (Fin (m - 1) × Bool)) (c h b : ℤ) :
    ∃ f : Soergel.HHH (Soergel.rouquierEH ℚ m w) c h b →ₗ[ℚ]
        collapsedHHH n w (b - writhe w - h) (c + 2 * h + m + n * (writhe w - m + 2 * h)),
      Function.Injective f := by
  have key : ∀ c' b' : ℤ, c' = c → b' = b →
      ∃ f : Soergel.HHH (Soergel.rouquierEH ℚ m w) c h b →ₗ[ℚ]
        Soergel.HHH (Soergel.rouquierEH ℚ m w) c' h b', Function.Injective f := by
    rintro c' b' rfl rfl
    exact ⟨LinearMap.id, Function.injective_id⟩
  obtain ⟨f, hf⟩ := key
    (c + 2 * h + m + n * (writhe w - m + 2 * h) - 2 * h - m - n * (writhe w - m + 2 * h))
    (b - writhe w - h + writhe w + h) (by ring) (by ring)
  exact ⟨(DirectSum.lof ℚ ℤ (fun h' => Soergel.HHH (Soergel.rouquierEH ℚ m w)
      (c + 2 * h + m + n * (writhe w - m + 2 * h) - 2 * h' - m - n * (writhe w - m + 2 * h'))
      h' (b - writhe w - h + writhe w + h')) h) ∘ₗ f,
    (DirectSum.of_injective (β := fun h' => Soergel.HHH (Soergel.rouquierEH ℚ m w)
      (c + 2 * h + m + n * (writhe w - m + 2 * h) - 2 * h' - m - n * (writhe w - m + 2 * h'))
      h' (b - writhe w - h + writhe w + h')) h).comp hf⟩

/-! ### The unknot -/

/-- The collapsed homology of the empty word on one strand, with the number of strands and the
writhe put in. -/
theorem nonempty_collapsedHHH_unknot_equiv (i j : ℤ) :
    Nonempty (collapsedHHH n unknotWord i j ≃ₗ[ℚ]
      DirectSum ℤ fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 1 unknotWord)
        (j - 2 * h - 1 - n * (2 * h - 1)) h (i + h)) :=
  nonempty_collapsedHHH_equiv_directSum n unknotWord i j _ _
    (fun h => by simp only [writhe, unknotWord, List.countP_nil]; push_cast; ring)
    (fun h => by simp only [writhe, unknotWord, List.countP_nil]; push_cast; ring)

/-- Value. The unknot in homological degree `0`: the collapsed homology is a line in every
quantum degree `2 e + 1 - n`. These are the classes `xᵉ` of `ℚ[x] ⊗ Λ[θ]`, of `a`-exponent `-1`
and `q`-exponent `2 e + 1`: the variable `x` has `q`-exponent `2`. -/
theorem collapsedHHH_unknot_zero (e : ℕ) :
    Nonempty (collapsedHHH n unknotWord 0 (2 * e + 1 - n) ≃ₗ[ℚ] ℚ) := by
  obtain ⟨e1⟩ := nonempty_collapsedHHH_unknot_equiv n 0 (2 * e + 1 - n)
  obtain ⟨e2⟩ := page_two_unknot_equiv_HHH n 0 (2 * e + 1 - n)
  obtain ⟨e3⟩ := page_unknot_zero n 2 e (Or.inl le_rfl)
  exact ⟨e1.trans (e2.symm.trans e3)⟩

/-- Value. The unknot in homological degree `-1`: the collapsed homology is a line in every
quantum degree `2 d + 1 + n`. These are the classes `x^d θ` of `ℚ[x] ⊗ Λ[θ]`, of `a`-exponent
`1` and `q`-exponent `2 d + 1`. -/
theorem collapsedHHH_unknot_neg_one (d : ℕ) :
    Nonempty (collapsedHHH n unknotWord (-1) (2 * d + 1 + n) ≃ₗ[ℚ] ℚ) := by
  obtain ⟨e1⟩ := nonempty_collapsedHHH_unknot_equiv n (-1) (2 * d + 1 + n)
  obtain ⟨e2⟩ := page_two_unknot_equiv_HHH n (-1) (2 * d + 1 + n)
  obtain ⟨e3⟩ := page_unknot_neg_one n 2 le_rfl d
  exact ⟨e1.trans (e2.symm.trans e3)⟩

/-- Value. The collapsed homology of the unknot vanishes in every other bidegree. -/
theorem subsingleton_collapsedHHH_unknot (i j : ℤ)
    (h : ¬ (i = -1 ∧ ∃ d : ℕ, j = 2 * d + 1 + n)) (h' : ¬ (i = 0 ∧ ∃ e : ℕ, j = 2 * e + 1 - n)) :
    Subsingleton (collapsedHHH n unknotWord i j) := by
  obtain ⟨e1⟩ := nonempty_collapsedHHH_unknot_equiv n i j
  obtain ⟨e2⟩ := page_two_unknot_equiv_HHH n i j
  have := subsingleton_page_unknot_of_bidegree n 2 i j h h'
  exact (e1.trans e2.symm).toEquiv.subsingleton

/-- Value. The dimensions of the collapsed homology of the unknot in homological degree `0`:
one in the quantum degrees `1 - n, 3 - n, 5 - n, …`, zero in the others. -/
theorem finrank_collapsedHHH_unknot_zero (j : ℤ) :
    Module.finrank ℚ (collapsedHHH n unknotWord 0 j) =
      if 1 - (n : ℤ) ≤ j ∧ Odd (j + n) then 1 else 0 := by
  split_ifs with hc
  · obtain ⟨hj, k, hk⟩ := hc
    obtain ⟨e, rfl⟩ : ∃ e : ℕ, j = 2 * e + 1 - n := ⟨k.toNat, by omega⟩
    obtain ⟨f⟩ := collapsedHHH_unknot_zero n e
    rw [f.finrank_eq, Module.finrank_self]
  · have := subsingleton_collapsedHHH_unknot n 0 j (fun h => by omega)
      (fun h => hc (by
        obtain ⟨-, e, rfl⟩ := h
        exact ⟨by omega, e, by ring⟩))
    exact Module.finrank_zero_of_subsingleton

/-- Value. The dimensions of the collapsed homology of the unknot in homological degree `-1`:
one in the quantum degrees `n + 1, n + 3, n + 5, …`, zero in the others. -/
theorem finrank_collapsedHHH_unknot_neg_one (j : ℤ) :
    Module.finrank ℚ (collapsedHHH n unknotWord (-1) j) =
      if (n : ℤ) + 1 ≤ j ∧ Odd (j + n) then 1 else 0 := by
  split_ifs with hc
  · obtain ⟨hj, k, hk⟩ := hc
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = 2 * d + 1 + n := ⟨(k - n).toNat, by omega⟩
    obtain ⟨f⟩ := collapsedHHH_unknot_neg_one n d
    rw [f.finrank_eq, Module.finrank_self]
  · have := subsingleton_collapsedHHH_unknot n (-1) j
      (fun h => hc (by
        obtain ⟨-, d, rfl⟩ := h
        exact ⟨by omega, d + n, by ring⟩))
      (fun h => by omega)
    exact Module.finrank_zero_of_subsingleton

/-- Value. The graded Euler characteristic of the collapsed homology of the unknot: in the
quantum degree `j`, the dimension in homological degree `0` minus the dimension in homological
degree `-1` is `1` for `j = 1 - n, 3 - n, …, n - 1` and `0` otherwise. This is the graded
dimension of `ℚ[x]/(xⁿ)`, the `sl(n)` homology of the unknot, and the value at `a = qⁿ` of
`(a⁻¹ - a) / (q⁻¹ - q)`. -/
theorem finrank_collapsedHHH_unknot_sub (j : ℤ) :
    (Module.finrank ℚ (collapsedHHH n unknotWord 0 j) : ℤ) -
        Module.finrank ℚ (collapsedHHH n unknotWord (-1) j) =
      if 1 - (n : ℤ) ≤ j ∧ j ≤ n - 1 ∧ Odd (j + n) then 1 else 0 := by
  rw [finrank_collapsedHHH_unknot_zero, finrank_collapsedHHH_unknot_neg_one]
  by_cases hodd : Odd (j + n)
  · have hne : j ≠ n := by
      obtain ⟨k, hk⟩ := hodd
      omega
    by_cases h1 : 1 - (n : ℤ) ≤ j
    · by_cases h2 : (n : ℤ) + 1 ≤ j
      · rw [if_pos ⟨h1, hodd⟩, if_pos ⟨h2, hodd⟩, if_neg (fun h => by have := h.2.1; omega)]
        norm_num
      · rw [if_pos ⟨h1, hodd⟩, if_neg (fun h => h2 h.1), if_pos ⟨h1, by omega, hodd⟩]
        norm_num
    · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 (by have := h.1; omega)),
        if_neg (fun h => h1 h.1)]
      norm_num
  · rw [if_neg (fun h => hodd h.2), if_neg (fun h => hodd h.2), if_neg (fun h => hodd h.2.2)]
    norm_num

/-- Non-example. The bidegree of the class `θ` of the unknot moves with `n`: it is
`(-1, 1 + n)`, so the bidegree `(-1, 2)` holds a line for `n = 1` and nothing for `n = 2`, where
the line is in the bidegree `(-1, 3)`. -/
theorem finrank_collapsedHHH_unknot_theta :
    Module.finrank ℚ (collapsedHHH 1 unknotWord (-1) 2) = 1 ∧
      Module.finrank ℚ (collapsedHHH 2 unknotWord (-1) 2) = 0 ∧
      Module.finrank ℚ (collapsedHHH 2 unknotWord (-1) 3) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_collapsedHHH_unknot_neg_one, if_pos ⟨by norm_num, 1, by norm_num⟩]
  · rw [finrank_collapsedHHH_unknot_neg_one, if_neg (fun h => by have := h.1; norm_num at this)]
  · rw [finrank_collapsedHHH_unknot_neg_one, if_pos ⟨by norm_num, 2, by norm_num⟩]

/-! ### The unknot with one crossing -/

/-- The writhe of the generator on two strands is `1`. -/
theorem writhe_crossingWord : writhe crossingWord = 1 := by
  decide

/-- The writhe of the inverse of the generator on two strands is `-1`. -/
theorem writhe_crossingInvWord : writhe crossingInvWord = -1 := by
  decide

/-- Value. The generator on two strands, whose closed braid is an unknot with one positive
crossing: its collapsed homology is that of the empty word on one strand in every bidegree.
Here the number of strands is `2` and the writhe is `1`. -/
theorem collapsedHHH_crossing_equiv_unknot (i j : ℤ) :
    Nonempty (collapsedHHH n crossingWord i j ≃ₗ[ℚ] collapsedHHH n unknotWord i j) := by
  obtain ⟨e1⟩ := nonempty_collapsedHHH_equiv_directSum n crossingWord i j
    (fun h => j - 2 * h - 2 - n * (2 * h - 1)) (fun h => i + 1 + h)
    (fun h => by rw [writhe_crossingWord]; push_cast; ring)
    (fun h => by rw [writhe_crossingWord])
  obtain ⟨e2⟩ := collapsed_HHH_crossing_equiv_unknot n i j
  obtain ⟨e3⟩ := nonempty_collapsedHHH_unknot_equiv n i j
  exact ⟨e1.trans (e2.trans e3.symm)⟩

/-- Value. The inverse of the generator on two strands, whose closed braid is an unknot with one
negative crossing: its collapsed homology is that of the empty word on one strand in every
bidegree. Here the number of strands is `2` and the writhe is `-1`. -/
theorem collapsedHHH_crossingInv_equiv_unknot (i j : ℤ) :
    Nonempty (collapsedHHH n crossingInvWord i j ≃ₗ[ℚ] collapsedHHH n unknotWord i j) := by
  obtain ⟨e1⟩ := nonempty_collapsedHHH_equiv_directSum n crossingInvWord i j
    (fun h => j - 2 * h - 2 - n * (2 * h - 3)) (fun h => i - 1 + h)
    (fun h => by rw [writhe_crossingInvWord]; push_cast; ring)
    (fun h => by rw [writhe_crossingInvWord]; ring)
  obtain ⟨e2⟩ := collapsed_HHH_crossingInv_equiv_unknot n i j
  obtain ⟨e3⟩ := nonempty_collapsedHHH_unknot_equiv n i j
  exact ⟨e1.trans (e2.trans e3.symm)⟩

/-! ### The trefoil -/

/-- The writhe of the cube of the generator on two strands is `3`. -/
theorem writhe_trefoilWord : writhe trefoilWord = 3 := by
  decide

/-- Value. The trefoil, the closed braid of the cube of the generator on two strands: the
dimension of its collapsed homology in every bidegree, for every `n`. It is zero unless `j + n`
is odd. Then there is a line in homological degree `0` from the quantum degree `n - 1` on, in
degree `-1` from `3 n - 1` on, in degree `-2` from `n + 3` on, in degree `-3` from `3 n + 1` on
and a second one from `3 n + 3` on, and in degree `-4` from `5 n + 1` on: the six monomials of
`(a (q⁻¹ + q³) - a³ (q⁻¹ + q + q³) + a⁵ q) / (1 - q²)`, the HOMFLY-PT polynomial of the trefoil,
at `a = qⁿ`. They are the two families of lines of the unknot, `a⁻¹ q^(2k+1)` in degree `0` and
`a q^(2k+1)` in degree `-1`, moved by `a² q⁻²` in degree `0`, by `a² q²` in degree `-2` and by
`a⁴` in degree `-3`, the three classes of the reduced triply graded homology of the trefoil. -/
theorem finrank_collapsedHHH_trefoil (i j : ℤ) :
    Module.finrank ℚ (collapsedHHH n trefoilWord i j) =
      if Odd (j + n) then
        (if i = 0 ∧ (n : ℤ) - 1 ≤ j then 1 else 0) +
        (if i = -1 ∧ 3 * (n : ℤ) - 1 ≤ j then 1 else 0) +
        (if i = -2 ∧ (n : ℤ) + 3 ≤ j then 1 else 0) +
        (if i = -3 ∧ 3 * (n : ℤ) + 1 ≤ j then 1 else 0) +
        (if i = -3 ∧ 3 * (n : ℤ) + 3 ≤ j then 1 else 0) +
        (if i = -4 ∧ 5 * (n : ℤ) + 1 ≤ j then 1 else 0)
      else 0 := by
  obtain ⟨e⟩ := nonempty_collapsedHHH_equiv_directSum n trefoilWord i j
    (fun h => j - 2 * h - 2 - n * (1 + 2 * h)) (fun h => i + 3 + h)
    (fun h => by rw [writhe_trefoilWord]; push_cast; ring)
    (fun h => by rw [writhe_trefoilWord])
  rw [e.finrank_eq]
  have hfin : ∀ h : ℤ, Module.Finite ℚ (Soergel.HHH (Soergel.rouquierEH ℚ 2 trefoilWord)
      (j - 2 * h - 2 - n * (1 + 2 * h)) h (i + 3 + h)) :=
    fun h => Soergel.TwoStrand.finite_HHH_rouquierEH_trefoil ℚ _ _ _
  have hrank := Soergel.TwoStrand.finrank_HHH_rouquierEH_trefoil ℚ
  have hsub : ∀ h : ℤ, h ∉ ({0, 1, 2} : Finset ℤ) →
      Subsingleton (Soergel.HHH (Soergel.rouquierEH ℚ 2 trefoilWord)
        (j - 2 * h - 2 - n * (1 + 2 * h)) h (i + 3 + h)) := by
    intro h hh
    have := hfin h
    refine (Module.finrank_eq_zero_iff_of_free ℚ _).mp ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    rw [show trefoilWord = [(0, true), (0, true), (0, true)] from rfl, hrank,
      if_neg (fun hc => by omega), if_neg (fun hc => by omega), if_neg (fun hc => by omega)]
  rw [Module.finrank_directSum_of_subsingleton
    (fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 2 trefoilWord)
      (j - 2 * h - 2 - n * (1 + 2 * h)) h (i + 3 + h)) {0, 1, 2} hsub]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show trefoilWord = [(0, true), (0, true), (0, true)] from rfl, hrank, hrank, hrank]
  have key : ∀ x : ℤ, (x - (j + n + 1)) % 2 = 0 → (Even x ↔ Odd (j + n)) := by
    intro x hx
    rw [Int.even_iff, Int.odd_iff]
    omega
  simp (disch := omega) only [key]
  by_cases hpar : Odd (j + n)
  · simp only [hpar, and_true, if_true]
    grind
  · simp only [hpar, and_false, if_false, add_zero]

/-- Value. The collapsed homology of the trefoil vanishes outside the homological degrees
`-4, …, 0`. -/
theorem finrank_collapsedHHH_trefoil_of_not_mem (i j : ℤ) (hi : i < -4 ∨ 0 < i) :
    Module.finrank ℚ (collapsedHHH n trefoilWord i j) = 0 := by
  rw [finrank_collapsedHHH_trefoil]
  split_ifs <;> omega

/-- Value. For `n = 2` the graded Euler characteristic of the collapsed homology of the trefoil
is `q + q³ + q⁵ - q⁹`, the unnormalised Jones polynomial of the trefoil: in the quantum degree
`j` the alternating sum of the dimensions over the homological degrees `0, -1, -2, -3, -4` is
`1` for `j = 1, 3, 5`, `-1` for `j = 9` and `0` otherwise. -/
theorem finrank_collapsedHHH_trefoil_two_alternating (j : ℤ) :
    (Module.finrank ℚ (collapsedHHH 2 trefoilWord 0 j) : ℤ) -
        Module.finrank ℚ (collapsedHHH 2 trefoilWord (-1) j) +
        Module.finrank ℚ (collapsedHHH 2 trefoilWord (-2) j) -
        Module.finrank ℚ (collapsedHHH 2 trefoilWord (-3) j) +
        Module.finrank ℚ (collapsedHHH 2 trefoilWord (-4) j) =
      if j = 1 ∨ j = 3 ∨ j = 5 then 1 else if j = 9 then -1 else 0 := by
  simp only [finrank_collapsedHHH_trefoil, Int.odd_iff]
  push_cast
  grind

/-- Non-example. The collapsed homology tells the trefoil from the unknot: in the bidegree
`(-2, n + 3)` the trefoil has a line and the unknot has nothing. -/
theorem not_nonempty_collapsedHHH_trefoil_equiv_unknot :
    ¬ Nonempty (collapsedHHH n trefoilWord (-2) (n + 3) ≃ₗ[ℚ]
      collapsedHHH n unknotWord (-2) (n + 3)) := by
  rintro ⟨e⟩
  have h1 : Module.finrank ℚ (collapsedHHH n trefoilWord (-2) (n + 3)) = 1 := by
    rw [finrank_collapsedHHH_trefoil, if_pos ⟨n + 1, by ring⟩]
    norm_num
  have := subsingleton_collapsedHHH_unknot n (-2) (n + 3) (fun h => by omega) (fun h => by omega)
  rw [e.finrank_eq, Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

/-! ### Every braid word -/

/-- Property. For every braid word the second page of Rasmussen's spectral sequence, all
filtration degrees together, is the collapsed triply graded homology in the same homological
and quantum degree. -/
theorem nonempty_page_two_equiv_collapsedHHH {m : ℕ} (w : List (Fin (m - 1) × Bool)) (i j : ℤ) :
    Nonempty (page n w 2 i j ≃ₗ[ℚ] collapsedHHH n w i j) :=
  nonempty_page_two_bfc_equiv_HHH n w i j

/-- Property. The collapsed homology does not change under stabilisation: adding a strand to a
braid word on `m ≥ 1` strands, with a crossing of the last two strands of either sign, gives a
word with the same collapsed homology in every bidegree. The number of strands grows by one and
the writhe changes by one, and the shifts of the collapse make up for it. -/
theorem nonempty_collapsedHHH_stabilisation {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) (e : Bool) (i j : ℤ) :
    Nonempty (collapsedHHH n (m := m + 1) (((⟨m - 1, by omega⟩ : Fin (m + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 - 1)), x.2)) i j ≃ₗ[ℚ]
      collapsedHHH n w i j) := by
  obtain ⟨e1⟩ := (e2Equiv_rouquierBFC_stabilisation n hm w e).pagesEquivFrom 2 le_rfl i j
  obtain ⟨e3⟩ := nonempty_page_two_rouquierBFC_equiv_HHH n w i j
  exact (nonempty_page_two_rouquierBFC_equiv_HHH n _ i j).elim fun e2 =>
    ⟨e2.symm.trans (e1.trans e3)⟩

open scoped Manifold in
/-- Property. The collapsed homology is an invariant of the link: two braid words whose braids
have closures that are isotopic as oriented links have isomorphic collapsed homology in every
bidegree, whatever their numbers of strands and their writhes. -/
theorem nonempty_collapsedHHH_equiv_of_isotopicB (m m' c : ℕ)
    (w : List (Fin (m - 1) × Bool)) (w' : List (Fin (m' - 1) × Bool))
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c)
    (hL : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L)
    (hL' : Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) L')
    (h : L.IsotopicB L') (i j : ℤ) :
    Nonempty (collapsedHHH n w i j ≃ₗ[ℚ] collapsedHHH n w' i j) := by
  obtain ⟨e1⟩ := (e2Equiv_rouquierBFC_of_isotopic n m m' c w w' L L' hL hL' h).pagesEquivFrom
    2 le_rfl i j
  obtain ⟨e2⟩ := nonempty_page_two_rouquierBFC_equiv_HHH n w i j
  obtain ⟨e3⟩ := nonempty_page_two_rouquierBFC_equiv_HHH n w' i j
  exact ⟨e2.symm.trans (e1.trans e3)⟩

end CollapsedSanity
end Rasmussen
end KhovanovRozansky
