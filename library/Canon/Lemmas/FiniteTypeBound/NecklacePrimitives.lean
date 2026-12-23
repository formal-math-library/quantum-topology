/-
Linearly independent primitive chord diagrams indexed by restricted partitions.
-/
import Canon.Lemmas.FiniteTypeBound.Necklace
import Canon.Lemmas.FiniteTypeBound.NecklaceCoefficient
import Canon.Lemmas.FiniteTypeBound.RegularSpanning
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Primitive elements from restricted partitions

A partition of an even number `M` into `K` parts, none above `b`, gives a necklace with `2 * b`
segments: the odd parts and the even parts are put two by two into bridges and an even part left
over into a bubble. The classes of these necklaces are primitive of degree `2 * b + M + K`, and
the functional of the monomial with the exponents `b`, `b` and the parts of a partition vanishes
at all of them but the one of this partition. So they are linearly independent.

## Main results

* `FiniteTypeBound.card_partitions_le_finrank_primitive`.
-/

noncomputable section

namespace FiniteTypeBound

open MvPolynomial ChordDiagram

/-- The members of a list, two by two. -/
def pairUp : List ℕ → List (List ℕ)
  | [] => []
  | [r] => [[r]]
  | r :: s :: L => [r, s] :: pairUp L

/-- Pairing keeps the members and their order. -/
theorem flatten_pairUp : ∀ L : List ℕ, (pairUp L).flatten = L
  | [] => rfl
  | [_] => rfl
  | r :: s :: L => by simp [pairUp, flatten_pairUp L]

/-- Pairs have one or two members. -/
theorem length_mem_pairUp : ∀ (L : List ℕ), ∀ ν ∈ pairUp L, ν ≠ [] ∧ ν.length ≤ 2
  | [], ν, h => by simp [pairUp] at h
  | [r], ν, h => by
    simp only [pairUp, List.mem_singleton] at h
    simp [h]
  | r :: s :: L, ν, h => by
    simp only [pairUp, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact length_mem_pairUp L ν h

/-- There are at most as many pairs as members. -/
theorem length_pairUp_le : ∀ L : List ℕ, (pairUp L).length ≤ L.length
  | [] => le_rfl
  | [_] => le_rfl
  | r :: s :: L => by
    have := length_pairUp_le L
    simp [pairUp]
    omega

/-- Pairs of members of one parity have even sums, when the odd members are even in number. -/
theorem even_sum_mem_pairUp : ∀ (L : List ℕ),
    ((∀ r ∈ L, Even r) ∨ ((∀ r ∈ L, Odd r) ∧ Even L.length)) → ∀ ν ∈ pairUp L, Even ν.sum
  | [], _, ν, h => by simp [pairUp] at h
  | [r], hL, ν, h => by
    simp only [pairUp, List.mem_singleton] at h
    rcases hL with h' | ⟨-, h'⟩
    · simpa [h] using h' r (by simp)
    · simp at h'
  | r :: s :: L, hL, ν, h => by
    simp only [pairUp, List.mem_cons] at h
    rcases h with rfl | h
    · rcases hL with h' | ⟨h', -⟩
      · simpa using (h' r (by simp)).add (h' s (by simp))
      · simpa using (h' r (by simp)).add_odd (h' s (by simp))
    · refine even_sum_mem_pairUp L ?_ ν h
      rcases hL with h' | ⟨h', h''⟩
      · exact Or.inl fun t ht => h' t (by simp [ht])
      · refine Or.inr ⟨fun t ht => h' t (by simp [ht]), ?_⟩
        simpa [List.length_cons, parity_simps] using h''

/-- The segments of a list of parts: the odd ones two by two and the even ones two by two. -/
def partSegments (L : List ℕ) : List (List ℕ) :=
  pairUp (L.filter fun r => decide (Odd r)) ++ pairUp (L.filter fun r => !decide (Odd r))

/-- The parts in the segments are those of the list. -/
theorem perm_flatten_partSegments (L : List ℕ) : (partSegments L).flatten.Perm L := by
  rw [partSegments, List.flatten_append, flatten_pairUp, flatten_pairUp]
  exact List.filter_append_perm _ L

/-- A segment has one or two parts. -/
theorem length_mem_partSegments (L : List ℕ) {ν : List ℕ} (h : ν ∈ partSegments L) :
    ν ≠ [] ∧ ν.length ≤ 2 :=
  (List.mem_append.mp h).elim (length_mem_pairUp _ ν) (length_mem_pairUp _ ν)

/-- There are at most as many segments as parts. -/
theorem length_partSegments_le (L : List ℕ) : (partSegments L).length ≤ L.length := by
  rw [partSegments, List.length_append, ← (List.filter_append_perm (fun r => decide (Odd r)) L).length_eq,
    List.length_append]
  exact Nat.add_le_add (length_pairUp_le _) (length_pairUp_le _)

/-- The number of odd members has the parity of the sum. -/
theorem even_length_filter_odd (L : List ℕ) :
    Even (L.filter fun r => decide (Odd r)).length ↔ Even L.sum := by
  induction L with
  | nil => simp
  | cons r L ih =>
    rcases Nat.even_or_odd r with h | h
    · simp [Nat.not_odd_iff_even.mpr h, ih, Nat.even_add, h]
    · simp [h, ih, Nat.even_add, Nat.not_even_iff_odd.mpr h]

/-- With an even sum every segment has an even sum. -/
theorem even_sum_mem_partSegments {L : List ℕ} (hL : Even L.sum) {ν : List ℕ}
    (h : ν ∈ partSegments L) : Even ν.sum := by
  rcases List.mem_append.mp h with h | h
  · refine even_sum_mem_pairUp _ (Or.inr ⟨fun r hr => ?_, (even_length_filter_odd L).mpr hL⟩) ν h
    simpa using (List.mem_filter.mp hr).2
  · refine even_sum_mem_pairUp _ (Or.inl fun r hr => ?_) ν h
    simpa using (List.mem_filter.mp hr).2

/-- A product over the segments padded by empty ones is the product over the segments. -/
theorem prod_getD_nil {A : Type*} [CommMonoid A] (g : List ℕ → A) (hg : g [] = 1) :
    ∀ (S : List (List ℕ)) (n : ℕ), S.length ≤ n → ∏ l : Fin n, g (S.getD l []) = (S.map g).prod
  | [], n, _ => by simp [hg]
  | ν :: S, 0, h => by simp at h
  | ν :: S, n + 1, h => by
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons,
      ← prod_getD_nil g hg S n (by simpa using h)]
    simp

/-- A sum over the segments padded by empty ones is the sum over the segments. -/
theorem sum_getD_nil {A : Type*} [AddCommMonoid A] (g : List ℕ → A) (hg : g [] = 0) :
    ∀ (S : List (List ℕ)) (n : ℕ), S.length ≤ n → ∑ l : Fin n, g (S.getD l []) = (S.map g).sum
  | [], n, _ => by simp [hg]
  | ν :: S, 0, h => by simp at h
  | ν :: S, n + 1, h => by
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons,
      ← sum_getD_nil g hg S n (by simpa using h)]
    simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar of a segment with even sum is its main part up to terms without new colours. -/
theorem segmentEigen_sub_mainFactor_mem {ν : List ℕ} (hν : ν ≠ []) (hlen : ν.length ≤ 2)
    (he : Even ν.sum) (i j : ι) :
    segmentEigen ν (i, j) - mainFactor ν i j ∈ lowerPart i j (ν.length - 1) := by
  have hflip : ∀ r : ℕ, ∑ f, (X j - X f : MvPolynomial ι ℚ) ^ r
      = (-1) ^ r * ∑ f, (X f - X j) ^ r := fun r => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [← mul_pow]; ring
  rcases ν with - | ⟨r, - | ⟨s, - | ⟨t, L⟩⟩⟩
  · exact absurd rfl hν
  · have hr : Even r := by simpa using he
    simp [segmentEigen, mainFactor, sideFactor, hflip, hr.neg_one_pow]
  · have hrs : Even (r + s) := by simpa using he
    have hmain : segmentEigen [r, s] (i, j) - mainFactor [r, s] i j
        = -(2 * ((X j - X i) ^ r * (X j - X i) ^ s)) := by
      simp only [segmentEigen, mainFactor, sideFactor, hflip, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      rw [mul_mul_mul_comm, ← pow_add, hrs.neg_one_pow]
      ring
    rw [hmain]
    refine neg_mem fun m hm => ?_
    have hsub : m.support ⊆ {i, j} := by
      intro c hc
      have h₁ : c ∈ (2 * ((X j - X i) ^ r * (X j - X i) ^ s) : MvPolynomial ι ℚ).vars :=
        (mem_vars_iff_mem_support c).mpr ⟨m, hm, hc⟩
      rw [← pow_add, show (2 : MvPolynomial ι ℚ) = C 2 from (map_ofNat C 2).symm] at h₁
      have h₂ := vars_mul _ _ h₁
      rw [vars_C, Finset.empty_union] at h₂
      have h₃ := vars_sub_subset _ (vars_pow _ _ h₂)
      simp only [vars_X, Finset.mem_union, Finset.mem_singleton] at h₃
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    show (m.support \ {i, j}).card ≤ [r, s].length - 1
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub]
    simp
  · simp at hlen

/-- The colours of a monomial, each repeated as often as its exponent. -/
def colourList {n : ℕ} (μ : Fin n →₀ ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun c => List.replicate (μ c) c

/-- The length of the list of colours is the degree of the monomial. -/
theorem length_colourList {n : ℕ} (μ : Fin n →₀ ℕ) : (colourList μ).length = ∑ c, μ c := by
  simp [colourList, List.length_flatMap, ← List.sum_ofFn, List.ofFn_eq_map]

/-- The monomial of the list of colours is the monomial. -/
theorem sum_single_colourList {n : ℕ} (μ : Fin n →₀ ℕ) :
    ((colourList μ).map fun c => Finsupp.single c 1).sum = μ := by
  rw [colourList, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map,
    ← List.ofFn_eq_map, List.sum_ofFn]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (Finsupp.univ_sum_single μ)
  simp [List.map_replicate, List.sum_replicate]

/-- Partitions of an even number `M` into `K` parts, all at most `b`, give at least as many
dimensions of primitive elements of degree `2 * b + M + K`. -/
theorem card_partitions_le_finrank_primitive (b K M : ℕ) (hM : Even M) (hK : K < 2 * b) :
    ((Finset.univ : Finset (Nat.Partition M)).filter fun p =>
        p.parts.card = K ∧ ∀ i ∈ p.parts, i ≤ b).card
      ≤ Module.finrank ℚ (ReducedSpace.primitivePart ℚ (2 * b + M + K)) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * b = m + 1 := ⟨2 * b - 1, by omega⟩
  have := (finrank_reducedDegree_le_regularCount ℚ (2 * b + M + K)).1
  have : Module.Finite ℚ (ReducedSpace.primitivePart ℚ (2 * b + M + K)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  set S := (Finset.univ : Finset (Nat.Partition M)).filter fun p =>
    p.parts.card = K ∧ ∀ i ∈ p.parts, i ≤ b with hS
  let parts : S → List ℕ := fun p => p.1.parts.toList
  let seg : S → Fin (m + 1) → List ℕ := fun p l => (partSegments (parts p)).getD l []
  have hpK : ∀ p : S, (parts p).length = K := fun p => by
    simpa [parts] using (Finset.mem_filter.mp p.2).2.1
  have hsum : ∀ p : S, (parts p).sum = M := fun p => by
    rw [Multiset.sum_toList, p.1.parts_sum]
  have hflat : ∀ p : S, (partSegments (parts p)).flatten.sum = M
      ∧ (partSegments (parts p)).flatten.length = K := fun p =>
    ⟨(perm_flatten_partSegments _).sum_eq.trans (hsum p),
      (perm_flatten_partSegments _).length_eq.trans (hpK p)⟩
  have hlt : ∀ p : S, (partSegments (parts p)).length < m + 1 := fun p =>
    lt_of_le_of_lt (length_partSegments_le _) (by rw [hpK]; omega)
  have hseg : ∀ p l, seg p l = [] ∨ seg p l ∈ partSegments (parts p) := fun p l => by
    by_cases h : (l : ℕ) < (partSegments (parts p)).length
    · exact Or.inr (by rw [show seg p l = _ from List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    · exact Or.inl (by simp [seg, Nat.le_of_not_lt h])
  have hlen : ∀ p l, (seg p l).length ≤ 2 := fun p l => by
    rcases hseg p l with h | h
    · simp [h]
    · exact (length_mem_partSegments _ h).2
  have hmem : ∀ (p : S) (r : ℕ), r ∈ (partSegments (parts p)).flatten → 1 ≤ r ∧ r ≤ b :=
    fun p r hr => by
      have h : r ∈ p.1.parts := Multiset.mem_toList.mp ((perm_flatten_partSegments _).mem_iff.mp hr)
      exact ⟨p.1.parts_pos h, (Finset.mem_filter.mp p.2).2.2 r h⟩
  have hpos : ∀ p l, (seg p l).length = 2 → ∀ r ∈ seg p l, r ≠ 0 := fun p l _ r hr => by
    rcases hseg p l with h | h
    · simp [h] at hr
    · have := (hmem p r (List.mem_flatten.mpr ⟨_, h, hr⟩)).1
      omega
  have hsums : ∀ p, ∑ l, (seg p l).sum = M := fun p => by
    rw [sum_getD_nil (fun ν => ν.sum) rfl _ _ (hlt p).le, ← List.sum_flatten, (hflat p).1]
  have hlens : ∀ p, ∑ l, (seg p l).length = K := fun p => by
    rw [sum_getD_nil (fun ν => ν.length) rfl _ _ (hlt p).le, ← List.length_flatten, (hflat p).2]
  let x : S → ReducedSpace ℚ 1 := fun p => bracketClass (necklaceSlots (seg p))
  have hx : ∀ p, x p ∈ ReducedSpace.primitivePart ℚ (2 * b + M + K) := fun p => by
    have h := bracketClass_mem_primitivePart (isPaired_necklaceSlots (seg p))
      (isLinked_necklaceSlots _)
    rw [card_necklaceChord, Finset.sum_add_distrib, hsums p, hlens p] at h
    rw [show 2 * b + M + K = m + 1 + (M + K) by omega]
    exact h
  let μ : S → Fin (K + 2) →₀ ℕ := fun p => Finsupp.equivFunOnFinite.symm fun c =>
    (b :: b :: parts p).get (Fin.cast (by simp [hpK p]) c)
  have hμmap : ∀ p, Finset.univ.val.map (μ p) = b ::ₘ b ::ₘ p.1.parts := fun p => by
    rw [Fin.univ_val_map, show List.ofFn (⇑(μ p)) = b :: b :: parts p from ?_]
    · rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.coe_toList]
    refine List.ext_getElem (by simp [hpK p]) fun n h₁ h₂ => ?_
    rw [List.getElem_ofFn]
    rfl
  have hμ : ∀ p c, 1 ≤ μ p c ∧ μ p c ≤ b := fun p c => by
    have h : μ p c ∈ Finset.univ.val.map (μ p) := Multiset.mem_map_of_mem _ (Finset.mem_univ c)
    rw [hμmap, Multiset.mem_cons, Multiset.mem_cons] at h
    rcases h with h | h | h
    · omega
    · omega
    · exact ⟨p.1.parts_pos h, (Finset.mem_filter.mp p.2).2.2 _ h⟩
  have hμsum : ∀ p, ∑ c, μ p c = 2 * b + M := fun p => by
    rw [Finset.sum_eq_multiset_sum, hμmap, Multiset.sum_cons, Multiset.sum_cons, p.1.parts_sum]
    omega
  let f : S → ReducedSpace ℚ 1 →ₗ[ℚ] ℚ := fun p =>
    (wordFunctional (colourList (μ p))).comp (unframedSection ℚ 1)
  have hf : ∀ p q, f p (x q) = 0 ↔ p ≠ q := by
    intro p q
    obtain ⟨a, ha, h⟩ := exists_wordFunctional_bracketClass (κ := NecklaceChord (seg q))
      (colourList (μ p))
    have h' := h (necklaceSlots (seg q)) (isPaired_necklaceSlots _)
      (isBracket_necklaceSlots _) (by
        rw [length_necklaceSlots, length_colourList, hsums q, hμsum p, hm])
    have hl₀ : seg q (Fin.last m) = [] := by
      simp [seg, Nat.le_of_lt_succ (hlt q)]
    rw [sum_single_colourList, sum_necklace _ (hlen q) (hpos q) _ hl₀] at h'
    show (f p) (bracketClass (necklaceSlots (seg q))) = 0 ↔ _
    rw [h', mul_eq_zero, or_iff_right ha]
    have hsum' : (∑ i, ∑ j, (X j - X i) ^ (m + 1) * ∏ l, segmentEigen (seg q l) (i, j))
        = necklaceSum b (partSegments (parts q))
          (fun (i j : Fin (K + 2)) ν => segmentEigen ν (i, j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact congrArg₂ (· * ·) (by rw [hm])
        (prod_getD_nil (fun ν => segmentEigen ν (i, j)) (by simp [segmentEigen]) _ _ (hlt q).le)
    rw [hsum', coeff_necklaceSum_eq_zero_iff b _ _
      (fun ν hν => (length_mem_partSegments _ hν).1)
      (fun ν hν i j _ => segmentEigen_sub_mainFactor_mem (length_mem_partSegments _ hν).1
        (length_mem_partSegments _ hν).2
        (even_sum_mem_partSegments (by rw [hsum q]; exact hM) hν) i j)
      (by simp [(hflat q).2]) (μ p) (hμ p) (by rw [hμsum p, (hflat q).1]), hμmap,
      ne_eq, ne_eq]
    refine not_congr ?_
    rw [Multiset.cons_inj_right, Multiset.cons_inj_right,
      Multiset.coe_eq_coe.mpr (perm_flatten_partSegments (parts q)), Multiset.coe_toList,
      ← Nat.Partition.ext_iff, Subtype.val_inj]
  have hind : LinearIndependent ℚ
      (fun p : S => (⟨x p, hx p⟩ : ReducedSpace.primitivePart ℚ (2 * b + M + K))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have h := congrArg (fun y : ReducedSpace.primitivePart ℚ (2 * b + M + K) => f p y) hg
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
      smul_eq_mul, ZeroMemClass.coe_zero, map_zero] at h
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [(hf p q).mpr (Ne.symm hq), mul_zero])
      (by simp)] at h
    exact (mul_eq_zero.mp h).resolve_right fun h0 => (hf p p).mp h0 rfl
  simpa using hind.fintype_card_le_finrank

end FiniteTypeBound

end
