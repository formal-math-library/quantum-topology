import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Preorder.Chain

/-!
# Weights on the product of a chain with an edge

A point of the product of the simplex on `n + 1` vertices with an interval is a pair of weights,
on `Fin (n + 1)` and on `Fin 2`. It is in one way only the pair of marginals of a weight on
`Fin (n + 1) × Fin 2` whose support is a chain. Such a weight is pushed forward from the weights
on a chain without repetition, and of two monotone presentations of one weight one is obtained
from the other through that chain.

## Main results

* `eq_of_marginals`: a weight carried by a chain is determined by its two marginals.
* `exists_marginals`: every pair of weights is the pair of marginals of such a weight.
* `exists_injective_presentation`: a weight carried by a chain comes from an injective monotone
  map.
* `exists_factor`: a presentation of such a weight factors through the injective one.
-/

open Finset

namespace CobordismProgram.Realization

section Map

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The weight pushed forward along a map is the sum over the preimage. -/
theorem map_apply_eq_sum [DecidableEq κ] (f : ι → κ) (z : stdSimplex ℝ ι) (k : κ) :
    stdSimplex.map f z k = ∑ i with f i = k, z i := by
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]

/-- Where no positive weight is sent the pushed forward weight vanishes. -/
theorem map_apply_eq_zero (f : ι → κ) (z : stdSimplex ℝ ι) {k : κ}
    (h : ∀ i, f i = k → z i = 0) : stdSimplex.map f z k = 0 := by
  classical
  rw [map_apply_eq_sum]
  exact sum_eq_zero fun i hi ↦ h i (mem_filter.1 hi).2

/-- An injective map keeps the weight of each point. -/
theorem map_apply_of_injective {f : ι → κ} (hf : Function.Injective f) (z : stdSimplex ℝ ι)
    (i : ι) : stdSimplex.map f z (f i) = z i := by
  classical
  rw [map_apply_eq_sum]
  exact sum_eq_single_of_mem i (by simp) fun j hj hne ↦ absurd (hf (mem_filter.1 hj).2) hne

/-- Pushing weights forward along an injective map is injective. -/
theorem map_injective {f : ι → κ} (hf : Function.Injective f) :
    Function.Injective (stdSimplex.map (S := ℝ) f) := fun z z' h ↦
  stdSimplex.ext <| funext fun i ↦ by
    rw [← map_apply_of_injective hf z i, h, map_apply_of_injective hf]

/-- The image of a point carries at least its weight. -/
theorem le_map_apply (f : ι → κ) (z : stdSimplex ℝ ι) (i : ι) :
    z i ≤ stdSimplex.map f z (f i) := by
  classical
  rw [map_apply_eq_sum]
  exact single_le_sum (fun j _ ↦ stdSimplex.zero_le z j) (by simp)

end Map

/-- A weight on a simplex is pushed forward from positive weights on a face. -/
theorem exists_positive_face {m : ℕ} (z : stdSimplex ℝ (Fin (m + 1))) :
    ∃ (r : ℕ) (β : Fin (r + 1) →o Fin (m + 1)) (z' : stdSimplex ℝ (Fin (r + 1))),
      (∀ i, 0 < z' i) ∧ stdSimplex.map β z' = z := by
  classical
  set S := univ.filter fun i ↦ 0 < z i
  have hS : S.Nonempty := by
    by_contra h
    have : ∑ i, z i = 0 := sum_eq_zero fun i _ ↦ le_antisymm
      (not_lt.1 fun hi ↦ h ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩) (stdSimplex.zero_le z i)
    rw [stdSimplex.sum_eq_one z] at this
    exact one_ne_zero this
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero hS.card_ne_zero
  let e := S.orderEmbOfFin hr
  have hsum : ∑ i, z (e i) = 1 := by
    rw [← stdSimplex.sum_eq_one z,
      ← sum_subset (subset_univ S) fun i _ hi ↦ le_antisymm
        (not_lt.1 fun h ↦ hi (mem_filter.2 ⟨mem_univ _, h⟩)) (stdSimplex.zero_le z i),
      ← map_orderEmbOfFin_univ S hr, sum_map]
    rfl
  refine ⟨r, e.toOrderHom, ⟨fun i ↦ z (e i), fun i ↦ stdSimplex.zero_le z _, hsum⟩,
    fun i ↦ (mem_filter.1 (orderEmbOfFin_mem S hr i)).2, stdSimplex.ext <| funext fun k ↦ ?_⟩
  by_cases hk : k ∈ S
  · obtain ⟨i, rfl⟩ : k ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hk
    exact map_apply_of_injective e.injective _ i
  · rw [map_apply_eq_zero _ _ fun i hi ↦
      absurd (show k ∈ S by rw [← hi]; exact orderEmbOfFin_mem S hr i) hk]
    exact (le_antisymm (not_lt.1 fun h ↦ hk (mem_filter.2 ⟨mem_univ _, h⟩))
      (stdSimplex.zero_le z k)).symm

variable {n : ℕ}

/-- The weights on `Fin (n + 1) × Fin 2` whose support is a chain. -/
def IsChainWeight (w : stdSimplex ℝ (Fin (n + 1) × Fin 2)) : Prop :=
  IsChain (· ≤ ·) {p | 0 < w p}

/-- A weight pushed forward along a monotone map is carried by a chain. -/
theorem isChainWeight_map {m : ℕ} (x : Fin (m + 1) →o Fin (n + 1) × Fin 2)
    (z : stdSimplex ℝ (Fin (m + 1))) : IsChainWeight (stdSimplex.map x z) := by
  intro p hp q hq _
  have h : ∀ p, 0 < stdSimplex.map x z p → ∃ i, x i = p := fun p hp ↦ by
    by_contra! h
    exact hp.ne' (map_apply_eq_zero _ _ fun i hi ↦ absurd hi (h i))
  obtain ⟨i, rfl⟩ := h p hp
  obtain ⟨j, rfl⟩ := h q hq
  exact (le_total i j).imp (fun h ↦ x.monotone h) fun h ↦ x.monotone h

/-- The first marginal is the sum over the edge. -/
theorem map_fst_apply (w : stdSimplex ℝ (Fin (n + 1) × Fin 2)) (i : Fin (n + 1)) :
    stdSimplex.map Prod.fst w i = w (i, 0) + w (i, 1) := by
  rw [map_apply_eq_sum, sum_filter, Fintype.sum_prod_type, sum_comm, Fin.sum_univ_two]
  simp

/-- The weight of the first end in the second marginal. -/
theorem map_snd_apply_zero (w : stdSimplex ℝ (Fin (n + 1) × Fin 2)) :
    stdSimplex.map Prod.snd w 0 = ∑ i, w (i, 0) := by
  rw [map_apply_eq_sum, sum_filter, Fintype.sum_prod_type]
  simp

/-- On a chain, the weight below a bound at the first end is the smaller of the two marginals. -/
theorem sum_fst_eq_min {w : stdSimplex ℝ (Fin (n + 1) × Fin 2)} (hw : IsChainWeight w)
    (D : Finset (Fin (n + 1))) (hD : ∀ i ∈ D, ∀ j ≤ i, j ∈ D) :
    ∑ i ∈ D, w (i, 0) = min (∑ i ∈ D, (w (i, 0) + w (i, 1))) (∑ i, w (i, 0)) := by
  by_cases h : ∃ i ∈ D, 0 < w (i, 1)
  · obtain ⟨i, hi, hpos⟩ := h
    have hB : ∑ j ∈ D, w (j, 0) = ∑ j, w (j, 0) := sum_subset (subset_univ _) fun j _ hj ↦ by
      by_contra hne
      rcases hw hpos (lt_of_le_of_ne (stdSimplex.zero_le w _) (Ne.symm hne))
        (fun e ↦ by simp at e) with h' | h'
      · exact absurd h'.2 (by simp)
      · exact hj (hD i hi j h'.1)
    rw [hB, min_eq_right]
    rw [← hB]
    exact sum_le_sum fun j _ ↦ le_add_of_nonneg_right (stdSimplex.zero_le w _)
  · push Not at h
    have hA : ∑ j ∈ D, (w (j, 0) + w (j, 1)) = ∑ j ∈ D, w (j, 0) := sum_congr rfl fun j hj ↦ by
      rw [le_antisymm (h j hj) (stdSimplex.zero_le w _), add_zero]
    rw [hA, min_eq_left]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ stdSimplex.zero_le w _

/-- A weight carried by a chain is determined by its two marginals. -/
theorem eq_of_marginals {w w' : stdSimplex ℝ (Fin (n + 1) × Fin 2)} (hw : IsChainWeight w)
    (hw' : IsChainWeight w') (h₁ : stdSimplex.map Prod.fst w = stdSimplex.map Prod.fst w')
    (h₂ : stdSimplex.map Prod.snd w = stdSimplex.map Prod.snd w') : w = w' := by
  have ht : ∀ i, w (i, 0) + w (i, 1) = w' (i, 0) + w' (i, 1) := fun i ↦ by
    rw [← map_fst_apply, h₁, map_fst_apply]
  have hB : ∑ i, w (i, 0) = ∑ i, w' (i, 0) := by
    rw [← map_snd_apply_zero, h₂, map_snd_apply_zero]
  have hD : ∀ D : Finset (Fin (n + 1)), (∀ i ∈ D, ∀ j ≤ i, j ∈ D) →
      ∑ i ∈ D, w (i, 0) = ∑ i ∈ D, w' (i, 0) := fun D hD ↦ by
    rw [sum_fst_eq_min hw D hD, sum_fst_eq_min hw' D hD, hB, sum_congr rfl fun i _ ↦ ht i]
  have h0 : ∀ k, w (k, 0) = w' (k, 0) := fun k ↦ by
    have hi := hD (Iic k) fun i hi j hj ↦ mem_Iic.2 (hj.trans (mem_Iic.1 hi))
    rw [← Iio_insert k, sum_insert (by simp), sum_insert (by simp),
      hD (Iio k) fun i hi j hj ↦ mem_Iio.2 (hj.trans_lt (mem_Iio.1 hi))] at hi
    linarith
  refine stdSimplex.ext <| funext fun ⟨k, b⟩ ↦ ?_
  fin_cases b
  · exact h0 k
  · simpa using by linarith [ht k, h0 k]

/-- Every pair of weights is the pair of marginals of a weight carried by a chain. -/
theorem exists_marginals (t : stdSimplex ℝ (Fin (n + 1))) (s : stdSimplex ℝ (Fin 2)) :
    ∃ w : stdSimplex ℝ (Fin (n + 1) × Fin 2), IsChainWeight w ∧
      stdSimplex.map Prod.fst w = t ∧ stdSimplex.map Prod.snd w = s := by
  let T : ℕ → ℝ := fun j ↦ if h : j < n + 1 then t ⟨j, h⟩ else 0
  let A : ℕ → ℝ := fun j ↦ min (∑ i ∈ range j, T i) (s 0)
  let c : Fin (n + 1) → ℝ := fun k ↦ A (k + 1) - A k
  have hT0 : ∀ j, 0 ≤ T j := fun j ↦ by
    simp only [T]; split
    exacts [stdSimplex.zero_le t _, le_rfl]
  have hT : ∀ k : Fin (n + 1), T k = t k := fun k ↦ dif_pos k.2
  have hs0 := stdSimplex.zero_le s 0
  have hmono : ∀ {i j}, i ≤ j → ∑ l ∈ range i, T l ≤ ∑ l ∈ range j, T l := fun h ↦
    sum_le_sum_of_subset_of_nonneg (range_mono h) fun l _ _ ↦ hT0 l
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦
    sub_nonneg.2 (min_le_min_right _ (hmono (Nat.le_succ _)))
  have hct : ∀ k, c k ≤ t k := fun k ↦ by
    simp only [c, A, sum_range_succ, hT]
    have := stdSimplex.zero_le t k
    rcases le_total (∑ x ∈ range (k : ℕ), T x) (s 0) with h | h
    · rw [min_eq_left h]; linarith [min_le_left (∑ x ∈ range (k : ℕ), T x + t k) (s 0)]
    · rw [min_eq_right h]; linarith [min_le_right (∑ x ∈ range (k : ℕ), T x + t k) (s 0)]
  have htot : ∑ k, c k = s 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ A (j + 1) - A j), sum_range_sub]
    have : ∑ i ∈ range (n + 1), T i = 1 := by
      rw [← Fin.sum_univ_eq_sum_range, ← stdSimplex.sum_eq_one t]
      exact sum_congr rfl fun k _ ↦ hT k
    simp only [A, this, min_eq_right (stdSimplex.le_one s 0), range_zero, sum_empty,
      min_eq_left hs0, sub_zero]
  let w : Fin (n + 1) × Fin 2 → ℝ := fun p ↦ ![c p.1, t p.1 - c p.1] p.2
  have hw1 : w ∈ stdSimplex ℝ (Fin (n + 1) × Fin 2) := by
    refine ⟨fun p ↦ ?_, ?_⟩
    · obtain ⟨k, b⟩ := p
      fin_cases b
      exacts [hc0 k, sub_nonneg.2 (hct k)]
    · rw [Fintype.sum_prod_type]
      simp [w, Fin.sum_univ_two, stdSimplex.sum_eq_one t]
  refine ⟨⟨w, hw1⟩, ?_, ?_, ?_⟩
  · have key : ∀ i j : Fin (n + 1), i < j → c i < t i → c j = 0 := fun i j hij hi ↦ by
      have h : s 0 < ∑ l ∈ range ((i : ℕ) + 1), T l := by
        by_contra! h
        have h' : ∑ l ∈ range (i : ℕ), T l ≤ s 0 := (hmono (Nat.le_succ _)).trans h
        change min (∑ l ∈ range ((i : ℕ) + 1), T l) (s 0) - min (∑ l ∈ range (i : ℕ), T l) (s 0) <
          t i at hi
        rw [min_eq_left h, min_eq_left h', sum_range_succ, hT] at hi
        linarith
      have hj : ∀ l, (i : ℕ) + 1 ≤ l → A l = s 0 := fun l hl ↦
        min_eq_right (h.le.trans (hmono hl))
      simp only [c, hj _ (Nat.succ_le_of_lt (Fin.lt_def.1 hij)),
        hj _ (Nat.le_succ_of_le (Nat.succ_le_of_lt (Fin.lt_def.1 hij))), sub_self]
    rintro ⟨i, a⟩ hi ⟨j, b⟩ hj -
    replace hi : 0 < ![c i, t i - c i] a := hi
    replace hj : 0 < ![c j, t j - c j] b := hj
    fin_cases a <;> fin_cases b
    · exact (le_total i j).imp (fun h ↦ ⟨h, le_rfl⟩) fun h ↦ ⟨h, le_rfl⟩
    · refine Or.inl ⟨not_lt.1 fun h ↦ ?_, Fin.zero_le _⟩
      exact (show (0 : ℝ) < c i from hi).ne' (key j i h (sub_pos.1 hj))
    · refine Or.inr ⟨not_lt.1 fun h ↦ ?_, Fin.zero_le _⟩
      exact (show (0 : ℝ) < c j from hj).ne' (key i j h (sub_pos.1 hi))
    · exact (le_total i j).imp (fun h ↦ ⟨h, le_rfl⟩) fun h ↦ ⟨h, le_rfl⟩
  · refine stdSimplex.ext <| funext fun i ↦ ?_
    rw [map_fst_apply]
    show c i + (t i - c i) = t i
    ring
  · have h0 : stdSimplex.map Prod.snd ⟨w, hw1⟩ 0 = s 0 := (map_snd_apply_zero _).trans htot
    refine stdSimplex.ext <| funext fun b ↦ ?_
    fin_cases b
    · exact h0
    · exact add_left_cancel (a := s 0)
        (((congrArg (· + _) h0.symm).trans (stdSimplex.add_eq_one _)).trans
          (stdSimplex.add_eq_one s).symm)

/-- A weight carried by a chain is pushed forward along an injective monotone map, whose image
contains its support and which has fewer points than the product. -/
theorem exists_injective_presentation {w : stdSimplex ℝ (Fin (n + 1) × Fin 2)}
    (hw : IsChainWeight w) :
    ∃ (r : ℕ) (y : Fin (r + 1) →o Fin (n + 1) × Fin 2) (v : stdSimplex ℝ (Fin (r + 1))),
      r < (n + 1) * 2 ∧ Function.Injective y ∧ stdSimplex.map y v = w ∧
        ∀ p, 0 < w p → p ∈ Set.range y := by
  classical
  set S : Finset (Lex (Fin (n + 1) × Fin 2)) := univ.filter fun p ↦ 0 < w (ofLex p) with hSdef
  have mem_S : ∀ p, p ∈ S ↔ 0 < w (ofLex p) := fun p ↦ by simp [hSdef]
  have hS : S.Nonempty := by
    by_contra h
    have : ∑ p, w p = 0 := sum_eq_zero fun p _ ↦ le_antisymm
      (not_lt.1 fun hp ↦ h ⟨toLex p, (mem_S _).2 hp⟩) (stdSimplex.zero_le w p)
    rw [stdSimplex.sum_eq_one w] at this
    exact one_ne_zero this
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero hS.card_ne_zero
  let e := S.orderEmbOfFin hr
  have hpos : ∀ i, 0 < w (ofLex (e i)) := fun i ↦ (mem_S _).1 (orderEmbOfFin_mem S hr i)
  have hcard : r < (n + 1) * 2 := by
    have h := card_le_univ S
    simp only [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, hr] at h
    omega
  have hym : Monotone fun i ↦ ofLex (e i) := fun i j hij ↦ by
    rcases eq_or_ne (ofLex (e i)) (ofLex (e j)) with h | h
    · exact h.le
    rcases hw (hpos i) (hpos j) h with h' | h'
    · exact h'
    · exact absurd (congrArg ofLex (le_antisymm (e.monotone hij) (Prod.Lex.toLex_mono h'))) h
  have hyi : Function.Injective fun i ↦ ofLex (e i) := ofLex.injective.comp e.injective
  have hrange : ∀ p, 0 < w p → p ∈ Set.range fun i ↦ ofLex (e i) := fun p hp ↦ by
    obtain ⟨i, hi⟩ : toLex p ∈ Set.range e := by
      rw [range_orderEmbOfFin]; exact (mem_S _).2 hp
    exact ⟨i, congrArg ofLex hi⟩
  have hsum : ∑ i, w (ofLex (e i)) = 1 := by
    have h := map_orderEmbOfFin_univ S hr
    calc ∑ i, w (ofLex (e i)) = ∑ p ∈ S, w (ofLex p) := by rw [← h, sum_map]; rfl
      _ = ∑ p : Lex (Fin (n + 1) × Fin 2), w (ofLex p) := sum_subset (subset_univ S) fun p _ hp ↦
          le_antisymm (not_lt.1 fun h' ↦ hp ((mem_S p).2 h')) (stdSimplex.zero_le w _)
      _ = 1 := (Equiv.sum_comp ofLex fun p ↦ w p).trans (stdSimplex.sum_eq_one w)
  refine ⟨r, ⟨fun i ↦ ofLex (e i), hym⟩, ⟨fun i ↦ w (ofLex (e i)),
    fun i ↦ stdSimplex.zero_le w _, hsum⟩, hcard, hyi, stdSimplex.ext <| funext fun p ↦ ?_, hrange⟩
  by_cases hp : p ∈ Set.range fun i ↦ ofLex (e i)
  · obtain ⟨i, rfl⟩ := hp
    exact map_apply_of_injective hyi _ i
  · refine (map_apply_eq_zero (fun i ↦ ofLex (e i)) _ fun i hi ↦ absurd ⟨i, hi⟩ hp).trans ?_
    exact (le_antisymm (not_lt.1 fun h ↦ hp (hrange p h)) (stdSimplex.zero_le w p)).symm

/-- A monotone presentation of a weight factors, on a face carrying its weights, through the
injective presentation. -/
theorem exists_factor {m r : ℕ} (x : Fin (m + 1) →o Fin (n + 1) × Fin 2)
    (z : stdSimplex ℝ (Fin (m + 1))) (y : Fin (r + 1) →o Fin (n + 1) × Fin 2)
    (v : stdSimplex ℝ (Fin (r + 1))) (hy : Function.Injective y)
    (hv : stdSimplex.map y v = stdSimplex.map x z)
    (hrange : ∀ p, 0 < stdSimplex.map x z p → p ∈ Set.range y) :
    ∃ (q : ℕ) (β : Fin (q + 1) →o Fin (m + 1)) (γ : Fin (q + 1) →o Fin (r + 1))
      (z' : stdSimplex ℝ (Fin (q + 1))),
      stdSimplex.map β z' = z ∧ stdSimplex.map γ z' = v ∧ x.comp β = y.comp γ := by
  obtain ⟨q, β, z', hpos, hz⟩ := exists_positive_face z
  have hmem : ∀ i, x (β i) ∈ Set.range y := fun i ↦ hrange _
    (((hpos i).trans_le (le_map_apply β z' i)).trans_le (hz ▸ le_map_apply x z (β i)))
  choose γ hγ using hmem
  have hγm : Monotone γ := fun i j hij ↦ not_lt.1 fun h ↦ h.ne (hy (le_antisymm
    (y.monotone h.le) (by rw [hγ, hγ]; exact x.monotone (β.monotone hij))))
  refine ⟨q, β, ⟨γ, hγm⟩, z', hz, map_injective hy ?_,
    OrderHom.ext _ _ (funext fun i ↦ (hγ i).symm)⟩
  rw [hv, ← hz, stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  exact congrArg (fun f ↦ stdSimplex.map f z') (funext hγ)

end CobordismProgram.Realization
