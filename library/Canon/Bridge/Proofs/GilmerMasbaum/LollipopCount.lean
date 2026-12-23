/-
The coloured lollipop combs are as many as the coloured paths.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PetalSums
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceDimension

/-!
# The number of coloured lollipop combs

At level `k` the truncated Clebsch–Gordan rule is associative on a repeated colour: passing a
colour twice through a path is passing one colour of its square.  So the colourings of `g` loops
below `m` with sticks and a path of sticks from `0` to `0` are as many as the coloured paths of
`g` petals.

## Main definitions

* `Canon.BHMVPlanar.LollipopPath k m g`

## Main results

* `Canon.TL.sum_truncatedCG_mul_truncatedCG`
* `Canon.BHMVPlanar.card_lollipopPath`
-/

noncomputable section

open Finset
open Canon.TL (truncatedCG colourPaths petalMultiplicity)
open Canon.PlanarMatching (petalSize)

namespace Canon

namespace TL

variable {k : ℕ}

/-- Two steps with one colour are one step with a colour of its square. -/
theorem sum_truncatedCG_mul_truncatedCG {d a c : ℕ} (hd : d ≤ k) (ha : a ≤ k) (hc : c ≤ k) :
    ∑ e : Fin (k + 1), truncatedCG k d a e * truncatedCG k e a c =
      ∑ s : Fin (k + 1), truncatedCG k a a s * truncatedCG k d s c := by
  simp only [truncatedCG, ite_zero_mul_ite_zero, one_mul, sum_boole, Nat.cast_id]
  -- the two intervals have one length: translate by `u - v`
  obtain ⟨u, v, huv⟩ : ∃ u v : ℕ, (d ≤ c ∧ d + c ≤ 2 * a ∧ u = a ∧ v = c) ∨
      (d ≤ c ∧ 2 * a < d + c ∧ u = d ∧ v = a) ∨ (c < d ∧ d + c ≤ 2 * a ∧ u = a ∧ v = d) ∨
      (c < d ∧ 2 * a < d + c ∧ u = c ∧ v = a) := by
    rcases Nat.lt_or_ge c d with h₁ | h₁ <;> rcases Nat.lt_or_ge (2 * a) (d + c) with h₂ | h₂
    · exact ⟨c, a, by simp [h₁, h₂]⟩
    · exact ⟨a, d, by simp [h₁, h₂]⟩
    · exact ⟨d, a, by simp [h₁, h₂]⟩
    · exact ⟨a, c, by simp [h₁, h₂]⟩
  refine card_bij' (fun e h => ⟨(e : ℕ) + v - u, ?_⟩) (fun s h => ⟨(s : ℕ) + u - v, ?_⟩)
    ?_ ?_ ?_ ?_
  · simp only [mem_filter, mem_univ, true_and] at h
    rcases huv with h' | h' | h' | h' <;> omega
  · simp only [mem_filter, mem_univ, true_and] at h
    rcases huv with h' | h' | h' | h' <;> omega
  · intro e h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rcases huv with h' | h' | h' | h' <;> omega
  · intro s h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rcases huv with h' | h' | h' | h' <;> omega
  · intro e h
    simp only [mem_filter, mem_univ, true_and] at h
    exact Fin.ext (by simp only; rcases huv with h' | h' | h' | h' <;> omega)
  · intro s h
    simp only [mem_filter, mem_univ, true_and] at h
    exact Fin.ext (by simp only; rcases huv with h' | h' | h' | h' <;> omega)

/-- The paths of sticks of a row of loops, counted with the vertices at the loops, are as many
as the multiplicity in the row of petals. -/
theorem sum_prod_mul_card_colourPaths_eq_petalMultiplicity : ∀ {g : ℕ} (a : Fin g → ℕ),
    (∀ j, a j ≤ k) → ∀ c ≤ k,
    ∑ s : Fin g → Fin (k + 1), (∏ j, truncatedCG k (a j) (a j) (s j)) *
      (colourPaths k (fun j => (s j : ℕ)) c).card = petalMultiplicity k a c
  | 0, a, _, c, _ => by
    simp only [Fintype.sum_unique, univ_eq_empty, prod_empty, one_mul, petalMultiplicity]
    exact card_colourPaths_zero _ c
  | g + 1, a, ha, c, hc => by
    rw [← (Fin.snocEquiv fun _ : Fin (g + 1) => Fin (k + 1)).sum_comp, Fintype.sum_prod_type]
    have hpath : ∀ (l : Fin (k + 1)) (t : Fin g → Fin (k + 1)),
        (colourPaths k (fun j => (Fin.snoc (α := fun _ => Fin (k + 1)) t l j : ℕ)) c).card =
          ∑ d : Fin (k + 1), (colourPaths k (fun j => (t j : ℕ)) d).card *
            truncatedCG k d l c := fun l t => by
      rw [card_colourPaths_succ _ hc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      hpath, petalMultiplicity]
    calc _ = ∑ d : Fin (k + 1),
          petalMultiplicity k (fun j => a j.castSucc) d * ∑ s : Fin (k + 1),
            truncatedCG k (a (Fin.last g)) (a (Fin.last g)) s * truncatedCG k d s c := by
          simp only [← sum_prod_mul_card_colourPaths_eq_petalMultiplicity
            (fun j => a j.castSucc) (fun j => ha j.castSucc) _ (Nat.le_of_lt_succ (Fin.isLt _)),
            sum_mul, mul_sum]
          rw [sum_comm]
          refine (sum_congr rfl fun t _ => sum_comm).trans (sum_comm.trans ?_)
          refine sum_congr rfl fun d _ => sum_comm.trans ?_
          exact sum_congr rfl fun t _ => sum_congr rfl fun l _ => by ring
      _ = _ := by
          simp only [← sum_truncatedCG_mul_truncatedCG (Nat.le_of_lt_succ (Fin.isLt _))
            (ha (Fin.last g)) hc, sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun e _ => sum_congr rfl fun d _ => by ring

end TL

namespace BHMVPlanar

/-- The colourings below `m` of `g` loops, with sticks admissible at the loops and a path of the
sticks from `0` to `0` at level `k`. -/
abbrev LollipopPath (k m g : ℕ) : Type :=
  {x : (Fin g → Fin m) × (Fin g → Fin (k + 1)) × (Fin (g + 1) → Fin (k + 1)) //
    (∀ j, truncatedCG k (x.1 j) (x.1 j) (x.2.1 j) = 1) ∧
      x.2.2 ∈ colourPaths k (fun j => (x.2.1 j : ℕ)) 0}

namespace LollipopPath

variable {k m g : ℕ}

/-- The colours of the loops, continued by zeros. -/
def loops (x : LollipopPath k m g) (t : ℕ) : ℕ :=
  if h : t < g then (x.1.1 ⟨t, h⟩ : ℕ) else 0

/-- The colours of the sticks, continued by zeros. -/
def sticks (x : LollipopPath k m g) (t : ℕ) : ℕ :=
  if h : t < g then (x.1.2.1 ⟨t, h⟩ : ℕ) else 0

/-- The colours along the path, continued by zeros. -/
def colours (x : LollipopPath k m g) (t : ℕ) : ℕ :=
  if h : t < g + 1 then (x.1.2.2 ⟨t, h⟩ : ℕ) else 0

theorem loops_eq (x : LollipopPath k m g) (j : Fin g) : x.loops j = x.1.1 j := by
  rw [loops, dif_pos j.isLt]

theorem colours_zero (x : LollipopPath k m g) : x.colours 0 = 0 := by
  rw [colours, dif_pos (by omega)]
  exact (mem_filter.1 x.2.2).2.1

theorem colours_self (x : LollipopPath k m g) : x.colours g = 0 := by
  rw [colours, dif_pos (by omega)]
  exact (mem_filter.1 x.2.2).2.2.1

theorem truncatedCG_sticks (x : LollipopPath k m g) {t : ℕ} (ht : t < g) :
    truncatedCG k (x.loops t) (x.loops t) (x.sticks t) = 1 := by
  rw [loops, dif_pos ht, sticks, dif_pos ht]
  exact x.2.1 ⟨t, ht⟩

theorem truncatedCG_colours (x : LollipopPath k m g) {t : ℕ} (ht : t < g) :
    truncatedCG k (x.colours t) (x.sticks t) (x.colours (t + 1)) = 1 := by
  rw [colours, dif_pos (by omega), sticks, dif_pos ht, colours, dif_pos (by omega)]
  exact (mem_filter.1 x.2.2).2.2.2 ⟨t, ht⟩

/-- Combs with the same loops, sticks and path are equal. -/
theorem ext_of_eq {x y : LollipopPath k m g} (ha : ∀ j, x.1.1 j = y.1.1 j)
    (hs : ∀ t < g, x.sticks t = y.sticks t) (hp : ∀ t ≤ g, x.colours t = y.colours t) :
    x = y := by
  refine Subtype.ext (Prod.ext (funext ha) (Prod.ext (funext fun j => Fin.ext ?_)
    (funext fun t => Fin.ext ?_)))
  · simpa [sticks, j.isLt] using hs j j.isLt
  · simpa [colours, t.isLt] using hp t (Nat.le_of_lt_succ t.isLt)

end LollipopPath

/-- The lollipop combs are as many as the coloured paths. -/
theorem card_lollipopPath {k m g : ℕ} (hm : m ≤ k + 1) :
    Fintype.card (LollipopPath k m g) = Fintype.card (ColouredPath k m g) := by
  classical
  rw [card_colouredPath]
  have hle : ∀ (a : Fin g → Fin m) j, (a j : ℕ) ≤ k := fun a j => by
    have := (a j).isLt; omega
  have hprod : ∀ (a : Fin g → Fin m) (s : Fin g → Fin (k + 1)),
      ∏ j, truncatedCG k (a j) (a j) (s j) =
        if ∀ j, truncatedCG k (a j) (a j) (s j) = 1 then 1 else 0 := fun a s => by
    split_ifs with h
    · exact prod_eq_one fun j _ => h j
    · obtain ⟨j, hj⟩ := not_forall.1 h
      refine prod_eq_zero (mem_univ j) ?_
      have := TL.truncatedCG_le_one k (a j) (a j) (s j)
      omega
  simp only [← TL.sum_prod_mul_card_colourPaths_eq_petalMultiplicity _ (hle _) 0 k.zero_le, hprod,
    ite_mul, one_mul, zero_mul, ← sum_filter]
  rw [Fintype.card_subtype]
  simp only [← card_sigma]
  exact card_bij' (fun x _ => ⟨x.1, x.2.1, x.2.2⟩) (fun y _ => (y.1, y.2.1, y.2.2))
    (fun x hx => by simpa using hx) (fun y hy => by simpa using hy)
    (fun _ _ => rfl) (fun _ _ => rfl)

end BHMVPlanar

end Canon

end
