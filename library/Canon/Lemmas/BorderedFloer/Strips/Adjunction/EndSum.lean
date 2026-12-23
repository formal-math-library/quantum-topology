/-
The increases of the domain of a curve across the ends at the puncture.
-/
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Basic
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Spin

/-!
# The sum over the ends

In a sector at the puncture the domain of a curve counts the chords that cover the sector.  Across
an end it therefore increases by the chords that begin there less those that finish there, and the
sum over the ends of side one is minus half the sum over the chords of the change of side.

## Main results

* `BorderedFloer.Strips.Adjunction.two_mul_endSum`: the sum over the ends in terms of the chords.
* `BorderedFloer.Strips.Adjunction.endSum_sum`: it only sees the class and is additive.
-/

open scoped Topology Real
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {N : Set H.Surface} {n : H.Surface → ℤ}

/-- The domain of a curve at the point of the sector `j` counts the chords over it. -/
theorem domain_sectorPoint (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hN : N ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ N, ∀ b : ℂ, (J s a b : ℂ) = Complex.I * b)
    (hn : H.IsDomain u n) (j : Fin (4 * k + 1)) :
    n (H.sectorPoint j) = ∑ l : Fin ρs.length, ∑ c ∈ ρs[(l : ℕ)],
      if (c.1 : ℕ) < j ∧ (j : ℕ) ≤ c.2 then 1 else 0 := by
  obtain ⟨hanti, hI⟩ := H.angle_spec
  set U : ℝ := if h : (j : ℕ) = 0 then 0 else H.angle ⟨j - 1, by omega⟩ with hU
  set L : ℝ := if h : (j : ℕ) = 4 * k then -(2 * π) else H.angle ⟨j, by omega⟩ with hL
  set t := (U + L) / 2 with ht
  have hbd : L < U ∧ U ≤ 0 ∧ -(2 * π) ≤ L := by
    rw [hU, hL]
    split_ifs with h1 h2
    · exact ⟨neg_lt_zero.2 (by positivity), le_rfl, le_rfl⟩
    · exact ⟨(hI _).1, (hI _).2.le, le_rfl⟩
    · exact ⟨(hI _).2, le_rfl, (hI _).1.le⟩
    · exact ⟨hanti (Fin.mk_lt_mk.2 (by omega)), (hI _).2.le, (hI _).1.le⟩
  have hord : ∀ p : Fin (4 * k),
      ((p : ℕ) < j → t < H.angle p) ∧ ((j : ℕ) ≤ p → H.angle p < t) := by
    refine fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · have : U ≤ H.angle p := by
        rw [hU, dif_neg (by omega)]
        exact hanti.antitone (show (p : ℕ) ≤ (j : ℕ) - 1 by omega)
      linarith [hbd.1]
    · have : H.angle p ≤ L := by
        rw [hL, dif_neg (by omega)]
        exact hanti.antitone (show (j : ℕ) ≤ p from hp)
      linarith [hbd.1]
  have hoff : ∀ p, t ≠ H.angle p := fun p => by
    rcases Nat.lt_or_ge (p : ℕ) j with hp | hp
    · exact ((hord p).1 hp).ne
    · exact ((hord p).2 hp).ne'
  have hs : H.sectorPoint j =
      H.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    simp only [AnalyticBorderedDiagram.sectorPoint, ← hU, ← hL, ht]
    norm_num
  rw [hs, EastInfinity.domain_eq_chordCount_of_isSimpleCurve h hN hJ hn (by norm_num)
    ⟨by linarith [hbd.1, hbd.2.2], by linarith [hbd.1, hbd.2.1]⟩ hoff, EastInfinity.chordCount,
    ← List.ofFn_getElem_eq_map, List.sum_ofFn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h2, h1⟩
    exact ⟨Nat.lt_of_not_le fun hle => ((hord c.1).2 hle).not_ge h1,
      Nat.le_of_not_lt fun hlt => ((hord c.2).1 hlt).not_ge h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨((hord c.2).2 h2).le, ((hord c.1).1 h1).le⟩

/-- **The sum over the ends.** -/
theorem two_mul_endSum (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hN : N ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ N, ∀ b : ℂ, (J s a b : ℂ) = Complex.I * b)
    (hn : H.IsDomain u n) :
    2 * endSum H n =
      -∑ l : Fin ρs.length, ∑ c ∈ ρs[(l : ℕ)], (endSign Z c.2 - endSign Z c.1) := by
  obtain ⟨t, lab, -, hbij, hl⟩ := h.chords
  have hlt : ∀ l : Fin ρs.length, ∀ c ∈ ρs[(l : ℕ)], c.1 < c.2 := fun l c hc => by
    obtain ⟨q, -, e⟩ := hbij.surjOn (show ((l, c) : Fin ρs.length × _) ∈
      {l : Fin ρs.length × (Fin (4 * k) × Fin (4 * k)) | l.2 ∈ ρs[(l.1 : ℕ)]} from hc)
    simpa [e] using (hl q).2.1
  simp only [endSum, domain_sectorPoint h hN hJ hn, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hone : ∀ q : Fin (4 * k),
      ((if (c.1 : ℕ) < q.succ ∧ (q.succ : ℕ) ≤ c.2 then 1 else 0 : ℤ) -
        if (c.1 : ℕ) < q.castSucc ∧ (q.castSucc : ℕ) ≤ c.2 then 1 else 0) =
      (if q = c.1 then 1 else 0) - if q = c.2 then 1 else 0 := fun q => by
    have hc' : (c.1 : ℕ) < c.2 := hlt l c hc
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  simp only [hone, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and]
  rcases endSign_eq (Z := Z) c.1 with e | e <;> rcases endSign_eq (Z := Z) c.2 with e' | e' <;>
    simp [e, e']

/-- The sum over the ends only sees the class and adds. -/
theorem endSum_sum {ι : Type*} [Fintype ι] {n₀ : H.Surface → ℤ} (n : ι → H.Surface → ℤ)
    (h : EqOn n₀ (∑ i, n i) (H.alphaSet ∪ H.betaSet)ᶜ) :
    endSum H n₀ = ∑ i, endSum H (n i) := by
  simp only [endSum, h (H.sectorPoint_notMem _), Finset.sum_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

end BorderedFloer.Strips.Adjunction
