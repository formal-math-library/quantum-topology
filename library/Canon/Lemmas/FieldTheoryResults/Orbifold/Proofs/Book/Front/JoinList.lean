/-
Any number of blocks joined into one, with spare holes between consecutive ones.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.JoinBlocks
import Mathlib.Algebra.BigOperators.Fin

/-!
# Joining blocks

Finitely many blocks with disjoint rectangles, off a compact set with connected complement, are
the germs of one block at the offsets `∑_{j < i} (g j + 1)`, off the compact set.

## Main results

* `FieldTheoryResults.Orbifold.exists_joined_blocks`: **the joined block**.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A holed rectangle shifted by a whole number of columns lies in any long enough one. -/
theorem add_single_mem_holedRect {g G n : ℕ} (h : n + g ≤ G) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ holedRect g) :
    x + EuclideanSpace.single 0 (n : ℝ) ∈ holedRect G := by
  obtain ⟨h1, ⟨h0, h0'⟩, h2, hi⟩ := hx
  have hG : (n : ℝ) + g ≤ G := by exact_mod_cast h
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨by simp [h1], ?_, by simpa using h2, fun i => ?_⟩
  · simp only [PiLp.add_apply, PiLp.single_apply, if_true, mem_Icc]
    constructor <;> linarith
  · simp
    rcases lt_or_ge (i : ℕ) n with hin | hin
    · have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hin
      nlinarith
    rcases lt_or_ge ((i : ℕ) - n) g with hig | hig
    · have h' := hi ⟨(i : ℕ) - n, hig⟩
      rw [Nat.cast_sub hin] at h'
      linear_combination h'
    · have : (g : ℝ) + n ≤ ((i : ℕ) : ℝ) := by exact_mod_cast (by omega : g + n ≤ (i : ℕ))
      nlinarith

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {o : Manifold.Orientation I M}

/-- **Joining blocks.**  Blocks with disjoint rectangles, off a compact `K` with connected
complement, are the germs of one block at the offsets `∑_{j < i} (g j + 1)`, off `K`. -/
theorem exists_joined_blocks {k : ℕ} (g : Fin (k + 1) → ℕ)
    (e : Fin (k + 1) → EuclideanSpace ℝ (Fin 3) → M)
    (he : ∀ i, IsBlock o (g i) (e i))
    (hd : Pairwise (Disjoint on fun i => e i '' holedRect (g i))) {K : Set M} (hK : IsCompact K)
    (hKc : IsPreconnected Kᶜ) (heK : ∀ i, Disjoint (e i '' holedRect (g i)) K) :
    ∃ (G : ℕ) (E : EuclideanSpace ℝ (Fin 3) → M), G + 1 = ∑ i, (g i + 1) ∧ IsBlock o G E ∧
      Disjoint (E '' holedRect G) K ∧
      ∀ i, (∑ j ∈ Finset.Iio i, (g j + 1)) + g i ≤ G ∧
        ∀ x ∈ holedRect (g i), (fun y => E (y +
          EuclideanSpace.single 0 ((∑ j ∈ Finset.Iio i, (g j + 1) : ℕ) : ℝ))) =ᶠ[𝓝 x] e i := by
  induction k generalizing K with
  | zero =>
    refine ⟨g 0, e 0, by simp, he 0, heK 0, fun i => ?_⟩
    obtain rfl := Fin.fin_one_eq_zero i
    have h0 : Finset.Iio (0 : Fin (0 + 1)) = ∅ := by decide
    rw [h0]
    refine ⟨by simp, fun x _ => EventuallyEq.of_eq (funext fun y => congrArg (e 0) ?_)⟩
    ext j
    simp
  | succ k ih =>
    set L := Fin.last (k + 1)
    have hKL : IsPreconnected (K ∪ e L '' holedRect (g L))ᶜ := by
      rw [compl_union, ← Set.sdiff_eq]
      exact (he L).isPreconnected_sdiff hK.isClosed.isOpen_compl hKc
        fun x hx => disjoint_left.1 (heK L) ⟨x, hx, rfl⟩
    obtain ⟨G, E, hG, hE, hEK, hgerm⟩ := ih (fun i => g i.castSucc) (fun i => e i.castSucc)
      (fun i => he _) (fun i j hij => hd (fun h => hij (Fin.castSucc_injective _ h)))
      (hK.union (he L).isCompact_image) hKL
      (fun i => disjoint_union_right.2 ⟨heK _, hd (Fin.castSucc_ne_last i)⟩)
    rw [disjoint_union_right] at hEK
    obtain ⟨E', hE', hE'K, hl, hr⟩ := hE.exists_join (he L) hK hKc hEK.2 hEK.1 (heK L)
    have hsum : ∀ i : Fin (k + 1), ∑ j ∈ Finset.Iio i.castSucc, (g j + 1) =
        ∑ j ∈ Finset.Iio i, (g j.castSucc + 1) := fun i => by
      rw [← Fin.map_castSuccEmb_Iio, Finset.sum_map]
      rfl
    have hlast : ∑ j ∈ Finset.Iio L, (g j + 1) = G + 1 := by
      rw [hG, Fin.Iio_last_eq_map, Finset.sum_map]
      rfl
    refine ⟨G + 1 + g L, E', ?_, hE', hE'K, Fin.lastCases ?_ fun i => ?_⟩
    · rw [Fin.sum_univ_castSucc, ← hG]
      ring
    · refine ⟨by rw [hlast], fun x hx => ?_⟩
      rw [hlast]
      push_cast
      exact hr x hx
    · obtain ⟨hle, hx⟩ := hgerm i
      rw [hsum]
      refine ⟨by omega, fun x hxR => ?_⟩
      refine EventuallyEq.trans ?_ (hx x hxR)
      exact (continuousAt_id.add continuousAt_const).tendsto.eventually
        (hl _ (add_single_mem_holedRect hle hxR))

end FieldTheoryResults.Orbifold

end
