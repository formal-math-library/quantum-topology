/-
Increasing diffeomorphisms of the line that translate given intervals.
-/
import Canon.Lemmas.Analysis.IncreasingPieces
import Canon.Lemmas.Tangle.Reparam

/-!
# Increasing diffeomorphisms that translate intervals

Disjoint closed intervals between two numbers can be carried to other ones of the same lengths, in
the same order, by an increasing diffeomorphism of the line that is a translation near every one of
them and the identity outside.
-/

open Set Filter TangleB
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- An increasing diffeomorphism that translates given intervals and their neighbourhoods and is the
identity outside a larger interval. -/
theorem exists_isIncrDiffeo_translate {m : ℕ} {α β δ : Fin m → ℝ} {c d : ℝ} (hcd : c < d)
    (hαβ : ∀ i, α i ≤ β i) (hc : ∀ i, c < α i ∧ c < α i + δ i) (hd : ∀ i, β i < d ∧ β i + δ i < d)
    (h : ∀ i i', i < i' → β i < α i' ∧ β i + δ i < α i' + δ i') :
    ∃ φ, IsIncrDiffeo φ ∧ (∀ t ≤ c, φ t = t) ∧ (∀ t, d ≤ t → φ t = t) ∧
      ∃ ε > 0, ∀ i, ∀ t ∈ Icc (α i - ε) (β i + ε), φ t = t + δ i := by
  have hlt : ∀ x y : ℝ, x < y → ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε < y - ε := fun x y hxy => by
    have h1 : ContinuousAt (fun ε : ℝ => y - ε - (x + ε)) 0 := by fun_prop
    have h2 := h1.eventually_const_lt (show (0 : ℝ) < y - 0 - (x + 0) by linarith)
    filter_upwards [nhdsWithin_le_nhds h2] with ε hε
    linarith [show (0 : ℝ) < y - ε - (x + ε) from hε]
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, c + ε < α i - ε ∧ c + ε < α i + δ i - ε ∧
      β i + ε < d - ε ∧ β i + δ i + ε < d - ε := eventually_all.2 fun i =>
    (hlt _ _ (hc i).1).and ((hlt _ _ (hc i).2).and ((hlt _ _ (hd i).1).and (hlt _ _ (hd i).2)))
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i i', i < i' → β i + ε < α i' - ε ∧
      β i + δ i + ε < α i' + δ i' - ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun i' => ?_
    by_cases hi : i < i'
    · filter_upwards [hlt _ _ (h i i' hi).1, hlt _ _ (h i i' hi).2] with ε h1 h2 _ using ⟨h1, h2⟩
    · exact Eventually.of_forall fun _ h' => absurd h' hi
  obtain ⟨ε, ⟨h3, h4⟩, hε⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hε' : 0 < ε := hε
  obtain ⟨φ, hφ, hφ', hl, hr, hp⟩ := Real.exists_increasing_pieces (A := fun i t => t + δ i)
    (fun i => contDiff_id.add contDiff_const) (fun i t => by simp) (l := id) (r := id)
    contDiff_id (fun t => by simp) contDiff_id (fun t => by simp) (u := fun i => α i - ε)
    (v := fun i => β i + ε) hcd hcd (fun i => by linarith [hαβ i])
    (fun i => ⟨by linarith [(h3 i).1], show c < α i - ε + δ i by linarith [(h3 i).2.1]⟩)
    (fun i => ⟨by linarith [(h3 i).2.2.1], show β i + ε + δ i < d by linarith [(h3 i).2.2.2]⟩)
    (fun i i' hi => ⟨(h4 i i' hi).1, by linarith [(h4 i i' hi).2]⟩)
  refine ⟨φ, ⟨hφ, hφ', ?_⟩, hl, hr, ε, hε', hp⟩
  refine hφ.continuous.surjective ?_ ?_
  · exact tendsto_id.congr' ((eventually_ge_atTop d).mono fun t ht => (hr t ht).symm)
  · exact tendsto_id.congr' ((eventually_le_atBot c).mono fun t ht => (hl t ht).symm)

/-- An increasing diffeomorphism that moves a point of an interval inside the interval, is a
translation near it and the identity outside the interval. -/
theorem exists_isIncrDiffeo_apply {a b c d : ℝ} (ha : a ∈ Ioo c d) (hb : b ∈ Ioo c d) :
    ∃ φ, IsIncrDiffeo φ ∧ (∀ t ∉ Ioo c d, φ t = t) ∧ φ a = b ∧
      ∀ᶠ t in 𝓝 a, φ t = φ a + (t - a) := by
  obtain ⟨φ, h1, h2, h3, ε, hε, h4⟩ := exists_isIncrDiffeo_translate (m := 1) (α := fun _ => a)
    (β := fun _ => a) (δ := fun _ => b - a) (ha.1.trans ha.2) (fun _ => le_rfl)
    (fun _ => ⟨ha.1, by linarith [hb.1]⟩) (fun _ => ⟨ha.2, by linarith [hb.2]⟩)
    (fun i i' hi => absurd hi (by simp [Subsingleton.elim i i']))
  have h5 : φ a = b := by
    rw [h4 0 a ⟨by linarith, by linarith⟩, add_sub_cancel]
  refine ⟨φ, h1, fun t ht => ?_, h5, ?_⟩
  · rcases le_or_gt t c with h6 | h6
    · exact h2 t h6
    · exact h3 t (not_lt.1 fun h7 => ht ⟨h6, h7⟩)
  · filter_upwards [Icc_mem_nhds (sub_lt_self a hε) (lt_add_of_pos_right a hε)] with t ht
    rw [h4 0 t ht, h5]
    ring

end ComparisonTheorems.AnnularIsotopy
