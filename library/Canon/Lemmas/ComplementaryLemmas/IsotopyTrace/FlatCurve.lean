import Canon.Lemmas.FlatTangle.SameEnds

/-!
# Flat tangles near a point and near the boundary lines

Inside the strip a flat tangle is near each of its points one regular curve, an arc or a circle.
Near the two boundary lines it consists of vertical segments over the marked points.

## Main results

* `ComplementaryLemmas.IsotopyTrace.exists_curve_of_mem_image`: the curve through a point.
* `ComplementaryLemmas.IsotopyTrace.exists_forall_mem_carrier_iff`: the vertical segments.
-/

open Set Filter Topology
open scoped ContDiff

namespace ComplementaryLemmas.IsotopyTrace

open FlatTangle

/-- A set covered by a curve and a closed set is near a point that the curve passes once, off the
closed set, covered by any piece of the curve around this point. -/
theorem eventually_exists_apply_eq {X : Type*} [TopologicalSpace X] [T2Space X] {c : ℝ → X}
    (hc : Continuous c) {K : Set ℝ} (hK : IsCompact K) {T B : Set X} (hB : IsClosed B)
    (hT : T ⊆ c '' K ∪ B) {t₀ : ℝ} (h₀ : c t₀ ∉ B) (hinj : ∀ t ∈ K, c t = c t₀ → t = t₀)
    {J : Set ℝ} (hJ : J ∈ 𝓝 t₀) : ∀ᶠ w in 𝓝 (c t₀), w ∈ T → ∃ t ∈ J, c t = w := by
  obtain ⟨J', hJ', hJo, ht₀⟩ := mem_nhds_iff.1 hJ
  have h₁ : IsClosed (c '' (K \ J') ∪ B) := ((hK.diff hJo).image hc).isClosed.union hB
  have h₂ : c t₀ ∉ c '' (K \ J') ∪ B := by
    rintro (⟨t, ht, h⟩ | h)
    · exact ht.2 (hinj t ht.1 h ▸ ht₀)
    · exact h₀ h
  filter_upwards [h₁.isOpen_compl.mem_nhds h₂] with w hw hwT
  rcases hT hwT with ⟨t, ht, rfl⟩ | h
  · exact ⟨t, hJ' (by_contra fun h => hw (Or.inl ⟨t, ⟨ht, h⟩, rfl⟩)), rfl⟩
  · exact (hw (Or.inr h)).elim

variable {m n : ℕ}

/-- A curve one of whose coordinates moves has a velocity. -/
theorem deriv_ne_zero_of_coordinate {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) {t : ℝ}
    (h : deriv (fun s => (c s).1) t ≠ 0 ∨ deriv (fun s => (c s).2) t ≠ 0) : deriv c t ≠ 0 := by
  intro h0
  have h₁ : HasDerivAt c 0 t := h0 ▸ (hc.differentiable (by simp) t).hasDerivAt
  refine h.elim (fun h => h ?_) fun h => h ?_
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h₁).deriv
  · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h₁).deriv

/-- **The curve through a point.** Near a point inside the strip a flat tangle is one regular
curve. -/
theorem exists_curve_of_mem_image (p : FlatTangleEmbedding m n) {z : ℝ × ℝ} (hz : z ∈ p.image)
    (h : z.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ (c : ℝ → ℝ × ℝ) (t₀ : ℝ), ContDiff ℝ ∞ c ∧ c t₀ = z ∧ deriv c t₀ ≠ 0 ∧
      (∀ᶠ t in 𝓝 t₀, c t ∈ p.image) ∧
      ∀ J ∈ 𝓝 t₀, ∀ᶠ w in 𝓝 z, w ∈ p.image → ∃ t ∈ J, c t = w := by
  have harc (i : Fin p.nA) : IsClosed (p.arc i '' Icc 0 1) :=
    (isCompact_Icc.image (p.smooth_arc i).continuous).isClosed
  have hper (j : Fin p.nL) (a : ℝ) : range (p.loop j) = p.loop j '' Icc a (a + 1) :=
    ((p.periodic j).image_Icc one_pos a).symm
  have hloop (j : Fin p.nL) : IsClosed (range (p.loop j)) := by
    rw [hper j 0]
    exact (isCompact_Icc.image (p.smooth_loop j).continuous).isClosed
  rcases hz with hz | hz
  · obtain ⟨i, t₀, ht₀, rfl⟩ := mem_iUnion.1 hz
    have ht₁ : t₀ ∈ Ioo (0 : ℝ) 1 := by
      have h₁ (h₂ : p.arc i t₀ ∈ markedPoints m n) : False := by
        rcases snd_eq_of_mem_markedPoints h₂ with h₃ | h₃
        · exact h.1.ne h₃.symm
        · exact h.2.ne h₃
      refine ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩
      · rintro rfl
        exact h₁ (p.arc_zero_mem i)
      · rintro rfl
        exact h₁ (p.arc_one_mem i)
    refine ⟨p.arc i, t₀, p.smooth_arc i, rfl,
      deriv_ne_zero_of_coordinate (p.smooth_arc i) (p.immersion_arc i t₀ ht₀), ?_, fun J hJ => ?_⟩
    · filter_upwards [Icc_mem_nhds ht₁.1 ht₁.2] with t ht
      exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    · refine eventually_exists_apply_eq (p.smooth_arc i).continuous isCompact_Icc
        (B := (⋃ i' ∈ ({i}ᶜ : Set (Fin p.nA)), p.arc i' '' Icc 0 1) ∪ ⋃ j, range (p.loop j))
        (((toFinite _).isClosed_biUnion fun i' _ => harc i').union
          (isClosed_iUnion_of_finite hloop)) ?_ ?_
        (fun t ht h => (p.arc_inj i i t ht t₀ ht₀ h).2) hJ
      · rintro w (hw | hw)
        · obtain ⟨i', hi'⟩ := mem_iUnion.1 hw
          by_cases hii : i' = i
          · exact Or.inl (hii ▸ hi')
          · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨i', hii, hi'⟩))
        · exact Or.inr (Or.inr hw)
      · rintro (hw | hw)
        · obtain ⟨i', hii, t, ht, h'⟩ := mem_iUnion₂.1 hw
          exact hii (p.arc_inj i' i t ht t₀ ht₀ h').1
        · obtain ⟨j, t, h'⟩ := mem_iUnion.1 hw
          exact p.arc_ne_loop i j t₀ ht₀ t h'.symm
  · obtain ⟨j, t₀, rfl⟩ := mem_iUnion.1 hz
    refine ⟨p.loop j, t₀, p.smooth_loop j, rfl,
      deriv_ne_zero_of_coordinate (p.smooth_loop j) (p.immersion_loop j t₀),
      Eventually.of_forall fun t => Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩), fun J hJ => ?_⟩
    refine eventually_exists_apply_eq (p.smooth_loop j).continuous
      (K := Icc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1)) isCompact_Icc
      (B := (⋃ i, p.arc i '' Icc 0 1) ∪ ⋃ j' ∈ ({j}ᶜ : Set (Fin p.nL)), range (p.loop j'))
      ((isClosed_iUnion_of_finite harc).union
        ((toFinite _).isClosed_biUnion fun j' _ => hloop j')) ?_ ?_ (fun t ht h => ?_) hJ
    · rintro w (hw | hw)
      · exact Or.inr (Or.inl hw)
      · obtain ⟨j', hj'⟩ := mem_iUnion.1 hw
        by_cases hjj : j' = j
        · subst hjj
          exact Or.inl (hper j' _ ▸ hj')
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j', hjj, hj'⟩))
    · rintro (hw | hw)
      · obtain ⟨i, t, ht, h'⟩ := mem_iUnion.1 hw
        exact p.arc_ne_loop i j t ht t₀ h'
      · obtain ⟨j', hjj, t, h'⟩ := mem_iUnion₂.1 hw
        exact hjj (p.loop_inj j' j t t₀ h').1
    · obtain ⟨k, hk⟩ := (p.loop_inj j j t t₀ h).2
      have h₁ : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have h₂ : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h₁)
      simp [hk, h₂]

/-- A flat tangle is compact and lies in the closed strip. -/
theorem isCompact_carrier (T : FlatTangle m n) :
    IsCompact T.carrier ∧ ∀ x ∈ T.carrier, x.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨T, p, rfl⟩ := T
  refine ⟨(isCompact_iUnion fun i => isCompact_Icc.image (p.smooth_arc i).continuous).union
    (isCompact_iUnion fun j => ?_), ?_⟩
  · rw [← (p.periodic j).image_Icc one_pos 0]
    exact isCompact_Icc.image (p.smooth_loop j).continuous
  · rintro x (hx | hx)
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact p.arc_snd_mem_Icc i hs
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
      exact Ioo_subset_Icc_self (p.loop_mem j s)

/-- **The vertical segments.** Near the two boundary lines a flat tangle consists of the vertical
segments over the marked points. -/
theorem exists_forall_mem_carrier_iff (T : FlatTangle m n) : ∃ δ > (0 : ℝ), ∀ x y : ℝ,
    (y ∈ Icc 0 δ → ((x, y) ∈ T.carrier ↔ ∃ k : ℕ, k < 2 * n ∧ x = k + 1)) ∧
      (y ∈ Icc (1 - δ) 1 → ((x, y) ∈ T.carrier ↔ ∃ k : ℕ, k < 2 * m ∧ x = k + 1)) := by
  obtain ⟨T, p, rfl⟩ := T
  have hK : IsCompact (⋃ j, range (p.loop j)) := isCompact_iUnion fun j => by
    have h := (p.periodic j).image_Icc one_pos 0
    rw [← h]
    exact isCompact_Icc.image (p.smooth_loop j).continuous
  have hloop : ∀ᶠ δ : ℝ in 𝓝 0, ∀ w ∈ ⋃ j, range (p.loop j), δ < w.2 ∧ w.2 < 1 - δ := by
    refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hw
    have h := p.loop_mem j s
    have h₁ : IsOpen ({q : ℝ × ℝ × ℝ | q.1 < q.2.2} ∩ {q | q.2.2 < 1 - q.1}) :=
      (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
    exact h₁.mem_nhds (x := (0, p.loop j s)) ⟨h.1, by simpa using h.2⟩
  obtain ⟨δ, ⟨hδ, hδ₁⟩, hδ₀, hδ₂⟩ := ((p.eventually_vertical.and
    (hloop.filter_mono nhdsWithin_le_nhds)).and (Ioo_mem_nhdsGT one_pos)).exists
  have harcs {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (h : y ≤ δ ∨ 1 - δ ≤ y) :
      (x, y) ∈ p.image ↔ ∃ i, (⟨x, y⟩ : ℂ) ∈ thread (p.arc i '' Icc 0 1) := by
    refine ⟨?_, fun ⟨i, hi⟩ => Or.inl (mem_iUnion.2 ⟨i, (mem_thread hy.1 hy.2).1 hi⟩)⟩
    rintro (h' | h')
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact ⟨i, (mem_thread hy.1 hy.2).2 hi⟩
    · have h₁ := hδ₁ _ h'
      exact (h.elim (fun h => h₁.1.not_ge h) fun h => h₁.2.not_ge h).elim
  have hmark {x : ℝ} : (x, (0 : ℝ)) ∈ markedPoints m n ↔ ∃ k : ℕ, k < 2 * n ∧ x = k + 1 := by
    simp [markedPoints]
  have hmark' {x : ℝ} : (x, (1 : ℝ)) ∈ markedPoints m n ↔ ∃ k : ℕ, k < 2 * m ∧ x = k + 1 := by
    simp [markedPoints]
  refine ⟨δ, hδ₀, fun x y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · rw [← hmark, ← p.mem_arcs_iff (Or.inl rfl), FlatTangleEmbedding.arcs, mem_iUnion]
    refine (harcs ⟨hy.1, hy.2.trans hδ₂.le⟩ (Or.inl hy.2)).trans (exists_congr fun i => ?_)
    exact (hδ i ⟨x, y⟩).1 hy.2
  · rw [← hmark', ← p.mem_arcs_iff (Or.inr rfl), FlatTangleEmbedding.arcs, mem_iUnion]
    refine (harcs ⟨by linarith [hy.1], hy.2⟩ (Or.inr hy.1)).trans (exists_congr fun i => ?_)
    exact (hδ i ⟨x, y⟩).2 hy.1

end ComplementaryLemmas.IsotopyTrace
