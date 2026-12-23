import Canon.Lemmas.DefectTQFT.Gray.Engine.EndPush
import Canon.Lemmas.DefectTQFT.Gray.Engine.Flat

/-!
# Pushing the cube away from its faces

The shell coordinate on each axis carries the cube onto the points deeper than the push and keeps
the marks of flat pictures.

## Main results

* `DefectTQFT.shellCoord_one_sub`, `DefectTQFT.shellCoord_cube`.
* `DefectTQFT.IsFlat.apply_shellCoord`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- The shell coordinate commutes with the reflection of the unit interval. -/
theorem shellCoord_one_sub {c : ℝ} (hc : c ≤ 1 / 4) (x : ℝ) :
    shellCoord c (1 - x) = 1 - shellCoord c x := by
  simp only [shellCoord]
  grind

/-- A push moves a coordinate by at most its depth. -/
theorem shellCoord_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) : shellCoord c x ≤ c + x :=
  max_le (by linarith) ((min_le_left _ _).trans (by linarith))

/-- The marks of a shell coordinate wherever the picture is flat. -/
theorem IsFlat.apply_shellCoord {α : Type*} {ν : (Fin 3 → ℝ) → α} {δ d : ℝ} (h : IsFlat δ ν)
    (hd₀ : 0 ≤ d) (hd : d ≤ δ) (hδ : δ ≤ 1 / 4) {v : Fin 3 → ℝ}
    (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) : ν (fun i => shellCoord d (v i)) = ν v :=
  h.eq_of_flatPoint_eq
    (fun i => ⟨hd₀.trans (shellCoord_mem hd₀ (hd.trans hδ) (hv i)).1,
      (shellCoord_mem hd₀ (hd.trans hδ) (hv i)).2.trans (sub_le_self _ hd₀)⟩)
    hv (funext fun i => flatPoint_shellCoord hd hδ (v i))

/-- A map pushing every coordinate away from the ends of the interval carries the cube into the
cube, deeper than the push and by at most it, onto the points deeper than it. -/
theorem shellCoord_cube {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {d : ℝ} (hd : 0 < d) (hd₄ : d ≤ 1 / 4)
    (hT : ∀ q i, T q i = shellCoord d (q i)) :
    (∀ v : Fin 3 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) → (∀ i, T v i ∈ Icc (0 : ℝ) 1) ∧
      d ≤ cubeDepth (T v) ∧ cubeDepth (T v) ≤ d + cubeDepth v ∧
      (cubeDepth (T v) ≤ d → v ∈ cubeBoundary)) ∧
    T '' {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} ∪ {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} =
      {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
  have hm : ∀ v : Fin 3 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) → ∀ i, T v i ∈ Icc d (1 - d) :=
    fun v hv i => hT v i ▸ shellCoord_mem hd.le hd₄ (hv i)
  have hmono := strictMono_shellCoord d
  have k0 := shellCoord_zero hd.le
  have k1 := shellCoord_one hd.le hd₄
  refine ⟨fun v hv => ⟨fun i => ⟨hd.le.trans (hm v hv i).1, (hm v hv i).2.trans (by linarith)⟩,
    le_cubeDepth fun i => le_min (hm v hv i).1 (by linarith [(hm v hv i).2]), ?_, fun h => ?_⟩,
    subset_antisymm (union_subset ?_ fun q hq => hq.1) fun q hq => ?_⟩
  · obtain ⟨i, b, hb⟩ := exists_cubeDepth_eq v
    refine (cubeDepth_le _ i).trans ?_
    rw [hb, hT, endDist]
    cases b
    · exact (min_le_left _ _).trans (shellCoord_le hd.le (hv i).1)
    · refine (min_le_right _ _).trans ?_
      rw [← shellCoord_one_sub hd₄]
      exact shellCoord_le hd.le (sub_nonneg.2 (hv i).2)
  · obtain ⟨i, b, hb⟩ := exists_cubeDepth_eq (T v)
    rw [hb] at h
    refine ⟨hv, i, ?_⟩
    have hi := hm v hv i
    rw [hT] at h hi
    cases b
    · exact .inl (hmono.injective ((le_antisymm (by simpa using h) hi.1).trans k0.symm))
    · exact .inr (hmono.injective ((le_antisymm hi.2 (by simp at h; linarith)).trans k1.symm))
  · rintro _ ⟨v, hv, rfl⟩ i
    exact ⟨hd.le.trans (hm v hv i).1, (hm v hv i).2.trans (by linarith)⟩
  by_cases hdq : cubeDepth q ≤ d
  · exact .inr ⟨hq, hdq⟩
  refine .inl ⟨T.symm q, fun i => ?_, T.apply_symm_apply q⟩
  have he := hT (T.symm q) i
  rw [T.apply_symm_apply] at he
  have hi := (not_le.1 hdq).le.trans (cubeDepth_le q i)
  simp only [endDist, le_min_iff] at hi
  rw [mem_Icc, ← hmono.le_iff_le, ← hmono.le_iff_le (a := T.symm q i), k0, k1, ← he]
  exact ⟨hi.1, by linarith [hi.2]⟩

end DefectTQFT

end
