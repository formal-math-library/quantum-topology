/-
Maps to the quaternions joined without zeros off a closed set.
-/
import Mathlib.Analysis.Quaternion

/-!
# Maps to the quaternions joined off a set

Two maps of a space to the quaternions are joined off a set `C` in an open set `O` when there is a
homotopy without zeros between them on the complement of `C` that moves them in a compact part of
`O` only.

## Main definitions and results

* `FloerAnalysis.JoinedOff O C v w`: such maps.
* `FloerAnalysis.JoinedOff.trans`, `FloerAnalysis.JoinedOff.mul`: composites and products.
-/

open scoped Quaternion
open Set

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {O O' C C' : Set X} {u v w v' w' : X → ℍ[ℝ]}

/-- The maps `v` and `w` are joined off `C` by maps without zeros, which differ from `v` in a
compact part of `O` only. -/
def JoinedOff (O C : Set X) (v w : X → ℍ[ℝ]) : Prop :=
  ∃ (K : Set X) (H : ℝ × X → ℍ[ℝ]), IsCompact K ∧ K ⊆ O ∧ ContinuousOn H (Icc 0 1 ×ˢ Cᶜ) ∧
    ∀ x ∉ C, H (0, x) = v x ∧ H (1, x) = w x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, H (t, x) ≠ 0 ∧ (x ∉ K → H (t, x) = v x)

namespace JoinedOff

theorem mono (h : JoinedOff O C v w) (hO : O ⊆ O') (hC : C ⊆ C') : JoinedOff O' C' v w := by
  obtain ⟨K, H, hK, hKO, hH, h⟩ := h
  exact ⟨K, H, hK, hKO.trans hO, hH.mono (prod_mono_right (compl_subset_compl.2 hC)), fun x hx =>
    h x fun h' => hx (hC h')⟩

theorem refl (hv : ContinuousOn v Cᶜ) (h0 : ∀ x ∉ C, v x ≠ 0) : JoinedOff O C v v :=
  ⟨∅, fun p => v p.2, isCompact_empty, empty_subset O, hv.comp continuousOn_snd fun _ hp => hp.2,
    fun x hx => ⟨rfl, rfl, fun _ _ => ⟨h0 x hx, fun _ => rfl⟩⟩⟩

theorem symm (h : JoinedOff O C v w) : JoinedOff O C w v := by
  obtain ⟨K, H, hK, hKO, hH, h⟩ := h
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨K, fun p => H (1 - p.1, p.2), hK, hKO, hH.comp (by fun_prop) fun p hp =>
    ⟨hI _ hp.1, hp.2⟩, fun x hx => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h x hx
  refine ⟨by simpa using h1, by simpa using h0, fun t ht => ⟨(h2 _ (hI t ht)).1, fun hxK => ?_⟩⟩
  exact ((h2 _ (hI t ht)).2 hxK).trans (((h2 1 (by simp)).2 hxK).symm.trans h1)

/-- Joined maps are continuous without zeros. -/
theorem left (h : JoinedOff O C v w) : ContinuousOn v Cᶜ ∧ ∀ x ∉ C, v x ≠ 0 := by
  obtain ⟨K, H, -, -, hH, h⟩ := h
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  exact ⟨(hH.comp (f := fun x => ((0 : ℝ), x)) (by fun_prop) fun x hx => ⟨h01, hx⟩).congr
    fun x hx => (h x hx).1.symm, fun x hx => (h x hx).1 ▸ ((h x hx).2.2 0 h01).1⟩

theorem mul (h : JoinedOff O C v w) (h' : JoinedOff O C v' w') :
    JoinedOff O C (v * v') (w * w') := by
  obtain ⟨K, H, hK, hKO, hH, h⟩ := h
  obtain ⟨K', H', hK', hKO', hH', h'⟩ := h'
  refine ⟨K ∪ K', H * H', hK.union hK', union_subset hKO hKO', hH.mul hH', fun x hx =>
    ⟨by simp [(h x hx).1, (h' x hx).1], by simp [(h x hx).2.1, (h' x hx).2.1], fun t ht =>
      ⟨mul_ne_zero ((h x hx).2.2 t ht).1 ((h' x hx).2.2 t ht).1, fun hxK => ?_⟩⟩⟩
  rw [mem_union, not_or] at hxK
  simp [((h x hx).2.2 t ht).2 hxK.1, ((h' x hx).2.2 t ht).2 hxK.2]

theorem trans (h : JoinedOff O C u v) (h' : JoinedOff O C v w) : JoinedOff O C u w := by
  obtain ⟨hv, hv0⟩ := h'.left
  have h1 := (h.mul (refl (O := O) (hv.inv₀ hv0) fun x hx => inv_ne_zero (hv0 x hx))).mul h'
  obtain ⟨K, H, hK, hKO, hH, h⟩ := h1
  have he : ∀ x ∉ C, (u * v⁻¹ * v) x = u x := fun x hx => by simp [hv0 x hx]
  refine ⟨K, H, hK, hKO, hH, fun x hx => ⟨(h x hx).1.trans (he x hx), (h x hx).2.1.trans ?_,
    fun t ht => ⟨((h x hx).2.2 t ht).1, fun hxK => (((h x hx).2.2 t ht).2 hxK).trans (he x hx)⟩⟩⟩
  simp [hv0 x hx]

end JoinedOff

end FloerAnalysis
