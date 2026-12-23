import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareRealised
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareStrip
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Side

/-!
# Darts with one name along an alpha circle

Walking along an alpha circle on one side reaches every dart with the same side and direction.
Maps which keep the names of the darts along alpha circles thus keep the parallel strands.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_walk_eq`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o}

variable [T2Space S]

/-- Darts with one side and direction along an alpha circle are joined by the walk. -/
theorem exists_walk_eq {i : Fin m} {t t' : ℝ} {σ w : Bool} {x y : H.Dart}
    (hx : F.DartAt true i t σ w x) (hy : F.DartAt true i t' σ w y) :
    ∃ n, F.toSquareMap.walk^[n] x = y := by
  have hstep : ∀ {s n}, F.DartAt true i s σ w (F.toSquareMap.walk^[n] x) → ∃ s',
      0 < sgn σ * (s' - s) ∧ F.FreeBetween true i σ s s' ∧
        F.DartAt true i s' σ w (F.toSquareMap.walk^[n + 1] x) := by
    intro s n hd
    obtain ⟨j, r, r', τ, v, hlt, hfree, hd₁, hd₂⟩ :=
      joined_edgeStep (F := F) true (F.toSquareMap.walk^[n] x)
    obtain ⟨rfl, rfl, rfl, l, rfl⟩ := hd₁.rep_eq hd
    refine ⟨r' + l, by linarith, fun u h1 h2 hu => ?_, ?_⟩
    · refine hfree (u - l) (by linarith) (by linarith) ?_
      rw [← F.times_add_int l, sub_add_cancel]
      exact hu
    · rw [iterate_succ_apply']
      have := (hd₂.add_int l).flip_direction
      rwa [Bool.not_not] at this
  obtain ⟨l, hl⟩ : ∃ l : ℤ, 0 ≤ sgn σ * (t' + l - t) := by
    cases σ
    · exact ⟨⌊t - t'⌋, by simp; linarith [Int.floor_le (t - t')]⟩
    · exact ⟨⌈t - t'⌉, by simp; linarith [Int.le_ceil (t - t')]⟩
  have hy' := hy.add_int l
  obtain ⟨s, ⟨hs, ⟨n, hn⟩, hs1⟩, hmax⟩ :=
    (((F.finite_times_inter_Icc true i (min t (t' + l)) (max t (t' + l))).subset
      (show {s | s ∈ uIcc t (t' + l) ∧ (∃ n, F.DartAt true i s σ w (F.toSquareMap.walk^[n] x)) ∧
          0 ≤ sgn σ * (t' + l - s)} ⊆ _ from fun s hs =>
        ⟨hs.2.1.choose_spec.mem_times, hs.1⟩)).exists_maximalFor (fun s => sgn σ * s) _
      ⟨t, left_mem_uIcc, ⟨0, hx⟩, hl⟩)
  rcases hs1.eq_or_lt with h0 | h0
  · obtain rfl : s = t' + l := by cases σ <;> simp at h0 <;> linarith
    exact ⟨n, hn.eq hy'⟩
  obtain ⟨s', hlt, hfree, hs'⟩ := hstep hn
  have hle : 0 ≤ sgn σ * (t' + l - s') := by
    by_contra! hgt
    exact hfree (t' + l) h0 (by linarith) hy'.mem_times
  have hmem : s' ∈ uIcc t (t' + l) := by
    rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases σ <;>
      simp at hlt hle hl <;> rw [mem_uIcc] <;>
      first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith⟩
  have h := hmax ⟨hmem, ⟨n + 1, hs'⟩, hle⟩ (show sgn σ * s ≤ sgn σ * s' by linarith)
  simp only at h
  exact absurd h (by linarith)

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
