/-
Limits with one level.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelChords
import Canon.Lemmas.BorderedFloer.Strips.Compactness.SingleLevel

/-!
# One level

With one level the translates converge to the tautological map of its curve, which runs from `x`
to `y` in the class; if it has no defect it is a tautological map of an embedded curve of the
class with its chords.

## Main results

* `BorderedFloer.Strips.LimitLevels.exists_tendsto_of_one_level`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {x y : H.Generator} {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- The translates of a system of one level converge. -/
theorem IsLevelSystem.tendsto_translate_of_eq_one {M m : ℕ}
    {Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus}
    {W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Fin m → Set ℂ}
    {c : ℕ → Fin m → ℝ} (h : IsLevelSystem H J M e x y w Q W B c) (hm : m = 1) (he : Continuous e)
    (he' : Function.Injective e) (i : Fin m)
    {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hW : ∀ p ∈ closedStrip, stripForm wW p = W i p) :
    Tendsto (fun j => translate (c j i) (w j)) atTop (𝓝 wW) := by
  subst hm
  obtain rfl := Subsingleton.elim i 0
  exact h.tendsto_translate he he' hW

namespace LimitLevels

variable {V : H.Surface → ℂ} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **One level.**  The translates converge to the map of the level, a tautological map of the
class with the chords of the level; its weight is the index of the class with these chords. -/
theorem exists_tendsto_of_one_level (D : LimitLevels H J V x y n ρs e w) (hm : D.m = 1)
    (he : Continuous e) (he' : Function.Injective e) (hδ : ∀ i, D.δ i = 0) :
    ∃ i : Fin D.m, (∀ i', i' = i) ∧ D.wl i ∈ tautMaps H J x y n (D.ρl i) ∧
      H.embeddedIndex x y n (D.ρl i) =
        levelWeight H V (D.z i.castSucc) (D.z i.succ) (D.nl i) (D.ρl i) (D.Pml i) (D.Ppl i)
          (D.vl i) ∧
      Tendsto (fun j => translate (D.c j i) (w j)) atTop (𝓝 (D.wl i)) := by
  have hone : ∀ i i' : Fin D.m, i = i' := fun i i' => Fin.ext (by omega)
  let i : Fin D.m := ⟨0, by omega⟩
  refine ⟨i, fun i' => hone i' i, ?_, ?_,
    D.system.tendsto_translate_of_eq_one hm he he' i (D.stripForm_eq i)⟩
  all_goals
    have hz : D.z i.castSucc = x := (congrArg D.z (Fin.ext rfl : i.castSucc = 0)).trans D.z_zero
    have hz' : D.z i.succ = y :=
      (congrArg D.z (Fin.ext (by simp [i, hm]) : i.succ = Fin.last D.m)).trans D.z_last
    have hsum : EqOn n (D.nl i) (H.alphaSet ∪ H.betaSet)ᶜ := fun a ha => by
      rw [D.eqOn_sum ha, Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        fun i' _ hne => absurd (hone i' i) hne]
  · refine ⟨D.Xl i, inferInstance, inferInstance, D.Pml i, D.Ppl i, D.El i, D.ul i, D.vl i, ?_,
      ?_, D.isTautological_level i⟩
    · have h := D.isCurve_level i (hδ i)
      rwa [hz, hz'] at h
    · obtain ⟨B₀, hB₀, hn₀⟩ := (D.isDomain_level i).2
      exact ⟨(D.isDomain 0).1, B₀, hB₀,
        fun a ha => (hsum fun hh => ha (.inl hh)).trans (hn₀ a ha)⟩
  · rw [embeddedIndex_congr hsum]
    have h := D.index_level i (hδ i)
    rwa [hz, hz'] at h ⊢

end LimitLevels

end BorderedFloer.Strips

end
