/-
Null-homotopic segments of curves and their lifts to a covering.
-/
import Canon.Lemmas.FundamentalGroup.ClosedCurve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Null-homotopic segments of curves

A segment of a curve is null-homotopic when the closed curve that runs along it once contracts.  In
a simply connected covering these are the segments whose lifts are closed.

## Main result

* `IsCoveringMap.exists_nullhomotopic_iff`
-/

open Set unitInterval

namespace IsCoveringMap

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {p : X → S}

/-- The lifts of a null-homotopic closed curve are closed. -/
theorem eq_of_nullhomotopic (hp : IsCoveringMap p) {β : C(AddCircle (1 : ℝ), S)}
    (hβ : β.Nullhomotopic) {x y : X} (a : Path x y) (ha : ∀ u : I, p (a u) = β (u : ℝ)) :
    x = y := by
  let P : Path (p x) (p x) :=
    { toFun := fun u => β ((u : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := by fun_prop
      source' := by rw [← ha, a.source]
      target' := by
        have h := ha 0
        rw [a.source] at h
        simpa [AddCircle.coe_period] using h.symm }
  have hP := (FundamentalGroup.nullhomotopic_iff_homotopic_refl β P fun _ => rfl).1 hβ
  have key := hp.liftPath_apply_one_eq_of_homotopicRel hP x P.source rfl
  have h1 : (a : C(I, X)) = hp.liftPath P.toContinuousMap x P.source :=
    (hp.eq_liftPath_iff' _).2 ⟨funext ha, a.source⟩
  have h2 : ContinuousMap.const I x = hp.liftPath (Path.refl (p x)).toContinuousMap x rfl :=
    (hp.eq_liftPath_iff' _).2 ⟨rfl, rfl⟩
  rw [← h1, ← h2] at key
  exact (key.symm.trans a.target)

/-- **A segment of a curve is null-homotopic if and only if its lift is closed**, in a simply
connected covering. -/
theorem exists_nullhomotopic_iff [SimplyConnectedSpace X] (hp : IsCoveringMap p) {k : ℝ → S}
    {l : ℝ → X} {s t : ℝ} (hst : s ≤ t) (hl : ContinuousOn l (Icc s t))
    (hk : ∀ u ∈ Icc s t, p (l u) = k u) :
    (∃ β : C(AddCircle (1 : ℝ), S), β.Nullhomotopic ∧
      ∀ u ∈ Icc (0 : ℝ) 1, β u = k (s + u * (t - s))) ↔ l s = l t := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, s + u * (t - s) ∈ Icc s t := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  let a : Path (l s) (l t) :=
    { toFun := fun u => l (s + u * (t - s))
      continuous_toFun := hl.comp_continuous (by fun_prop) fun u => hmem u u.2
      source' := by simp
      target' := by simp }
  have ha : ∀ u : I, p (a u) = k (s + u * (t - s)) := fun u => hk _ (hmem u u.2)
  refine ⟨fun ⟨β, hβ, h⟩ => hp.eq_of_nullhomotopic hβ a fun u => (ha u).trans (h u u.2).symm,
    fun e => ?_⟩
  obtain ⟨β, hβ⟩ := FundamentalGroup.exists_closedCurve ((a.cast rfl e).map hp.continuous)
  exact ⟨β, (FundamentalGroup.nullhomotopic_iff_homotopic_refl β _ hβ).2
    ((SimplyConnectedSpace.paths_homotopic (a.cast rfl e) (Path.refl _)).map ⟨p, hp.continuous⟩),
    fun u hu => (hβ ⟨u, hu⟩).symm.trans (ha ⟨u, hu⟩)⟩

end IsCoveringMap
