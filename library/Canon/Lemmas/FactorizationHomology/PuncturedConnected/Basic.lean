/-
Removing finitely many points from a connected surface without boundary.
-/
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Preconnected sets without a point

* `IsPreconnected.diff_singleton_of_isOpen`: a preconnected set `s` of a `T₁` space stays
  preconnected when a point `p` is removed, provided that `p` has an open neighbourhood `W` inside
  `s` such that `W` without `p` is preconnected.
* `Metric.isPreconnected_ball_diff_center`: in a real normed space of dimension at least two, a ball
  without its centre is preconnected.
-/

open Set Metric Topology

open scoped Manifold

universe u

/-- A preconnected set `s` of a `T₁` space stays preconnected when a point `p` is removed,
provided that `p` has an open neighbourhood `W` inside `s` such that `W` without `p` is
preconnected. -/
theorem IsPreconnected.diff_singleton_of_isOpen {X : Type*} [TopologicalSpace X] [T1Space X]
    {s W : Set X} {p : X} (hs : IsPreconnected s) (hW : IsOpen W) (hWs : W ⊆ s) (hpW : p ∈ W)
    (hW' : IsPreconnected (W \ {p})) : IsPreconnected (s \ {p}) := by
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → s \ {p} ⊆ u ∪ v → (s \ {p} ∩ u).Nonempty →
      (s \ {p} ∩ v).Nonempty → W \ {p} ⊆ u → (s \ {p} ∩ (u ∩ v)).Nonempty := by
    rintro u v hu hv hsuv ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩ hWu
    have hcov : s ⊆ (u ∪ W) ∪ v \ {p} := by
      intro z hz
      by_cases hzp : z = p
      · exact Or.inl (Or.inr (hzp ▸ hpW))
      · exact (hsuv ⟨hz, hzp⟩).imp Or.inl fun h => ⟨h, hzp⟩
    obtain ⟨z, hz, hzu, hzv⟩ := hs (u ∪ W) (v \ {p}) (hu.union hW)
      (hv.sdiff isClosed_singleton) hcov ⟨x, hx.1, Or.inl hxu⟩ ⟨y, hy.1, hyv, hy.2⟩
    exact ⟨z, ⟨hz, hzv.2⟩, hzu.elim id fun h => hWu ⟨h, hzv.2⟩, hzv.1⟩
  intro u v hu hv hsuv hsu hsv
  by_cases h1 : ((W \ {p}) ∩ u).Nonempty
  · by_cases h2 : ((W \ {p}) ∩ v).Nonempty
    · obtain ⟨z, hz, hzuv⟩ := hW' u v hu hv (fun z hz => hsuv ⟨hWs hz.1, hz.2⟩) h1 h2
      exact ⟨z, ⟨hWs hz.1, hz.2⟩, hzuv⟩
    · exact key u v hu hv hsuv hsu hsv fun z hz =>
        (hsuv ⟨hWs hz.1, hz.2⟩).resolve_right fun hzv => h2 ⟨z, hz, hzv⟩
  · have h3 := key v u hv hu (by rwa [union_comm]) hsv hsu fun z hz =>
      (hsuv ⟨hWs hz.1, hz.2⟩).resolve_left fun hzu => h1 ⟨z, hz, hzu⟩
    rwa [inter_comm v u] at h3

/-- In a real normed space of dimension at least two, a ball without its centre is
preconnected. -/
theorem Metric.isPreconnected_ball_diff_center {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : 1 < Module.rank ℝ E) (c : E) (r : ℝ) :
    IsPreconnected (ball c r \ {c}) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, empty_sdiff]
    exact isPreconnected_empty
  · have h1 : ball c r \ {c} = OpenPartialHomeomorph.univBall c r '' ({0}ᶜ : Set E) := by
      ext y
      constructor
      · rintro ⟨hy, hyc⟩
        have hy' : y ∈ (OpenPartialHomeomorph.univBall c r).target := by
          rwa [OpenPartialHomeomorph.univBall_target c hr]
        refine ⟨(OpenPartialHomeomorph.univBall c r).symm y, fun h0 => hyc ?_,
          (OpenPartialHomeomorph.univBall c r).right_inv hy'⟩
        have h2 := (OpenPartialHomeomorph.univBall c r).right_inv hy'
        rw [mem_singleton_iff.1 h0, OpenPartialHomeomorph.univBall_apply_zero] at h2
        exact h2.symm
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, fun h0 => hx ?_⟩
        · rw [← OpenPartialHomeomorph.univBall_target c hr]
          exact (OpenPartialHomeomorph.univBall c r).map_source (by simp)
        · have hinj := (OpenPartialHomeomorph.univBall c r).injOn
          rw [OpenPartialHomeomorph.univBall_source] at hinj
          exact hinj (mem_univ x) (mem_univ 0)
            ((mem_singleton_iff.1 h0).trans (OpenPartialHomeomorph.univBall_apply_zero c r).symm)
    rw [h1]
    exact (isConnected_compl_singleton_of_one_lt_rank h 0).isPreconnected.image _
      (OpenPartialHomeomorph.continuous_univBall c r).continuousOn
