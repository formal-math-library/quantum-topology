import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold
import Canon.CobordismProgram.Submanifolds.Proofs.Pullback

/-!
# Families that are locally translates of a given family

A function from a space of parameters to submanifolds with structure is a family as soon as near
every point it is a translate of a family pulled back along a continuous map of parameters.

## Main results

* `CobordismProgram.Topological.isFamily_of_translates`
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open scoped Topology

noncomputable section

namespace CobordismProgram.Topological

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]

/-- Functions that are near every point translates of a given family are families. -/
theorem isFamily_of_translates {w : B → Member D} {W₀ : Set (E × B)} (hW₀ : IsOpen W₀)
    (hw : IsFamilyOn D d W₀ w) {v : P → Member D} (h : ∀ e s, ∃ (f : P → B) (c : E),
      Continuous f ∧ (e + c, f s) ∈ W₀ ∧ ∀ᶠ q in 𝓝 (e, s), v q.2 q.1 = w (f q.2) (q.1 + c)) :
    Submanifolds.IsFamily D d univ v := by
  refine IsFamily.of_isFamilyOn (fun _ ↦ subset_univ _) fun e _ s ↦ ?_
  obtain ⟨f, c, hf, hc, hv⟩ := h e s
  obtain ⟨W, hWv, hW, heW⟩ := eventually_nhds_iff.1 hv
  have hcont : Continuous fun q : E × P ↦ (q.1 + c, f q.2) :=
    (continuous_fst.add continuous_const).prodMk (hf.comp continuous_snd)
  have hd : ∀ q : E × P, fibreDeriv (fun q : E × P ↦ q.1 + c) q = ContinuousLinearMap.id ℝ E :=
    fun q ↦ ((hasFDerivAt_id q.1).add_const c).fderiv
  have hg : IsSmoothAlongFibres (fun q : E × P ↦ q.1 + c) univ :=
    HigherBord.isSmoothAlongFibres_of_contDiff_prod (contDiff_fst.add contDiff_snd)
      (continuous_const (y := c))
  have hW' := hW.inter (hW₀.preimage hcont)
  refine ⟨_, hW', ⟨heW, hc⟩, hw.pullback hW₀ hW' hf
    ⟨fun q _ ↦ hg.1 q trivial, fun k ↦ (hg.2 k).mono (subset_univ _)⟩
    (fun q _ ↦ by rw [hd]; exact Function.bijective_id) (fun q hq ↦ hq.2) fun q hq ↦ ?_⟩
  rw [hWv q hq.1, pullValue, hd, ContinuousLinearMap.inverse_id, funext D.map_id]
  exact (congrFun Option.map_id _).symm

end CobordismProgram.Topological
