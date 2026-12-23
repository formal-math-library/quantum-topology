/-
Circles which are the same and of which one does not separate have one class of curves.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.HomotopicIsotopic
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Pieces
import Canon.Surface.CutSystem.Action.Proofs.CurveHomotopy
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible.CurveMotion

/-!
# The class of a nonseparating circle

On a closed oriented surface two embedded circles which are freely homotopic up to reversal, the
first not separating, are isotopic.  So a homeomorphism which keeps such a circle up to homotopy
and reversal fixes its class of curves.

## Main results

* `BordismPresentation.Nonseparating.mk_eq_mk_of_sameCircle`: the classes agree.
-/

noncomputable section

open Set Function Topology Surface
open scoped Manifold ContDiff unitInterval
open BordismPresentation.Surgery

namespace BordismPresentation.Nonseparating

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

omit [CompactSpace S] [IsManifold (𝓡 2) ∞ S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [T2Space S] in
/-- The points of an embedded circle form a simple closed curve. -/
theorem isSimpleClosedCurve_range {γ : C(Circle, S)} (hγ : IsEmbedding γ) :
    IsSimpleClosedCurve (range γ) :=
  ⟨γ, hγ, rfl⟩

omit [CompactSpace S] [IsManifold (𝓡 2) ∞ S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [T2Space S] in
/-- A circle read on the line runs once around in each period. -/
theorem exists_add_int_of_exp {γ : C(Circle, S)} (hγ : IsEmbedding γ) {s t : ℝ}
    (h : γ (Circle.exp (2 * Real.pi * s)) = γ (Circle.exp (2 * Real.pi * t))) :
    ∃ n : ℤ, t = s + n := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ.injective h).symm
  exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)⟩

/-- An embedded circle is carried by an isotopy onto a smooth curve to which it is freely
homotopic up to direction. -/
theorem exists_smooth_homotopic {γ : C(Circle, S)} (hγ : IsEmbedding γ) :
    ∃ (x : Canon.SimpleClosedCurve (𝓡 2) S) (h : S ≃ₜ S),
      CurveClass.mk (range γ) (isSimpleClosedCurve_range hγ) = x.curveClass ∧
      h '' range γ = x.range ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        LoopHomotopic (fun t => γ (Circle.exp (2 * Real.pi * t))) fun t => x (ε * t) := by
  obtain ⟨x, F, hF, h0, -, h1⟩ :=
    exists_isotopy_image_eq_smooth isClosed_empty (isSimpleClosedCurve_range hγ) (disjoint_empty _)
  set γ₀ : ℝ → S := fun t => γ (Circle.exp (2 * Real.pi * t)) with hγ₀
  have hc : Continuous γ₀ := γ.continuous.comp (by fun_prop)
  have hp : Periodic γ₀ 1 := fun t => by simp [hγ₀, mul_add, Circle.exp_add, Circle.exp_two_pi]
  refine ⟨x, F 1, CurveClass.mk_eq_mk_iff.2 ⟨F, hF, h0, ⟨univ, isCompact_univ,
    fun t y hy => absurd (mem_univ y) hy⟩, h1⟩, h1, ?_⟩
  obtain ⟨ε, hε, hh⟩ := Surface.exists_sign_loopHomotopic x.contMDiff_toFun.continuous x.periodic
    x.injective_mod ((F 1).continuous.comp hc) (hp.comp _)
    (fun s t h => exists_add_int_of_exp hγ ((F 1).injective h)) (by
      rintro _ ⟨t, rfl⟩
      exact h1.subset (mem_image_of_mem _ ⟨_, rfl⟩))
  exact ⟨ε, hε, (LoopHomotopic.of_family hF h0 hc hp).trans hh⟩

/-- **Circles which are the same have one class**, when the first does not separate. -/
theorem mk_eq_mk_of_sameCircle (o : Manifold.Orientation (𝓡 2) S) {γ δ : C(Circle, S)}
    (hγ : IsEmbedding γ) (hδ : IsEmbedding δ) (hne : IsPreconnected (range γ)ᶜ)
    (h : SameCircle γ δ) : CurveClass.mk (range γ) (isSimpleClosedCurve_range hγ) =
      CurveClass.mk (range δ) (isSimpleClosedCurve_range hδ) := by
  obtain ⟨x, u, hx, hux, hγx⟩ := exists_smooth_homotopic hγ
  obtain ⟨y, -, hy, -, hδy⟩ := exists_smooth_homotopic hδ
  have hγδ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      LoopHomotopic (fun t => γ (Circle.exp (2 * Real.pi * t)))
        fun t => δ (Circle.exp (2 * Real.pi * (ε * t))) := by
    rcases h with h | h
    · exact ⟨1, .inl rfl, LoopHomotopic.of_homotopic h (fun _ => rfl) fun t => by simp⟩
    · refine ⟨-1, .inr rfl, LoopHomotopic.of_homotopic h (fun _ => rfl) fun t => ?_⟩
      simp [Circle.exp_neg]
  rw [hx, hy]
  refine Canon.SimpleClosedCurve.curveClass_eq_of_loopHomotopic o.toOther ?_
    (exists_sign_loopHomotopic_trans (exists_sign_loopHomotopic_symm hγx)
      (exists_sign_loopHomotopic_trans hγδ hδy))
  rw [← hux, ← image_compl_eq u.bijective]
  exact hne.image u u.continuous.continuousOn

end BordismPresentation.Nonseparating
