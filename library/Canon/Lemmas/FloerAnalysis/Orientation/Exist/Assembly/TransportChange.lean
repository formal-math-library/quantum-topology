/-
Change of the orientations at the ends of a transport.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Change of the orientations at the ends of a transport

The sign of the transport along a path of operators changes with the orientations at its two ends.
-/

open Set SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : ℝ → U → T}
  {f f₀ f₁ g : Border U T} {s : ℤ}

/-- Another framing at the start changes the transported sign by the relative sign. -/
theorem transportSign_change_left (h0 : IsLinearMap ℝ fun u : U0 => D 0 u)
    (hg : g.IsFraming (D 0) U0 T0 Q0) (hf : f₀.IsFraming (D 0) U0 T0 Q0)
    (h : TransportSign D (U0 : Set U) T0 Q0 f₀ f₁ s) :
    TransportSign D (U0 : Set U) T0 Q0 g f₁ (relSign (D 0) (U0 : Set U) T0 Q0 g f₀ * s) := by
  obtain ⟨hl, N, r, b, h00, h11, hm, hfr, hc, rfl⟩ := h
  refine ⟨hl, N, r, b, h00, h11, hm, hfr, hc, ?_⟩
  have hb : (b 0).IsFraming (D 0) U0 T0 Q0 := hfr 0 0
    ⟨le_of_eq (by simp [h00]), h00 ▸ hm.monotone (Fin.zero_le _)⟩
  rw [← relSign_trans h0 hg hf hb]
  ring

/-- Another framing at the end changes the transported sign by the relative sign. -/
theorem transportSign_change_right (h1 : IsLinearMap ℝ fun u : U0 => D 1 u)
    (hf : f₁.IsFraming (D 1) U0 T0 Q0) (hg : g.IsFraming (D 1) U0 T0 Q0)
    (h : TransportSign D (U0 : Set U) T0 Q0 f₀ f₁ s) :
    TransportSign D (U0 : Set U) T0 Q0 f₀ g (s * relSign (D 1) (U0 : Set U) T0 Q0 f₁ g) := by
  obtain ⟨hl, N, r, b, h00, h11, hm, hfr, hc, rfl⟩ := h
  refine ⟨hl, N, r, b, h00, h11, hm, hfr, hc, ?_⟩
  have hb : (b (Fin.last N)).IsFraming (D 1) U0 T0 Q0 := hfr _ 1
    ⟨h11 ▸ hm.monotone (Fin.le_last _), le_of_eq (by rw [Fin.succ_last, h11])⟩
  rw [← relSign_trans h1 hb hf hg]
  ring

end FloerAnalysis.Orientation

end
