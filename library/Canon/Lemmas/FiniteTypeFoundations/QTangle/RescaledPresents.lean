import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# Diagrams of rescaled tangles

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Presents.of_isRescaling`: a diagram presents the tangles
  obtained by rescaling the box.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set TangleB

variable {a c : ℕ}

/-- Rescaling keeps a numbered change of parametrisation. -/
theorem IsNumberedReparam.rescale {T T' : FramedTangleB a c} (h : IsNumberedReparam T T')
    {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    IsNumberedReparam (T.rescale f g hf hg hf0 hg0) (T'.rescale f g hf hg hf0 hg0) := by
  obtain ⟨φ, ψ, h, hA, hC⟩ := h
  refine ⟨φ, ψ, IsReparamVia.of_forall (congrArg f h.width_eq) (congrArg g h.height_eq)
    (fun i => ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => ?_⟩)
    (fun j => ⟨h.circle_diffeo j, h.circle_add_one j, fun t => ?_⟩), fun i t ht => ?_,
    fun j t => ?_⟩
  · show (f (T'.arc i t).1, (T'.arc i t).2.1, g (T'.arc i t).2.2) = _
    rw [show T'.arc i t = _ from h.arc_eq i ht]
    rfl
  · show (f (T'.circle j t).1, (T'.circle j t).2.1, g (T'.circle j t).2.2) = _
    rw [show T'.circle j t = _ from h.circle_eq j t]
    rfl
  · show (deriv f (T'.arc i t).1 * (T'.arcFrame i t).1, (T'.arcFrame i t).2.1,
      deriv g (T'.arc i t).2.2 * (T'.arcFrame i t).2.2) = _
    rw [show T'.arc i t = _ from h.arc_eq i ht, hA i t ht]
    rfl
  · show (deriv f (T'.circle j t).1 * (T'.circleFrame j t).1, (T'.circleFrame j t).2.1,
      deriv g (T'.circle j t).2.2 * (T'.circleFrame j t).2.2) = _
    rw [show T'.circle j t = _ from h.circle_eq j t, hC j t]
    rfl

/-- **A diagram presents the rescaled tangle.** -/
theorem QTangleDecomposition.Presents.of_isRescaling {X : Type} {D : QTangleDecomposition X}
    {e : X ≃ Fin a ⊕ Fin c} {L L' : FramedTangleB a c} (hD : D.Presents e L)
    (h : L.IsRescaling L') : D.Presents e L' := by
  obtain ⟨f, g, hf, hg, hf0, hg0, rfl⟩ := h.exists_eq_rescale
  obtain ⟨T, T₁, hb, hd, hR, F, hF, h0, h1⟩ := hD
  exact ⟨T, _, hb, hd, hR.trans (T₁.isRescaling_rescale hf hg hf0 hg0),
    fun s => (F s).rescale f g hf hg hf0 hg0, hF.rescale hf hg hf0 hg0,
    h0.rescale hf hg hf0 hg0, h1.rescale hf hg hf0 hg0⟩

end FiniteTypeFoundations

end
