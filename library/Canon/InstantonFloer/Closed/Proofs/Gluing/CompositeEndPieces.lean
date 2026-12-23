/-
The two solutions of a composite as pieces for gluing on the fields of the first frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeData
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeExist
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndPathPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.PieceMaps

/-!
# The pieces of a composite

A solution of interpolating data ending where a solution of reversed data begins gives, on every
order of the first frame, two pieces around one point with one rate, and each solves the weak
equation of the maps of its piece, with the gauge fixing row as forcing.

## Main results

* `FarTopology.InstantonClosed.exists_compositeEndPieces`: the two pieces.
* `FarTopology.InstantonClosed.isWeakPath_homotopyPiece`,
  `FarTopology.InstantonClosed.isWeakPath_reversedPiece`: their equations.
-/

open Set UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {α η γ : Form M} {L N : ℝ → Form M} {n : ℕ}
  {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
  {Λ Z : ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}

/-- **The two pieces of a composite**, around the fields of their common end, with one rate. -/
theorem exists_compositeEndPieces (H : Homotopy P π P' π') (K : Homotopy P' π' P π)
    (hL : H.IsFlowLine α η L) (hN : K.IsFlowLine η γ N) (hα : IsConnection α)
    (hη : IsConnection η) (hγ : IsConnection γ) (n : ℕ) :
    ∃ (μ C : ℝ) (d d' : ℝ → Completion (PairFields e)), 0 < μ ∧
      IsDecayingPiece
        (fun s => (trivialScale e).embed n
          (frameFields e (H.frame s) (formField (H.frame s) (L s) (hL.1 s)))) d
        ((trivialScale e).embed n (frameFields e e' (formField e' η hη))) C μ ∧
      IsDecayingPiece
        (fun s => (trivialScale e).embed n
          (frameFields e (K.frame (-s)) (formField (K.frame (-s)) (N (-s)) (hN.1 (-s)))))
        (fun s => -d' (-s))
        ((trivialScale e).embed n (frameFields e e' (formField e' η hη))) C μ := by
  obtain ⟨μ₁, hμ₁, h₁⟩ :=
    exists_isDecayingPiece_moving H ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩ hα hη
  obtain ⟨C₁, d, hp, -⟩ := h₁ n
  obtain ⟨μ₂, hμ₂, h₂⟩ := exists_isDecayingPiece_rests (isSmoothFamily_reversedFrame K)
    K.frame_left K.frame_right (L := N) ⟨hN.1, hN.2.1, isExpSmall_frame e hN.2.1 hη hN.2.2.2.1,
      isExpSmall_frame e hN.2.1 hγ hN.2.2.2.2⟩ hη hγ
  obtain ⟨C₂, d', -, hp'⟩ := h₂ n
  exact ⟨min μ₁ μ₂, max C₁ C₂, d, d', lt_min hμ₁ hμ₂, hp.mono (le_max_left _ _) (min_le_left _ _),
    hp'.mono (le_max_right _ _) (min_le_right _ _)⟩

/-- **The equation of a solution of interpolating data** for the maps of its piece. -/
theorem isWeakPath_homotopyPiece (H : Homotopy P π P' π') (hL : H.IsFlowLine α η L)
    {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (H.frame t) x a b}
    {hG : ∀ t b, IsConnection b → IsConnection (H.baseGradient t b)}
    (hP : IsPieceMaps H.frame H.baseGradient hF hG n Φ Λ Z) :
    IsWeakPath toCompletion (movingOrderHessian e H.frame n) 0
      (fun t => (trivialScale e).embed n
          (formPart (frameHessian e (H.frame t)
              (frameFields e (H.frame t) (formField (H.frame t) (L t) (hL.1 t)))) -
            frameHessian e (H.frame t)
              (frameFields e (H.frame t) (formField (H.frame t) (L t) (hL.1 t)))) -
        -Φ t ((trivialScale e).embed n
          (frameFields e (H.frame t) (formField (H.frame t) (L t) (hL.1 t)))))
      fun t => (trivialScale e).embed n
        (frameFields e (H.frame t) (formField (H.frame t) (L t) (hL.1 t))) :=
  isWeakPath_movingPiece hF hG hL.1 hL.2.1
    (fun t a x => (hL.2.2.1 t a x).trans (by rw [pathField_homotopy])) n hP.value

/-- **The equation of a solution of reversed data**, seen from the first frame, for the maps of its
piece. -/
theorem isWeakPath_reversedPiece (K : Homotopy P' π' P π) (hN : K.IsFlowLine η γ N)
    {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (K.frame t) x a b}
    {hG : ∀ t b, IsConnection b → IsConnection (reversedGradient K t b)}
    (hP : IsPieceMaps K.frame (reversedGradient K) hF hG n Φ Λ Z) :
    IsWeakPath toCompletion (movingOrderHessian e K.frame n) 0
      (fun t => (trivialScale e).embed n
          (formPart (frameHessian e (K.frame t)
              (frameFields e (K.frame t) (formField (K.frame t) (N t) (hN.1 t)))) -
            frameHessian e (K.frame t)
              (frameFields e (K.frame t) (formField (K.frame t) (N t) (hN.1 t)))) -
        -Φ t ((trivialScale e).embed n
          (frameFields e (K.frame t) (formField (K.frame t) (N t) (hN.1 t)))))
      fun t => (trivialScale e).embed n
        (frameFields e (K.frame t) (formField (K.frame t) (N t) (hN.1 t))) :=
  isWeakPath_movingPiece hF hG hN.1 hN.2.1 (deriv_eq_pathField_reversed K hN) n hP.value

end FarTopology.InstantonClosed

end
