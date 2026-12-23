/-
Diagrams transverse to a pants decomposition in the state space of a handlebody: proof.
-/
import Canon.Export.TQFT.PantsRegionLine.Statements
import Canon.Bridge.Proofs.Export.TQFT.CrossingSpans

/-!
# Diagrams transverse to a pants decomposition: proof

* `Export.exists_vector_span_of_one_lt_proved`; the second statement is proved in
  `Canon.Export.TQFT.PantsRegionLine.Proofs.Inadmissible`.
-/

open scoped Manifold ContDiff
open WRT

noncomputable section

namespace Export

/-- Diagrams with given crossing numbers and signs span one line modulo fewer crossings.

Route: `Canon.SimpleDiagram.IsPantsDecomposition.exists_vector_span_of_one_lt`, carried to an
arbitrary splitting through the collar of the standard handlebody
(`Export.exists_line_curveClass`).  Departures: the curves are flat links read by their shadows;
if no system of curves has the signs, the vector is zero. -/
theorem exists_vector_span_of_one_lt_proved {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
    {g : ℕ} (S : Surface.ClosedOriented F g) (s : HeegaardSplitting S.orientation g)
    {K : Type*} [Field K] (A : Kˣ) (hA : (A : K) ^ 2 + (↑A⁻¹ : K) ^ 2 ≠ 0)
    {k : ℕ} (hk : 1 < k) (P : Knot.Link (𝓡 2) F k)
    (hP : Surface.IsPantsDecomposition (Set.range fun e => Set.range (P e)))
    (D : Fin k → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hD : ∀ e, Manifold3.IsProperDisc
      (X := ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
      (Subtype.val ⁻¹' D e))
    (hDH : ∀ e, D e ⊆ (s.upper : Set _)ᶜ)
    (hDP : ∀ e, D e ∩ ((s.lower : Set _) ∪ s.upper)ᶜ =
      (fun x => s.bicollar (x, 0)) '' Set.range (P e))
    (m : Fin k → ℕ) (σ : C(s.lower, Circle) → ℤˣ) :
    ∃ w : BHMVSpace s K A, ∀ (n : ℕ) (C : Knot.Link (𝓡 2) F n),
      (∀ i e a b, C i a = P e b → LinearIndependent ℝ
        ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
          mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) b (1 : ℝ)]) →
      collarSign s C = σ → (fun e => (C.carrier ∩ Set.range (P e)).ncard) = m →
      skeinOperator s K A (Skein.curveClass S.orientation K A C.carrier)
          (BHMVSpace.ofLink s K A ∅) ∈
        Submodule.span K {w} ⊔ Submodule.span K {v : BHMVSpace s K A |
          ∃ (n' : ℕ) (C' : Knot.Link (𝓡 2) F n'),
            (∀ i e a b, C' i a = P e b → LinearIndependent ℝ
              ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C' i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
                mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) b (1 : ℝ)]) ∧
            collarSign s C' = σ ∧ (fun e => (C'.carrier ∩ Set.range (P e)).ncard) < m ∧
            skeinOperator s K A (Skein.curveClass S.orientation K A C'.carrier)
              (BHMVSpace.ofLink s K A ∅) = v} := by
  have := S.isOfType.compactSpace
  have := S.isOfType.connectedSpace
  exact exists_line_curveClass P S s hk hP D hD hDH hDP hA m σ

end Export

end
