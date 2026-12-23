/-
The rule on graphs from the values of their cuts.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.SurgeryMap
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CutValues
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FormTrees

/-!
# The rule on graphs from the values of their cuts

Where the value of a cut of a graph does not depend on the cut, values of cuts respect renaming,
AS and IHX. If they span the classes of a degree and have their graphs as lowest terms, they form
a rule on graphs.

## Main results

* `CylinderLie.exists_isGraphRule_of_cutValues`: the rule on graphs.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open Jacobi Jacobi.Diagram ChordDiagram CutTree

variable {g : ℕ} {Z : Cylinder g → SymplecticJacobi.Series (RationalHomology g)}
  {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
  {T : CongruenceFiltration (Cylinder g)}

/-- **The rule on graphs**, from values of cuts that are unique, span the classes of the degree
and have the graphs as lowest terms (for forms: `cutValue_spec`). -/
theorem exists_isGraphRule_of_cutValues (k : ℕ+)
    (φ : (Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2)) →
      DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ[ℚ] RationalAssociatedGraded T)
    (huniq : ∀ (L : Type) [Fintype L] (G : Diagram (Fin k) L) (col : L → Fin g ⊕ Fin g) y y',
      IsCutValue φ LeafSite.colour (fun a => .pair a true) G col y →
      IsCutValue φ LeafSite.colour (fun a => .pair a true) G col y' → y = y')
    (hspans : ∀ x hx, rationalPieceClass T k x hx ∈ Submodule.span ℚ {y | ∃ (m : ℕ)
      (G : Diagram (Fin k) (Fin m)) (col : Fin m → Fin g ⊕ Fin g),
      G.Connected ∧ DiagramSpace.IsSubstantial Set.univ G col ∧
      IsCutValue φ LeafSite.colour (fun a => .pair a true) G col y})
    (hvalue : ∀ (L : Type) [Fintype L] (G : Diagram (Fin k) L) (col : L → Fin g ⊕ Fin g) y,
      G.Connected → DiagramSpace.IsSubstantial Set.univ G col →
      IsCutValue φ LeafSite.colour (fun a => .pair a true) G col y →
      y ∈ Submodule.span ℚ {u | ∃ x hx, u = rationalPieceClass T k x hx} ∧
        ∀ (e : RationalAssociatedGraded T →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g)),
          (∀ x hx, e (rationalPieceClass T k x hx) = (Z x).component k) →
          ∀ (r : ℕ) (hr : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ _ r),
            e y = (SymplecticJacobi.Series.chiInverseSPhi ω rationalMeridian rationalParallel
              (GradedCompletion.ofHomogeneous _ r ⟨_, hr⟩)).component k) :
    ∃ β : ∀ (L : Type) [Fintype L], Diagram (Fin k) L → (L → Fin g ⊕ Fin g) →
        RationalAssociatedGraded T,
      IsGraphRule Z ω T k β := by
  obtain ⟨β, hβ, hren, hanti, hihx⟩ :=
    exists_rule φ LeafSite.colour (fun a => .pair a true) rfl huniq
  refine ⟨β, ⟨fun L L' _ _ e u G col hG _ => hren L L' e u G col hG,
    fun L _ _ G col v i j hij hG _ => hanti L G col v i j hij hG,
    fun L _ _ G col v w hvw hp hG _ => hihx L G col v w hvw hp hG,
    fun x hx => Submodule.span_mono ?_ (hspans x hx),
    fun L _ G col hG hs => (hvalue L G col _ hG hs (hβ L G col hG)).1,
    fun L _ G col hG hs => (hvalue L G col _ hG hs (hβ L G col hG)).2⟩⟩
  rintro y ⟨m, G, col, hG, hs, hy⟩
  exact ⟨m, G, col, hG, hs, huniq (Fin m) G col _ _ hy (hβ (Fin m) G col hG)⟩

end FiniteTypeFoundations.CylinderLie
