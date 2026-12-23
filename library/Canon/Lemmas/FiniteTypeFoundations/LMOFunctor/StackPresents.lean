import Canon.FiniteTypeFoundations.Cobordism.Composition
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClaspDiagram
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StraightPresentation

/-!
# Stacks of presentations present composites

## Main definitions

* `FiniteTypeFoundations.StackPresents`: diagrams of straight presentations of two composable
  Lagrangian cobordisms and a row of clasps between them stack to a presentation of the composite.
-/

noncomputable section

namespace FiniteTypeFoundations

open CompositeKernel Matrix

/-- For Lagrangian cobordisms, a diagram of a presentation of the upper one, a row of clasps and a
diagram of a presentation of the lower one stack to a diagram of a presentation of their composite,
if the two presentations are straight,
whose circles are those of the two links and the arcs closed through the clasps. -/
def StackPresents : Prop :=
  ∀ {g f h k l : ℕ} (M : Cobordism g f) (N : Cobordism h g) (TM : BottomTopTangle g f)
    (TN : BottomTopTangle h g) (SM : FramedTangleB (g + f) k) (SN : FramedTangleB (h + g) l)
    (LkM : Matrix (Fin k) (Fin k) ℤ) (LkN : Matrix (Fin l) (Fin l) ℤ)
    (DM : QTangleDecomposition (ArcIndex g f ⊕ Fin k))
    (DN : QTangleDecomposition (ArcIndex h g ⊕ Fin l))
    (DT : QTangleDecomposition (ArcIndex g g)) (x : NonAssocWord Unit),
    TM.Presents M → IsStraightPresentation SM TM (fun _ => 1) →
    IsCircleLinkingMatrix SM LkM → DM.Presents (presentationComponents g f k) SM →
    TN.Presents N → IsStraightPresentation SN TN (fun _ => 1) →
    IsCircleLinkingMatrix SN LkN → DN.Presents (presentationComponents h g l) SN →
    x.length = g → IsClaspRow DT x → DM.top = bulletWord x → DN.bottom = bulletWord x →
    ∃ (P : Cobordism h f) (TP : BottomTopTangle h f) (n : ℕ) (S : FramedTangleB (h + f) n)
      (Lk : Matrix (Fin n) (Fin n) ℤ) (D : QTangleDecomposition (ArcIndex h f ⊕ Fin n)) (m : ℕ)
      (D₂ : QTangleDecomposition (Fin m))
      (c : ArcIndex h f ⊕ Fin n → List ((ArcIndex h g ⊕ Fin l) ⊕ Fin m))
      (c₂ : Fin m → List (ArcIndex g g ⊕ (ArcIndex g f ⊕ Fin k)))
      (e : Fin n ≃ (Fin 2 × Fin g) ⊕ (Fin k ⊕ Fin l)),
      Quot.mk _ P = CobordismClass.comp (Quot.mk _ N) (Quot.mk _ M) ∧
      (M.IsLagrangian → N.IsLagrangian → TP.toCobordism.IsHomologyCube) ∧ TP.Presents P ∧
      IsSurgeryOn S TP ∧
      IsCircleLinkingMatrix S Lk ∧ D.Presents (presentationComponents h f n) S ∧
      D.IsStack DN D₂ c ∧ D₂.IsStack DT DM c₂ ∧
      ∀ y, composePieces c (keepLeftPieces (ArcIndex h g ⊕ Fin l) c₂)
        (Sum.map id e.symm y) = pieces y

end FiniteTypeFoundations

end
