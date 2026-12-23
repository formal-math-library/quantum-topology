/-
The surgery sum of a closed manifold at an open book.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookPlans
import Canon.Lemmas.RibbonGraph.Stacking
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.Value

/-!
# The surgery sum of an open book

The invariant of a figure at the seam of an open book, for the figure with no points: the closed
value of the manifold is the surgery sum of the traces of the braid on slots.

## Main definitions

* `FurtherProofs.Orbifold.closedSum`: the surgery sum of the traces of a braid on slots.

## Main results

* `FurtherProofs.Orbifold.exists_isGraphInvariant_closedSum`: the closed value of an open book.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook FieldTheoryResults.Orbifold
open ReshetikhinTuraev (Component IsGraphInvariant surgeryFactor)
open ReshetikhinTuraev.braidClosureValue (signature)

universe w' v' v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- **The surgery sum of a braid**: the sum over simple objects at the components of their
dimensions and the trace of the braid on the slots with their duals. -/
def closedSum [RightRigidCategory C] [Fintype (TensorCat.SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) {n m : ℕ}
    (w : List (Fin (n - 1) × Bool)) (ec : Fin m ≃ Component w) : k :=
  ∑ x : Fin m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (x j).out) *
    endScalar k (ribbonTrace θ
      (eqToHom (congrArg slotsObj (slotColours_symm ec fun j => (x j).out)).symm ≫
        slotBraid w (slotColours ec fun j => (x j).out)))

variable {Y : Type v'} [TopologicalSpace Y] {y : Y} {G : Type w'} [Group G]
  {γ : FundamentalGroup.Concat Y y ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, Y)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}

/-- **The closed value of an open book** is its surgery factor times the surgery sum. -/
theorem exists_isGraphInvariant_closedSum [IsAlgClosed k] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} (hθ : IsModular k θ)
    (hr : r ^ 2 = premodularDim k θ) [Fintype (TensorCat.SimpleClass C)]
    (P : Presentation γ w t d V.orientation g) (T : InManifold C V.orientation)
    (hT : T.figure = (∅, ∅)) :
    ∃ ec : Fin P.m ≃ Component w,
      (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) ∧
      IsGraphInvariant k θ r T 0 (surgeryFactor k θ r (signature w) P.m * closedSum θ w ec) := by
  obtain ⟨s, -, -, hchoice⟩ := Cell.exists_bookChoices w
  obtain ⟨Ch⟩ := hchoice 1 one_pos
  obtain ⟨ec, E, t₂, hec, -, hval⟩ :=
    exists_isGraphInvariant_slotClosure (θ := θ) hθ hr P Ch (Z := ∅) isCompact_empty
      (empty_subset _)
  have hvoid : ∀ (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), Figure.map f ((∅, ∅) : Figure C) = ⊥ := fun f =>
    Prod.ext (image_empty _) (eq_empty_of_forall_notMem fun _ ⟨_, hw, _⟩ => hw.elim)
  let A := fun x : Fin P.m → TensorCat.SimpleClass C =>
    slotBoundary (n := n) fun i => (x (ec.symm (Component.mk w i))).out
  refine ⟨ec, hec, ?_⟩
  have h := hval (∅, ∅) (by rintro p (⟨z, hz, -⟩ | ⟨r, hr, -⟩) <;> exact False.elim ‹_›) T
    (by
      refine hT.trans (Prod.ext (image_empty _) ?_).symm
      exact eq_empty_of_forall_notMem fun _ ⟨_, hw, _⟩ => hw.elim)
    (fun x => (A x).cylinderDiagram) fun x => by
      rw [(A x).figure_cylinderDiagram, hvoid]
      exact (bot_sup_eq _).symm
  unfold closedSum
  convert h using 4 with x
  rw [(isCentredEvaluation_presentedVal hθ.1.2).vertical (slotBoundary_isCentred _)
    (A x).isVertical_cylinderDiagram]
  have key : ∀ {a b c d : C} (u : a ⟶ b) (f : b ⟶ c) (i : d ≅ c),
      u ≫ f = u ≫ f ≫ i.inv ≫ 𝟙 d ≫ i.hom := fun u f i => by simp
  exact congrArg (fun f => endScalar k (ribbonTrace θ f)) (key _ _ (slotBoundaryIso _))

end FurtherProofs.Orbifold

end
