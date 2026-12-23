import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StrutPart
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.VertexPart

/-!
# The terms with two trivalent vertices of the inverse symmetrisation

Merging two legs adds a vertex, so on a diagram with at least two vertices the terms with exactly
two vertices of the inverse symmetrisation are read off without reordering.

## Main definitions

* `LMOExamples.openTwo X`: inverse symmetrisation followed by the projection on two vertices.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open Jacobi

variable {X : Type}

/-- Having exactly two trivalent vertices is stable. -/
theorem twoVertices_stable : DiagramSpace.Condition.Stable
    (fun (V L : Type) (_ : Jacobi.Diagram V L) (_ : L → X) => Nat.card V = 2) :=
  ⟨fun _ _ _ _ f _ _ _ => by simp only [Nat.card_congr f], fun _ _ _ _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

/-- The projection on the diagrams with exactly two trivalent vertices. -/
def keepTwo (X : Type) : DiagramSpace ℚ X →ₗ[ℚ] DiagramSpace ℚ X :=
  DiagramSpace.keep ℚ twoVertices_stable

theorem keepTwo_of {V L : Type} [Fintype V] [Fintype L] (G : Jacobi.Diagram V L) (col : L → X) :
    keepTwo X (DiagramSpace.of ℚ G col) =
      if Fintype.card V = 2 then DiagramSpace.of ℚ G col else 0 := by
  rw [keepTwo, DiagramSpace.keep_of]
  simp only [Nat.card_eq_fintype_card]

variable [Fintype X] [DecidableEq X]

/-- The inverse of the symmetrisation, followed by the projection on two vertices. -/
def openTwo (X : Type) [Fintype X] [DecidableEq X] :
    TangleSpace ℚ (skeletonKinds fun _ : X => false) →ₗ[ℚ] DiagramSpace ℚ X :=
  ((keepTwo X).comp (ofOpenSpace X)).comp intervalEquiv.symm.toLinearMap

/-- **On a diagram with at least two vertices the legs are forgotten their order.** -/
theorem openTwo_of (D : TangleDiagram X) (h : 2 ≤ Fintype.card D.V) :
    openTwo X (TangleSpace.of ℚ _ D) =
      if Fintype.card D.V = 2 then DiagramSpace.of ℚ D.graph D.site else 0 :=
  keep_vertexCount_intervalEquiv_symm_of 2 D h

/-- A diagram with two vertices after any series: only the struts of the latter are left. -/
theorem openTwo_stack (D : TangleDiagram X) (hD : Fintype.card D.V = 2)
    (h : ∀ x : X, skeletonKinds (fun _ : X => false) x = SiteKind.interval ∨
      skeletonKinds (fun _ : X => false) x = SiteKind.asterisk)
    (x : TangleSpace ℚ (skeletonKinds fun _ : X => false)) :
    openTwo X (TangleSpace.stack ℚ _ h x (TangleSpace.of ℚ _ D)) =
      strutPart _ x * DiagramSpace.of ℚ D.graph D.site := by
  refine LinearMap.congr_fun
    (f := (openTwo X).comp ((TangleSpace.stack ℚ _ h).flip (TangleSpace.of ℚ _ D)))
    (g := (LinearMap.mulRight ℚ (DiagramSpace.of ℚ D.graph D.site)).comp (strutPart _))
    (TangleSpace.hom_ext fun E => ?_) x
  rw [LinearMap.comp_apply, LinearMap.flip_apply, TangleSpace.stack_of_of, LinearMap.comp_apply,
    LinearMap.mulRight_apply, strutPart_of]
  have hc : Fintype.card (E.stack D).V = Fintype.card E.V + 2 := by
    rw [← hD]
    exact (Fintype.card_congr (Equiv.refl (E.V ⊕ D.V))).trans Fintype.card_sum
  rw [openTwo_of _ (by omega)]
  by_cases hE : IsEmpty E.V
  · rw [if_pos (by rw [hc, Fintype.card_eq_zero]), strutValue_of_isEmpty _ hE,
      DiagramSpace.of_mul_of]
    refine congrArg (DiagramSpace.of ℚ (E.graph.sum D.graph)) (funext fun l => ?_)
    rcases l with l | l
    · exact (E.stack D).site_eq_of_mem
        (List.mem_append.mpr (Or.inl (List.mem_map_of_mem (E.mem_legs_site l))))
    · exact (E.stack D).site_eq_of_mem
        (List.mem_append.mpr (Or.inr (List.mem_map_of_mem (D.mem_legs_site l))))
  · rw [not_isEmpty_iff] at hE
    obtain ⟨v⟩ := hE
    rw [if_neg (by have := Fintype.card_pos_iff.2 ⟨v⟩; omega), strutValue_of_vertex E v, zero_mul]

end FiniteTypeFoundations.LMOExamples

end
