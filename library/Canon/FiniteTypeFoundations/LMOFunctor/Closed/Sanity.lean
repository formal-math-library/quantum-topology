/-
Tests for series of trivalent graphs read as series of coloured diagrams.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Closed
import Canon.FiniteTypeFoundations.JacobiCategory.ColouredDiagram.Sanity
import Canon.FiniteTypeFoundations.JacobiCategory.DisjointUnion.Sanity
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueExpStrut
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Tests for the map `A(∅) → A(C)`

* The empty graph goes to the empty diagram and a graph to itself, without legs, in its degree.
* The map is multiplicative and commutes with every change of colours.
* Without colours it is bijective; with a colour the strut is not a value of it.
* The theta graph does not go to zero; it acts on a strut by disjoint union, keeping both factors.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace ClosedSanity

open Jacobi DiagramSpace

variable {C C' : Type}

/-- The disjoint union goes to the disjoint union. -/
theorem ofSpace_mul (x y : Space ℚ Empty) :
    ofSpace ℚ (Empty.elim : Empty → C) (x * y) =
      ofSpace ℚ Empty.elim x * ofSpace ℚ Empty.elim y := by
  rw [Space.mul_def, Space.mulHom, LinearMap.compr₂_apply, ofSpace_relabelLegs, ← ofSpace_union]
  exact congrArg (fun c => ofSpace ℚ c _) (funext fun l => by rcases l with l | l <;> exact l.elim)

/-- The empty graph goes to the empty diagram. -/
theorem ofSpace_one : ofSpace ℚ (Empty.elim : Empty → C) 1 = 1 := by
  rw [Space.one_def, ofSpace_cls, DiagramSpace.one_def]
  exact (of_map (Diagram.nil (Fin 0) Empty) (Equiv.refl (Fin 0))
    (Equiv.equivOfIsEmpty Empty (Fin 0)) Empty.elim Fin.elim0 fun l => l.elim).symm.trans
    (congrArg (fun D => of ℚ D _) (Jacobi.Diagram.ext fun a => by
      rcases a with ⟨v, -⟩ | l
      · exact Fin.elim0 v
      · exact Fin.elim0 l))

/-- The empty series goes to the empty series. -/
theorem ofClosed_one : JacobiSeries.ofClosed C 1 = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.ofClosed, GradedCompletion.component_mapL, GradedCompletion.component_one,
    GradedCompletion.component_one]
  split_ifs
  · exact ofSpace_one
  · exact map_zero _

/-- **A graph of degree `d` goes to the diagram without legs in degree `d`.** -/
theorem component_ofClosed_graph {n d : ℕ} (G : Diagram (Fin n) Empty)
    (h : Space.of ℚ n G ∈ Space.degreePart ℚ d) :
    GradedCompletion.component _ d (JacobiSeries.ofClosed C
      (GradedCompletion.ofHomogeneous (Space.degreePart ℚ) d ⟨Space.of ℚ n G, h⟩)) =
        of ℚ G (Empty.elim : Empty → C) := by
  rw [JacobiSeries.ofClosed, GradedCompletion.component_mapL,
    GradedCompletion.component_ofHomogeneous_self]
  exact DiagramSpace.ofSpace_of _ n G

/-- **The disjoint union of series goes to the disjoint union.** -/
theorem ofClosed_mul (y y' : Space.Completed ℚ) :
    JacobiSeries.ofClosed C (y * y') =
      JacobiSeries.ofClosed C y * JacobiSeries.ofClosed C y' := by
  refine GradedCompletion.ext fun d => ?_
  simp only [JacobiSeries.ofClosed, GradedCompletion.component_mapL,
    GradedCompletion.component_mul, map_sum, ofSpace_mul]

/-- A change of colours does nothing to it. -/
theorem recolour_ofClosed (u : C → C') (y : Space.Completed ℚ) :
    JacobiSeries.recolour ℚ u (JacobiSeries.ofClosed C y) = JacobiSeries.ofClosed C' y := by
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.ofClosed,
    GradedCompletion.component_mapL, JacobiSeries.ofClosed, GradedCompletion.component_mapL]
  induction GradedCompletion.component (Space.degreePart ℚ) d y using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof n G =>
    rw [DiagramSpace.ofSpace_of, DiagramSpace.ofSpace_of, recolour_of]
    exact congrArg _ (funext fun l => l.elim)

/-- Without colours it is one to one. -/
theorem ofClosed_empty_injective : Function.Injective (JacobiSeries.ofClosed Empty) := fun y y' h =>
  GradedCompletion.ext fun d => by
    have e := congrArg (GradedCompletion.component _ d) h
    rw [JacobiSeries.ofClosed, GradedCompletion.component_mapL, GradedCompletion.component_mapL] at e
    exact JacobiCategoryDisjointUnionSanity.ofSpace_empty_bijective.1 e

/-- A series without legs has the same value for all vectors at the colours. -/
theorem crossEval_component_ofClosed (v w : C → Fin 3 → ℚ) (y : Space.Completed ℚ) (d : ℕ) :
    crossEval ℚ v (GradedCompletion.component _ d (JacobiSeries.ofClosed C y)) =
      crossEval ℚ w (GradedCompletion.component _ d (JacobiSeries.ofClosed C y)) := by
  rw [JacobiSeries.ofClosed, GradedCompletion.component_mapL]
  induction GradedCompletion.component (Space.degreePart ℚ) d y using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof n G => rw [DiagramSpace.ofSpace_of, crossEval_of, crossEval_of]; simp

/-- **The strut is not a value of the map.** -/
theorem strut_notMem_range :
    GradedCompletion.ofHomogeneous _ 1 ⟨strut ℚ () (), strut_mem_degreePart _ _⟩ ∉
      Set.range (JacobiSeries.ofClosed Unit) := by
  rintro ⟨y, hy⟩
  have h := crossEval_component_ofClosed (C := Unit) (fun _ => ![1, 0, 0]) 0 y 1
  rw [hy, GradedCompletion.component_ofHomogeneous_self, crossEval_strut, crossEval_strut] at h
  simp [Fin.sum_univ_three] at h

/-- The theta graph has degree `1`. -/
theorem theta_mem_degreePart : Diagram.theta.cls ℚ ∈ Space.degreePart ℚ 1 := by
  have h := Space.cls_mem_trivalentPart ℚ Diagram.theta
  simpa [Space.degreePart] using h

/-- **The theta graph, of degree one, is the theta graph in degree one and nothing in the other
degrees, and it is not zero.** -/
theorem ofClosed_theta :
    let x : JacobiSeries ℚ C := JacobiSeries.ofClosed C
      (GradedCompletion.ofHomogeneous (Space.degreePart ℚ) 1
        ⟨Diagram.theta.cls ℚ, theta_mem_degreePart⟩)
    GradedCompletion.component _ 1 x = of ℚ Diagram.theta (Empty.elim : Empty → C) ∧
      (∀ d ≠ 1, GradedCompletion.component _ d x = 0) ∧ x ≠ 0 := by
  intro x
  have h1 : GradedCompletion.component _ 1 x = of ℚ Diagram.theta (Empty.elim : Empty → C) := by
    simp only [x]
    rw [JacobiSeries.ofClosed, GradedCompletion.component_mapL,
      GradedCompletion.component_ofHomogeneous_self, ofSpace_cls]
  refine ⟨h1, fun d hd => ?_, fun e => ?_⟩
  · simp only [x]
    rw [JacobiSeries.ofClosed, GradedCompletion.component_mapL,
      GradedCompletion.component_ofHomogeneous, if_neg hd, map_zero]
  · rw [e, map_zero] at h1
    exact JacobiCategoryColouredDiagramSanity.theta_ne_zero h1.symm

/-- The theta graph keeps its value in the weight system: `-6` for every choice of vectors. -/
theorem crossEval_ofClosed_theta (v : C → Fin 3 → ℚ) :
    crossEval ℚ v (GradedCompletion.component _ 1 (JacobiSeries.ofClosed C
      (GradedCompletion.ofHomogeneous (Space.degreePart ℚ) 1
        ⟨Diagram.theta.cls ℚ, theta_mem_degreePart⟩))) = -6 := by
  rw [(ofClosed_theta (C := C)).1, crossEval_theta]

/-- **The action by disjoint union**: the theta graph acting on a strut gives their union in
degree two, where the weight is the product of the two weights. -/
theorem action_theta_strut (v : C → Fin 3 → ℚ) (a b : C) :
    crossEval ℚ v (GradedCompletion.component _ 2 (JacobiSeries.ofClosed C
        (GradedCompletion.ofHomogeneous (Space.degreePart ℚ) 1
          ⟨Diagram.theta.cls ℚ, theta_mem_degreePart⟩) *
      GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ C) 1
        ⟨strut ℚ a b, strut_mem_degreePart _ _⟩)) = -6 * ∑ i, v a i * v b i := by
  have h := (ofClosed_theta (C := C)).2.1
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.sub_zero,
    GradedCompletion.component_ofHomogeneous]
  rw [h 0 (by decide), h 2 (by decide)]
  simp only [zero_mul, add_zero, zero_add, crossEval_mul, crossEval_strut, if_pos]
  rw [crossEval_ofClosed_theta]

end ClosedSanity

end FiniteTypeFoundations

end
