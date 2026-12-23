import Canon.Jacobi.BoundaryConnectedProjection
import Canon.Jacobi.Sum
import Canon.Lemmas.Jacobi.SupportDiagrams
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.Wheeling.GlueStack
import Canon.Lemmas.Jacobi.VacuumConnSum

/-!
# Tests for the boundary-connected projection

The boundary-connected projection `π^bc` of the space `A(X)` of Jacobi diagrams with support `X`
fixes the class of a diagram without vacuum components and kills the class of a diagram with a
vacuum component. The tests check this on diagrams: the empty diagram and a chord are kept; the
theta graph, which does not meet the support, is killed although its class is not zero; a chord
together with a theta graph is killed. They also check that `π^bc` is a projection onto the
boundary-connected part `A_bc(X)`, that `A_bc(X)` is not the whole space, that the Jacobi
diagrams in which every component has a univalent vertex, `Jacobi.TangleSpace`, are fixed, and
that `π^bc` is multiplicative for the connected sum, which is the product of the diagrams on a
circle.
-/

noncomputable section

namespace Jacobi

namespace BoundaryConnectedProjectionSanity

open SupportSpace ListedDiagram Diagram

variable (k : Type*) [CommRing k] {X : Type} (closed : X → Bool)

/-! ### Values on diagrams -/

/-- Property. The class of a diagram with no vacuum component is fixed. -/
theorem boundaryConnectedProjection_of_of_isBoundaryConnected {D : ListedDiagram X}
    (hD : D.IsBoundaryConnected) :
    (boundaryConnectedProjection k closed (of k closed D) : SupportSpace k closed)
      = of k closed D := by
  classical
  rw [boundaryConnectedProjection_of, if_pos hD]

/-- Property. The class of a diagram with a vacuum component is sent to zero: a trivalent vertex
`v` that no chain of edges joins to a univalent vertex lies in a component that does not meet
the support. -/
theorem boundaryConnectedProjection_of_of_vacuum {D : ListedDiagram X} (v : D.V)
    (hv : ∀ l : D.L, ¬ D.graph.Linked (Sum.inl v) (Sum.inr l)) :
    boundaryConnectedProjection k closed (of k closed D) = 0 := by
  classical
  refine Subtype.ext ?_
  rw [boundaryConnectedProjection_of, if_neg fun h => ?_]
  · rfl
  · obtain ⟨l, hl⟩ := h v
    exact hv l hl

/-- Example. The empty diagram is kept, and its class is not zero: the unit of the algebra of
diagrams on a circle is not killed. -/
theorem boundaryConnectedProjection_of_empty :
    (boundaryConnectedProjection ℚ closed (of ℚ closed (ListedDiagram.empty X))
        : SupportSpace ℚ closed) = of ℚ closed (ListedDiagram.empty X) ∧
      of ℚ closed (ListedDiagram.empty X) ≠ 0 :=
  ⟨boundaryConnectedProjection_of_of_isBoundaryConnected ℚ closed fun v => Empty.elim v,
    of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))⟩

/-- Example. A chord with both ends on one component is kept, and its class is not zero. -/
theorem boundaryConnectedProjection_of_chordOn (closed : Bool → Bool) (b : Bool) :
    (boundaryConnectedProjection ℚ closed (of ℚ closed (chordOn b)) : SupportSpace ℚ closed)
        = of ℚ closed (chordOn b) ∧
      of ℚ closed (chordOn b) ≠ 0 :=
  ⟨boundaryConnectedProjection_of_of_isBoundaryConnected ℚ closed fun v => Empty.elim v,
    of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))⟩

/-- Property. A diagram without univalent vertices whose dashed graph is not empty is all
vacuum, and is killed. -/
theorem boundaryConnectedProjection_of_ofClosed {n : ℕ} (G : Diagram (Fin n) Empty)
    (hn : n ≠ 0) :
    boundaryConnectedProjection k closed (of k closed (ofClosed X G)) = 0 :=
  boundaryConnectedProjection_of_of_vacuum k closed (D := ofClosed X G)
    (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) fun l => Empty.elim l

/-- Example. The theta graph beside the support is killed, although its class is not zero: the
projection is not injective. -/
theorem boundaryConnectedProjection_of_ofClosed_theta :
    boundaryConnectedProjection ℚ closed (of ℚ closed (ofClosed X theta)) = 0 ∧
      of ℚ closed (ofClosed X theta) ≠ 0 := by
  refine ⟨boundaryConnectedProjection_of_ofClosed ℚ closed theta (by decide), fun h => ?_⟩
  have h1 := congrArg (toClosed (closed := closed)) h
  rw [toClosed_of_ofClosed, map_zero] at h1
  exact cls_theta_ne_zero ℚ h1

/-- A chord on a circle together with a theta graph: the theta graph is a vacuum component. -/
def chordTheta : ListedDiagram Unit :=
  .mk (V := Fin 2 ⊕ Empty) (L := Empty ⊕ Fin 2) (graph := theta.sum SmallDiagram.strut.graph)
    (legs := fun _ => [Sum.inr 0, Sum.inr 1]) (legs_nodup := fun _ => by decide)
    (legs_disjoint := fun x y h => absurd (Subsingleton.elim x y) h)
    (legs_cover := fun l => ⟨(), by
      rcases l with l | l
      · exact l.elim
      · fin_cases l <;> simp⟩)

/-- Example. A diagram with a component on the support and a vacuum component is killed: one
vacuum component is enough. -/
theorem boundaryConnectedProjection_of_chordTheta (closed : Unit → Bool) :
    boundaryConnectedProjection k closed (of k closed chordTheta) = 0 := by
  refine boundaryConnectedProjection_of_of_vacuum k closed (D := chordTheta) (Sum.inl 0)
    fun l hl => ?_
  obtain ⟨b', hb', -⟩ := Linked.of_sum_inl
    (G := theta) (K := SmallDiagram.strut.graph) (a := Sum.inl 0) hl
  rcases l with l | l
  · exact l.elim
  · rcases b' with v | e
    · simp at hb'
    · exact e.elim

/-! ### The projection onto the boundary-connected part -/

/-- Property. The projection fixes the boundary-connected part. -/
theorem boundaryConnectedProjection_apply_coe (a : boundaryConnected k closed) :
    boundaryConnectedProjection k closed (a : SupportSpace k closed) = a := by
  obtain ⟨a, ha⟩ := a
  refine Subtype.ext ?_
  change (boundaryConnectedProjection k closed a : SupportSpace k closed) = a
  refine Submodule.span_induction
    (p := fun a _ => (boundaryConnectedProjection k closed a : SupportSpace k closed) = a)
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D, hD, rfl⟩
    exact boundaryConnectedProjection_of_of_isBoundaryConnected k closed hD
  · rw [map_zero]
    rfl
  · intro a b _ _ ha hb
    rw [map_add, Submodule.coe_add, ha, hb]
  · intro r a _ ha
    rw [map_smul, Submodule.coe_smul, ha]

/-- Property. The projection maps onto the boundary-connected part. -/
theorem boundaryConnectedProjection_surjective :
    Function.Surjective (boundaryConnectedProjection k closed) := fun a =>
  ⟨a, boundaryConnectedProjection_apply_coe k closed a⟩

/-- Property. Applying the projection twice is the same as applying it once. -/
theorem boundaryConnectedProjection_idem (a : SupportSpace k closed) :
    boundaryConnectedProjection k closed
        (boundaryConnectedProjection k closed a : SupportSpace k closed)
      = boundaryConnectedProjection k closed a :=
  boundaryConnectedProjection_apply_coe k closed _

/-- Property. The boundary-connected part is not the whole space: the class of the theta graph
beside the support is not a combination of boundary-connected diagrams. -/
theorem of_ofClosed_theta_notMem_boundaryConnected :
    of ℚ closed (ofClosed X theta) ∉ boundaryConnected ℚ closed := by
  intro h
  have h1 := congrArg Subtype.val
    (boundaryConnectedProjection_apply_coe ℚ closed ⟨_, h⟩)
  rw [(boundaryConnectedProjection_of_ofClosed_theta closed).1] at h1
  exact (boundaryConnectedProjection_of_ofClosed_theta closed).2 h1.symm

/-! ### Diagrams in which every component has a univalent vertex -/

/-- Property. The Jacobi diagrams of `Jacobi.TangleSpace`, in which every component has a leg,
have no vacuum component: their classes in `A(X)` are fixed by the projection, so the image of
that space lies in the boundary-connected part. -/
theorem boundaryConnectedProjection_ofTangle (x : TangleSpace k (skeletonKinds closed)) :
    (boundaryConnectedProjection k closed (ofTangle (closed := closed) x)
        : SupportSpace k closed) = ofTangle (closed := closed) x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]; rfl
  | hof D =>
    rw [ofTangle_of]
    exact boundaryConnectedProjection_of_of_isBoundaryConnected k closed
      (D := D.toSupport) D.linked_leg
  | hadd x y hx hy => rw [map_add, map_add, Submodule.coe_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, Submodule.coe_smul, hx]

/-! ### Multiplicativity -/

section product

variable [Invertible (2 : k)] {X' : Type} [DecidableEq X'] (closed' : X' → Bool) (c : X) (c' : X')

/-- Property. The projection is multiplicative for the connected sum of diagrams along a circle
`c` of a first support and a component `c'` of a second one,
`Jacobi.SupportSpace.connSumAlong`: the dashed graph of a connected sum consists of the two
dashed graphs, so it has a vacuum component exactly when one of the two diagrams has one. -/
theorem boundaryConnectedProjection_connSumAlong (a : SupportSpace k (fun _ : X => true))
    (b : SupportSpace k closed') :
    (boundaryConnectedProjection k _ (connSumAlong k closed' c c' a b) : SupportSpace k _) =
      connSumAlong k closed' c c' (boundaryConnectedProjection k _ a : SupportSpace k _)
        (boundaryConnectedProjection k closed' b : SupportSpace k closed') :=
  dropVacuum_connSumAlong k closed' c c' a b

/-- Property. On the space `A` of the diagrams on one circle the projection is multiplicative
for the product of `A`, the connected sum of two diagrams on a circle. -/
theorem boundaryConnectedProjection_connSumAlong_circle
    (a b : SupportSpace k (fun _ : Unit => true)) :
    (boundaryConnectedProjection k _ (connSumAlong k (fun _ : Unit => true) () () a b)
        : SupportSpace k _) =
      connSumAlong k (fun _ : Unit => true) () ()
        (boundaryConnectedProjection k _ a : SupportSpace k _)
        (boundaryConnectedProjection k _ b : SupportSpace k _) :=
  dropVacuum_connSumAlong k _ () () a b

end product

end BoundaryConnectedProjectionSanity

end Jacobi

end
