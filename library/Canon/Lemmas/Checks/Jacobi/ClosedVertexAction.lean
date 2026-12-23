import Canon.Jacobi.VogelAction
import Canon.Jacobi.VogelRing
import Canon.Lemmas.Jacobi.EdgeAction
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.SymmetrizationInjective

/-!
# Vogel's algebra acts on the primitive closed diagrams

An element `u` of Vogel's `Λ` can take the place of a trivalent vertex of a closed Jacobi diagram.
When the graph of the diagram, without the Wilson loop, is connected, the class of the result
depends only on `u` and on the class of the diagram modulo AS, IHX and STU. So `Λ` acts on the span
of the classes of these diagrams, the primitive elements of degree greater than `1`.

STU relates connected diagrams to disconnected ones, to which the insertion does not extend. The
action is therefore carried over from the open diagrams by the symmetrization map, an isomorphism by
the Poincaré–Birkhoff–Witt theorem. That it is the insertion is proved by induction on the number of
legs: exchanging two neighbouring legs changes a diagram by one with fewer legs and the same
trivalent vertex.

## Main results

* `Checks.ClosedVertexAction.insertAt_fuse`: inserting at a trivalent vertex respects STU.
* `Checks.ClosedVertexAction.closedAct_of`: there is a linear map on the closed diagrams that sends
  every connected diagram to the diagram with `u` in place of a vertex.
* `Checks.ClosedVertexAction.exists_module_closedPos`: `Λ` acts on the span of the connected closed
  diagrams with a trivalent vertex.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Jacobi.TangleSpace

namespace Checks.ClosedVertexAction

section graph

variable {V W L : Type*} [DecidableEq V] [DecidableEq L] {p q : L} (hpq : p ≠ q)

omit [DecidableEq V] in
/-- A connected graph stays connected when two of its legs are merged. -/
theorem connected_fuseGraph {G : Diagram V L} (hG : G.Connected) :
    (G.fuseGraph p q hpq).Connected := by
  have hn : (G.fuseGraph p q hpq).Linked (Sum.inl none) (Sum.inr ⟨p, hpq⟩) := by
    have h := (G.fuseGraph p q hpq).linked_pair (Sum.inl (none, 0))
    rwa [fuseGraph_pair_none_zero] at h
  have key : ∀ x : HalfEdge V L, (G.fuseGraph p q hpq).Linked
      (vertexOf (fuseEquiv p q hpq (Sum.inl x))) (Sum.inl none) := by
    intro x
    have h := Linked.map (E := G.fuseGraph p q hpq) (fun x => fuseEquiv p q hpq (Sum.inl x))
      (fun x => fuseGraph_pair_emb G p q hpq x)
      (fun x y hxy => by
        rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | m <;>
          simp only [vertexOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hxy
        · subst hxy; exact Linked.refl _ _
        · subst hxy; exact Linked.refl _ _)
      (hG.2 (vertexOf x) (Sum.inr q)) x (Sum.inr q) rfl rfl
    have e : vertexOf (fuseEquiv (V := V) p q hpq (Sum.inl (Sum.inr q))) = Sum.inl none := by
      rw [fuseEquiv_inl_inr_right]
      rfl
    rwa [e] at h
  have all : ∀ a : Option V ⊕ {l : L // l ≠ q},
      (G.fuseGraph p q hpq).Linked a (Sum.inl none) := by
    rintro ((_ | v) | ⟨l, hl⟩)
    · exact Linked.refl _ _
    · exact key (Sum.inl (v, 0))
    · by_cases hp : l = p
      · subst hp
        exact hn.symm
      · have h := key (Sum.inr l)
        rw [fuseEquiv_inl_inr_of_ne p q hpq hl hp] at h
        exact h
  exact ⟨⟨Sum.inl none⟩, fun a b => (all a).trans (all b).symm⟩

/-- The vertices of a graph in which the vertex `v` has been replaced and then two legs have been
merged, and those of the graph in which this has been done in the other order. -/
def fuseVertexEquiv (W : Type*) (v : V) :
    Option (W ⊕ {u : V // u ≠ v}) ≃ W ⊕ {u : Option V // u ≠ some v} where
  toFun
    | none => Sum.inr ⟨none, nofun⟩
    | some (Sum.inl w) => Sum.inl w
    | some (Sum.inr u) => Sum.inr ⟨some u.1, fun h => u.2 (Option.some_injective _ h)⟩
  invFun
    | Sum.inl w => some (Sum.inl w)
    | Sum.inr ⟨none, _⟩ => none
    | Sum.inr ⟨some u, h⟩ => some (Sum.inr ⟨u, fun e => h (congrArg some e)⟩)
  left_inv x := by rcases x with _ | w | u <;> rfl
  right_inv x := by rcases x with w | ⟨_ | u, h⟩ <;> rfl

/-- An end of an edge of the graph with the vertex `v` replaced, seen in the graph in which two legs
are merged as well. -/
theorem fuseVertexEquiv_replaceVertexEnd (v : V) {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L)
    (x' : HalfEdge (W ⊕ {u : Option V // u ≠ some v}) {l : L // l ≠ q}) (y : HalfEdge V L) :
    vertexEquiv _ (fuseVertexEquiv W v)
        (fuseEquiv p q hpq (Sum.inl (replaceVertexEnd v E x y))) =
      replaceVertexEnd (some v) E x' (fuseEquiv p q hpq (Sum.inl y)) := by
  rcases y with ⟨u, k⟩ | l
  · by_cases h : u = v
    · subst h
      obtain ⟨⟨w, i⟩, hp⟩ := hE k
      rw [replaceVertexEnd_self _ _ _ hp, fuseEquiv_inl_inl, fuseEquiv_inl_inl,
        replaceVertexEnd_self _ _ _ hp]
      rfl
    · rw [replaceVertexEnd_of_ne _ _ _ h, fuseEquiv_inl_inl, fuseEquiv_inl_inl,
        replaceVertexEnd_of_ne _ _ _ fun e => h (Option.some_injective _ e)]
      rfl
  · rw [replaceVertexEnd_inr]
    by_cases hq : l = q
    · subst hq
      rw [fuseEquiv_inl_inr_right, fuseEquiv_inl_inr_right,
        replaceVertexEnd_of_ne _ _ _ (Option.some_ne_none v).symm]
      rfl
    · by_cases hp : l = p
      · subst hp
        rw [fuseEquiv_inl_inr_left, fuseEquiv_inl_inr_left,
          replaceVertexEnd_of_ne _ _ _ (Option.some_ne_none v).symm]
        rfl
      · rw [fuseEquiv_inl_inr_of_ne p q hpq hq hp, fuseEquiv_inl_inr_of_ne p q hpq hq hp]
        rfl

/-- Replacing a trivalent vertex commutes with merging two legs. -/
theorem replaceVertex_fuseGraph (G : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) :
    (G.fuseGraph p q hpq).replaceVertex (some v) E hE =
      ((G.replaceVertex v E hE).fuseGraph p q hpq).relabel (fuseVertexEquiv W v) := by
  refine eq_relabel_fuseGraph hpq _ _ _ (fun x => ?_) ?_
  · rw [replaceVertex_pair, replaceVertex_pair]
    rcases exists_replaceVertexEnd_or v E x with ⟨y, hy⟩ | ⟨w, i, w', i', rfl, h⟩
    · rw [← hy, replaceVertexFun_replaceVertexEnd G v hE x x,
        fuseVertexEquiv_replaceVertexEnd hpq v hE x (Sum.inl (Sum.inr ⟨none, nofun⟩, 0)),
        fuseVertexEquiv_replaceVertexEnd hpq v hE x (Sum.inl (Sum.inr ⟨none, nofun⟩, 0)),
        replaceVertexFun_replaceVertexEnd _ (some v) hE _ (Sum.inl (Sum.inr ⟨none, nofun⟩, 0)),
        fuseGraph_pair_emb]
    · rw [replaceVertexFun_of_vertex G v E h]
      exact replaceVertexFun_of_vertex _ (some v) E h
  · have h := replaceVertexFun_replaceVertexEnd (G.fuseGraph p q hpq) (some v) hE
      (Sum.inl (Sum.inr ⟨none, nofun⟩, 0)) (Sum.inl (Sum.inr ⟨none, nofun⟩, 0))
      (Sum.inl (none, 0))
    rw [fuseGraph_pair_none_zero, replaceVertexEnd_inr,
      replaceVertexEnd_of_ne _ _ _ (Option.some_ne_none v).symm] at h
    exact h

end graph

section stu

variable {S : Type} (κ : S → SiteKind)

/-- Inserting an element at a trivalent vertex respects STU: the vertex stays when two neighbouring
legs are merged. -/
theorem insertAt_fuse (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hl : D.legs s = l₁ ++ p :: q :: l₂)
    (v : D.V) (x : Space ℚ (Fin 3)) :
    TangleDiagram.insertAt ℚ (κ := κ) (D.fuse p q hpq) (some v) x =
      TangleDiagram.insertAt ℚ D v x -
        TangleDiagram.insertAt ℚ (D.permLegs (Equiv.swap p q)) v x := by
  induction x using Space.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero, sub_zero]
  | hof n E =>
    change ofGraph κ (D.fuse p q hpq)
        (Diagram.insertAt ℚ (D.graph.fuseGraph p q hpq) (some v) (Space.of ℚ n E)) =
      stuDiff κ D p q (Diagram.insertAt ℚ D.graph v (Space.of ℚ n E))
    rw [Diagram.insertAt_of, Diagram.insertAt_of]
    by_cases hE : E.LegsOnVertices
    · rw [insertCls_of_legsOnVertices _ _ hE, insertCls_of_legsOnVertices _ _ hE,
        replaceVertex_fuseGraph hpq, cls_relabel]
      exact ofGraph_fuseGraph_cls κ D hpq hs hl _
    · rw [insertCls_of_not_legsOnVertices _ _ hE, insertCls_of_not_legsOnVertices _ _ hE]
      exact (map_zero _).trans (map_zero _).symm
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
  | hsmul r x hx => rw [map_smul, map_smul, map_smul, hx, smul_sub]

end stu

section line

/-- A family indexed by the one-point type takes equal values off its point, as there is nothing off
it. -/
theorem eq_of_ne_unit {A : Sort*} {f g : Unit → A} (t : Unit) (ht : t ≠ ()) : f t = g t :=
  absurd (Subsingleton.elim t ()) ht

/-- The symmetrization map from the open diagrams to the diagrams on a line. -/
def toLine : OpenSpace ℚ →ₗ[ℚ] LineSpace ℚ :=
  symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
    (Or.inl ⟨rfl, rfl⟩) eq_of_ne_unit

/-- Its inverse, from the Poincaré–Birkhoff–Witt theorem. -/
def ofLine : LineSpace ℚ →ₗ[ℚ] OpenSpace ℚ :=
  pbwLift ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval) rfl rfl eq_of_ne_unit
    fun _ => nofun

/-- Symmetrizing an open diagram and applying the inverse map gives the diagram back. -/
theorem ofLine_toLine (x : OpenSpace ℚ) : ofLine (toLine x) = x :=
  LinearMap.congr_fun (pbwLift_comp_symmetrizationAt (k := ℚ) (s := ())
    (κ := fun _ => SiteKind.asterisk) (κ' := fun _ => SiteKind.interval) rfl rfl eq_of_ne_unit
    fun _ => nofun) x

/-- The symmetrization map sends an open diagram to the average of the diagrams on a line with its
legs, over all orders of the legs. -/
theorem toLine_of (D : TangleDiagram Unit) :
    toLine (of ℚ _ D) = ((D.numLegs ()).factorial : ℚ)⁻¹ •
      ((D.legs ()).permutations.map fun l => of ℚ _ (D.setLegs () l)).sum := by
  unfold toLine
  exact lift_of _ _ _ _ _ _ D

/-- A graph on the legs of a diagram, placed on the line with these legs in the order `l`. -/
def place (D : TangleDiagram Unit) (l : List D.L) : Space ℚ D.L →ₗ[ℚ] LineSpace ℚ :=
  ofGraph _ (D.setLegs () l)

/-- The symmetrization map takes a graph on the legs of a diagram to its average over the orders of
the legs. -/
theorem toLine_ofGraph (D : TangleDiagram Unit) (x : Space ℚ D.L) :
    toLine (ofGraph _ D x) = ((D.numLegs ()).factorial : ℚ)⁻¹ •
      ((D.legs ()).permutations.map fun l => place D l x).sum := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n G =>
    rw [← Diagram.cls_fin]
    by_cases hG : G.LegLinked
    · have h : ∀ l, place D l (G.cls ℚ) = of ℚ _ ((D.withGraph G hG).setLegs () l) :=
        fun l => ofGraph_cls _ (D.setLegs () l) G hG
      rw [ofGraph_cls _ D G hG, toLine_of, List.map_congr_left fun l _ => h l]
      rfl
    · have h : ∀ l, place D l (G.cls ℚ) = 0 := fun l => ofGraph_cls_of_not _ (D.setLegs () l) G hG
      rw [ofGraph_cls_of_not _ D G hG, map_zero, List.map_congr_left fun l _ => h l]
      simp
  | hadd x y hx hy =>
    rw [map_add, map_add, hx, hy, ← smul_add, ← List.sum_map_add]
    simp only [map_add]
  | hsmul r x hx =>
    rw [map_smul, map_smul, hx, smul_comm, List.smul_sum, List.map_map]
    simp only [map_smul, Function.comp_def]

/-- The action of an element of `Λ` on the diagrams on a line, carried over from the open
diagrams. -/
def lineAct (u : Lambda) : LineSpace ℚ →ₗ[ℚ] LineSpace ℚ :=
  toLine ∘ₗ Lambda.insertOpen u ∘ₗ ofLine

/-- Equal diagrams have equal insertions at the same vertex. -/
theorem insertAt_congr {S : Type} {κ : S → SiteKind} {D E : TangleDiagram S} (h : D = E) {v : D.V}
    {w : E.V} (hvw : HEq v w) (x : Space ℚ (Fin 3)) :
    TangleDiagram.insertAt ℚ (κ := κ) D v x = TangleDiagram.insertAt ℚ E w x := by
  subst h
  cases hvw
  rfl

/-- On the average over the orders of the legs the action is the average of the insertions. -/
theorem lineAct_toLine_of (u : Lambda) (D : TangleDiagram Unit) (hD : D.graph.Connected)
    (v : D.V) : lineAct u (toLine (of ℚ _ D)) = ((D.numLegs ()).factorial : ℚ)⁻¹ •
      ((D.legs ()).permutations.map
        fun l => ((D.setLegs () l).vertexAct v u : LineSpace ℚ)).sum := by
  have h : Lambda.insertOpen u (of ℚ _ D) =
      ofGraph _ D (Lambda.act D.L u (D.graph.cls ℚ)) := by
    simp only [Lambda.insertOpen, LinearMap.coe_mk, AddHom.coe_mk, lift_of]
  rw [lineAct, LinearMap.comp_apply, LinearMap.comp_apply, ofLine_toLine, h, toLine_ofGraph,
    Lambda.act_cls u D.graph hD v]
  rfl

/-- An element of `Λ` acts on the class of a diagram on a line, whose graph is connected, by taking
the place of any trivalent vertex. -/
theorem lineAct_of (u : Lambda) (n : ℕ) : ∀ D : TangleDiagram Unit, D.numLegs () = n →
    D.graph.Connected → ∀ v : D.V, lineAct u (of ℚ _ D) = D.vertexAct v u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hn hD v
    let Φ : List D.L → LineSpace ℚ := fun l => lineAct u (of ℚ _ (D.setLegs () l))
    let Ψ : List D.L → LineSpace ℚ := fun l => (D.setLegs () l).vertexAct v u
    let τ : List D.L → D.L → D.L → List D.L → LineSpace ℚ :=
      fun a x y b => Φ (a ++ x :: y :: b) - Φ (a ++ y :: x :: b)
    have hΦ : IsPotential τ (D.legs ()) Φ := fun _ _ _ _ _ => rfl
    have hΨ : IsPotential τ (D.legs ()) Ψ := by
      intro a x y b h
      have hxy : x ≠ y := ne_of_perm_legs D h
      have hl := setLegs_legs_self D h
      have hs := setLegs_permLegs_swap D () h
      have h1 := of_stu (k := ℚ) (κ := fun _ => SiteKind.interval)
        (D.setLegs () (a ++ x :: y :: b)) hxy (Or.inl rfl) hl
      have h2 := insertAt_fuse (fun _ => SiteKind.interval)
        (D.setLegs () (a ++ x :: y :: b)) hxy (Or.inl rfl) hl v (Lambda.val u)
      have h3 := ih _ (numLegs_setLegs_fuse_lt D h hxy hn.le)
        ((D.setLegs () (a ++ x :: y :: b)).fuse x y hxy) rfl (connected_fuseGraph hxy hD) (some v)
      have h4 := insertAt_congr (κ := fun _ => SiteKind.interval) hs (v := v) (w := v) HEq.rfl
        (Lambda.val u)
      rw [h4] at h2
      rw [hs] at h1
      rw [h1, map_sub] at h3
      exact h3.trans h2
    have hc : ∀ b ∈ (D.legs ()).permutations,
        Φ b = Ψ b + (Φ (D.legs ()) - Ψ (D.legs ())) := fun b hb => by
      rw [← hΦ.sub_eq hΨ (List.mem_permutations.mp hb)]
      abel
    have h1 := lineAct_toLine_of u D hD v
    rw [toLine_of, map_smul, map_list_sum, List.map_map] at h1
    change ((D.legs ()).length.factorial : ℚ)⁻¹ • ((D.legs ()).permutations.map Φ).sum =
      ((D.legs ()).length.factorial : ℚ)⁻¹ • ((D.legs ()).permutations.map Ψ).sum at h1
    rw [List.map_congr_left hc, sum_map_add_const, List.length_permutations, smul_add,
      factorial_inv_smul_nsmul, add_eq_left, sub_eq_zero] at h1
    have h2 := insertAt_congr (κ := fun _ => SiteKind.interval) (setLegs_self D ()) (v := v)
      (w := v) HEq.rfl (Lambda.val u)
    have h3 : Φ (D.legs ()) = lineAct u (of ℚ _ D) :=
      congrArg (fun E => lineAct u (of ℚ _ E)) (setLegs_self D ())
    exact h3.symm.trans (h1.trans h2)

end line

section closed

/-- Closing the line leaves a graph on the legs of a diagram in its place. -/
theorem lineClosure_ofGraph (D : TangleDiagram Unit) (x : Space ℚ D.L) :
    lineClosure ℚ (ofGraph _ D x) = ofGraph _ D x := by
  induction x using Space.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hof n G =>
    rw [← Diagram.cls_fin]
    by_cases hG : G.LegLinked
    · rw [ofGraph_cls _ D G hG, ofGraph_cls _ D G hG, lineClosure_of]
    · rw [ofGraph_cls_of_not _ D G hG, ofGraph_cls_of_not _ D G hG, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, map_smul, hx]

/-- The action of an element of `Λ` on the closed diagrams, carried over from the line. -/
def closedAct (u : Lambda) : ClosedSpace ℚ →ₗ[ℚ] ClosedSpace ℚ :=
  lineClosure ℚ ∘ₗ lineAct u ∘ₗ lineCut ℚ

/-- An element of `Λ` acts on the class of a closed diagram, whose graph is connected, by taking the
place of any trivalent vertex. -/
theorem closedAct_of (u : Lambda) (D : TangleDiagram Unit) (hD : D.graph.Connected) (v : D.V) :
    closedAct u (of ℚ _ D) = D.vertexAct v u := by
  rw [closedAct, LinearMap.comp_apply, LinearMap.comp_apply, lineCut_of, lineAct_of u _ D rfl hD v]
  exact lineClosure_ofGraph D _

/-- Acting on a diagram in which an element has taken the place of a vertex is acting on that
element. -/
theorem closedAct_insertAt (u : Lambda) (D : TangleDiagram Unit) (hD : D.graph.Connected)
    (v : D.V) {z : Space ℚ (Fin 3)} (hz : z ∈ connSubmodule ℚ (Fin 3)) :
    closedAct u (TangleDiagram.insertAt ℚ D v z) =
      TangleDiagram.insertAt ℚ D v (Lambda.act (Fin 3) u z) := by
  refine Submodule.span_induction (p := fun z _ => closedAct u (TangleDiagram.insertAt ℚ D v z) =
    TangleDiagram.insertAt ℚ D v (Lambda.act (Fin 3) u z)) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨n, E, hE, rfl⟩
    obtain ⟨w⟩ := Lambda.nonempty_of_connected_three hE
    obtain ⟨l, -⟩ := D.linked_leg v
    have hG := hD.replaceVertex v hE
    have h1 : TangleDiagram.insertAt ℚ (κ := fun _ => SiteKind.circle) D v (Space.of ℚ n E) =
        of ℚ _ (D.withGraph (D.graph.replaceVertex v E hE.legsOnVertices) (hG.legLinked l)) := by
      rw [TangleDiagram.insertAt, LinearMap.comp_apply, Diagram.insertAt_of,
        insertCls_of_legsOnVertices _ _ hE.legsOnVertices, ofGraph_cls _ D _ (hG.legLinked l)]
    rw [h1, closedAct_of u _ hG (Sum.inl w), ← Diagram.cls_fin (R := ℚ) n E,
      Lambda.act_cls u E hE w]
    have h2 := LinearMap.congr_fun (insertAt_replaceVertex (R := ℚ) D.graph v hE.legsOnVertices w)
      (Lambda.val u)
    exact congrArg (ofGraph _ D) h2
  · rw [map_zero, map_zero, map_zero, map_zero]
  · intro a b _ _ ha hb
    rw [map_add, map_add, map_add, map_add, ha, hb]
  · intro r a _ ha
    rw [map_smul, map_smul, map_smul, map_smul, ha]

/-- The span of the classes of the closed diagrams whose graph, without the Wilson loop, is
connected and has a trivalent vertex. -/
def closedPos : Submodule ℚ (ClosedSpace ℚ) :=
  Submodule.span ℚ {x | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ Nonempty D.V ∧ x = of ℚ _ D}

/-- Two linear maps agree on `closedPos` when they agree on the classes of the connected diagrams
with a trivalent vertex. -/
theorem closedPos_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f g : ClosedSpace ℚ →ₗ[ℚ] M}
    (h : ∀ D : TangleDiagram Unit, D.graph.Connected → ∀ _ : D.V, f (of ℚ _ D) = g (of ℚ _ D))
    {x : ClosedSpace ℚ} (hx : x ∈ closedPos) : f x = g x := by
  refine LinearMap.eqOn_span (s := {x | ∃ D : TangleDiagram Unit, D.graph.Connected ∧
    Nonempty D.V ∧ x = of ℚ _ D}) ?_ hx
  rintro _ ⟨D, hD, ⟨v⟩, rfl⟩
  exact h D hD v

/-- The action of `Λ` keeps the span of the connected closed diagrams with a trivalent vertex. -/
theorem closedAct_mem (u : Lambda) {x : ClosedSpace ℚ} (hx : x ∈ closedPos) :
    closedAct u x ∈ closedPos := by
  refine (Submodule.span_le (p := closedPos.comap (closedAct u))).2 ?_ hx
  rintro _ ⟨D, hD, ⟨v⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, closedAct_of u D hD v]
  exact Lambda.insertAt_mem_span _ D hD v (Lambda.val_mem_conn u)

/-- The unit of `Λ` acts as the identity on the span of the connected closed diagrams with a
trivalent vertex. -/
theorem closedAct_one {x : ClosedSpace ℚ} (hx : x ∈ closedPos) : closedAct 1 x = x := by
  refine closedPos_ext (g := LinearMap.id) (fun D hD v => ?_) hx
  have : Nonempty D.V := ⟨v⟩
  rw [closedAct_of 1 D hD v, ← Lambda.ofGraph_act_cls _ 1 D hD v, Lambda.ofGraph_act_one_cls _ D hD]
  rfl

/-- A product in `Λ` acts as the composite of the two actions on the span of the connected closed
diagrams with a trivalent vertex. -/
theorem closedAct_mul (u w : Lambda) {x : ClosedSpace ℚ} (hx : x ∈ closedPos) :
    closedAct (u * w) x = closedAct u (closedAct w x) := by
  refine closedPos_ext (g := closedAct u ∘ₗ closedAct w) (fun D hD v => ?_) hx
  rw [LinearMap.comp_apply, closedAct_of _ D hD v, closedAct_of w D hD v]
  exact (closedAct_insertAt u D hD v (Lambda.val_mem_conn w)).symm

/-- A sum in `Λ` acts as the sum of the two actions on the span of the connected closed diagrams
with a trivalent vertex. -/
theorem closedAct_add (u w : Lambda) {x : ClosedSpace ℚ} (hx : x ∈ closedPos) :
    closedAct (u + w) x = closedAct u x + closedAct w x := by
  refine closedPos_ext (g := closedAct u + closedAct w) (fun D hD v => ?_) hx
  rw [LinearMap.add_apply, closedAct_of _ D hD v, closedAct_of u D hD v, closedAct_of w D hD v,
    map_add]

/-- **The vertex action of `Λ` on the closed diagrams.** The span of the classes of the closed
diagrams whose graph, without the Wilson loop, is connected and has a trivalent vertex is a module
over Vogel's algebra: an element of `Λ` acts on such a diagram by taking the place of any trivalent
vertex. -/
theorem exists_module_closedPos : ∃ _ : Module Lambda closedPos,
    ∀ (u : Lambda) (x : closedPos) (D : TangleDiagram Unit), D.graph.Connected → ∀ v : D.V,
      (x : ClosedSpace ℚ) = of ℚ _ D → ((u • x : closedPos) : ClosedSpace ℚ) = D.vertexAct v u :=
  ⟨{ smul := fun u x => ⟨closedAct u x, closedAct_mem u x.2⟩
     one_smul := fun x => Subtype.ext (closedAct_one x.2)
     mul_smul := fun u w x => Subtype.ext (closedAct_mul u w x.2)
     smul_zero := fun u => Subtype.ext (map_zero (closedAct u))
     smul_add := fun u _ _ => Subtype.ext (map_add (closedAct u) _ _)
     add_smul := fun u w x => Subtype.ext (closedAct_add u w x.2)
     zero_smul := fun x => Subtype.ext (add_eq_left.1
        ((closedAct_add 0 0 x.2).symm.trans (congrArg (closedAct · _) (add_zero 0)))) },
    fun u _ D hD v hx => (congrArg (closedAct u) hx).trans (closedAct_of u D hD v)⟩

end closed

end Checks.ClosedVertexAction
