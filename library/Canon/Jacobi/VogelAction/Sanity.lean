import Canon.Jacobi.VogelAction
import Canon.Jacobi.VogelRing
import Canon.Jacobi.VertexAction.Sanity
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.WheelGraph
import Canon.Lemmas.Jacobi.Wheeling.StrutSquare

/-!
# Tests of the action of Vogel's `Λ` on connected open diagrams and on 3-graphs

The subspace `PB^{>0}` contains the wheel with two spokes, which is not zero, and does not contain
the strut. On a connected open diagram with a trivalent vertex the action is the insertion at any
one of its trivalent vertices; on a 3-graph likewise. In both cases the unit of `Λ`, the class of
the tripod, acts as the identity, the action of a product is the composite of the actions, and the
action is the scalar multiplication of a module structure over the commutative ring `Λ`. The
insertion does not fix the strut, so the action does not extend to all connected open diagrams.
The triangle sends the theta graph to the tetrahedron, which is not zero. The two actions are the
components `action.1` and `action.2` of the notion `Jacobi.Lambda.action`.
-/

namespace Jacobi

namespace VogelActionSanity

open Diagram Lambda TangleSpace

/-! ### The subspace `PB^{>0}` -/

/-- The class of a connected open diagram with a trivalent vertex lies in `PB^{>0}`. -/
theorem of_mem_connPos (D : TangleDiagram Unit) (hD : D.graph.Connected) (v : D.V) :
    of ℚ (fun _ : Unit => SiteKind.asterisk) D ∈ OpenSpace.connPos :=
  Submodule.subset_span ⟨D, hD, ⟨v⟩, rfl⟩

/-- The wheel with two spokes lies in `PB^{>0}`. -/
theorem wheel_two_mem_connPos : wheel ℚ 2 ∈ OpenSpace.connPos :=
  of_mem_connPos (wheelDiagram 2) (wheelGraph_connected 1) (0 : Fin 2)

/-- `PB^{>0}` is not zero: the wheel with two spokes is a nonzero element of it. -/
theorem connPos_ne_bot : OpenSpace.connPos ≠ ⊥ := fun h =>
  wheel_two_rat_ne_zero ((Submodule.mem_bot ℚ).mp (h ▸ wheel_two_mem_connPos))

/-- The linear form that reads off the diagrams without trivalent vertices and with `n` legs
vanishes on `PB^{>0}`. -/
theorem vertexFree_eq_zero_of_mem_connPos (n : ℕ) {x : OpenSpace ℚ}
    (hx : x ∈ OpenSpace.connPos) : vertexFree ℚ (fun _ : Unit => SiteKind.asterisk) n x = 0 := by
  refine Submodule.span_induction
    (p := fun x _ => vertexFree ℚ (fun _ : Unit => SiteKind.asterisk) n x = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, -, ⟨v⟩, rfl⟩
    rw [vertexFree_of, if_neg]
    rintro ⟨h, -⟩
    exact (Fintype.card_eq_zero_iff.mp h).false v
  · exact map_zero _
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro r a _ ha; rw [map_smul, ha, smul_zero]

/-- The strut, the connected open diagram without trivalent vertices, does not lie in
`PB^{>0}`. -/
theorem strut_not_mem_connPos :
    of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ∉ OpenSpace.connPos := by
  intro h
  have h1 := vertexFree_eq_zero_of_mem_connPos 2 h
  rw [vertexFree_of, if_pos ⟨rfl, rfl⟩] at h1
  exact one_ne_zero h1

/-- The strut is connected: it is left out of `PB^{>0}` for want of a trivalent vertex only. -/
theorem strut_connected : SmallDiagram.strut.graph.Connected := by
  have h01 : SmallDiagram.strut.graph.Linked (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) :=
    Relation.ReflTransGen.single ⟨Sum.inr (0 : Fin 2), rfl, rfl⟩
  have key : ∀ a : Empty ⊕ Fin 2,
      SmallDiagram.strut.graph.Linked (Sum.inr (0 : Fin 2)) a := by
    rintro (v | l)
    · exact v.elim
    · fin_cases l
      · exact Relation.ReflTransGen.refl
      · exact h01
  exact ⟨⟨Sum.inr (0 : Fin 2)⟩, fun a b => (key a).symm.trans (key b)⟩

/-! ### The action on `PB^{>0}` -/

/-- The insertion on the class of an open diagram: the vertex action on its graph, with the legs
of the diagram. -/
theorem insertOpen_of (u : Lambda) (D : TangleDiagram Unit) :
    insertOpen u (of ℚ (fun _ : Unit => SiteKind.asterisk) D) =
      ofGraph (fun _ : Unit => SiteKind.asterisk) D (act D.L u (D.graph.cls ℚ)) := by
  simp only [insertOpen, LinearMap.coe_mk, AddHom.coe_mk, TangleSpace.lift_of]

/-- On the class of a connected open diagram with a trivalent vertex an element of `Λ` acts by
insertion at a trivalent vertex, whichever vertex is taken: the action is the vertex action
`Jacobi.TangleDiagram.vertexAct` at any trivalent vertex `v`. -/
theorem action_fst_eq_vertexAct (u : Lambda) (D : TangleDiagram Unit) (hD : D.graph.Connected)
    (v : D.V) (x : ↥OpenSpace.connPos)
    (hx : (x : OpenSpace ℚ) = of ℚ (fun _ : Unit => SiteKind.asterisk) D) :
    ((action.1 u x : ↥OpenSpace.connPos) : OpenSpace ℚ) = D.vertexAct v u := by
  change insertOpen u (x : OpenSpace ℚ) = _
  rw [hx, insertOpen_of, ofGraph_act_cls _ u D hD v]

/-- Every connected open diagram with a trivalent vertex is an element of `PB^{>0}`, and every
element of `Λ` acts on it by insertion at that vertex: the action is defined on all of
`PB^{>0}`. -/
theorem exists_coe_eq_of_action_fst (D : TangleDiagram Unit) (hD : D.graph.Connected) (v : D.V) :
    ∃ x : ↥OpenSpace.connPos, (x : OpenSpace ℚ) = of ℚ (fun _ : Unit => SiteKind.asterisk) D ∧
      ∀ u : Lambda, ((action.1 u x : ↥OpenSpace.connPos) : OpenSpace ℚ) = D.vertexAct v u :=
  ⟨⟨_, of_mem_connPos D hD v⟩, rfl, fun u => action_fst_eq_vertexAct u D hD v _ rfl⟩

/-- The insertions at two trivalent vertices of a connected open diagram agree. -/
theorem vertexAct_eq_vertexAct (u : Lambda) (D : TangleDiagram Unit) (hD : D.graph.Connected)
    (v w : D.V) :
    D.vertexAct (κ := fun _ : Unit => SiteKind.asterisk) v u = D.vertexAct w u := by
  rw [← action_fst_eq_vertexAct u D hD v ⟨_, of_mem_connPos D hD v⟩ rfl,
    ← action_fst_eq_vertexAct u D hD w ⟨_, of_mem_connPos D hD v⟩ rfl]

/-- The unit of `Λ`, the class of the tripod, acts as the identity on `PB^{>0}`. -/
theorem action_fst_one (x : ↥OpenSpace.connPos) : action.1 1 x = x := by
  refine Subtype.ext ?_
  change insertOpen 1 (x : OpenSpace ℚ) = x
  refine Submodule.span_induction (p := fun x _ => insertOpen 1 x = x) ?_ ?_ ?_ ?_ x.2
  · rintro _ ⟨D, hD, hV, rfl⟩
    rw [insertOpen_of, ofGraph_act_one_cls _ D hD]
  · exact map_zero _
  · intro a b _ _ ha hb; rw [map_add, ha, hb]
  · intro r a _ ha; rw [map_smul, ha]

/-- The action of a product is the composite of the actions. -/
theorem action_fst_mul (u w : Lambda) (x : ↥OpenSpace.connPos) :
    action.1 (u * w) x = action.1 u (action.1 w x) := by
  refine Subtype.ext ?_
  change insertOpen (u * w) (x : OpenSpace ℚ) = insertOpen u (insertOpen w x)
  have h : insertOpen (u * w) = (insertOpen u).comp (insertOpen w) :=
    TangleSpace.hom_ext fun D => by
      rw [LinearMap.comp_apply, insertOpen_of, insertOpen_of,
        apply_ofGraph_act_cls _ u w (insertOpen u) (fun E => insertOpen_of u E) D]
  exact LinearMap.congr_fun h x

/-- The action on `PB^{>0}` is the scalar multiplication of a structure of module over the
commutative ring `Λ`. -/
theorem exists_module_action_fst :
    ∃ _ : Module Lambda ↥OpenSpace.connPos,
      ∀ (u : Lambda) (x : ↥OpenSpace.connPos), u • x = action.1 u x := by
  have h1 : (action.1 1 : Module.End ℚ ↥OpenSpace.connPos) = 1 :=
    LinearMap.ext fun x => action_fst_one x
  have hmul : ∀ a b : Lambda, (action.1 (a * b) : Module.End ℚ ↥OpenSpace.connPos) =
      action.1 a * action.1 b := fun a b => LinearMap.ext fun x => action_fst_mul a b x
  exact ⟨Module.compHom _ (AlgHom.ofLinearMap action.1 h1 hmul).toRingHom, fun _ _ => rfl⟩

/-- The unit of `Λ` fixes the wheel with two spokes, and the result is not zero: the action is
not the zero map. -/
theorem action_fst_one_wheel_two (x : ↥OpenSpace.connPos) (hx : (x : OpenSpace ℚ) = wheel ℚ 2) :
    ((action.1 1 x : ↥OpenSpace.connPos) : OpenSpace ℚ) = wheel ℚ 2 ∧
      ((action.1 1 x : ↥OpenSpace.connPos) : OpenSpace ℚ) ≠ 0 := by
  rw [action_fst_one, hx]
  exact ⟨rfl, wheel_two_rat_ne_zero⟩

/-- The action is linear in the element of `Λ`: twice the unit doubles the wheel with two spokes,
which it does not fix. -/
theorem action_fst_two_wheel_two (x : ↥OpenSpace.connPos) (hx : (x : OpenSpace ℚ) = wheel ℚ 2) :
    action.1 ((2 : ℚ) • (1 : Lambda)) x = (2 : ℚ) • x ∧ action.1 ((2 : ℚ) • (1 : Lambda)) x ≠ x := by
  have h : action.1 ((2 : ℚ) • (1 : Lambda)) x = (2 : ℚ) • x := by
    rw [map_smul, LinearMap.smul_apply, action_fst_one]
  refine ⟨h, fun h' => ?_⟩
  rw [h, two_smul, add_eq_left] at h'
  exact wheel_two_rat_ne_zero (hx ▸ congrArg Subtype.val h')

/-- The wheel with two spokes is an element of `PB^{>0}` on which the unit of `Λ` does not act by
zero. -/
theorem exists_action_fst_one_ne_zero :
    ∃ x : ↥OpenSpace.connPos, (x : OpenSpace ℚ) = wheel ℚ 2 ∧ action.1 1 x ≠ 0 :=
  ⟨⟨wheel ℚ 2, wheel_two_mem_connPos⟩, rfl, fun h =>
    (action_fst_one_wheel_two ⟨wheel ℚ 2, wheel_two_mem_connPos⟩ rfl).2
      (congrArg Subtype.val h)⟩

/-- The unit of `Λ` acts on `PB^{>0}` only: none of its values is the strut, which has no
trivalent vertex. -/
theorem coe_action_fst_one_ne_strut (x : ↥OpenSpace.connPos) :
    ((action.1 1 x : ↥OpenSpace.connPos) : OpenSpace ℚ) ≠
      of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut :=
  fun h => strut_not_mem_connPos (h ▸ (action.1 1 x).2)

/-- The insertion sends the strut to zero, and the strut is not zero: the unit of `Λ` does not
fix it, so the action does not extend to the span of all connected open diagrams. -/
theorem insertOpen_strut (u : Lambda) :
    insertOpen u (of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut) = 0 ∧
      of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ≠ 0 := by
  have : IsEmpty SmallDiagram.strut.V := inferInstanceAs (IsEmpty Empty)
  rw [insertOpen_of, ofGraph_act_cls_of_isEmpty]
  exact ⟨rfl, of_ne_zero_of_card_eq_zero ℚ _ SmallDiagram.strut rfl⟩

/-! ### The action on `Γ^{>0}` -/

/-- Every generator of `Γ^{>0}` has a vertex: a connected graph without legs has a trivalent
vertex. -/
theorem nonempty_of_connected {V : Type*} (G : Diagram V Empty) (hG : G.Connected) : Nonempty V :=
  nonempty_of_connected_empty hG

/-- The action on `Γ^{>0}` is the vertex action `Jacobi.Lambda.act` on the space of trivalent
graphs without legs. -/
theorem coe_action_snd (u : Lambda) (x : ↥(connSubmodule ℚ Empty)) :
    ((action.2 u x : ↥(connSubmodule ℚ Empty)) : Space ℚ Empty) = act Empty u x :=
  rfl

/-- On the class of a 3-graph an element of `Λ` acts by insertion at a vertex, whichever vertex
is taken. -/
theorem action_snd_eq_insertAt (u : Lambda) {V : Type*} [Fintype V] [DecidableEq V]
    (G : Diagram V Empty) (hG : G.Connected) (v : V) (x : ↥(connSubmodule ℚ Empty))
    (hx : (x : Space ℚ Empty) = G.cls ℚ) :
    ((action.2 u x : ↥(connSubmodule ℚ Empty)) : Space ℚ Empty) = G.insertAt ℚ v (val u) := by
  rw [coe_action_snd, hx, act_cls u G hG v]

/-- Every 3-graph is an element of `Γ^{>0}`, and every element of `Λ` acts on it by insertion at
any of its vertices: the action is defined on all of `Γ^{>0}`. -/
theorem exists_coe_eq_cls_action_snd {V : Type*} [Fintype V] [DecidableEq V]
    (G : Diagram V Empty) (hG : G.Connected) (v : V) :
    ∃ x : ↥(connSubmodule ℚ Empty), (x : Space ℚ Empty) = G.cls ℚ ∧
      ∀ u : Lambda, ((action.2 u x : ↥(connSubmodule ℚ Empty)) : Space ℚ Empty) =
        G.insertAt ℚ v (val u) :=
  ⟨⟨_, cls_mem_connSubmodule hG⟩, rfl, fun u => action_snd_eq_insertAt u G hG v _ rfl⟩

/-- The unit of `Λ`, the class of the tripod, acts as the identity on `Γ^{>0}`. -/
theorem action_snd_one (x : ↥(connSubmodule ℚ Empty)) : action.2 1 x = x :=
  Subtype.ext (act_one_of_mem_conn_empty x.2)

/-- The action of a product is the composite of the actions. -/
theorem action_snd_mul (u w : Lambda) (x : ↥(connSubmodule ℚ Empty)) :
    action.2 (u * w) x = action.2 u (action.2 w x) :=
  Subtype.ext (act_mul u w x.1)

/-- The action on `Γ^{>0}` is the scalar multiplication of a structure of module over the
commutative ring `Λ`. -/
theorem exists_module_action_snd :
    ∃ _ : Module Lambda ↥(connSubmodule ℚ Empty),
      ∀ (u : Lambda) (x : ↥(connSubmodule ℚ Empty)), u • x = action.2 u x := by
  have h1 : (action.2 1 : Module.End ℚ ↥(connSubmodule ℚ Empty)) = 1 :=
    LinearMap.ext fun x => action_snd_one x
  have hmul : ∀ a b : Lambda, (action.2 (a * b) : Module.End ℚ ↥(connSubmodule ℚ Empty)) =
      action.2 a * action.2 b := fun a b => LinearMap.ext fun x => action_snd_mul a b x
  exact ⟨Module.compHom _ (AlgHom.ofLinearMap action.2 h1 hmul).toRingHom, fun _ _ => rfl⟩

/-- The triangle sends the theta graph to the tetrahedron, which is not zero. -/
theorem action_snd_triangle_theta (x : ↥(connSubmodule ℚ Empty))
    (hx : (x : Space ℚ Empty) = Diagram.theta.cls ℚ) :
    ((action.2 VertexActionSanity.triangleElement x : ↥(connSubmodule ℚ Empty)) : Space ℚ Empty) =
        Diagram.tetrahedron.cls ℚ ∧
      action.2 VertexActionSanity.triangleElement x ≠ 0 := by
  have h : ((action.2 VertexActionSanity.triangleElement x : ↥(connSubmodule ℚ Empty)) :
      Space ℚ Empty) = Diagram.tetrahedron.cls ℚ := by
    rw [coe_action_snd, hx, VertexActionSanity.act_triangle_theta]
  refine ⟨h, fun h' => cls_tetrahedron_ne_zero ℚ ?_⟩
  rw [← h, h']
  rfl

/-- The unit of `Λ` fixes the theta graph, which is not zero, while twice the unit does not fix
it. -/
theorem action_snd_two_theta (x : ↥(connSubmodule ℚ Empty))
    (hx : (x : Space ℚ Empty) = Diagram.theta.cls ℚ) :
    action.2 ((2 : ℚ) • (1 : Lambda)) x = (2 : ℚ) • x ∧ action.2 ((2 : ℚ) • (1 : Lambda)) x ≠ x := by
  have h : action.2 ((2 : ℚ) • (1 : Lambda)) x = (2 : ℚ) • x := by
    rw [map_smul, LinearMap.smul_apply, action_snd_one]
  refine ⟨h, fun h' => ?_⟩
  rw [h, two_smul, add_eq_left] at h'
  exact cls_theta_ne_zero ℚ (hx ▸ congrArg Subtype.val h')

end VogelActionSanity

end Jacobi
