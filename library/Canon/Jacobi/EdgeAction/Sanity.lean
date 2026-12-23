import Canon.Jacobi.EdgeAction
import Canon.Jacobi.LegFiltration.Sanity
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.EdgeActionTheta

/-!
# Tests of the edge action of the algebra of 3-graphs on the primitive space

The primitive space `P` is the sum of its parts `P_n`; it contains the chord diagram with one
chord, which is not zero, and does not contain the diagram of two chords side by side. The class
of a 3-graph `G` with a vertex sends the class of a connected closed diagram `D` to the class of
the diagram obtained by cutting any edge of `G` and any edge of `D` and joining the ends
crosswise; the unit of `Γ` acts as the identity, the action of a product is the composite of the
actions, and the part of degree `n` of `Γ` sends `P_m` into `P_{n+m}`. The theta graph sends the chord diagram with one chord to the chord with a bubble,
which is not zero and is not the chord.
-/

namespace Jacobi

namespace EdgeActionSanity

open Diagram TangleDiagram TangleSpace SmallDiagram

/-! ### The primitive space -/

section primitive

variable (k : Type*) [CommRing k]

/-- The class of a closed diagram with connected graph lies in `P`. -/
theorem of_mem_primitiveSpace (D : TangleDiagram Unit) (hD : D.graph.Connected) :
    of k _ D ∈ primitiveSpace k :=
  Submodule.subset_span ⟨D, hD, rfl⟩

/-- `P` is the sum of its parts `P_n`, where `P_n` is spanned by the connected closed diagrams of
degree `n`. -/
theorem primitiveSpace_eq_iSup : primitiveSpace k = ⨆ n, primitivePart k n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun n => Submodule.span_mono ?_)
  · rintro _ ⟨D, hD, rfl⟩
    exact Submodule.mem_iSup_of_mem D.degree (Submodule.subset_span ⟨D, hD, rfl, rfl⟩)
  · rintro _ ⟨D, hD, -, rfl⟩
    exact ⟨D, hD, rfl⟩

/-- The chord diagram with one chord is an element of `P`, and it is not zero. -/
theorem of_strut_mem_primitiveSpace [Nontrivial k] :
    of k _ strut ∈ primitiveSpace k ∧ of k (fun _ : Unit => SiteKind.circle) strut ≠ 0 :=
  ⟨of_mem_primitiveSpace k strut connected_strut,
    of_ne_zero_of_card_eq_zero k _ strut rfl⟩

/-- Two chords side by side form a closed diagram that is not connected, and its class does not
lie in `P`. -/
theorem of_parallelChords_notMem_primitiveSpace [Nontrivial k] :
    of k _ parallelChords ∉ primitiveSpace k := by
  intro h
  have hle : primitiveSpace k ≤
      LinearMap.ker (vertexFree k (fun _ : Unit => SiteKind.circle) 4) := by
    rw [primitiveSpace_eq_iSup]
    refine iSup_le fun n x hx => ?_
    rw [LegFiltrationSanity.primitivePart_eq_primitiveFiltration] at hx
    exact PrimitiveSanity.vertexFree_eq_zero_of_mem_primitiveFiltration k (by norm_num) n
      (n + 1) hx
  have h0 := hle h
  rw [LinearMap.mem_ker, vertexFree_of, if_pos ⟨rfl, rfl⟩] at h0
  exact one_ne_zero h0

end primitive

/-! ### The action -/

section action

variable (k : Type*) [Field k] [CharZero k]

/-- The action of an element of `Γ`: its term of degree `0` multiplies, and its part without
term of degree `0` is inserted. -/
theorem edgeAction_apply (g : Unitization k ↥(connSubmodule k Empty))
    (x : ↥(primitiveSpace k)) : edgeAction k g x = g.fst • x + edgeInsertion k g.snd x :=
  rfl

/-- The unit of `Γ`, the 3-graph without vertices, acts as the identity. -/
theorem edgeAction_one (x : ↥(primitiveSpace k)) : edgeAction k 1 x = x := by
  rw [edgeAction_apply, Unitization.fst_one, Unitization.snd_one, one_smul, map_zero,
    LinearMap.zero_apply, add_zero]

/-- The action takes its values in `P`, the span of the connected closed diagrams: no element of
`Γ` sends an element of `P` to the class of two chords side by side, which is not connected. -/
theorem coe_edgeAction_ne_of_parallelChords (g : Unitization k ↥(connSubmodule k Empty))
    (x : ↥(primitiveSpace k)) :
    ((edgeAction k g x : ↥(primitiveSpace k)) : ClosedSpace k) ≠
      of k (fun _ : Unit => SiteKind.circle) parallelChords :=
  fun h => of_parallelChords_notMem_primitiveSpace k (h ▸ (edgeAction k g x).2)

/-- The scalars, which make up the part of degree `0` of `Γ`, act by multiplication: `Γ_0` sends
each `P_m` to itself. -/
theorem edgeAction_algebraMap (c : k) (x : ↥(primitiveSpace k)) :
    edgeAction k (algebraMap k (Unitization k ↥(connSubmodule k Empty)) c) x = c • x := by
  rw [edgeAction_apply, Unitization.algebraMap_eq_inl, Unitization.fst_inl, Unitization.snd_inl,
    map_zero, LinearMap.zero_apply, add_zero]

/-- On an element of `Γ` without term of degree `0` the action is the edge insertion. -/
theorem edgeAction_inr (g : ↥(connSubmodule k Empty)) (x : ↥(primitiveSpace k)) :
    edgeAction k (g : Unitization k ↥(connSubmodule k Empty)) x = edgeInsertion k g x := by
  rw [edgeAction_apply, Unitization.fst_inr, Unitization.snd_inr, zero_smul, zero_add]

variable {W : Type} [Fintype W] [DecidableEq W] {G : Diagram W Empty}

/-- The value of the action on generators. For a connected trivalent graph `G` without legs and a
closed diagram `D` with connected graph, take any half-edge `a` of `G` and any half-edge `h` of
the graph of `D`, cut the two edges and join the ends crosswise. When every vertex of the graph
so obtained is joined to a leg, the class of `G` sends the class of `D` to the class of the closed
diagram with this graph and the legs of `D`. -/
theorem coe_edgeAction_cls_of (hG : G.Connected) {D : TangleDiagram Unit}
    (hD : D.graph.Connected) (a : HalfEdge W Empty) (h : HalfEdge D.V D.L)
    (hL : ((G.connSum D.graph a h).relabelLegs (Equiv.emptySum Empty D.L)).LegLinked)
    (g : ↥(connSubmodule k Empty)) (hg : (g : Space k Empty) = G.cls k)
    (x : ↥(primitiveSpace k)) (hx : (x : ClosedSpace k) = of k _ D) :
    ((edgeAction k (g : Unitization k ↥(connSubmodule k Empty)) x : ↥(primitiveSpace k)) :
        ClosedSpace k) =
      of k _ (D.withGraph ((G.connSum D.graph a h).relabelLegs (Equiv.emptySum Empty D.L))
        hL) := by
  rw [edgeAction_inr]
  change edgeOp _ _ (g : Space k Empty) (x : ClosedSpace k) = _
  rw [hg, hx, edgeOp_cls_of_connected _ _ hG hD a h, edgeInsCls, ← cls_relabelLegs,
    ofGraph_cls _ D _ hL]

omit [Fintype W] [DecidableEq W] in
/-- When the graph obtained by cutting two edges and joining the ends crosswise is connected,
every vertex of it is joined to a leg: it is the graph of a closed diagram. -/
theorem legLinked_connSum {D : TangleDiagram Unit} [DecidableEq W] (a : HalfEdge W Empty)
    (h : HalfEdge D.V D.L) (hC : (G.connSum D.graph a h).Connected) :
    ((G.connSum D.graph a h).relabelLegs (Equiv.emptySum Empty D.L)).LegLinked := by
  obtain ⟨l⟩ : Nonempty D.L := by
    rcases h with ⟨v, -⟩ | l
    · exact (D.linked_leg v).nonempty
    · exact ⟨l⟩
  exact (hC.relabelLegs _).legLinked l

/-- When the graph obtained by cutting two edges and joining the ends crosswise is not connected,
the edge of `G` that was cut separates `G`, the class of `G` is zero and it acts by zero. -/
theorem edgeAction_eq_zero_of_not_connected (hG : G.Connected) {D : TangleDiagram Unit}
    (hD : D.graph.Connected) (a : HalfEdge W Empty) (h : HalfEdge D.V D.L)
    (hC : ¬ (G.connSum D.graph a h).Connected)
    (g : ↥(connSubmodule k Empty)) (hg : (g : Space k Empty) = G.cls k)
    (x : ↥(primitiveSpace k)) :
    edgeAction k (g : Unitization k ↥(connSubmodule k Empty)) x = 0 := by
  have h0 : g = 0 := Subtype.ext (hg.trans (cls_eq_zero_of_connSum_not_connected hG hD a h hC))
  rw [h0, Unitization.inr_zero, map_zero, LinearMap.zero_apply]

/-- The result does not depend on the two edges: the closed diagrams obtained from any two pairs
of half-edges have the same class. -/
theorem of_withGraph_connSum_eq (hG : G.Connected) {D : TangleDiagram Unit}
    (hD : D.graph.Connected) (a a' : HalfEdge W Empty) (h h' : HalfEdge D.V D.L)
    (hL : ((G.connSum D.graph a h).relabelLegs (Equiv.emptySum Empty D.L)).LegLinked)
    (hL' : ((G.connSum D.graph a' h').relabelLegs (Equiv.emptySum Empty D.L)).LegLinked) :
    of k (fun _ : Unit => SiteKind.circle)
        (D.withGraph ((G.connSum D.graph a h).relabelLegs (Equiv.emptySum Empty D.L)) hL) =
      of k _ (D.withGraph ((G.connSum D.graph a' h').relabelLegs (Equiv.emptySum Empty D.L))
        hL') := by
  rw [← coe_edgeAction_cls_of k hG hD a h hL ⟨G.cls k, cls_mem_connSubmodule hG⟩ rfl
      ⟨of k _ D, of_mem_primitiveSpace k D hD⟩ rfl,
    ← coe_edgeAction_cls_of k hG hD a' h' hL' ⟨G.cls k, cls_mem_connSubmodule hG⟩ rfl
      ⟨of k _ D, of_mem_primitiveSpace k D hD⟩ rfl]

/-- The action respects the gradings: the part `Γ_n` of `Γ`, spanned by the classes of the
connected trivalent graphs with `2 n` vertices, sends `P_m` into `P_{n+m}`. -/
theorem coe_edgeAction_mem_primitivePart (n m : ℕ) (g : ↥(connSubmodule k Empty))
    (hg : (g : Space k Empty) ∈ Submodule.span k
      {y | ∃ G : Diagram (Fin (2 * n)) Empty, G.Connected ∧ y = Space.of k (2 * n) G})
    (x : ↥(primitiveSpace k)) (hx : (x : ClosedSpace k) ∈ primitivePart k m) :
    ((edgeAction k (g : Unitization k ↥(connSubmodule k Empty)) x : ↥(primitiveSpace k)) :
        ClosedSpace k) ∈ primitivePart k (n + m) := by
  rw [edgeAction_inr]
  change edgeOp _ _ (g : Space k Empty) (x : ClosedSpace k) ∈ _
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨G, hG, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨D, hD, hdeg, rfl⟩
      rw [← cls_fin]
      refine Submodule.span_mono ?_ (edgeOp_cls_of_mem _ _ hG hD)
      rintro _ ⟨E, hE, hEdeg, rfl⟩
      refine ⟨E, hE, ?_, rfl⟩
      rw [hEdeg, hdeg, Fintype.card_fin, Nat.mul_div_cancel_left n two_pos]
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
  · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

/-- The product of two 3-graphs with vertices, their connected sum, is inserted by inserting the
second and then the first. -/
theorem edgeInsertion_mul (g g' : ↥(connSubmodule k Empty)) (x : ↥(primitiveSpace k)) :
    edgeInsertion k (g * g') x = edgeInsertion k g (edgeInsertion k g' x) :=
  Subtype.ext (edgeOp_connSumMap _ _ g.2 g'.2 x.2)

/-- The action of a product in `Γ` is the composite of the actions. -/
theorem edgeAction_mul (g g' : Unitization k ↥(connSubmodule k Empty))
    (x : ↥(primitiveSpace k)) :
    edgeAction k (g * g') x = edgeAction k g (edgeAction k g' x) := by
  simp only [edgeAction_apply, Unitization.fst_mul, Unitization.snd_mul, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, edgeInsertion_mul, smul_add, mul_smul]
  rw [smul_comm g'.fst g.fst x]
  abel

/-- The action is the scalar multiplication of a structure of module over the commutative
algebra `Γ`. -/
theorem exists_module_edgeAction :
    ∃ _ : Module (Unitization k ↥(connSubmodule k Empty)) ↥(primitiveSpace k),
      ∀ (g : Unitization k ↥(connSubmodule k Empty)) (x : ↥(primitiveSpace k)),
        g • x = edgeAction k g x := by
  have h1 : (edgeAction k 1 : Module.End k ↥(primitiveSpace k)) = 1 :=
    LinearMap.ext (edgeAction_one k)
  have hmul : ∀ a b : Unitization k ↥(connSubmodule k Empty),
      (edgeAction k (a * b) : Module.End k ↥(primitiveSpace k)) =
        edgeAction k a * edgeAction k b := fun a b => LinearMap.ext (edgeAction_mul k a b)
  exact ⟨Module.compHom _ (AlgHom.ofLinearMap (edgeAction k) h1 hmul).toRingHom, fun _ _ => rfl⟩

end action

/-! ### The theta graph on a chord -/

section thetaOnChord

variable (k : Type*) [Field k] [CharZero k]

/-- The theta graph sends the chord diagram with one chord to the chord with a bubble, the wheel
with two spokes on the Wilson loop, which is not zero. -/
theorem coe_edgeAction_theta_strut (g : ↥(connSubmodule k Empty))
    (hg : (g : Space k Empty) = theta.cls k) (x : ↥(primitiveSpace k))
    (hx : (x : ClosedSpace k) = of k _ strut) :
    ((edgeAction k (g : Unitization k ↥(connSubmodule k Empty)) x : ↥(primitiveSpace k)) :
        ClosedSpace k) = of k _ (wheelDiagram 2) ∧
      edgeAction k (g : Unitization k ↥(connSubmodule k Empty)) x ≠ 0 := by
  have h1 : ((edgeAction k (g : Unitization k ↥(connSubmodule k Empty)) x :
      ↥(primitiveSpace k)) : ClosedSpace k) = of k _ (wheelDiagram 2) := by
    rw [coe_edgeAction_cls_of k theta_connected connected_strut
      (Sum.inl (0, 0)) (Sum.inr (0 : Fin 2)) thetaStrut_legLinked g hg x hx]
    exact (of_iso iso_thetaStrut_wheelDiagram).symm
  refine ⟨h1, fun h0 => of_wheelDiagram_two_ne_zero k ?_⟩
  rw [← h1, h0, Submodule.coe_zero]

/-- The theta graph does not fix the chord diagram with one chord: it raises the degree by
one. -/
theorem edgeAction_theta_strut_ne (g : ↥(connSubmodule k Empty))
    (hg : (g : Space k Empty) = theta.cls k) (x : ↥(primitiveSpace k))
    (hx : (x : ClosedSpace k) = of k _ strut) :
    edgeAction k (g : Unitization k ↥(connSubmodule k Empty)) x ≠ x := by
  intro h
  have h1 := (coe_edgeAction_theta_strut k g hg x hx).1
  rw [h, hx] at h1
  have h2 := congrArg (degreeComponent k (fun _ : Unit => SiteKind.circle) 1) h1
  rw [degreeComponent_of, degreeComponent_of, if_pos (by decide), if_neg (by decide)] at h2
  exact of_ne_zero_of_card_eq_zero k _ strut rfl h2

end thetaOnChord

end EdgeActionSanity

end Jacobi
