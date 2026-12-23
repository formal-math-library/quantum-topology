import Canon.Lemmas.Jacobi.VogelOpen

/-!
# The action of Vogel's `Λ` on connected open diagrams and on 3-graphs

An element of Vogel's `Λ` acts on a connected diagram that has a trivalent vertex: the vertex is
removed and the element is put in its place. On the span `PB^{>0}` of the connected open diagrams
with a trivalent vertex and on the span `Γ^{>0}` of the 3-graphs with a vertex this gives bilinear
maps `Λ × PB^{>0} → PB^{>0}` and `Λ × Γ^{>0} → Γ^{>0}`.

## Main definitions

* `Jacobi.OpenSpace.connPos`: the subspace `PB^{>0}` of the space of open diagrams.
* `Jacobi.Lambda.actOpen`: the action of `Λ` on `PB^{>0}`.
* `Jacobi.Lambda.actGraph`: the action of `Λ` on `Γ^{>0}`.
* `Jacobi.Lambda.action`: the two actions together.
-/

noncomputable section

namespace Jacobi

/-- The subspace `PB^{>0}` of the space `B` of open Jacobi diagrams over the rationals: the span
of the classes of the open diagrams whose graph is connected and has at least one trivalent
vertex. The strut, the connected open diagram without trivalent vertices, is not among these
generators. -/
def OpenSpace.connPos : Submodule ℚ (OpenSpace ℚ) :=
  Submodule.span ℚ {x | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ Nonempty D.V ∧
    x = TangleSpace.of ℚ _ D}

namespace Lambda

/-- Insertion of an element `u` of `Λ` in open diagrams, as an endomorphism of the whole space
`B`, linear in `u`: the class of an open diagram `D` goes to the class of the combination of open
diagrams with the legs of `D` whose graphs are given by the vertex action `Jacobi.Lambda.act` of
`u` on the graph of `D`. When the graph of `D` is connected and has a trivalent vertex, `u` is
inserted at one of its trivalent vertices; otherwise the class goes to zero. -/
def insertOpen : Lambda →ₗ[ℚ] OpenSpace ℚ →ₗ[ℚ] OpenSpace ℚ where
  toFun u := TangleSpace.lift
    (fun D => TangleSpace.ofGraph _ D (act D.L u (D.graph.cls ℚ)))
    (fun _ _ h => TangleSpace.ofGraph_apply_cls_iso _ (fun L _ => act L u)
      (fun _ _ _ _ e x => relabelLegs_act u e x) h)
    (fun D v _ _ hij => TangleSpace.ofGraph_apply_cls_swapSlots _ (fun L _ => act L u) D v hij)
    (fun D v w hD hvw => TangleSpace.ofGraph_apply_cls_ihx _ (fun L _ => act L u) D v w hD hvw)
    (fun _ _ _ _ _ _ _ hs _ => by rcases hs with h | h <;> cases h)
    (fun _ _ _ hs _ => by cases hs)
  map_add' u u' := TangleSpace.hom_ext fun D => by
    rw [LinearMap.add_apply, TangleSpace.lift_of, TangleSpace.lift_of, TangleSpace.lift_of,
      map_add, LinearMap.add_apply, map_add]
  map_smul' c u := TangleSpace.hom_ext fun D => by
    rw [LinearMap.smul_apply, TangleSpace.lift_of, TangleSpace.lift_of, map_smul,
      RingHom.id_apply, LinearMap.smul_apply, map_smul]

/-- The action of Vogel's algebra `Λ` on `PB^{>0}`, the span of the connected open Jacobi
diagrams that have at least one trivalent vertex, as a bilinear map `Λ × PB^{>0} → PB^{>0}`. For
`u ∈ Λ` and a connected open diagram `D` with a trivalent vertex, `u · D` is obtained by removing
a trivalent vertex of `D` and putting `u` in its place: in each diagram of `u` the legs `0, 1, 2`
are joined to what the three half-edges at the removed vertex were joined to, in their cyclic
order. The result does not depend on the vertex, because `D` is connected, and it is again a
combination of connected open diagrams with a trivalent vertex. -/
def actOpen : Lambda →ₗ[ℚ] ↥OpenSpace.connPos →ₗ[ℚ] ↥OpenSpace.connPos where
  toFun u := (insertOpen u).restrict fun x _ =>
    TangleSpace.apply_mem_of_forall_of _ (insertOpen u) OpenSpace.connPos (fun D => by
      simp only [insertOpen, LinearMap.coe_mk, AddHom.coe_mk, TangleSpace.lift_of]
      exact ofGraph_act_cls_mem _ u D) x
  map_add' u u' := LinearMap.ext fun x => Subtype.ext (by
    change insertOpen (u + u') (x : OpenSpace ℚ) = insertOpen u x + insertOpen u' x
    rw [map_add, LinearMap.add_apply])
  map_smul' c u := LinearMap.ext fun x => Subtype.ext (by
    change insertOpen (c • u) (x : OpenSpace ℚ) = c • insertOpen u x
    rw [map_smul, LinearMap.smul_apply])

/-- The action of Vogel's algebra `Λ` on `Γ^{>0}`, the span of the 3-graphs that have at least
one vertex, taken modulo AS and IHX, as a bilinear map `Λ × Γ^{>0} → Γ^{>0}`. A 3-graph is a
connected graph all of whose vertices are trivalent, with a cyclic order of the half-edges at
each vertex. For `u ∈ Λ` and a 3-graph `G`, `u · G` is obtained by removing a vertex of `G` and
putting `u` in its place: in each diagram of `u` the legs `0, 1, 2` are joined to what the three
half-edges at the removed vertex were joined to, in their cyclic order. The result does not
depend on the vertex, because `G` is connected, and it is again a combination of 3-graphs. -/
def actGraph : Lambda →ₗ[ℚ] ↥(connSubmodule ℚ Empty) →ₗ[ℚ] ↥(connSubmodule ℚ Empty) where
  toFun u := (act Empty u).restrict fun x _ => act_mem_conn u x
  map_add' u u' := LinearMap.ext fun x => Subtype.ext (by
    change act Empty (u + u') (x : Space ℚ Empty) = act Empty u x + act Empty u' x
    rw [map_add, LinearMap.add_apply])
  map_smul' c u := LinearMap.ext fun x => Subtype.ext (by
    change act Empty (c • u) (x : Space ℚ Empty) = c • act Empty u x
    rw [map_smul, LinearMap.smul_apply])

/-- The **action of Vogel's algebra `Λ` on `PB` and on `Γ`**: the pair of the bilinear maps
`Λ × PB^{>0} → PB^{>0}` and `Λ × Γ^{>0} → Γ^{>0}`. Here `PB^{>0}` is the span of the connected
open Jacobi diagrams that have a trivalent vertex and `Γ^{>0}` is the span of the 3-graphs that
have a vertex. In both cases an element `u` of `Λ` acts on a diagram `D` by removing a trivalent
vertex of `D` and putting `u` in its place: in each diagram of `u` the legs `0, 1, 2` are joined
to what the three half-edges at the removed vertex were joined to, in their cyclic order. The
result does not depend on the vertex, because `D` is connected.

See more: cdm-vassiliev-book p.223
See more: cdm-vassiliev-book p.223
Convention: over ℚ; `PB^{>0}` is `Jacobi.OpenSpace.connPos` (connected open diagrams with a trivalent vertex, so no strut) and `Γ^{>0}` is `Jacobi.connSubmodule ℚ Empty` (3-graphs with a vertex, so no circle); leg `l` of the inserted element replaces the half-edge `(v, l)` of the removed vertex `v`, no sign. -/
def action : (Lambda →ₗ[ℚ] ↥OpenSpace.connPos →ₗ[ℚ] ↥OpenSpace.connPos) ×
    (Lambda →ₗ[ℚ] ↥(connSubmodule ℚ Empty) →ₗ[ℚ] ↥(connSubmodule ℚ Empty)) :=
  (actOpen, actGraph)

end Lambda

end Jacobi
