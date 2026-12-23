/-
Planar algebras whose operations depend only on the wiring diagrams.
-/
import Canon.BarNatan.PlanarAlgebra
import Canon.Lemmas.BarNatan.OrientedPlanarArcDiagram

/-!
# Planar algebras through wiring diagrams

The planar algebras of this library that come from tangles and from complexes of cobordisms have
operations that depend only on the wiring diagram of a planar arc diagram: on the pairing of its
marked points by its arcs and on the number of its closed arcs, not on the regions in which the
closed arcs and the pieces not joined to the rest lie.  This file packages such families of
operations, indexed by planar wiring diagrams, with the unit law and associativity stated for the
composition of wiring diagrams, and shows that forgetting the regions turns them into planar
algebras.  It also regards a planar algebra as an oriented one, by forgetting the directions of
the arcs of the diagrams.

## Main definitions

* `BarNatan.WiringAlgebra`: operations of the planar wiring diagrams.
* `BarNatan.WiringAlgebra.toPlanarAlgebraB`: the planar algebra that they give.
* `BarNatan.PlanarAlgebraB.toOriented`: a planar algebra regarded as an oriented planar algebra.
-/

namespace BarNatan

universe u

/-- The wiring diagram of the result of placing diagrams into the holes of a diagram is the
composition of the wiring diagrams. -/
theorem PlanarArcDiagram.IsSubst.toArcDiagram_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {ls : ∀ i, κ i → ℕ} {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {D : PlanarArcDiagram ι ks k} {E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)}
    {τ : (Σ i, κ i) ≃ ι'} {F : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    (h : D.IsSubst E τ F) :
    F.toArcDiagram = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex τ := by
  obtain ⟨d, e, f, rfl, he, rfl, h⟩ := h
  obtain rfl : (fun i => PlanarArcDiagram.mk (e i)) = E := funext he
  exact h.1

/-- Sets `P k`, one for every number `k` of boundary points, together with an operation `op D`
for every planar wiring diagram `D`, which takes an element of `P (ks i)` for every hole `i` of
`D` and gives an element of `P k`.  The radial diagrams act as identities, and the operation of
the wiring diagram obtained by placing diagrams `E i` into the holes of `D`, its holes being
numbered hole after hole of `D`, is the operation of `D` applied to the results of the
operations of the `E i`. -/
structure WiringAlgebra (P : ℕ → Type u) where
  /-- The operation of a planar wiring diagram. -/
  op : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k),
    D.IsDrawable → (∀ i, P (ks i)) → P k
  /-- The radial diagrams act as identities. -/
  op_radial : ∀ (k : ℕ) (h : (ArcDiagram.radial k).IsDrawable) (x : P k),
    op (ArcDiagram.radial k) h (fun _ => x) = x
  /-- Associativity: placing diagrams into the holes of a diagram composes the operations. -/
  op_subst : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ} (E : ∀ i, ArcDiagram (Fin (e i)) (ls i) (ks i))
    (hE : ∀ i, (E i).IsDrawable) (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable)
    (x : ∀ i j, P (ls i j)),
    op ((D.subst E).reindex finSigmaFinEquiv) h
        (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      op D hD fun i => op (E i) (hE i) (x i)

namespace WiringAlgebra

variable {P : ℕ → Type u}

/-- The operations depend on the wiring diagram only, not on the proof that it is planar. -/
theorem op_congr (A : WiringAlgebra P) {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    {D D' : ArcDiagram (Fin d) ks k} (h : D = D') (hD : D.IsDrawable) (hD' : D'.IsDrawable)
    (x : ∀ i, P (ks i)) : A.op D hD x = A.op D' hD' x := by
  subst h
  rfl

/-- Operations of the planar wiring diagrams give a planar algebra: a planar arc diagram acts
through its wiring diagram, whatever its regions. -/
def toPlanarAlgebraB (A : WiringAlgebra P) : PlanarAlgebraB P where
  op D x := A.op D.toArcDiagram D.planar x
  op_radial k D h x :=
    (A.op_congr h D.planar (h ▸ D.planar) fun _ => x).trans (A.op_radial k (h ▸ D.planar) x)
  op_subst D _ _ E F h x :=
    (A.op_congr h.toArcDiagram_eq F.planar (h.toArcDiagram_eq ▸ F.planar) _).trans
      (A.op_subst D.toArcDiagram D.planar (fun i => (E i).toArcDiagram) (fun i => (E i).planar)
        (h.toArcDiagram_eq ▸ F.planar) x)

theorem toPlanarAlgebra_op (A : WiringAlgebra P) {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) (x : ∀ i, P (ks i)) :
    A.toPlanarAlgebraB.op D x = A.op D.toArcDiagram D.planar x :=
  rfl

end WiringAlgebra

namespace PlanarAlgebraB

variable {P : ℕ → Type u}

/-- A planar algebra regarded as an oriented planar algebra: the set attached to a string `s` of
in and out symbols is the set `P s.length` attached to its length, and an oriented planar arc
diagram acts as the planar arc diagram that it becomes when the directions of its arcs are
forgotten. -/
def toOriented (A : PlanarAlgebraB P) : OrientedPlanarAlgebra fun s => P s.length where
  op D x := A.op D.toPlanarArcDiagram x
  op_radial s D h x := A.op_radial s.length D.toPlanarArcDiagram h x
  op_subst D _ _ E F h x :=
    A.op_subst D.toPlanarArcDiagram (fun i => (E i).toPlanarArcDiagram) F.toPlanarArcDiagram
      h.toPlanarArcDiagram_isSubst x

/-- The oriented planar algebra `A.toOriented` is `A` regarded as an oriented planar algebra. -/
theorem isOrientedForm_toOriented (A : PlanarAlgebraB P) : A.IsOrientedForm A.toOriented :=
  fun _ _ => rfl

end PlanarAlgebraB

end BarNatan
