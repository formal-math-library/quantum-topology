/-
Arcs that cannot be drawn on the sphere: the codes of virtual links as raw codes.
-/
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.Diagram.ExampleCodes

/-!
# Arcs that are not the arcs of a planar code

The arc tables of the virtual Hopf link and of the virtual trefoil pair the ends of strands at
their crossings, but the pictures they describe lie on a torus and not on the sphere.  This file
records them as raw codes, shows that Euler's formula for the sphere fails for them, and states
what this means for diagram codes: no planar code has these arcs.

## Main definitions

* `Diagram.RawPD.virtualHopf`, `Diagram.RawPD.virtualTrefoil`: the raw codes of the virtual Hopf
  link and of the virtual trefoil.

## Main statements

* `Diagram.PD.IsPlanar.faceCount_eq`: the arcs of a planar code satisfy Euler's formula for the
  sphere, `faceCount edge _ = n + 2 * pieceCount edge`.
* `Diagram.PD.IsPlanar.arcs_ne`, `Diagram.PD.IsPlanar.not_heq_edge`,
  `Diagram.PD.IsPlanar.exists_edge_ne`: a planar code does not have arcs for which Euler's
  formula fails; three ways to say that a code has given arcs.
* `Diagram.Example.faceCount_virtualHopfEdge_ne`, `Diagram.Example.faceCount_virtualTrefoilEdge_ne`:
  Euler's formula fails for the two tables.
* `Diagram.PD.IsPlanar.toRaw_ne_virtualHopf`, `Diagram.PD.IsPlanar.toRaw_ne_virtualTrefoil`: the
  two raw codes are not the raw codes of planar codes.
-/

namespace Diagram

/-! ### Planar codes and Euler's formula for their arcs -/

namespace PD

/-- **The arcs of a planar code satisfy Euler's formula for the sphere.** -/
theorem IsPlanar.faceCount_eq {D : PD} (hD : D.IsPlanar) :
    faceCount D.edge D.edge_edge = D.numCrossings + 2 * pieceCount D.edge := by
  have h1 : faceCount D.edge D.edge_edge = D.numFaces := RawPD.faceCount_edge D.toRaw
  have h2 : pieceCount D.edge = D.numPieces :=
    (RawPD.pieceCount_edge D.toRaw).trans D.numPieces_toRaw
  rw [h1, h2]
  exact hD

/-- The raw code of a planar code is planar. -/
theorem IsPlanar.toRaw {D : PD} (hD : D.IsPlanar) : D.toRaw.IsPlanar := by
  change D.toRaw.numFaces = D.toRaw.numCrossings + 2 * D.toRaw.numPieces
  rw [numFaces_toRaw, numPieces_toRaw]
  exact hD

/-- A planar code does not have arcs for which Euler's formula for the sphere fails: its arcs
are not equal to such arcs `e`, as functions on the ends at the same number of crossings. -/
theorem IsPlanar.not_heq_edge {D : PD} (hD : D.IsPlanar) {n : ℕ}
    {e : Fin n × ZMod 4 → Fin n × ZMod 4} {h : ∀ d, e (e d) = d}
    (hne : faceCount e h ≠ n + 2 * pieceCount e) (hn : D.numCrossings = n) : ¬HEq D.edge e := by
  intro he
  subst hn
  obtain rfl := eq_of_heq he
  exact hne hD.faceCount_eq

/-- A planar code does not have arcs for which Euler's formula for the sphere fails: the pair of
its number of crossings and its arcs is not the pair of `n` and such arcs `e`. -/
theorem IsPlanar.arcs_ne {D : PD} (hD : D.IsPlanar) {n : ℕ}
    {e : Fin n × ZMod 4 → Fin n × ZMod 4} {h : ∀ d, e (e d) = d}
    (hne : faceCount e h ≠ n + 2 * pieceCount e) :
    (⟨D.numCrossings, D.edge⟩ : Σ m : ℕ, (Fin m × ZMod 4 → Fin m × ZMod 4)) ≠ ⟨n, e⟩ := by
  intro heq
  obtain ⟨hn, he⟩ := Sigma.mk.inj_iff.mp heq
  exact hD.not_heq_edge hne hn he

/-- A planar code with `n` crossings does not have arcs for which Euler's formula for the sphere
fails: at some end its arc differs from the arc of the table `e`. -/
theorem IsPlanar.exists_edge_ne {D : PD} (hD : D.IsPlanar) {n : ℕ}
    {e : Fin n × ZMod 4 → Fin n × ZMod 4} {h : ∀ d, e (e d) = d}
    (hne : faceCount e h ≠ n + 2 * pieceCount e) (hn : D.numCrossings = n) :
    ∃ d : D.Dart, ((D.edge d).1.val, (D.edge d).2) ≠
      ((e (Fin.cast hn d.1, d.2)).1.val, (e (Fin.cast hn d.1, d.2)).2) := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  subst hn
  refine hD.not_heq_edge hne rfl (heq_of_eq (funext fun d => ?_))
  have h1 := Prod.mk.inj (hall d)
  exact Prod.ext (Fin.ext h1.1) h1.2

end PD

/-! ### The two virtual tables -/

namespace Example

/-- Euler's formula for the sphere fails for the arcs of the virtual Hopf link: one crossing and
one face, where the sphere needs three. -/
theorem faceCount_virtualHopfEdge_ne (h : ∀ d, virtualHopfEdge (virtualHopfEdge d) = d) :
    faceCount virtualHopfEdge h ≠ 1 + 2 * pieceCount virtualHopfEdge :=
  (by decide : faceCount virtualHopfEdge virtualHopfEdge_edge ≠
    1 + 2 * pieceCount virtualHopfEdge)

/-- The arcs of the virtual Hopf link bound one face. -/
theorem faceCount_virtualHopfEdge (h : ∀ d, virtualHopfEdge (virtualHopfEdge d) = d) :
    faceCount virtualHopfEdge h = 1 :=
  (by decide : faceCount virtualHopfEdge virtualHopfEdge_edge = 1)

/-- Euler's formula for the sphere fails for the arcs of the virtual trefoil: two crossings and
two faces, where the sphere needs four. -/
theorem faceCount_virtualTrefoilEdge_ne
    (h : ∀ d, virtualTrefoilEdge (virtualTrefoilEdge d) = d) :
    faceCount virtualTrefoilEdge h ≠ 2 + 2 * pieceCount virtualTrefoilEdge :=
  (by decide : faceCount virtualTrefoilEdge virtualTrefoilEdge_edge ≠
    2 + 2 * pieceCount virtualTrefoilEdge)

/-- The arcs of the virtual trefoil bound two faces. -/
theorem faceCount_virtualTrefoilEdge (h : ∀ d, virtualTrefoilEdge (virtualTrefoilEdge d) = d) :
    faceCount virtualTrefoilEdge h = 2 :=
  (by decide : faceCount virtualTrefoilEdge virtualTrefoilEdge_edge = 2)

end Example

namespace RawPD

/-- The raw code of the virtual Hopf link: one crossing, each of whose two strands closes up on
itself. -/
def virtualHopf : RawPD :=
  ⟨1, Example.virtualHopfEdge, Example.virtualHopfEdge_edge, Example.virtualHopfEdge_ne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The raw code of the virtual trefoil: one component through two crossings, which it meets in
the order first, second, first, second. -/
def virtualTrefoil : RawPD :=
  ⟨2, Example.virtualTrefoilEdge, Example.virtualTrefoilEdge_edge, Example.virtualTrefoilEdge_ne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The raw code of the virtual Hopf link is not planar. -/
theorem virtualHopf_not_isPlanar : ¬virtualHopf.IsPlanar := by decide

/-- The raw code of the virtual trefoil is not planar. -/
theorem virtualTrefoil_not_isPlanar : ¬virtualTrefoil.IsPlanar := by decide

end RawPD

namespace PD

/-- The raw code of the virtual Hopf link is not the raw code of a planar code. -/
theorem IsPlanar.toRaw_ne_virtualHopf {D : PD} (hD : D.IsPlanar) :
    D.toRaw ≠ RawPD.virtualHopf := fun h =>
  RawPD.virtualHopf_not_isPlanar (h ▸ hD.toRaw)

/-- The raw code of the virtual trefoil is not the raw code of a planar code. -/
theorem IsPlanar.toRaw_ne_virtualTrefoil {D : PD} (hD : D.IsPlanar) :
    D.toRaw ≠ RawPD.virtualTrefoil := fun h =>
  RawPD.virtualTrefoil_not_isPlanar (h ▸ hD.toRaw)

end PD

end Diagram
