/-
Gluing, relabelling and stabilisation of stable pointed curves.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2

/-!
# Gluing and stabilisation of stable curves

Gluing stable curves at marked points, and forgetting a marked point followed by stabilisation,
as relations between stable curves given by their normalisations.  Both results are determined up
to isomorphism, so these relations describe the maps of Deligne–Mumford spaces.

## Main definitions

* `StableNodalCurve.IsGluing`: a curve is obtained from a family of curves by gluing.
* `StableNodalCurve.IsStabilisation`: a curve is obtained by forgetting the last marked point and
  stabilising.
-/

open Set Function
open scoped Manifold

namespace StableNodalCurve

variable {g n : ℕ}

/-- The nodes of a stable curve, each as the unordered pair of its branches. -/
def nodePairs (C : StableNodalCurve g n) : Set (Sym2 C.carrier) :=
  range fun k => s((C.node k).1, (C.node k).2)

/-- The stable curve `C` **is the gluing** of the stable curves `Cs v` along the pairs `joins` of
their marked points, `leg j` becoming the `j`-th marked point: the normalisation of `C` is the
disjoint union of theirs, its nodes are theirs and one for each pair of `joins`, and its marked
points are the remaining ones, so that every marked point of a `Cs v` is joined or is a `leg j`.
With one curve and no pairs this is isomorphism after relabelling.

See more: teleman-five-lectures-tft p.5
Convention: the glued curve is given up to isomorphism, so gluing is a relation; the marked points to be joined are named by the curve and their labels. -/
def IsGluing {ι : Type} {gs ns : ι → ℕ} (C : StableNodalCurve g n)
    (Cs : ∀ v, StableNodalCurve (gs v) (ns v)) (joins : Set (Sym2 (Σ v, Fin (ns v))))
    (leg : Fin n → Σ v, Fin (ns v)) : Prop :=
  (∀ p, p ∈ range leg ∨ ∃ z ∈ joins, p ∈ z) ∧ ∃ i : ∀ v, (Cs v).carrier → C.carrier,
    (∀ v, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v) ∧ Topology.IsOpenEmbedding (i v)) ∧
    Bijective (fun p : Σ v, (Cs v).carrier => i p.1 p.2) ∧
    C.nodePairs = (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) ∪
      Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' joins ∧
    ∀ j, C.mark j = i (leg j).1 ((Cs (leg j).1).mark (leg j).2)

/-- The stable curve `C` **is the stabilisation** of `C'` after its last marked point is
forgotten.  Either nothing is contracted and `C` is `C'` without that point; or the component `P`
of the normalisation through that point is a sphere with exactly three special points, it is
removed, two branches that met `P` at two of its points become one node, and a branch that met
`P` takes the label of the other marked point of `P`.

See more: teleman-structure-2d-semi p.14
Convention: the stabilised curve is given up to isomorphism, so stabilisation is a relation. -/
def IsStabilisation (C' : StableNodalCurve g (n + 1)) (C : StableNodalCurve g n) : Prop :=
  ∃ i : C.carrier → C'.carrier, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i ∧ Topology.IsOpenEmbedding i ∧
    ((Surjective i ∧ C'.nodePairs = Sym2.map i '' C.nodePairs ∧
        ∀ j, C'.mark (Fin.castSucc j) = i (C.mark j)) ∨
      ∃ P : Set C'.carrier, P = connectedComponent (C'.mark (Fin.last n)) ∧
        Surface.genus (connectedComponent (C'.mark (Fin.last n))) = 0 ∧
        ((range C'.mark ∪ C'.branchSet) ∩ P).ncard = 3 ∧ range i = Pᶜ ∧
        Sym2.map i '' C.nodePairs = {z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ P} ∪
          {z | ∃ a b p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ a ∉ P ∧ b ∉ P ∧
            s(a, p) ∈ C'.nodePairs ∧ s(b, q) ∈ C'.nodePairs ∧ z = s(a, b)} ∧
        ∀ j, (C'.mark (Fin.castSucc j) ∉ P ∧ i (C.mark j) = C'.mark (Fin.castSucc j)) ∨
          (C'.mark (Fin.castSucc j) ∈ P ∧ ∃ p ∈ P, s(i (C.mark j), p) ∈ C'.nodePairs))

end StableNodalCurve
