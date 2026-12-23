/-
The pieces of a 3-manifold around the vertices of a generic cell decomposition.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.SliceValue
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Caltrops

In a generic cell decomposition of a 3-manifold four edges, six faces and four chambers meet at
every vertex, as at the barycentre of a tetrahedron.  The tetrahedron with its corners cut off is a
caltrop.  Glued along the discs at the corners, the caltrops form a neighbourhood of all vertices
and edges.

## Main definitions

* `Topology.CWComplex.IsGeneric`: generic cell decompositions.
* `StateSum.caltrop`: the caltrop, with the discs `StateSum.caltropCap` and the rest of its boundary
  `StateSum.caltropSphere`.
* `Topology.CWComplex.CaltropDecomposition`: a neighbourhood of the vertices and edges, cut into
  caltrops.
* `StateSum.tunneledCaltrop`: the caltrop without six tunnels.
* `ModularFunctor.tunneledCaltropCoeff`: the coefficients of its value.
-/

open Set Topology ModularFunctor.LabelSet TensorProduct
open scoped DirectSum

noncomputable section

namespace StateSum

/-- The dimension of the cell through a point of the model: the number of coordinates that are not
minimal.  The vertex of the model is the barycentre. -/
def modelStratum (y : Fin 4 → ℝ) : ℕ := 4 - (Finset.univ.filter fun i => ∀ j, y i ≤ y j).card

/-- The model around an inner point of a 3-manifold: the 3-space of all points with coordinate sum
`1`. -/
def modelPlane : Set (Fin 4 → ℝ) := {y | ∑ i, y i = 1}

/-- The model around a boundary point: one of the four open chambers is taken away. -/
def halfModel : Set (Fin 4 → ℝ) := {y | ∑ i, y i = 1 ∧ ∃ j ≠ 0, y j ≤ y 0}

/-- The two models. -/
def chartModel : Set (Set (Fin 4 → ℝ)) := {modelPlane, halfModel}

/-- The caltrop: a tetrahedron with its corners cut off. -/
def caltrop : Set (Fin 4 → ℝ) := {y | ∑ i, y i = 1 ∧ ∀ i, 0 ≤ y i ∧ y i ≤ 2 / 3}

/-- The disc at which the corner `i` is cut off. -/
def caltropCap (i : Fin 4) : Set (Fin 4 → ℝ) := {y ∈ caltrop | y i = 2 / 3}

/-- The rest of the boundary of the caltrop, a sphere with four holes. -/
def caltropSphere : Set (Fin 4 → ℝ) := {y ∈ caltrop | ∃ i, y i = 0}

/-- The rim of a disc. -/
def capRim (i : Fin 4) : Set (Fin 4 → ℝ) := caltropCap i ∩ caltropSphere

/-- The two discs that the tunnel `t` joins. -/
def tunnelEnds : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (2, 3), (1, 3), (1, 2)]

/-- The tunnel `t`, which runs along an edge of the tetrahedron. -/
def tunnel (t : Fin 6) : Set (Fin 4 → ℝ) :=
  {y ∈ caltrop | ∀ k, k ≠ (tunnelEnds t).1 → k ≠ (tunnelEnds t).2 → |y k - 1 / 18| < 1 / 36}

/-- The caltrop without its six tunnels. -/
def tunneledCaltrop : Set (Fin 4 → ℝ) := caltrop \ ⋃ t, tunnel t

/-- The three tunnels that end at a disc, in their order around it. -/
def capTunnels : Fin 4 → Fin 3 → Fin 6 := ![![0, 1, 2], ![0, 4, 5], ![3, 1, 5], ![3, 4, 2]]

end StateSum

namespace Topology.CWComplex

open StateSum

/-- Around every point the cells look like those of one of the two models. -/
def IsGeneric (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] : Prop :=
  ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∃ S ∈ chartModel, ∃ W : Set S, IsOpen W ∧
    ∃ e : U ≃ₜ W, ∀ (x : U) (n : ℕ), (x : X) ∈ ⋃ i : RelCWComplex.cell (univ : Set X) n,
      RelCWComplex.openCell (C := univ) n i ↔ modelStratum (e x).1.1 = n

/-- A closed neighbourhood of the vertices and edges of `X`, put together from one caltrop around
each vertex.  An edge leaves a caltrop through a disc, and the caltrops at its two ends are glued
there.

See more: standard textbooks -/
structure CaltropDecomposition (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] where
  /-- The caltrop around a vertex. -/
  embed : RelCWComplex.cell (univ : Set X) 0 → (Fin 4 → ℝ) → X
  /-- The edge that leaves through a disc, with the end at which it does so. -/
  ends : RelCWComplex.cell (univ : Set X) 0 × Fin 4 ≃ RelCWComplex.cell (univ : Set X) 1 × Fin 2
  /-- Caltrops are embedded continuously. -/
  continuousOn_embed : ∀ v, ContinuousOn (embed v) caltrop
  /-- They are embedded injectively, apart from their discs. -/
  injOn_embed : ∀ v, InjOn (embed v) (caltrop \ ⋃ i, caltropCap i)
  /-- They meet one another, and themselves, only in discs on a common edge. -/
  embed_eq_embed : ∀ v w, ∀ y ∈ caltrop, ∀ y' ∈ caltrop, embed v y = embed w y' →
    (v = w ∧ y = y') ∨ ∃ i j, y ∈ caltropCap i ∧ y' ∈ caltropCap j ∧ (v, i) ≠ (w, j) ∧
      (ends (v, i)).1 = (ends (w, j)).1
  /-- The cells of `X` cut a caltrop like those of the model. -/
  embed_stratum : ∀ v, ∀ y ∈ caltrop, ∀ n, embed v y ∈ ⋃ i : RelCWComplex.cell (univ : Set X) n,
    RelCWComplex.openCell (C := univ) n i ↔ modelStratum y = n
  /-- The vertex is the centre of its caltrop. -/
  embed_vertex : ∀ v, embed v (fun _ => 1 / 4) ∈ RelCWComplex.openCell (C := univ) 0 v
  /-- The edge that leaves through a disc goes through the centre of the disc. -/
  embed_edge : ∀ v i, ∀ y ∈ caltropCap i, modelStratum y = 1 →
    embed v y ∈ RelCWComplex.openCell (C := univ) 1 (ends (v, i)).1
  /-- The two discs on an edge are glued, and so are their rims. -/
  glue : ∀ v i w j, (ends (v, i)).1 = (ends (w, j)).1 →
    embed v '' caltropCap i = embed w '' caltropCap j ∧ embed v '' capRim i = embed w '' capRim j
  /-- All vertices and edges are covered. -/
  oneSkeleton_subset : ∀ n ≤ 1, ∀ e : RelCWComplex.cell (univ : Set X) n,
    RelCWComplex.openCell (C := univ) n e ⊆ ⋃ v, embed v '' caltrop
  /-- The boundary consists of the spheres with four holes. -/
  frontier_neighborhood : frontier (⋃ v, embed v '' caltrop) = ⋃ v, embed v '' caltropSphere

namespace CaltropDecomposition

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- The neighbourhood formed by all caltrops. -/
def neighborhood (C : CaltropDecomposition X) : Set X := ⋃ v, C.embed v '' caltrop

/-- The curve around an edge on the boundary of the neighbourhood. -/
def edgeCurve (C : CaltropDecomposition X) (e : RelCWComplex.cell (univ : Set X) 1) : Set X :=
  C.embed (C.ends.symm (e, 0)).1 '' capRim (C.ends.symm (e, 0)).2

/-- The circle in which a face meets the boundary of the neighbourhood. -/
def attachingCircle (C : CaltropDecomposition X) (f : RelCWComplex.cell (univ : Set X) 2) :
    Set X :=
  RelCWComplex.openCell (C := univ) 2 f ∩ frontier C.neighborhood

end CaltropDecomposition

end Topology.CWComplex

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

/-- A surface whose boundary circles come in pairs, one pair for each face, with dual labels on the
two circles of a pair. -/
def faceLabel {Y : ExtendedSurface} {F : Type} (κ : Y.boundaryIndex ≃ F × Fin 2) (l : F → L) :
    LabeledExtendedSurface L :=
  ⟨Y, fun k => ![l (κ k).1, dual (l (κ k).1)] (κ k).2⟩

/-- The component of a vector at the trivial labels. -/
def faceComponent (V : ModularFunctor L) {Y : ExtendedSurface} {F : Type}
    (κ : Y.boundaryIndex ≃ F × Fin 2) :
    (⨁ l : F → L, V.space (faceLabel κ l)) →ₗ[ℂ] V.space (faceLabel κ fun _ => one) :=
  DirectSum.component ℂ (F → L) (fun l => V.space (faceLabel κ l)) fun _ => one

/-- The labels of the disc `c` of the tunneled caltrop, which has three holes: `m` on the tunnels
and `n` on the rims. -/
def capLabel (m : Fin 6 → L) (n : Fin 4 → L) (c : Fin 4) : Fin 4 → L :=
  Fin.cons (dual (n c)) fun k => if c = (StateSum.tunnelEnds (StateSum.capTunnels c k)).2
    then dual (m (StateSum.capTunnels c k)) else m (StateSum.capTunnels c k)

/-- The space of the boundary of the tunneled caltrop without the walls of the tunnels, cut into the
outer sphere with four holes and four discs with three holes each. -/
abbrev tunneledCaltropCoeff (V : ModularFunctor L) (Q : StandardSurface 4) (m : Fin 6 → L)
    (n : Fin 4 → L) : Type :=
  (V.space (Q.labeled n)) ⊗[ℂ] (⨂[ℂ] c, ((V.space (Q.labeled (capLabel m n c))) : Type))

end ModularFunctor
