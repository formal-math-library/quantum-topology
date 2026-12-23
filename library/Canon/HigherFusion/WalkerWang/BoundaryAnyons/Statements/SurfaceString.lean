/-
String operators on the surface of a cellulated three-manifold.
-/
import Canon.LatticeConjectures.WalkerWang

/-!
# String operators on the surface

A string operator of the Walker–Wang model lays a string along a path and fuses it into the edges.
Just above the surface of a lattice with smooth boundary the path threads no two-cell. Such a path
is an arc of a closed curve, or the whole of it, on the boundary of the thickened one-skeleton that
is disjoint from the curves of the two-cells.

The string is laid as for a plaquette operator, by moving its open end along the path, see
`Canon.FusionTheory.WalkerWang`: the end slides round the corners of the vertices by F-moves and
swings over or under their legs by exchanges. Where an open string begins and ends, in the middle
of two edges, the junctions at its ends are left alone, and each of these edges keeps the label of
the side that the string covers. The vertices beyond, its source and its target, then see a new
label on one leg.

## Main definitions

* `FurtherNotions.WalkerWang.SurfaceString`: the paths of strings.
* `FurtherNotions.WalkerWang.SurfaceString.IsNonseparating`: closed paths that cut no surface in two.
* `FurtherNotions.WalkerWang.SurfaceString.op`: the string operator `W^s` of a path.
-/

open CombinatorialMapB LatticeConjectures

-- the steps act on states and junctions, whose types need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

universe u

/-- A path along which a string threads no two-cell, as it does just above the surface. It runs on
the boundary of the thickened one-skeleton, from the middle of one edge to that of another,
disjoint from the curves of the two-cells.

The path comes with a simple closed curve of which it is an arc: it follows the curve `none` of
`curves` from its start to the point `stop`. The other curves of `curves` are those of the
two-cells (`isSubsystem`), and no curve runs along an edge twice (`once`), so there are no strings
in a lattice in which a two-cell does so. If the path stops where it starts, it is the whole closed
curve.

The source and the target are the vertices beyond the ends of the path, at which the string leaves
a defect.

See more: kbs-three-dimensional-topological p.35 ; kbs-three-dimensional-topological p.23
Convention: the path threads no two-cell, so it lies just above the boundary or within one three-cell; it is an arc of a simple closed curve, or all of it, and no curve runs along an edge twice; drawn on the boundary of the thickened one-skeleton, upper sheet over, lower under. -/
structure SurfaceString {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
    {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) where
  /-- The curves of the two-cells and one more closed curve, `none`, on which the path lies. -/
  curves : PlaquetteCurves Γ (Option P)
  /-- The point, in the middle of an edge, at which the path ends. -/
  stop : Γ.SidePoint curves.mid curves.corner
  /-- The vertex behind the start of the path. -/
  source : V
  /-- The vertex ahead of its end. -/
  target : V
  /-- The two-cells that pass the source. -/
  sourceCells : Set P
  /-- The two-cells that pass the target. -/
  targetCells : Set P
  isSubsystem : ∃ f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
      Fin (Γ.sidePoints curves.mid curves.corner d c top),
    let φ : Γ.SidePoint L.mid L.corner → Γ.SidePoint curves.mid curves.corner := fun x =>
      ⟨x.1, x.2.1, x.2.2.1, f _ _ _ x.2.2.2⟩
    (∀ x, φ (L.chord x) = curves.chord (φ x)) ∧ (∀ x, φ (joinPoint x) = joinPoint (φ x)) ∧
      ∀ p, φ (L.start p) = curves.start (some p)
  once : ∀ q, ∀ x ∈ curves.loop q, ∀ y ∈ curves.loop q, x.2.1 = false → y.2.1 = false →
    Γ.edge x.1 = Γ.edge y.1 → x = y
  stop_mem : stop ∈ curves.loop none
  stop_mid : stop.2.1 = false
  source_eq : source = Γ.vert (Γ.flip (curves.start none).1)
  target_eq : target = Γ.vert stop.1
  mem_sourceCells : ∀ p, p ∈ sourceCells ↔ source ∈ L.plaquetteVertices p
  mem_targetCells : ∀ p, p ∈ targetCells ↔ target ∈ L.plaquetteVertices p

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P}

namespace SurfaceString

variable (C : SurfaceString L)

/-- The path is a whole closed curve, and this curve does not separate the surface on which it lies:
cutting along it leaves the number of pieces the same. On a torus, such as the boundary of the solid
torus, these are the closed curves that cannot be contracted on the surface.

See more: kbs-three-dimensional-topological p.23 ; kbs-three-dimensional-topological p.34
Convention: on a boundary torus a simple closed curve is non-contractible on the surface exactly when it does not separate it; one that bounds a disc inside the manifold counts as well. -/
def IsNonseparating : Prop :=
  C.stop = C.curves.start none ∧
    Nat.card (Quot C.curves.AreAdjacent) = Nat.card (Quot L.AreAdjacent)

/-- The points at which the string enters a hexagon, in order: from the start of its curve to the
last one before `stop`. If the string ends where it starts, it runs once round the curve. -/
noncomputable def points : List (Γ.SidePoint C.curves.mid C.curves.corner) :=
  C.curves.start none :: (C.curves.loop none).tail.takeWhile fun x => x ≠ C.stop

/-- The vertices that the string passes. -/
noncomputable def vertices : Finset V := (C.points.map fun x => Γ.vert x.1).toFinset

variable (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- The matrix of one step on the states of the vertices of the string and the junction at its
moving end: a slide changes the state of its vertex and the junction, a swing the junction alone.
There are no other steps, as the string runs along each edge at most once. -/
noncomputable def stepMatrix (s : M) : LoopStep D →
    Matrix ((C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ
  | Sum.inl (Sum.inl d) => Matrix.of fun X' X =>
      if h : Γ.vert d ∈ C.vertices then
        if ∀ w, w ≠ ⟨Γ.vert d, h⟩ → X'.1 w = X.1 w then
          T.slideMatrix Γ b s d (X'.1 ⟨Γ.vert d, h⟩, X'.2) (X.1 ⟨Γ.vert d, h⟩, X.2)
        else 0
      else 0
  | Sum.inl (Sum.inr (d, top, back)) => Matrix.of fun X' X =>
      if X'.1 = X.1 then T.crossMatrix B Γ b s d top back X'.2 X.2 else 0
  | Sum.inr _ => 1

/-- The operator `W^s` of the path: it lays a string with label `s` along the path and fuses it
into the edges. Its entry from the configuration `c` to `c'` vanishes unless they agree at the
edges that the string does not run along and at the vertices that it does not pass. Then it is the
sum, over the states of `c` and of `c'` at the vertices of the string and over the junctions at its
two ends, of the entries of the product of all steps. If the path is a whole closed curve, the two
ends are joined, so the two junctions agree. The operator is zero on configurations that are not
admissible at some vertex of the string.

See more: kbs-three-dimensional-topological p.32 ; kbs-three-dimensional-topological p.35 ; kbs-three-dimensional-topological p.30
Convention: framed by the surface, top over (exchange R), bottom under; an edge at an open end gets the label of the side that the string covers, and the end is the sum of the basis junctions, one without multiplicities; zero unless the vertices passed are admissible; b gives the vertex bases. -/
noncomputable def op (s : M) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun c' c =>
      if (∀ e, (∀ x ∈ C.stop :: C.points, x.2.1 = false → Γ.edge x.1 ≠ e) →
            T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
          ∀ v, v ∉ C.vertices → c' (Sum.inr v) = c (Sum.inr v) then
        ∑ X' : C.vertices → Σ a b c, T.V a b c, ∑ X : C.vertices → Σ a b c, T.V a b c,
          if ∀ (w : C.vertices) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
              T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w) then
            ∑ ψ' : Σ a b c, T.V a b c, ∑ ψ : Σ a b c, T.V a b c,
              if C.stop = C.curves.start none → ψ' = ψ then
                (((C.points.flatMap fun x => C.curves.chordSteps b x (C.curves.chord x)).map
                  (C.stepMatrix T B b s)).reverse).prod (X', ψ') (X, ψ)
              else 0
          else 0
      else 0)

end SurfaceString

end FurtherNotions.WalkerWang
