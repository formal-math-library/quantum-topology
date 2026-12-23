/-
Pairs of point excitations in Walker–Wang models.
-/
import Canon.LatticeConjectures.WalkerWang.Hamiltonian
import Canon.FurtherTheorems.WalkerWang
import Canon.FurtherNotions.BoundaryStrings.SurfacePath

/-!
# Point excitations of Walker–Wang models

A point excitation is a vertex whose term of the Hamiltonian is violated. An open string makes a
pair of them, one at each end. They are deconfined if the string commutes with the Hamiltonian
except at its ends and if all strings of its type cost energy at their ends only, however far apart
these are.

## Main definitions

* `FurtherNotions.BoundaryStrings.StringPath.IsOpenPath`: the paths from one vertex to another.
* `FurtherNotions.BoundaryStrings.CommutesExceptAt`: the operators that commute with the terms of the
  Hamiltonian except at two given vertices.
* `FurtherNotions.BoundaryStrings.CreatesExcitations`: the operators that make a pair of point
  excitations at two given vertices.
* `FurtherNotions.BoundaryStrings.HasEnergyAtEndsOnly`: the types of strings whose energy does not grow
  with their length.
* `FurtherNotions.BoundaryStrings.CreatesDeconfinedExcitations`: the operators that make a pair of
  deconfined point excitations.
-/

open LatticeConjectures FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings

universe u

/-- The path is open and leads from one vertex to another. These are the paths whose strings make a
pair of excitations (`FurtherNotions.BoundaryStrings.StringPath.exists_createsExcitations_op_iff`).

See more: kbs-three-dimensional-topological p.14 ; kbs-three-dimensional-topological p.35
Convention: a path connecting A to B, which differ: they are the vertices beyond its two ends. -/
def StringPath.IsOpenPath {D V E F Q : Type*} [Finite D] [DecidableEq D]
    {Γ : CombinatorialMapB D V E F} {K : PlaquetteCurves Γ Q} (C : StringPath K) : Prop :=
  C.stop ≠ C.start ∧ C.source ≠ C.target

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}

/-- The operator `W` commutes with the terms of the Walker–Wang Hamiltonian except at the vertices
`u` and `v`: with those of all other vertices and of all two-cells that pass neither `u` nor `v`. In
the toric code the product of the operators `σ^x` of some edges has this property if and only if an
even number of these edges meets each vertex other than `u` and `v`, as for the edges of a path
between them (`FurtherNotions.BoundaryStrings.commutesExceptAt_edgeFlip_iff`).

See more: kbs-three-dimensional-topological p.14
Convention: u and v are the end points; the terms of the two-cells that pass them, which contain their vertex terms, are excepted too. -/
structure CommutesExceptAt (L : PlaquetteCurves Γ P) (T : FusionTheory M) (B : T.Braiding)
    (b : {dir : E → D // Γ.IsBranching dir})
    (W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) (u v : V) : Prop where
  vertexProj : ∀ w, w ≠ u → w ≠ v → Commute W (T.vertexProj Γ b w)
  plaquetteOp : ∀ p, u ∉ L.plaquetteVertices p → v ∉ L.plaquetteVertices p →
    Commute W (L.plaquetteOp T B b p)

/-- The operator `W` makes a pair of point excitations at the vertices `u` and `v`, the two ends of
one string. On the ground states it is, up to a factor, the operator of a string that is laid along
an open path between them. The path is drawn in a family `K` of disjoint curves that contains the
curves `L` of the two-cells. In the state that `W` makes of any ground state the vertex terms of `u`
and `v` are violated and those of all other vertices are not. For the toric code and the semion
model these are the source's vertex defects: `B_v = -1` at `u` and `v` and `B_v = 1` at all other
vertices (`FurtherNotions.BoundaryStrings.CreatesExcitations.vertexProj_apply_signTheory`). If no
two-cell runs along an edge twice, the operator of an open string with a label other than the unit
makes such a pair at its two ends and at no other vertices
(`FurtherNotions.BoundaryStrings.StringPath.createsExcitations_op_iff`).

See more: kbs-three-dimensional-topological p.14 ; kbs-three-dimensional-topological p.7 ; kbs-three-dimensional-topological p.32
Convention: violated: the vertex projection does not fix the state (toric code: B_v = -1), as a non-abelian string may leave an admissible part; nothing is asked of plaquettes, as a confined string violates those along it; W is free on states that are no ground states; no violation if 0 is the only one. -/
def CreatesExcitations (L : PlaquetteCurves Γ P) (T : FusionTheory M) (B : T.Braiding)
    (b : {dir : E → D // Γ.IsBranching dir})
    (W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) (u v : V) : Prop :=
  (∃ (n : ℕ) (K : PlaquetteCurves Γ (Fin n)) (i : P → Fin n) (C : StringPath K) (s : M) (a : ℂ),
    (∃ f, IsSubsystem i L K f) ∧ C.IsOpenPath ∧ s(u, v) = s(C.source, C.target) ∧
      ∀ Ω ∈ L.groundSpace T B b, W Ω = a • C.op T B b s Ω) ∧
    ∀ Ω ∈ L.groundSpace T B b, Ω ≠ 0 → ∀ w, T.vertexProj Γ b w (W Ω) ≠ W Ω ↔ w = u ∨ w = v

/-- The path `C` runs just above the boundary surface of the lattice `S` (`w = true`) or in its bulk
(`w = false`). -/
def StringPath.RunsIn {X Q : Type*} [TopologicalSpace X] {L : PlaquetteCurves Γ P}
    {K : PlaquetteCurves Γ Q} (C : StringPath K) (S : LatticeIn L X) (i : P → Q) (w : Bool) :
    Prop :=
  match w with
  | true => ∃ (q : Q) (C' : SurfacePath S K i q), C'.toStringPath = C
  | false => ∃ C' : BulkPath L K i, C'.toStringPath = C

/-- The open strings with the label `s`, just above the surface (`w = true`) or in the bulk
(`w = false`), cost energy at their ends only: the energy of the state that such a string makes of a
ground state exceeds the ground energy `-(|V| + |P|)` at most by the number of the terms at the two
ends. This holds in all lattices, however far apart the ends are. It is the same to ask that some
function of the number of the two-cells at the ends bounds the energy, by
`FurtherNotions.BoundaryStrings.hasEnergyAtEndsOnly_iff_exists`. In the bulk the transparent labels have
this property and no others, by `FurtherNotions.BoundaryStrings.hasEnergyAtEndsOnly_bulk_iff`. -/
def HasEnergyAtEndsOnly (T : FusionTheory M) (B : T.Braiding) (s : M) (w : Bool) : Prop :=
  ∀ {D : Type u} {V E F P Q X : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace X] {Γ : CombinatorialMapB D V E F}
    {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {i : P → Q} (S : LatticeIn L X)
    (C : StringPath K) (b : {dir : E → D // Γ.IsBranching dir}), C.RunsIn S i w → C.IsOpenPath →
      ∀ Ω ∈ L.groundSpace T B b,
        (inner ℂ (C.op T B b s Ω) (L.hamiltonian T B b (C.op T B b s Ω))).re ≤
          (({C.source, C.target} : Set V).ncard + {p | C.source ∈ L.plaquetteVertices p ∨
            C.target ∈ L.plaquetteVertices p}.ncard - (Fintype.card V + Fintype.card P) : ℝ) *
              ‖C.op T B b s Ω‖ ^ 2

/-- On the ground states the operator `W` is, up to a factor, that of an open string between the
vertices `u` and `v` whose type costs energy at its ends only. The type is the label of the string
and the place where it runs, just above the surface or in the bulk. -/
def LaysDeconfinedString {X : Type*} [TopologicalSpace X] {L : PlaquetteCurves Γ P}
    (S : LatticeIn L X) (T : FusionTheory M) (B : T.Braiding)
    (b : {dir : E → D // Γ.IsBranching dir})
    (W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) (u v : V) : Prop :=
  ∃ (n : ℕ) (K : PlaquetteCurves Γ (Fin n)) (i : P → Fin n) (C : StringPath K) (w : Bool) (s : M)
    (a : ℂ), C.RunsIn S i w ∧ C.IsOpenPath ∧ s(u, v) = s(C.source, C.target) ∧
      HasEnergyAtEndsOnly T B s w ∧ ∀ Ω ∈ L.groundSpace T B b, W Ω = a • C.op T B b s Ω

/-- The operator `W` makes a pair of deconfined point excitations at the vertices `u` and `v` of the
lattice `S`, by default the lattice in the context. It makes a pair of excitations there, commutes
with the Hamiltonian except at these two vertices, and the energy of the pairs of this type is
independent of their separation. The type is given by the string of the pair: by its label and by
the place where it runs, in the bulk or just above the boundary surface.

An open string with a label other than the unit and with an end inside the region makes such a pair
if and only if its label is transparent, however short the string is, by
`FurtherNotions.BoundaryStrings.createsDeconfinedExcitations_op_iff`. In the model of a modular category
all such pairs lie on the boundary surface, by
`FurtherNotions.BoundaryStrings.CreatesDeconfinedExcitations.exists_mem_outside`.

See more: kbs-three-dimensional-topological p.7 ; kbs-three-dimensional-topological p.14
Convention: the terms at the endpoints are those of u, of v and of the two-cells that pass them; the energy of a pair is independent of the separation if it exceeds the ground energy at most by the number of these terms, for all open strings of its type in all lattices. -/
def CreatesDeconfinedExcitations (L : PlaquetteCurves Γ P) (T : FusionTheory M) (B : T.Braiding)
    (b : {dir : E → D // Γ.IsBranching dir})
    (W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) (u v : V) {X : Type*} [TopologicalSpace X]
    (S : LatticeIn L X := by assumption) : Prop :=
  CommutesExceptAt L T B b W u v ∧ CreatesExcitations L T B b W u v ∧
    LaysDeconfinedString S T B b W u v

end FurtherNotions.BoundaryStrings
