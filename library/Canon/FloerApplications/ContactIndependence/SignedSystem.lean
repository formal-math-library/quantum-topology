/-
The maps of the edges between diagrams with signs, and the systems over the integers that they
form.
-/
import Canon.FloerApplications.ContactIndependence.SignedRelation
import Canon.FloerAnalysis.Naturality.System
import Canon.StatementNotions.SignedTriangleMap

/-!
# The system of Floer groups over the integers

Each edge between two vertices of a based manifold has, for systems of orientations at its two
ends, a map over the integers: the matching of generators, the count of strips or the count of
triangles, each term with its sign.  Such a map is defined up to sign.  A transitive system of
isomorphisms over the integers that has on each edge this map up to sign makes the groups at the
vertices one group; that it is canonical up to sign is a theorem, not built in.

No theorem uses these notions.  The theorems over the integers take the maps
`StatementNotions.IsSignedStepMap` of the steps between two vertices with systems of orientations, and
the direct limit `StatementNotions.SignedFloerLimit` that they define.

## Main definitions

* `FarFloer.ContactIndependence.IsSignedContinuation`,
  `FarFloer.ContactIndependence.IsSignedDeformation`,
  `FarFloer.ContactIndependence.IsSignedStabilisation`: the maps of some kinds of edges.
* `FarFloer.ContactIndependence.IsSignedEdgeMap`: the map of an edge over the integers.
* `FarFloer.ContactIndependence.IsSignedSystem`: orientations and isomorphisms that these maps
  generate up to sign.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.ContactIndependence

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation}

/-- The linear map is a *map over the integers of the change of path* from `J` to `J'` of one
diagram: for a regular family it is induced by the signed count `Φ` of its strips followed by the
isomorphism `[y, i] ↦ ε y [y, i]` between equivalent systems of orientations, the system at the end
being that at the beginning with the signs `ε`.  With a map its negative is one; with one system
at both ends and no signs it is the count itself.  From a generic path to itself the identity and
its negative are such maps, by theorem `FurtherNotions.SignedEdges.isSignedContinuation_smul_id`; on a
diagram of genus one without strips of index zero every such map matches each generator with itself
up to sign (`FurtherNotions.SignedEdges.isMatching_of_isSignedContinuation`).

Convention: one system on p.48: with o' = o and ε = 1 this is its Φ; two systems, outside its domain, are compared at the first path; free signs ε at the generators (σ of Lemma 4.16) multiply the output, and as −ε carries whenever ε does, with a map its negative is one; paths are not confined to a set U. 

This notion treats as one what are two notions: use
`StatementNotions.IsSignedStripCount` for the count with one system of orientations, and the step
`StatementNotions.IsSignedStepMap.signs` for a change to an equivalent system.  Its shortcomings:
the signs `ε` are only asked to exist, so it does not determine the map that the source defines;
also for one system both `Φ` and `-Φ` qualify.

See more: ozsvath-szabo-holomorphic-disks p.48 ; ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-holomorphic-disks p.41 ; jtz-naturality-mapping-class p.98 -/
def IsSignedContinuation (o o' : D.Orientations) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (J J' : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o' J' f (D.spinGenerators s)) : Prop :=
  ∃ (T : ℝ) (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)
    (ε : D.Generator → ℤˣ),
    IsStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal D.metric
      Set.univ J J' T K ∧
    IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) K ∧
    CarriesOrientation univ id (fun _ => J) J o o' ε ∧
    InducesOnHomology (levelMap (fun x y : D.spinGenerators s => fun n : ℤ =>
      (ε y.1 : ℤ) * signedStripCount D.basepoint o J K T x.1 y.1 n) f.levels) m

/-- The linear map is the map of a change of the analytic data: for a generic deformation it is
induced by the signed count of its strips followed by the identification `F'` of the generators,
which carries the orientations with the signs `ε`. On a diagram of genus one where a class of index
zero with a non-negative domain has domain zero, the map of a deformation back to the diagram
matches each generator with itself up to sign, by theorem
`FurtherNotions.SignedEdges.isMatching_of_isSignedDeformation`.

See more: ozsvath-szabo-holomorphic-disks p.50 ; ozsvath-szabo-holomorphic-disks p.48 ; jtz-naturality-mapping-class p.98
Convention: as `FloerAnalysis.IsDeformationMap`, with the signs of the strips for `o`; one generic deformation is asked for, its independence being a theorem; signs at the generators are free, so with a map its negative is one. -/
def IsSignedDeformation (o : D.Orientations) (o' : D'.Orientations) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (J : D.StructurePath) (J' : D'.StructurePath)
    (m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)) : Prop :=
  ∃ (T : ℝ) (E : ℝ → AnalyticDiagram X.orientation) (F : ∀ t, D.SymProduct → (E t).SymProduct)
    (F' : D.SymProduct → D'.SymProduct)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) (ε : D.Generator → ℤˣ),
    IsGenericDeformation D J D' J' T E F F' K ∧
    CarriesOrientation univ F' (fun τ r => K r (sweepTime T τ)) J' o o' ε ∧
    InducesOnHomology (levelMap (fun (x : D.spinGenerators s) (y : D'.spinGenerators s) =>
      fun n : ℤ => ∑ᶠ x' ∈ {x' : D.Generator | F' x'.1 = y.1.1},
        (ε x' : ℤ) * signedStripCount D.basepoint o J K T x.1 x' n) f.levels) m

/-- The linear map is *a map over the integers of a stabilisation*: `x ↦ ε x (x × c)` into the
group of the induced system `o''` on the stretched diagram, compared with `o` at the complex
structures of the two symmetric products, followed by a signed map of a change of path to the
equivalent system `o'` of the second vertex.  The stabilisation map followed by a map of the change
of path is one (`FarFloer.ContactIndependence.isSignedStabilisation_comp`).

This is an older notion, which no theorem uses; use `IsSignedStabilisationMap`, followed by
`StatementNotions.IsSignedStripCount` for the change of path.  What is wrong with it: `o''` and the
signs `ε` are only asked to exist, where the source takes the system that `o` induces on the
stabilisation and `x ↦ x × c` without signs; so it determines the map at best up to sign.  Of the
isomorphism of the source, which respects the action of `Λ^*H₁(Y)/Tors`, it has the map alone.

See more: ozsvath-szabo-holomorphic-disks p.92
Convention: long neck and general position are on the edge, `ElementaryMove.stabilisation`; isomorphy is Theorem 10.2, not built in; orientations compared at complex structures off the new handle's disc; signs at generators free, so negatives qualify; in genus one classes through it obey only the chain map. -/
def IsSignedStabilisation {n n' : FloerVertex X f s} (K : StabilisationDatum n.diagram n.path)
    (η : ℝ) (J' : n'.diagram.StructurePath) (o : n.diagram.Orientations)
    (o' : n'.diagram.Orientations)
    (m : n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path f (n'.diagram.spinGenerators s)) : Prop :=
  ∃ (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 4)) (h : K.ConnectedSum ⟨η, hη⟩ ≃ₜ n'.diagram.Surface)
    (o'' : n'.diagram.Orientations) (F : n.diagram.SymProduct → n'.diagram.SymProduct)
    (ε : n.diagram.Generator → ℤˣ)
    (σ : n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o'' J' f (n'.diagram.spinGenerators s))
    (c : n'.diagram.integralHomology o'' J' f (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path f (n'.diagram.spinGenerators s)),
    let U : Set n.diagram.SymProduct :=
      {x | ∀ q ∈ SymmetricProductSpace.points x, q ∉ K.chart.symm '' Metric.closedBall 0 1}
    IsStretchedStabilisation K η n'.diagram J' ∧ K.IsPlacedBy ⟨η, hη⟩ n'.diagram J' h ∧
    (∀ x ∈ U, K.AppendsCrossing ⟨η, hη⟩ h x (F x)) ∧
    CarriesOrientation U F (fun _ _ => complexStructure n.diagram.SymProduct)
      (fun _ => complexStructure n'.diagram.SymProduct) o o'' ε ∧
    IsInducedBySignedRelation (K.AppendsCrossing ⟨η, hη⟩ h) ε o o'' f n.path J'
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) σ ∧
    IsSignedContinuation o'' o' f s J' n'.path c ∧ m = c ∘ₗ σ

/-- The linear map *is assigned over the integers to the edge* `μ`, for the systems of
orientations at its ends: it is induced by the matching of generators with signs, by signed counts
of strips, or by the signed count of triangles with a top generator over `ℤ` in its corner,
according to the kind of the edge, the orientations at the second end being carried from those
that the count gives.

See more: jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.66 ; ozsvath-szabo-holomorphic-disks p.84
Convention: the maps of `FloerAnalysis.ElementaryMove.IsMap` with the signs of coherent orientations; signs at the generators are allowed in carrying, so with a map its negative is one; a destabilisation has the inverse; orientations for triangles are asked to exist, for one regular choice. -/
def IsSignedEdgeMap : {n n' : FloerVertex X f s} → ElementaryMove n n' →
    (o : n.diagram.Orientations) → (o' : n'.diagram.Orientations) →
    (n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path f (n'.diagram.spinGenerators s)) → Prop
  | _, _, .tautological n n' φ _ _, o, o', m =>
      ∃ (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
        (F : n.diagram.SymProduct → n'.diagram.SymProduct) (ε : n.diagram.Generator → ℤˣ),
        IsTransport φ.toDiffeomorph n.diagram n.path n'.diagram n'.path h ∧
        (∀ x, Carries h x (F x)) ∧
        CarriesOrientation univ F (fun _ => n.path) n'.path o o' ε ∧
        IsInducedBySignedRelation (Carries h) ε o o' f n.path n'.path (n.diagram.spinGenerators s)
          (n'.diagram.spinGenerators s) m
  | _, _, .continuation n J _, o, o', m => IsSignedContinuation o o' f s n.path J m
  | _, _, .deformation n n' _, o, o', m => IsSignedDeformation o o' f s n.path n'.path m
  | _, _, .upper _ _ σ, o, o', m => StatementNotions.IsSignedUpperMap σ o o' m
  | _, _, .lower _ _ σ, o, o', m => StatementNotions.IsSignedLowerMap σ o o' m
  | _, _, .stabilisation n n' K _ _ η J' _ _, o, o', m =>
      IsSignedStabilisation K η J' o o' m
  | _, _, .destabilisation n n' K _ _ η J' _ _, o', o, m =>
      ∃ e : n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
          n'.diagram.integralHomology o' n'.path f (n'.diagram.spinGenerators s),
        IsSignedStabilisation K η J' o o' e.toLinearMap ∧ m = e.symm.toLinearMap

/-- For a relation `edge` saying which maps are assigned to which pairs of indices: the
isomorphisms `Ψ` form a transitive system and on every pair `assigned` each is one of the maps or
the negative of one. -/
def IsSignedSystem.model {R : Type*} [CommRing R] {ι : Type*} {A : ι → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (assigned : ι → ι → Type*)
    (edge : ∀ n n', assigned n n' → (A n →ₗ[R] A n') → Prop) (Ψ : ∀ n n', A n ≃ₗ[R] A n') : Prop :=
  IsTransitiveSystem Ψ ∧
    ∀ n n' (μ : assigned n n'),
      edge n n' μ (Ψ n n').toLinearMap ∨ edge n n' μ (-(Ψ n n').toLinearMap)

/-- The systems of orientations `or` at the vertices and the isomorphisms `Ψ` between their groups
over the integers form a *signed system*: `Ψ` is a transitive system, `Ψ n n` the identity and
`Ψ n' n'' ∘ Ψ n n' = Ψ n n''`, and on every edge that has a map modulo two it is, up to sign, a
map assigned to the edge over the integers.  The comparisons then make the groups at the vertices
one group `HF(Y, w, s; ℤ)`; that the edges determine it up to sign is a theorem, not built in.

No theorem uses this notion; see `StatementNotions.SignedFloerLimit`, the direct
limit of the groups up to sign.  Where it differs from the source: a transitive system, as the source defines
it, has the laws of the identity and of composites alone (`FloerAnalysis.IsTransitiveSystem`).  The
law on the edges that is added here rests on `IsSignedEdgeMap`, whose maps are not those of the
source but composites of them with changes of sign at the generators.  Nor are the orientations
asked to be in the canonical class, for which the group is `HF(Y, w, s; ℤ)`.

See more: jtz-naturality-mapping-class p.19 ; jtz-naturality-mapping-class p.5 ; jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-genus-bounds p.16
Convention: the isomorphisms F_{H,H'} of p.19 for the Floer groups over ℤ: exactly transitive (p.5) and, on each edge having a map mod 2, the signed map of the edge, defined over ℤ up to sign, so orientations at the vertices correspond; that systems exist, one for each class of orientations, and that edges join any two vertices, are theorems, not built in. -/
def IsSignedSystem (or : ∀ n : FloerVertex X f s, n.diagram.Orientations)
    (Ψ : ∀ n n' : FloerVertex X f s,
      n.diagram.integralHomology (or n) n.path f (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology (or n') n'.path f (n'.diagram.spinGenerators s)) : Prop :=
  IsSignedSystem.model
    (fun n n' : FloerVertex X f s =>
      {μ : ElementaryMove n n' // ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
        μ.IsMap m.toLinearMap})
    (fun n n' μ => IsSignedEdgeMap μ.1 (or n) (or n')) Ψ

end FarFloer.ContactIndependence

end
