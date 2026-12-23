/-
Transitive systems, the edges between the vertices of a based manifold, and the module
`HF^∘(Y, w, s)` of the maps along the paths of edges.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.ModuliTopology
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.FloerAnalysis.Naturality.Deformation
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.FloerAnalysis.Naturality.Vertex
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Pi

/-!
# The system of Floer groups of a based three-manifold

The vertices of a based manifold are joined by edges: changes of the analytic data, equivalences
of the lower or upper circles, stabilisations, destabilisations and diffeomorphisms isotopic to
the identity.  The composites of the maps of the edges along paths are the canonical isomorphisms,
and the families that they respect form the Floer module of the manifold.

## Main definitions

* `FloerAnalysis.IsTransitiveSystem π`, `FloerAnalysis.compatibleFamilies π`: a transitive system
  of modules and the module that it determines.
* `FloerAnalysis.FloerVertex.IsImage d n n'`: the vertex `n'` is `d(n)`.
* `FloerAnalysis.IsLongNeck K ε s J'`: the neck of a stabilisation is long enough for the index one
  moduli spaces of the two diagrams to be identified.
* `FloerAnalysis.ElementaryMove`, `FloerAnalysis.ElementaryMove.IsMap`: the edges and the maps
  assigned to them.
* `FloerAnalysis.IsMoveComposite`: composites along paths of edges.
* `FloerAnalysis.floerModule`, `FloerAnalysis.totalModule`: `HF^∘(Y, w, s)` and `HF^∘(Y, w)`.
* `FloerAnalysis.IsInducedMap`: the map of these modules induced by a diffeomorphism.
-/

open scoped Manifold ContDiff Polynomial DirectSum

open HeegaardFloer

namespace FloerAnalysis

section TransitiveSystem

variable {R : Type*} [Semiring R] {ι : Type*} {G : ι → Type*} [∀ α, AddCommMonoid (G α)]
  [∀ α, Module R (G α)]

/-- The isomorphisms `π α β : G α ≅ G β`, one for every pair of indices, form a *transitive
system*: `π α α` is the identity and `π β γ ∘ π α β = π α γ`. These are the functors from the
category with one morphism between any two indices (`FloerAnalysis.isTransitiveSystem_iff_functor`).

See more: jtz-naturality-mapping-class p.5
Convention: stated for modules over a semiring; abelian groups are the case of the integers, and groups that are not abelian are left out. -/
def IsTransitiveSystem (π : ∀ α β, G α ≃ₗ[R] G β) : Prop :=
  (∀ α, π α α = LinearEquiv.refl R (G α)) ∧ ∀ α β γ, (π α β).trans (π β γ) = π α γ

/-- The *module of the system* `π`: the families `g` with `g α` in `G α` and `π α β (g α) = g β`
for all indices `α`, `β`. It is the inverse limit of the system
(`FloerAnalysis.existsUnique_compatibleFamilies_lift`) and, for a transitive one, isomorphic to each
`G α` by the projection (`FloerAnalysis.IsTransitiveSystem.bijective_compatibleFamilies_apply`) and
also its direct limit (`FloerAnalysis.IsTransitiveSystem.existsUnique_compatibleFamilies_desc`).

See more: jtz-naturality-mapping-class p.5
Convention: stated for any family of isomorphisms; for a transitive one every projection is an isomorphism. -/
def compatibleFamilies (π : ∀ α β, G α ≃ₗ[R] G β) : Submodule R (∀ α, G α) where
  carrier := {g | ∀ α β, π α β (g α) = g β}
  add_mem' ha hb α β := by simp [ha α β, hb α β]
  zero_mem' α β := by simp
  smul_mem' c g hg α β := by simp [hg α β]

end TransitiveSystem

variable {X : BasedThreeManifold}

/-- The space of the unparametrised `J`-holomorphic discs of Maslov index one from `x` to `y` for
the curves `a` and `b`: the disjoint union over the classes of index one. -/
abbrev IndexOneModuli {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x y : SymmetricProductSpace S d) : Type _ :=
  Σ φ : {φ : WhitneyClass (torus a) (torus b) x y // IsMaslovIndex a b φ 1},
    UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ.1

/-- The lower circles of the connected sum of `K` with parameter `ε`: the new one and the old. -/
def StabilisationDatum.lowerCurves {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    (K : StabilisationDatum D J) (ε : Set.Ioo (0 : ℝ) (1 / 4)) :
    Fin (D.genus + 1) → Set (K.ConnectedSum ε) :=
  Fin.cons (K.newPart ε '' Set.range K.lowerCircle)
    fun k : Fin D.genus => K.oldPart ε '' Set.range (D.lower k)

/-- The upper circles of the connected sum of `K` with parameter `ε`: the new one and the old. -/
def StabilisationDatum.upperCurves {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    (K : StabilisationDatum D J) (ε : Set.Ioo (0 : ℝ) (1 / 4)) :
    Fin (D.genus + 1) → Set (K.ConnectedSum ε) :=
  Fin.cons (K.newPart ε '' Set.range K.upperCircle)
    fun k : Fin D.genus => K.oldPart ε '' Set.range (D.upper k)

/-- The discs of Maslov index at most one from `x` to `y`, for the curves `a` and `b`, are *cut out
transversally* by the path `J`. -/
def AreLowDiscsRegular {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x y : SymmetricProductSpace S d) : Prop :=
  ∀ φ : WhitneyClass (torus a) (torus b) x y, ∀ μ ≤ (1 : ℤ), IsMaslovIndex a b φ μ →
    IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk a b J φ

/-- The class `φ'` on the connected sum has the multiplicities of the class `φ` on `D`,
`n_σ(φ) = n_σ'(φ')`, at every point `σ` of the surface off the circles and outside the disc at which
the sum is formed, and the corresponding point `σ'`. -/
def StabilisationDatum.IsCorrespondingClass {D : AnalyticDiagram X.orientation}
    {J : D.StructurePath} (K : StabilisationDatum D J) (ε : Set.Ioo (0 : ℝ) (1 / 4))
    {x y : D.SymProduct} {x' y' : SymmetricProductSpace (K.ConnectedSum ε) (D.genus + 1)}
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x y)
    (φ' : WhitneyClass (torus (K.lowerCurves ε)) (torus (K.upperCurves ε)) x' y') : Prop :=
  ∀ σ ∉ K.chart.symm '' Metric.closedBall 0 1, (∀ i, σ ∉ Set.range (D.lower i)) →
    (∀ i, σ ∉ Set.range (D.upper i)) → ∀ m : ℤ,
      IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) σ φ m ↔
        IsClassMultiplicity (K.lowerCurves ε) (K.upperCurves ε) (K.oldPart ε σ) φ' m

/-- The neck length `T` of the stretched stabilisation `(D', J')` of `(D, J)` by the datum `K` is
*long enough* for the `Spin^c` structure `s`: at `T` and at every greater length, that is for the
parameter `ε` and every smaller one, the moduli spaces of the classes of index one are identified,
with their deformation theories.

Convention: a property of `T`, as p.95 fixes it: Theorem 10.4 holds for all `φ` of index one (here for `s`, at `T` and every greater length), and `J'_s(T)` is nearly symmetric and can compute Floer homology, so discs of index at most one are transverse on both sides (Remark 10.5); that it exists is the theorem. Spaces modulo translation, homeomorphic, all index-one classes together, as in genus two multiplicities do not determine one; lower discs are constant; strong admissibility and general position, which give such lengths, are not asked; one placement in the manifold.

So `J'` is the path `J'_s(T)` that `K` builds from `J`, it is nearly symmetric, and for generators
`x`, `y` of `s` and every neck of at least that length

* the discs of index at most one are cut out transversally, from `x` to `y` for `J` and from
  `x × {c}` to `y × {c}` for the path of the neck;
* those of index one correspond, by a homeomorphism of the unparametrised moduli spaces, which have
  dimension zero, that keeps the multiplicities, `n_σ(φ) = n_σ'(φ')`.

The classes of index one are taken together, since in genus two the multiplicities do not determine
a class.  A class of `D` and one of the neck that correspond to each other alone have homeomorphic
spaces of parametrised holomorphic discs, as in Theorem 10.4, by a map that commutes with
translations (`FloerAnalysis.IsLongNeck.exists_homeomorph_moduliSpace`).  For such a neck
`x ↦ x × {c}` induces an isomorphism of Floer homology, the one stabilisation map
(`FurtherTheory.FloerNaturality.existsUnique_isStabilisationMap_of_isLongNeck`).  For an admissible
`D` and a generic `J` such lengths exist for a suitable torus, if the disc lies in the region of the
basepoint and its centre is off a finite set
(`FurtherProofs.FloerNaturality.exists_finite_isLongNeck`).

See more: ozsvath-szabo-holomorphic-disks p.95 ; ozsvath-szabo-holomorphic-disks p.94 ; ozsvath-szabo-holomorphic-disks p.93 ; jtz-naturality-mapping-class p.113 -/
def IsLongNeck {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
    (K : StabilisationDatum D J) (ε : ℝ) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (J' : D'.StructurePath) : Prop :=
  IsStretchedStabilisation K ε D' J' ∧
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D'.nearDiagonal D'.metric J' ∧
    ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε → ∃ η : Set.Ioo (0 : ℝ) (1 / 4), (η : ℝ) = ε' ∧
      ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s, ∀ x' y',
        K.AppendsCrossing η id x.1 x' → K.AppendsCrossing η id y.1 y' →
          AreLowDiscsRegular (Set.range ∘ D.lower) (Set.range ∘ D.upper) J x.1 y.1 ∧
            AreLowDiscsRegular (K.lowerCurves η) (K.upperCurves η) (K.path η) x' y' ∧
            ∃ e : IndexOneModuli (Set.range ∘ D.lower) (Set.range ∘ D.upper) J x.1 y.1 ≃ₜ
                IndexOneModuli (K.lowerCurves η) (K.upperCurves η) (K.path η) x' y',
              ∀ u, K.IsCorrespondingClass η u.1.1 (e u).1.1

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The vertex `n'` is the *image* `d(H)` of the vertex `n` under the diffeomorphism `d`: the image
diagram with the transported complex structure and path. Every vertex has an image, the vertex
pushed forward (`FloerAnalysis.FloerVertex.isImage_push`), and the generators and differentials
correspond (`FloerAnalysis.exists_isTautologicalMap`). The images of the vertex pushed forward under
a further diffeomorphism `e` are those of `n` under `e ∘ d`
(`FloerAnalysis.FloerVertex.isImage_push_iff`).

See more: jtz-naturality-mapping-class p.109 ; jtz-naturality-mapping-class p.114 ; jtz-naturality-mapping-class p.20
Convention: the two vertices may be of different `Spin^c` structures; the marked points, open sets and metrics are not compared. -/
def FloerVertex.IsImage {X' : BasedThreeManifold}
    {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier}
    (d : BasedDiffeomorphism X X') (n : FloerVertex X f s) (n' : FloerVertex X' f s') : Prop :=
  ∃ h : n.diagram.Surface ≃ₜ n'.diagram.Surface,
    IsTransport d.toDiffeomorph n.diagram n.path n'.diagram n'.path h

/-- An *edge* between admissible embedded diagrams of `(Y, w)` with generic analytic data, with
the data that its map is formed with:

* a diffeomorphism of `(Y, w)` isotopic to the identity carrying the one vertex to the other;
* a change of the path for one diagram;
* a small change of the complex structure and the other data of one embedded diagram;
* an equivalence of the upper or of the lower circles, with data for its triangle map;
* a stabilisation, stretched so far that the moduli spaces are identified, or the
  destabilisation that reverses one.

A diffeomorphism of based manifolds carries edges to edges and their maps to the maps of these, by
the theorem `FloerAnalysis.ElementaryMove.exists_push`; every change of the path has a map, and this
is an isomorphism (`FloerTheory.ContinuationEdge.exists_bijective_isMap_continuation`).

See more: jtz-naturality-mapping-class p.18 ; jtz-naturality-mapping-class p.98 ; jtz-naturality-mapping-class p.113 ; jtz-naturality-mapping-class p.109 ; ozsvath-szabo-holomorphic-disks p.94
Convention: vertices are admissible diagrams with data, not isotopy diagrams: changes of data are edges, equivalences need admissible triples; diffeomorphisms fix `w`; stabilisations are of strongly admissible diagrams in general position, other ones are not edges; their maps are then continued. -/
inductive ElementaryMove : FloerVertex X f s → FloerVertex X f s → Type 1
  /-- The image under a diffeomorphism isotopic to the identity. -/
  | tautological (n n' : FloerVertex X f s) (φ : BasedDiffeomorphism X X)
      (hφ : φ.IsIsotopicToId)
      (transport : n.IsImage φ n') :
      ElementaryMove n n'
  /-- A change of the path. -/
  | continuation (n : FloerVertex X f s) (J : n.diagram.StructurePath)
      (hP : J ∈ GenericPaths n.diagram) :
      ElementaryMove n { n with path := J, mem_generic := hP }
  /-- A change of the complex structure and of the data. -/
  | deformation (n n' : FloerVertex X f s)
      (joined : IsJoinedByDeformation n.diagram n.path n'.diagram n'.path) :
      ElementaryMove n n'
  /-- An equivalence of the upper circles. -/
  | upper (n n' : FloerVertex X f s)
      (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path) :
      ElementaryMove n n'
  /-- An equivalence of the lower circles. -/
  | lower (n n' : FloerVertex X f s)
      (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path) :
      ElementaryMove n n'
  /-- A stabilisation. -/
  | stabilisation (n n' : FloerVertex X f s) (K : StabilisationDatum n.diagram n.path)
      (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hgen : K.IsGeneralPosition s)
      (ε : ℝ) (J' : n'.diagram.StructurePath)
      (stretched : IsStretchedStabilisation K ε n'.diagram J') (long : IsLongNeck K ε s J') :
      ElementaryMove n n'
  /-- A destabilisation: the reverse of a stabilisation of `n` to `n'`. -/
  | destabilisation (n n' : FloerVertex X f s) (K : StabilisationDatum n.diagram n.path)
      (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hgen : K.IsGeneralPosition s)
      (ε : ℝ) (J' : n'.diagram.StructurePath)
      (stretched : IsStretchedStabilisation K ε n'.diagram J') (long : IsLongNeck K ε s J') :
      ElementaryMove n' n

/-- The diffeomorphism of an edge of that kind; the edges of the other kinds have none. -/
def ElementaryMove.diffeomorphism {n n' : FloerVertex X f s} :
    ElementaryMove n n' → Option (BasedDiffeomorphism X X)
  | .tautological _ _ φ _ _ => some φ
  | _ => none

/-- The map `m` is the continuation map of a diagram between two paths, by a family of nearly
symmetric structures. -/
def IsContinuationEdgeMap (D : AnalyticDiagram X.orientation) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (J J' : D.StructurePath)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J' f (D.spinGenerators s)) : Prop :=
  IsContinuationMap D Set.univ f s J J' m

/-- The map `m` is the stabilisation map to the stretched path `J'`, followed by the continuation
map to the path of `n'`. -/
def IsStabilisationEdgeMap (n n' : FloerVertex X f s) (K : StabilisationDatum n.diagram n.path)
    (ε : ℝ) (J' : n'.diagram.StructurePath)
    (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop :=
  ∃ (σ : n.floerGroup →ₗ[(ZMod 2)[X]]
      n'.diagram.homology J' f (n'.diagram.spinGenerators s))
    (c : n'.diagram.homology J' f (n'.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]] n'.floerGroup),
    IsStabilisationMap K ε f s n'.diagram J' σ ∧
      IsContinuationEdgeMap n'.diagram f s J' n'.path c ∧ m = c ∘ₗ σ

/-- The linear map `m` of Floer groups *is assigned to the edge* `μ`: it is the tautological map,
the continuation map, the map of a small change of data, the triangle map, the stabilisation map
followed by a continuation map or, for a destabilisation, the inverse of this, according to the
kind of the edge.  A map of complexes assigned to the edge induces exactly one map of Floer groups,
and this is assigned to the edge: `FloerAnalysis.ElementaryMove.IsChainMap.existsUnique_isMap`.

See more: jtz-naturality-mapping-class p.98 ; jtz-naturality-mapping-class p.113 ; jtz-naturality-mapping-class p.114
Convention: an isotopy is given its triangle map, which agrees with the continuation map of the isotopy (p.100); continuation maps take families of any nearly symmetric structures, as on p.95, since two generic paths need not share an open set free of spheres. -/
def ElementaryMove.IsMap :
    {n n' : FloerVertex X f s} → ElementaryMove n n' →
      (n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) → Prop
  | _, _, .tautological n n' φ _ _, m =>
      IsTautologicalMap φ f s s n.diagram n.path n'.diagram n'.path m
  | _, _, .continuation n J _, m => IsContinuationEdgeMap n.diagram f s n.path J m
  | _, _, .deformation n n' _, m =>
      IsDeformationMap f s n.diagram n.path n'.diagram n'.path m
  | _, _, .upper _ _ σ, m => σ.IsMap m
  | _, _, .lower _ _ σ, m => σ.IsMap m
  | _, _, .stabilisation n n' K _ _ ε J' _ _, m => IsStabilisationEdgeMap n n' K ε J' m
  | _, _, .destabilisation n n' K _ _ ε J' _ _, m =>
      ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
        IsStabilisationEdgeMap n n' K ε J' e.toLinearMap ∧ m = e.symm.toLinearMap

/-- The isomorphism `m` is a *composite along a path of edges* from `n` to `n'`: for a choice of a
finite sequence of edges relating the two vertices and of an isomorphism assigned to each of them,
`m` is their composite in the order of the sequence.  These are the candidates for the canonical
isomorphism of the two vertices.  They are the maps that arise from the identity of `n` edge by
edge: `FloerTheory.NaturalitySystem.isMoveComposite_iff_reflTransGen`.

See more: jtz-naturality-mapping-class p.19 ; hendricks-manolescu-involutive-heegaard-floer p.11 ; jtz-naturality-mapping-class p.98 ; jtz-naturality-mapping-class p.109 ; hendricks-manolescu-involutive-heegaard-floer p.10
Convention: the relation `m = F(η)` for some path η and choices of its maps; taken on homology, where the source's chain maps induce them; the empty sequence has the identity; that the composite is independent of the sequence and of the choices is the naturality theorem, not part of the notion. -/
inductive IsMoveComposite : ∀ n n' : FloerVertex X f s,
    (n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) → Prop
  /-- The path of no edge. -/
  | refl (n : FloerVertex X f s) : IsMoveComposite n n (LinearEquiv.refl _ _)
  /-- One edge. -/
  | move {n n' : FloerVertex X f s} (μ : ElementaryMove n n')
      (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) (hm : μ.IsMap m.toLinearMap) :
      IsMoveComposite n n' m
  /-- Two paths, one after the other. -/
  | trans {n n' n'' : FloerVertex X f s} {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
      {m' : n'.floerGroup ≃ₗ[(ZMod 2)[X]] n''.floerGroup}
      (h : IsMoveComposite n n' m) (h' : IsMoveComposite n' n'' m') :
      IsMoveComposite n n'' (m.trans m')

/-- The module `HF^∘(Y, w, s)` *of the based manifold*: the families `(x_H)` over the vertices
`H` with `F (x_H) = x_{H'}` for the composite `F` along every path of edges from `H` to `H'`. Where
composites do not depend on the path, the projection to the group of every vertex is an isomorphism
(`FloerTheory.NaturalitySystem.bijective_floerModule_apply`) and the module is also the direct limit
(`FloerTheory.NaturalitySystem.existsUnique_floerModule_lift`).

See more: jtz-naturality-mapping-class p.19 ; jtz-naturality-mapping-class p.5
Convention: the families form the inverse limit, which the direct limit of the page equals (p.5); formed without presupposing that composites are independent of the path, it is then that of the canonical isomorphisms. -/
noncomputable def floerModule (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) :
    Submodule (ZMod 2)[X] (∀ n : FloerVertex X f s, n.floerGroup) where
  carrier := {x | ∀ n n' m, IsMoveComposite n n' m → m (x n) = x n'}
  add_mem' ha hb n n' m h := by simp [ha n n' m h, hb n n' m h]
  zero_mem' n n' m _ := by simp
  smul_mem' c x hx n n' m h := by simp [hx n n' m h]

/-- The *module of all* `Spin^c` *structures*, `HF^∘(Y, w)`: the direct sum over `s` of the modules
`HF^∘(Y, w, s)` of the canonical isomorphisms. A based diffeomorphism induces an isomorphism of
these modules, on each summand the one that it induces there
(`FloerTheory.NaturalitySystem.exists_totalModule_equiv`), and the based mapping class group acts on
it (`FloerTheory.NaturalitySystem.exists_action_totalModule`).

See more: hendricks-manolescu-involutive-heegaard-floer p.10 ; ozsvath-szabo-holomorphic-disks p.36 ; jtz-naturality-mapping-class p.6
Convention: the page suppresses `Spin^c` structures; the sum is over all classes of vector fields. -/
noncomputable abbrev totalModule (X : BasedThreeManifold) (f : Flavour) : Type 1 :=
  ⨁ s : X.SpinClass, floerModule f s

/-- The family of classes at the vertices that an element of `HF^∘(Y, w)` has in the summand of
the `Spin^c` structure `s`. -/
noncomputable def totalModule.component {f : Flavour} (x : totalModule X f) (s : X.SpinClass)
    (n : FloerVertex X f s) : n.floerGroup :=
  (x s).1 n

/-- The isomorphism `F` of `HF^∘(Y, w, s)` and `HF^∘(Y', w', s')` is *induced by the
diffeomorphism* `d`: `s'` is `d_* s`, every vertex `H` has an image `d(H)` with its tautological
map, and from whichever `H` it is read, `F x` at `d(H)` is the image of `x` at `H`. A diffeomorphism
that carries `s` to `s'` induces exactly one isomorphism, by
`FloerTheory.NaturalitySystem.existsUnique_isInducedMap`. It can be read from any one vertex from
which the others are reached along edges, by `FloerTheory.NaturalitySystem.isInducedMap_iff_apply_eq`.

See more: jtz-naturality-mapping-class p.20 ; jtz-naturality-mapping-class p.114 ; jtz-naturality-mapping-class p.109
Convention: the page reads the map from one diagram and proves that the choice is harmless; here it is required from each, and `d(H)` is any vertex with a tautological map from `H`. -/
def IsInducedMap {X' : BasedThreeManifold} (d : BasedDiffeomorphism X X')
    {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier}
    (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s') : Prop :=
  d.PushesForward s s' ∧
    (∀ n : FloerVertex X f s, ∃ (n' : FloerVertex X' f s')
      (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup),
      IsTautologicalMap d f s s' n.diagram n.path n'.diagram n'.path m) ∧
    ∀ (x : floerModule f s) (n : FloerVertex X f s) (n' : FloerVertex X' f s') m,
      IsTautologicalMap d f s s' n.diagram n.path n'.diagram n'.path m →
        (F x).1 n' = m (x.1 n)

end FloerAnalysis
