/-
The elementary moves at the chain level: chain maps up to equivariant chain homotopy.
-/
import Canon.FloerAnalysis.Naturality.System

/-!
# The system of Floer complexes of a based three-manifold

At a vertex of the system of a based three-manifold stands a Floer complex, a complex of modules
over `F₂[U]`.  Each elementary move has a class of chain maps of these complexes up to
`F₂[U]`-linear chain homotopy, given by the same counts as its map of Floer groups; chains of
moves have the composites of these classes.

## Main definitions

* `FloerAnalysis.AreEquivariantlyHomotopic`, `FloerAnalysis.IsEquivariantHomotopyInverse`: chain
  homotopy of equivariant chain maps and homotopy inverses.
* `FloerAnalysis.FloerVertex.chainDifferential`, `FloerAnalysis.FloerVertex.chainU`: the complex
  at a vertex.
* `FloerAnalysis.ElementaryMove.IsChainMap`: the chain maps assigned to a move.
* `FloerAnalysis.IsChainMoveComposite`: their composites along chains of moves.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

namespace FloerAnalysis

section Homotopy

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- The linear map `φ` is an *equivariant chain map* of the complexes `(M, δ)`, `(M', δ')` with
variables `U`, `U'`: it commutes with the differentials and with the variables. These are the maps
of complexes of modules over `R[X]` (`FloerAnalysis.isEquivariantChainMap_iff`).

See more: hendricks-manolescu-involutive-heegaard-floer p.10
Convention: complexes of `F₂[U]`-modules are given as a module, an endomorphism for the differential and one for the variable. -/
def IsEquivariantChainMap (U δ : Module.End R M) (U' δ' : Module.End R M') (φ : M →ₗ[R] M') :
    Prop :=
  φ ∘ₗ U = U' ∘ₗ φ ∧ φ ∘ₗ δ = δ' ∘ₗ φ

/-- The equivariant chain maps `φ`, `ψ` from `(M, δ, U)` to `(M', δ', U')` are *equivariantly
chain homotopic*: `φ - ψ = δ' H + H δ` for a linear map `H` with `H U = U' H`. These are the
homotopic maps of complexes of modules over `R[X]` (`FloerAnalysis.areEquivariantlyHomotopic_iff`).
If the complexes are graded and the maps keep the degree, `H` can be taken homogeneous:
`FloerAnalysis.AreEquivariantlyHomotopic.exists_homogeneous`.

See more: hendricks-manolescu-involutive-heegaard-floer p.10
Convention: the complexes are differentials on modules with the variable an endomorphism; no degree is asked of `H`, as degrees of Floer complexes are only relative. -/
def AreEquivariantlyHomotopic (U δ : Module.End R M) (U' δ' : Module.End R M')
    (φ ψ : M →ₗ[R] M') : Prop :=
  IsEquivariantChainMap U δ U' δ' φ ∧ IsEquivariantChainMap U δ U' δ' ψ ∧
    ∃ H : M →ₗ[R] M', H ∘ₗ U = U' ∘ₗ H ∧ φ - ψ = δ' ∘ₗ H + H ∘ₗ δ

/-- The map `ψ` back is an *equivariant homotopy inverse* of `φ`: both composites are
equivariantly chain homotopic to the identities. These are the homotopy equivalences of complexes of
modules over `R[X]` (`FloerAnalysis.isEquivariantHomotopyInverse_iff`).

See more: hendricks-manolescu-involutive-heegaard-floer p.10 ; standard -/
def IsEquivariantHomotopyInverse (U δ : Module.End R M) (U' δ' : Module.End R M')
    (φ : M →ₗ[R] M') (ψ : M' →ₗ[R] M) : Prop :=
  IsEquivariantChainMap U δ U' δ' φ ∧ IsEquivariantChainMap U' δ' U δ ψ ∧
    AreEquivariantlyHomotopic U δ U δ (ψ ∘ₗ φ) LinearMap.id ∧
    AreEquivariantlyHomotopic U' δ' U' δ' (φ ∘ₗ ψ) LinearMap.id

end Homotopy

namespace FloerVertex

variable {X X' : BasedThreeManifold} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier}

/-- The differential of the *Floer complex* `CF^∘(H, s)` *at a vertex*: it sends `[x, i]` to the sum
of `#(M_J(φ) / ℝ) · [y, i - n_z(φ)]` over the classes `φ` of index one, for the diagram, the path
and the generators of the vertex. By
`FloerTheory.GenericPaths.exists_chainDifferential_single_eq_card` the coefficient of `[y, j]` is the
number modulo two of the finitely many discs of index one with `n_z = i - j`. Its square is zero
(`FloerTheory.GenericPaths.chainDifferential_mul_self`).

See more: ozsvath-szabo-holomorphic-disks p.36 ; ozsvath-szabo-holomorphic-disks p.40
Convention: over F₂; the complex whose homology is `FloerVertex.floerGroup`, with the same defaults, all outside the source's generic admissible case: an infinite moduli space, a count with infinitely many classes and a sum with infinitely many non-zero terms read as zero. -/
noncomputable def chainDifferential (n : FloerVertex X f s) : Module.End (ZMod 2) n.Chains :=
  levelDifferential (fun x y : n.diagram.spinGenerators s =>
    levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
      n.diagram.basepoint n.path x.1.1 y.1.1) f.levels

/-- The *variable* `U [x, i] = [x, i - 1]` on the chains at a vertex, zero where the level `i - 1`
is not one of the flavour. It commutes with the differential
(`FloerTheory.GenericPaths.commute_chainU_chainDifferential`).

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-holomorphic-disks p.36 -/
noncomputable abbrev chainU (n : FloerVertex X f s) : Module.End (ZMod 2) n.Chains :=
  lowerLevel (ZMod 2) (n.diagram.spinGenerators s) f.levels

/-- The two maps of the complexes at two vertices are `F₂[U]`-equivariantly chain homotopic. These
are the homotopic maps of complexes of modules over `F₂[U]`
(`FloerAnalysis.FloerVertex.areHomotopic_iff`).

See more: hendricks-manolescu-involutive-heegaard-floer p.10
Convention: as `FloerAnalysis.AreEquivariantlyHomotopic`, for these complexes. -/
abbrev AreHomotopic (n : FloerVertex X f s) (n' : FloerVertex X' f s')
    (φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains) : Prop :=
  AreEquivariantlyHomotopic n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ ψ

/-- The map back is an `F₂[U]`-equivariant homotopy inverse of the map of complexes at two vertices.
These are the homotopy equivalences of complexes of modules over `F₂[U]`
(`FloerAnalysis.FloerVertex.isHomotopyInverse_iff`).

See more: hendricks-manolescu-involutive-heegaard-floer p.10
Convention: as `FloerAnalysis.IsEquivariantHomotopyInverse`, for these complexes. -/
abbrev IsHomotopyInverse (n : FloerVertex X f s) (n' : FloerVertex X' f s')
    (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (ψ : n'.Chains →ₗ[ZMod 2] n.Chains) : Prop :=
  IsEquivariantHomotopyInverse n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ ψ

end FloerVertex

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The map `φ` of complexes is a *continuation map* from the path of the vertex `n` to the path `J`
on its diagram: for a regular family over the strip that connects the two paths in a neighbourhood
`U` of `Sym^g(j)` as in the theorem on boundary degenerations, `φ` is equivariantly homotopic to the
map of complexes of the family, `FloerAnalysis.continuationChainMap`. On the Floer groups these maps
induce exactly the continuation maps: `SharedLemmasB.ContinuationMaps.isContinuationMap_iff`. The
continuation maps of complexes form one equivariant homotopy class:
`Supplements.StructureJoinings.isContinuationChainMap_iff_areHomotopic`. For positive genus, two
generic paths in one such `U` have a continuation map that is an isomorphism of complexes:
`Supplements.StructureJoinings.exists_isContinuationChainMap_mem`.

See more: ozsvath-szabo-holomorphic-disks p.48 ; ozsvath-szabo-holomorphic-disks p.49 ; ozsvath-szabo-holomorphic-disks p.95
Convention: `U` is any neighbourhood as for `FloerAnalysis.GenericPaths`, where the source fixes one; two generic paths need not lie in one `U` and are then connected by two such maps, over a path near `Sym^g(j)`; maps are taken up to homotopy, which is what changes with the family. -/
def IsContinuationChainMap (n : FloerVertex X f s) (J : n.diagram.StructurePath)
    (hP : J ∈ GenericPaths n.diagram)
    (φ : n.Chains →ₗ[ZMod 2]
      FloerVertex.Chains ({ n with path := J, mem_generic := hP } :
        FloerVertex X f s)) : Prop :=
  ∃ U, GenericPaths.IsNeighbourhoodFor n.diagram U ∧
    ∃ (T : ℝ) (K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
        (SymmetricProductSpace n.diagram.Surface (n.diagram.genus + 1 - 1))),
      IsStripFamily (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.diagram.marked
        n.diagram.nearDiagonal n.diagram.metric U n.path J T K ∧
      IsRegularStripFamily (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) K ∧
      FloerVertex.AreHomotopic n { n with path := J, mem_generic := hP }
        φ (continuationChainMap n.diagram f s K)

/-- The map `φ` of complexes is a *triangle map* of a move of the upper circles: for a generic
path on the pair `(β, γ)` a cycle represents the top generator, and for every such cycle and a
generic family over the triangle `φ` is equivariantly homotopic to the count of triangles with
that cycle in the corner. A change of the upper circles has one
(`FurtherProofs.FloerNaturality.exists_isUpperChainMap`). Such a map `φ` induces exactly one map
of Floer groups, the triangle map `F(- ⊗ Θ)` of the move
(`FloerAnalysis.ElementaryMove.IsChainMap.existsUnique_isMap`). In positive genus any regular path,
top cycle and regular family will do: these are the maps homotopic to the count of their triangles
(`FurtherProofs.FloerNaturality.isUpperChainMap_iff_of_regular`).

See more: ozsvath-szabo-holomorphic-disks p.84 ; jtz-naturality-mapping-class p.98
Convention: generic families are taken with each corner size `T ≥ 1`, and that they exist is part of the meaning of generic, so that the condition is not empty; sums are finite, as the step is admissible, else 0; maps are taken up to homotopy. -/
def IsUpperChainMap (n n' : FloerVertex X f s)
    (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
    (φ : n.Chains →ₗ[ZMod 2] n'.Chains) : Prop :=
  HeegaardFloer.HoldsForGenericPath (a := Set.range ∘ n.diagram.upper)
    (b := Set.range ∘ σ.third) (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) fun J₂ =>
      (∃ θ, IsTopGenerator (Set.range ∘ n.diagram.upper) (Set.range ∘ σ.third)
        n.diagram.basepoint J₂ θ) ∧
      ∀ θ, IsTopGenerator (Set.range ∘ n.diagram.upper) (Set.range ∘ σ.third)
          n.diagram.basepoint J₂ θ →
        HoldsForGenericTriangleFamily (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
          (Set.range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric n.path J₂ σ.output fun K =>
            FloerVertex.AreHomotopic n n' φ (Finsupp.linearCombination (ZMod 2)
              fun p : _ × f.levels => ∑ᶠ q : _ × f.levels,
                Finsupp.single q (σ.coefficient K θ p.1 q.1 ((p.2 : ℤ) - q.2)) :)

/-- The map `φ` of complexes is a *triangle map* of a move of the lower circles: for a generic
path on the pair `(α', α)` a cycle represents the top generator, and for every such cycle and a
generic family over the triangle `φ` is equivariantly homotopic to the count of triangles with
that cycle in the corner. A change of the lower circles has one
(`FurtherProofs.FloerNaturality.exists_isLowerChainMap`). Such a map `φ` induces exactly one map
of Floer groups, the triangle map `F(Θ ⊗ -)` of the move
(`FloerAnalysis.ElementaryMove.IsChainMap.existsUnique_isMap`). In positive genus any regular path,
top cycle and regular family will do: these are the maps homotopic to the count of their triangles
(`FurtherProofs.FloerNaturality.isLowerChainMap_iff_of_regular`).

See more: ozsvath-szabo-holomorphic-disks p.84 ; jtz-naturality-mapping-class p.98
Convention: the top generator is that of `(α', α)`, which fits the complexes; generic families have each corner size `T ≥ 1`, and that they exist is part of the meaning of generic, so that the condition is not empty; sums are finite, as the step is admissible, else 0; maps are taken up to homotopy. -/
def IsLowerChainMap (n n' : FloerVertex X f s)
    (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
    (φ : n.Chains →ₗ[ZMod 2] n'.Chains) : Prop :=
  HeegaardFloer.HoldsForGenericPath (a := Set.range ∘ σ.third)
    (b := Set.range ∘ n.diagram.lower) (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.2) fun J₂ =>
      (∃ θ, IsTopGenerator (Set.range ∘ σ.third) (Set.range ∘ n.diagram.lower)
        n.diagram.basepoint J₂ θ) ∧
      ∀ θ, IsTopGenerator (Set.range ∘ σ.third) (Set.range ∘ n.diagram.lower)
          n.diagram.basepoint J₂ θ →
        HoldsForGenericTriangleFamily (Set.range ∘ σ.third) (Set.range ∘ n.diagram.lower)
          (Set.range ∘ n.diagram.upper) σ.marked σ.nearDiagonal σ.metric J₂ n.path σ.output
          fun K => FloerVertex.AreHomotopic n n' φ (Finsupp.linearCombination (ZMod 2)
            fun p : _ × f.levels => ∑ᶠ q : _ × f.levels,
              Finsupp.single q (σ.coefficient K θ p.1 q.1 ((p.2 : ℤ) - q.2)) :)

/-- The map `φ` of complexes is a *stabilisation map of complexes* to the vertex `n'`: for a
placement of the connected sum of the datum `K₀` with neck parameter `ε` whose structures are
suitable, so that `x ↦ x × {c}` is a chain map `ψ` to the complex of the stretched path `J'` with a
map `σ` on homology, and a regular family of nearly symmetric structures from `J'` to the path of
`n'`, the map is equivariantly homotopic to `ψ` followed by the map of complexes of the family. So
`φ` is, up to homotopy, the isomorphism of complexes `[x, i] ↦ [x × {c}, i]` followed by the map of
complexes of the family (`FurtherProofs.FloerNaturality.isStabilisationChainMap_iff`). For a long
neck the structures are suitable
(`FurtherTheory.FloerNaturality.existsUnique_isStabilisationMap_of_isLongNeck`), and each such map
is a homotopy equivalence
(`FurtherProofs.FloerNaturality.exists_isHomotopyInverse_of_isStabilisationChainMap`).

Convention: as `x ↦ x × {c}` is a bijection of generators, suitable makes it an isomorphism of complexes; that every long neck is suitable is the source's gluing theorem, and the moves that use this notion ask for long necks, as p.95 does; the paths are connected by families of any nearly symmetric structures, as there; maps are taken up to homotopy. 

With a long neck these maps form one class up to homotopy
(`FurtherProofs.FloerNaturality.isStabilisationChainMap_iff_areHomotopic`), which depends on the
two vertices alone (`FurtherProofs.FloerNaturality.areHomotopic_of_isStabilisationChainMap`).

See more: jtz-naturality-mapping-class p.113 ; ozsvath-szabo-holomorphic-disks p.95 ; ozsvath-szabo-holomorphic-disks p.48 -/
def IsStabilisationChainMap (n n' : FloerVertex X f s) (K₀ : StabilisationDatum n.diagram n.path)
    (ε : ℝ) (J' : n'.diagram.StructurePath) (φ : n.Chains →ₗ[ZMod 2] n'.Chains) : Prop :=
  ∃ (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) (h : K₀.ConnectedSum ⟨ε, hε⟩ ≃ₜ n'.diagram.Surface)
    (ψ : n.Chains →ₗ[ZMod 2] n'.Chains)
    (σ : n.floerGroup →ₗ[(ZMod 2)[X]]
      n'.diagram.homology J' f (n'.diagram.spinGenerators s)),
    K₀.IsPlacedBy ⟨ε, hε⟩ n'.diagram J' h ∧
    ψ = (Finsupp.linearCombination (ZMod 2) fun p : n.diagram.spinGenerators s × f.levels =>
      ∑ᶠ q : n'.diagram.spinGenerators s × f.levels, Finsupp.single q (pointCoefficient
        (fun x y => K₀.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) p.1 q.1 ((p.2 : ℤ) - q.2)) :) ∧
    InducesOnHomology ψ σ ∧
    ∃ (T : ℝ) (K : StripFamily 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)
        (SymmetricProductSpace n'.diagram.Surface (n'.diagram.genus + 1 - 1))),
      IsStripFamily (Set.range ∘ n'.diagram.lower) (Set.range ∘ n'.diagram.upper) n'.diagram.marked
        n'.diagram.nearDiagonal n'.diagram.metric Set.univ J' n'.path T K ∧
      IsRegularStripFamily (Set.range ∘ n'.diagram.lower) (Set.range ∘ n'.diagram.upper) K ∧
      FloerVertex.AreHomotopic n n' φ (continuationChainMap n'.diagram f s K ∘ₗ ψ)

/-- The map `φ` of the complexes at the ends of the move `μ` is *a chain map assigned to* `μ`: it
is equivariantly chain homotopic to the chain map by which the map of Floer groups of the move is
formed: that of the identification of generators for a diffeomorphism, of strips of index zero of
a generic family for a change of path or of analytic data, of triangles with a top generator, or of
`x ↦ x × {c}` followed by strips; a destabilisation has the homotopy inverses of the chain maps of
its stabilisation. A chain map assigned to a move induces exactly one map of Floer groups, and this
is the map assigned to the move (`FloerAnalysis.ElementaryMove.IsChainMap.existsUnique_isMap`).
Unless the move is a deformation of the data, they are all the maps that are homotopic to any one of
them (`FloerAnalysis.ElementaryMove.IsChainMap.iff_areHomotopic`).

See more: hendricks-manolescu-involutive-heegaard-floer p.10 ; jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.48
Convention: a class up to homotopy is assigned, as generic choices change the count by homotopies; generic is as in `FloerAnalysis.ElementaryMove.IsMap`, save that the family of a change of path lies in the open set of p.48, while those after a stabilisation are of any nearly symmetric structures, as all are there; the count itself must be a chain map. -/
def ElementaryMove.IsChainMap :
    {n n' : FloerVertex X f s} → ElementaryMove n n' →
      (n.Chains →ₗ[ZMod 2] n'.Chains) → Prop
  | _, _, .tautological n n' d _ _, φ =>
      ∃ h : n.diagram.Surface ≃ₜ n'.diagram.Surface,
        IsTransport d.toDiffeomorph n.diagram n.path n'.diagram n'.path h ∧
          FloerVertex.AreHomotopic n n' φ (Finsupp.linearCombination (ZMod 2)
            fun p : n.diagram.spinGenerators s × f.levels =>
              ∑ᶠ q : n'.diagram.spinGenerators s × f.levels, Finsupp.single q (pointCoefficient
                (fun x y => Carries h x.1.1 y.1.1) p.1 q.1 ((p.2 : ℤ) - q.2)) :)
  | _, _, .continuation n J hP, φ => IsContinuationChainMap n J hP φ
  | _, _, .deformation n n' _, φ =>
      ∃ T E F F' K, IsGenericDeformation n.diagram n.path n'.diagram n'.path T E F F' K ∧
        FloerVertex.AreHomotopic n n' φ (deformationChainMap f s F' K)
  | _, _, .upper n n' σ, φ => IsUpperChainMap n n' σ φ
  | _, _, .lower n n' σ, φ => IsLowerChainMap n n' σ φ
  | _, _, .stabilisation n n' K _ _ ε J' _ _, φ => IsStabilisationChainMap n n' K ε J' φ
  | _, _, .destabilisation n n' K _ _ ε J' _ _, φ =>
      ∃ ψ, IsStabilisationChainMap n n' K ε J' ψ ∧ n.IsHomotopyInverse n' ψ φ

/-- The map `φ` of the complexes at `n` and `n'` is a *composite of chain maps along a chain of
elementary moves* from `n` to `n'`: the family of these maps holds the identities and the chain
maps assigned to moves and is closed under composition and, for chains traversed backwards, under
homotopy inverses.

See more: hendricks-manolescu-involutive-heegaard-floer p.11 ; hendricks-manolescu-involutive-heegaard-floer p.10 ; jtz-naturality-mapping-class p.98
Convention: the empty chain has the identity, and a chain traversed backwards a homotopy inverse; that any two composites between the same vertices are homotopic is the naturality theorem, not part of it. -/
inductive IsChainMoveComposite : ∀ n n' : FloerVertex X f s,
    (n.Chains →ₗ[ZMod 2] n'.Chains) → Prop
  /-- The empty chain. -/
  | refl (n : FloerVertex X f s) : IsChainMoveComposite n n LinearMap.id
  /-- One move. -/
  | move {n n' : FloerVertex X f s} (μ : ElementaryMove n n')
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (hφ : μ.IsChainMap φ) :
      IsChainMoveComposite n n' φ
  /-- A chain backwards. -/
  | symm {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
      (h : IsChainMoveComposite n n' φ) (ψ : n'.Chains →ₗ[ZMod 2] n.Chains)
      (hψ : n.IsHomotopyInverse n' φ ψ) : IsChainMoveComposite n' n ψ
  /-- Two chains, one after the other. -/
  | trans {n n' n'' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
      {φ' : n'.Chains →ₗ[ZMod 2] n''.Chains}
      (h : IsChainMoveComposite n n' φ) (h' : IsChainMoveComposite n' n'' φ') :
      IsChainMoveComposite n n'' (φ' ∘ₗ φ)

end FloerAnalysis
