/-
Tests for the cellular chain complexes of a CW complex and of a regular covering of it.
-/
import Canon.AlgebraicTopology.CellularChain
import Canon.AlgebraicTopology.CellularChain.Witnesses.ProjectivePlane
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.CWComplex.CircleCovering
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.CWComplex.CoveringAugmentation
import Canon.Lemmas.Triangulation.CoveringComplexBasis
import Canon.Lemmas.Triangulation.CoveringComplexChain
import Canon.Lemmas.Triangulation.SimplexDifferential
import Canon.Lemmas.EulerStructure.FundamentalFamilyLift
import Canon.Topology.MaximalAbelianCovering

/-!
# Tests for the cellular chain complexes of a CW complex and of a covering

General facts, for a regular covering `p : E → X` of a CW complex with group `G`:

* the module of cellular `n`-chains of `E` is free over the group ring `ℤ[G]`, with a basis
  indexed by the `n`-cells of `X`: for every cell of `X` choose a cell of `E` above it; the
  classes of the chosen cells form a basis;
* so the module of `n`-chains is not zero when `X` has an `n`-cell, and it is zero when `X` has
  none;
* an element `g` of `G` sends the class of a lifted cell to the class of its translate by `g`;
* the two cases of the sources: for the universal covering, `G` is the fundamental group of `X`
  (Davis and Kirk); for the maximal abelian covering, `G = H₁(X)` (Turaev);
* over a triangulated space, in every degree, the differential sends the class of a lifted
  simplex to the alternating sum of the classes of its faces, and a face that is the translate
  by `g` of a chosen simplex counts with the coefficient `g`;
* for the covering of a finite simplicial complex `K` given by a colouring of its edges by a
  finite group `G` (the complex with the vertices `(v, g)`, over the realisation of `K`), the
  lifts of the simplices of `K` through the sheet of the unit are a basis over `ℤ[G]`, and the
  differential of the lift of a simplex is the alternating sum of the lifts of its faces, the
  face opposite to the first vertex `v₀` multiplied by the colour of the edge `v₀ v₁`: this is
  the whole complex, in all degrees;
* the sphere over the real projective plane, as in the example of Davis and Kirk, on the
  triangulation of the plane with six vertices and `G = ℤ/2` with generator `t`: the lifted
  triangles add up to a hemisphere whose boundary is `1 + t` times a half equator, the boundary
  of the half equator is `1 - t` times a lifted vertex, `1 - t` times the hemisphere is a
  cycle, and each of the three chains generates a free module of rank one;
* extending the scalars along the augmentation `ℤ[G] → ℤ` gives back the cellular chain complex
  of `X`, the class of a cell of `E` going to the class of the cell of `X` under it;
* extending the scalars along any homomorphism from `ℤ[G]` to a ring `F`, the chosen cells give
  a basis over `F` (Turaev's induced basis);
* the bases of chosen cells are also stated with the choice spelled out, as a family of
  continuous lifts of the characteristic maps of the cells of `X`.

The complex without the action of a group, `Topology.RelCWComplex.cellularChainComplexB`:

* for a CW complex itself, the classes of the characteristic maps of the cells are a basis of
  the cellular chains, and for a finite-dimensional complex the homology of the cellular chain
  complex is the singular homology; the same holds on a covering space, where the basis
  consists of all the translates of the chosen cells;
* the boundary of a `1`-cell is its end minus its origin, the boundary of a simplex over a
  triangulated space is the alternating sum of its faces, and two consecutive differentials
  compose to zero;
* the complex of the circle with one vertex and one edge is `R → R` with the zero map.

The complex over the group algebra, `Topology.RelCWComplex.equivariantCellularComplex`:

* it has the chains and the differentials of the complex above; a group element multiplies the
  class of a cell into the class of the translated cell, and a constant of the group algebra
  acts as the same element of the ring of coefficients;
* the chosen cells of a regular covering are a basis over `R[G]`, for every ring `R`;
* over a triangulated space, for every ring `R` and in every degree, the differential sends the
  class of a lifted simplex to the alternating sum of the classes of its faces, a face that is
  the translate by `g` of a chosen simplex counting with the coefficient `g`.

The circle `ℝ / ℤ`, with one vertex and one edge, and its universal covering `ℝ → ℝ / ℤ`, with
group the translations by integers; `t` is the translation by `1`:

* the cellular chain complex of the line is `ℤ[t, t⁻¹] → ℤ[t, t⁻¹]` in degrees `1` and `0`: the
  class of the vertex `a` is a basis in degree `0`, the class of the edge `[b, b + 1]` is a basis
  in degree `1`, and the modules of higher degree are zero;
* the translation by `k` sends the class of the vertex `a` to that of the vertex `k + a`, and
  the class of the edge `[b, b + 1]` to that of the edge `[k + b, k + b + 1]`;
* the differential sends the class of the edge `[b, b + 1]` to the class of its end `b + 1` minus
  the class of its origin `b`, that is, to `t - 1` times the class of the vertex `b`, and to
  `(t - 1) t ^ (b - a)` times the class of any vertex `a`;
* the differential is injective in degree `1` and is not surjective: the class of a vertex is
  not a boundary (the line has the homology of a point);
* the line is simply connected, so this is Davis and Kirk's complex over `ℤ[π₁]` for the circle:
  the fundamental group of the circle is the group of the translations by integers;
* the same values hold over the group algebra `R[t, t⁻¹]` of any ring `R`, and for the complex
  of the line without the action of the translations;
* the cells used are explicit: the vertex `a` is the constant map at the integer `a`, the edge
  `[b, b + 1]` is the affine map `x ↦ (x + 1) / 2 + b` of `[-1, 1]`, and `deck k` translates
  every cell by `k`.

The statements are proved in the lemma files under `Canon/Lemmas/CWComplex` and
`Canon/Lemmas/Triangulation`, and are restated here or deduced from them.
-/

namespace Topology.CWComplex.CellularChainSanity

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Set UnitAddCircle

universe u u' v w

section General

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]

/-- The class in the module `C_n(E)` of cellular `n`-chains of a cell of the covering space `E`,
given by a lift `f` to `E` of a characteristic map of an `n`-cell of `X` (a map from the closed
unit ball of `ℝ^n`): the class in `H_n(E^n, E^(n-1); ℤ)` of the singular simplex obtained by
composing `f` with the radial map from the standard `n`-simplex onto the ball. -/
noncomputable def cellClass (hp : IsQuotientCoveringMap p G) (n : ℕ)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) : (coveringCellularChainComplex hp).X n :=
  haveI := hp.toContinuousConstSMul
  equivariantCellClass ℤ (Set.univ : Set X) G (fun g _ => hp.map_smul g) n f

/-- **A cell above each cell gives a basis over the group ring.** For a regular covering
`p : E → X` of a CW complex with group `G` and a fundamental family `f` of cells of `E`, one over
each cell of `X`, the classes of the `n`-cells of the family form a basis of the module of
cellular `n`-chains of `E` over `ℤ[G]`. -/
theorem exists_basis_cellClass (hp : IsQuotientCoveringMap p G) (f : FundamentalFamily p)
    (n : ℕ) :
    ∃ b : Module.Basis (cell (Set.univ : Set X) n) (MonoidAlgebra ℤ G)
        ((coveringCellularChainComplex hp).X n),
      ∀ i, b i = cellClass hp n (f.lift n i) :=
  haveI := hp.toContinuousConstSMul
  exists_basis_equivariantCellularComplex ℤ hp f n

/-- An element `g` of the group sends the class of a cell of `E` to the class of its translate
by `g`. -/
theorem of_smul_cellClass (hp : IsQuotientCoveringMap p G) (n : ℕ) (g : G)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    MonoidAlgebra.of ℤ G g • cellClass hp n f =
      cellClass hp n ((⟨fun e => g • e, hp.continuous_const_smul g⟩ : C(E, E)).comp f) :=
  haveI := hp.toContinuousConstSMul
  of_smul_equivariantCellClass ℤ (Set.univ : Set X) G (fun g _ => hp.map_smul g) n g f

/-- The module of cellular `n`-chains of a regular covering of a CW complex `X` with group `G`
is free over `ℤ[G]`, on as many generators as `X` has `n`-cells. -/
theorem nonempty_basis (hp : IsQuotientCoveringMap p G) (n : ℕ) :
    Nonempty (Module.Basis (cell (Set.univ : Set X) n) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X n)) := by
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  exact ⟨(exists_basis_cellClass hp f n).choose⟩

/-- The module of cellular `n`-chains of a covering of `X` is not zero when `X` has an
`n`-cell. -/
theorem nontrivial_X (hp : IsQuotientCoveringMap p G) (n : ℕ)
    (i : cell (Set.univ : Set X) n) : Nontrivial ((coveringCellularChainComplex hp).X n) := by
  obtain ⟨b⟩ := nonempty_basis hp n
  exact ⟨⟨b i, 0, b.ne_zero i⟩⟩

/-- The module of cellular `n`-chains of a covering of `X` is zero when `X` has no `n`-cell, for
instance when `n` exceeds the dimension of `X`. -/
theorem subsingleton_X (hp : IsQuotientCoveringMap p G) (n : ℕ)
    [IsEmpty (cell (Set.univ : Set X) n)] :
    Subsingleton ((coveringCellularChainComplex hp).X n) := by
  obtain ⟨b⟩ := nonempty_basis hp n
  exact ⟨fun x y => b.ext_elem fun i => isEmptyElim i⟩

/-- Davis and Kirk's case, the universal covering: when the covering space `E` is simply
connected, the group `G` is the fundamental group of `X` (Mathlib's isomorphism
`IsQuotientCoveringMap.fundamentalGroupEquiv` onto the opposite group of `G`, loops being
composed in the other order), so the complex is one of modules over `ℤ[π₁(X)]`, and a choice of
a cell of `E` above each cell of `X` gives a basis of each module of cellular chains. -/
theorem exists_basis_of_simplyConnected [SimplyConnectedSpace E]
    (hp : IsQuotientCoveringMap p G) (f : FundamentalFamily p) (e : E) (n : ℕ) :
    Nonempty (FundamentalGroup X (p e) ≃* Gᵐᵒᵖ) ∧
      ∃ b : Module.Basis (cell (Set.univ : Set X) n) (MonoidAlgebra ℤ G)
          ((coveringCellularChainComplex hp).X n),
        ∀ i, b i = cellClass hp n (f.lift n i) :=
  ⟨⟨hp.fundamentalGroupEquiv ⟨e, rfl⟩⟩, exists_basis_cellClass hp f n⟩

end General

section Filtration

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The cells of a (relative) CW complex are a basis of its cellular chains: the module of
cellular `n`-chains of the complex itself (the case that the map `p` is the identity) is free on
the classes of the characteristic maps of the `n`-cells. -/
theorem cellularChainComplexB_id_exists_basis (C : Set X) {D : Set X} [RelCWComplex C D]
    (n : ℕ) :
    ∃ b : Module.Basis (cell C n) R ((cellularChainComplexB R (id : X → X) C).X n),
      ∀ (i : cell C n) (χ : C(Metric.closedBall (0 : Fin n → ℝ) 1, X)),
        (∀ x, χ x = map n i x) → b i = RelCWComplex.cellClass R (id : X → X) C n χ :=
  exists_basis_cellularChainComplex_id R C n

/-- Cellular homology is singular homology: for a finite-dimensional CW complex `X`, the
homology of the cellular chain complex of `X` is isomorphic to the singular homology of `X`,
and the isomorphism is the correspondence `IsCellularRepresentative` of classes. -/
theorem cellularChainComplexB_id_homology_linearEquiv [CWComplex (univ : Set X)]
    [RelCWComplex.FiniteDimensional (univ : Set X)] (n : ℕ) :
    ∃ e : (cellularChainComplexB R (id : X → X) (univ : Set X)).homology n ≃ₗ[R]
        (singularChainComplexB R X).homology n,
      ∀ a ξ, IsCellularRepresentative R (id : X → X) n a ξ ↔ e a = ξ :=
  exists_linearEquiv_isCellularRepresentative_id R n

variable {E : Type u} [TopologicalSpace E] [CWComplex (univ : Set X)] {p : E → X} {G : Type w}
  [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- The cellular chains of a covering space, without the action of the group: for a regular
covering `p : E → X` with group `G`, the module of cellular `n`-chains of `E` is free over the
ring of coefficients on the classes of all the translates of the cells of a fundamental family,
one for each `n`-cell of `X` and each element of `G`. -/
theorem cellularChainComplexB_covering_exists_basis (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (n : ℕ) :
    ∃ b : Module.Basis (cell (univ : Set X) n × G) R
        ((cellularChainComplexB R p (univ : Set X)).X n),
      ∀ (i : cell (univ : Set X) n) (g : G),
        b (i, g) = RelCWComplex.cellClass R p (univ : Set X) n ((smulMap G g).comp (f.lift n i)) :=
  exists_basis_cellularChainComplex R hp f n

/-- The cellular homology of a covering space of a finite-dimensional CW complex, for the CW
structure lifted from the base, is the singular homology of the covering space. -/
theorem cellularChainComplexB_covering_homology_linearEquiv
    [RelCWComplex.FiniteDimensional (univ : Set X)] (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (n : ℕ) :
    ∃ e : (cellularChainComplexB R p (univ : Set X)).homology n ≃ₗ[R]
        (singularChainComplexB R E).homology n,
      ∀ a ξ, IsCellularRepresentative R p n a ξ ↔ e a = ξ :=
  exists_linearEquiv_isCellularRepresentative R hp f n

end Filtration

section Boundary

variable (R : Type v) [CommRing R] {E : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace X] [T2Space X] (p : E → X) (C : Set X) {D : Set X} [RelCWComplex C D]

/-- The boundary of a `1`-cell is its end minus its origin: for a map `f` of the interval
`[-1, 1]` to `E` over the `1`-skeleton with ends over the `0`-skeleton, the differential sends
the class of `f` to the class of the point `f 1` minus the class of the point `f (-1)` (the
images of the vertices `1` and `0` of the standard `1`-simplex). -/
theorem cellularChainComplexB_d_cellClass_one (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, E))
    (hf : ∀ v, f v ∈ liftedSkeletonLT p C 2)
    (h₀ : f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) ∈ liftedSkeletonLT p C 1)
    (h₁ : f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)) ∈ liftedSkeletonLT p C 1) :
    ((cellularChainComplexB R p C).d 1 0).hom (RelCWComplex.cellClass R p C 1 f) =
      RelCWComplex.cellClass R p C 0
          (ContinuousMap.const _ (f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)))) -
        RelCWComplex.cellClass R p C 0
          (ContinuousMap.const _ (f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)))) :=
  cellularChainComplex_d_cellClass_one R p C f hf h₀ h₁

/-- The cellular chain of a cell, used in these tests: for a map `f` of the closed unit ball
of `ℝ^n` to `E`, it is the class in `H_n(p⁻¹ X^n, p⁻¹ X^(n-1); R)` of the singular simplex
`f ∘ r`, for the radial homeomorphism `r` of the standard `n`-simplex onto the ball. -/
theorem cellClass_eq_ofSimplex (n : ℕ) (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    (RelCWComplex.cellClass R p C n f : (cellularChainComplexB R p C).X n) =
      relativeHomology.ofSimplex R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n) n (f.comp (stdSimplex.toClosedBall n)) :=
  rfl

/-- Two consecutive differentials of the cellular chain complex compose to zero. -/
theorem cellularChainComplexB_d_comp_d (i j k : ℕ) (x : (cellularChainComplexB R p C).X i) :
    ((cellularChainComplexB R p C).d j k).hom (((cellularChainComplexB R p C).d i j).hom x) =
      0 :=
  congrArg (fun φ => φ.hom x) ((cellularChainComplexB R p C).d_comp_d i j k)

variable (G : Type w) [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- The equivariant complex has the chains and the differentials of the cellular chain complex:
a cellular chain `y`, read as an element of the module over the group algebra, has the same
boundary. -/
theorem equivariantCellularComplex_d_eq_cellularChainComplexB_d
    (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ)
    (y : (cellularChainComplexB R p C).X (n + 1)) :
    ((equivariantCellularComplex R C G hp).d (n + 1) n).hom
        ((deckRepresentation R C G hp (n + 1)).asModuleEquiv.symm y) =
      (deckRepresentation R C G hp n).asModuleEquiv.symm
        (((cellularChainComplexB R p C).d (n + 1) n).hom y) :=
  (equivariantCellularComplex_d_apply R C G hp n y).trans
    (congrArg (fun φ => (deckRepresentation R C G hp n).asModuleEquiv.symm (φ.hom y))
      (cellularChainComplex_dB R p C n).symm)

/-- The class of a cell in the equivariant complex is its cellular chain, read as an element of
the module over the group algebra. -/
theorem equivariantCellClass_eq_cellClass (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    (equivariantCellClass R C G hp n f : (equivariantCellularComplex R C G hp).X n) =
      (deckRepresentation R C G hp n).asModuleEquiv.symm (RelCWComplex.cellClass R p C n f) :=
  rfl

/-- In the equivariant complex, an element `g` of the group, as an element of the group
algebra, sends the class of a cell to the class of its translate by `g`. -/
theorem equivariantCellularComplex_of_smul_cellClass
    (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) (g : G)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    (MonoidAlgebra.of R G g • equivariantCellClass R C G hp n f :
        (equivariantCellularComplex R C G hp).X n) =
      equivariantCellClass R C G hp n ((smulMap G g).comp f) :=
  of_smul_equivariantCellClass R C G hp n g f

/-- In the equivariant complex, an element `r` of the ring of coefficients, as a constant of
the group algebra, acts on a cellular chain by the multiplication by `r`. -/
theorem equivariantCellularComplex_algebraMap_smul
    (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) (r : R)
    (y : (cellularChainComplexB R p C).X n) :
    (algebraMap R (MonoidAlgebra R G) r • (deckRepresentation R C G hp n).asModuleEquiv.symm y :
        (equivariantCellularComplex R C G hp).X n) =
      (deckRepresentation R C G hp n).asModuleEquiv.symm (r • y) :=
  ((deckRepresentation R C G hp n).asModuleEquiv_symm_map_smul r y).symm

end Boundary

section EquivariantBasis

variable (R : Type v) [CommRing R] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- Over any ring of coefficients `R`, the cells of a fundamental family of a regular covering
with group `G` are a basis of the equivariant cellular chain complex over `R[G]`. -/
theorem equivariantCellularComplex_exists_basis (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (n : ℕ) :
    ∃ b : Module.Basis (cell (univ : Set X) n) (MonoidAlgebra R G)
        ((equivariantCellularComplex R (univ : Set X) G fun g _ => hp.map_smul g).X n),
      ∀ i, b i = equivariantCellClass R (univ : Set X) G (fun g _ => hp.map_smul g) n
        (f.lift n i) :=
  exists_basis_equivariantCellularComplex R hp f n

end EquivariantBasis

section Simplex

variable {X E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E]

/-- The boundary of a simplex, in every dimension: for a space `E` over a triangulated space
`X` and a singular simplex `σ` of `E` over the `(n + 1)`-simplex `q` of the triangulation, the
differential of the cellular chain complex sends the class of `σ` to the alternating sum of
the classes of the faces of `σ`. -/
theorem cellularChainComplexB_d_cellClass_simplex (T : TriangulationB X) (p : E → X) {n : ℕ}
    (q : T.Simplex (n + 1)) (σ : C(stdSimplex ℝ (Fin (n + 2)), E))
    (hσ : ∀ x, p (σ x) = q.toSingular x) :
    letI := T.cwComplex
    ((cellularChainComplexB ℤ p (univ : Set X)).d (n + 1) n).hom
        (RelCWComplex.cellClass ℤ p (univ : Set X) (n + 1) (TriangulationB.ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        RelCWComplex.cellClass ℤ p (univ : Set X) n
          (TriangulationB.ballLift (σ.comp (stdFace i))) :=
  T.cellularChainComplex_d_cellClass_ballLift p q σ hσ

end Simplex

section MaximalAbelian

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- Turaev's case: for the maximal abelian covering `p : E → X` of a CW complex, the complex is
one of modules over `ℤ[H₁(X)]`, and the classes of the cells of a fundamental family form a
basis of each module of cellular chains of `E`. -/
theorem exists_basis_of_isMaximalAbelianCovering (hp : IsMaximalAbelianCovering p)
    (f : FundamentalFamily p) (n : ℕ) :
    ∃ b : Module.Basis (cell (Set.univ : Set X) n)
        (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
        ((coveringCellularChainComplex hp.1.toMultiplicative).X n),
      ∀ i, b i = cellClass hp.1.toMultiplicative n (f.lift n i) :=
  exists_basis_cellClass hp.1.toMultiplicative f n

end MaximalAbelian

section Circle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.uniqueCellZero
  UnitAddCircle.uniqueCellOne UnitAddCircle.continuousConstSMul_deck

/-- The cellular chain complex of the line over the circle, over the group ring
`ℤ[t, t⁻¹]` of the translations by integers: the class of the vertex `a` is a basis in degree
`0`, the class of the edge `[b, b + 1]` is a basis in degree `1`. -/
theorem exists_basis_circle (a b : ℤ) :
    ∃ B : ∀ n, Module.Basis (cell (univ : Set UnitAddCircle) n)
        (MonoidAlgebra ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
        ((coveringCellularChainComplex isQuotientCoveringMap_coe).X n),
      B 0 vertex = cellClass isQuotientCoveringMap_coe 0 (vertexLift a) ∧
        B 1 edge = cellClass isQuotientCoveringMap_coe 1 (edgeLift b) := by
  obtain ⟨B, hB⟩ := UnitAddCircle.exists_basis_equivariantCellClass ℤ a b
  exact ⟨B, hB 0 vertex, hB 1 edge⟩

/-- The modules of cellular chains of the line over the circle vanish in degrees at least
`2`. -/
theorem subsingleton_X_circle (n : ℕ) :
    Subsingleton ((coveringCellularChainComplex isQuotientCoveringMap_coe).X (n + 2)) :=
  subsingleton_equivariantCellularComplex_X ℤ n

/-- The differential of the cellular chain complex of the line over the circle sends the class
of the edge `[b, b + 1]` to `t - 1` times the class of the vertex `b`, where `t` is the
translation by `1`: the complex is `ℤ[t, t⁻¹] → ℤ[t, t⁻¹]` with differential `t - 1`. -/
theorem d_cellClass_edgeLift (b : ℤ) :
    ((coveringCellularChainComplex isQuotientCoveringMap_coe).d 1 0).hom
        (cellClass isQuotientCoveringMap_coe 1 (edgeLift b)) =
      (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) •
        cellClass isQuotientCoveringMap_coe 0 (vertexLift b) :=
  d_equivariantCellClass_edgeLift_self ℤ b

/-- The translation by `k` sends the class of the vertex `a` of the line to the class of the
vertex `k + a`. -/
theorem of_deck_smul_cellClass_vertexLift (k a : ℤ) :
    MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck k) •
        cellClass isQuotientCoveringMap_coe 0 (vertexLift a) =
      cellClass isQuotientCoveringMap_coe 0 (vertexLift (k + a)) := by
  rw [of_smul_cellClass]
  exact congrArg (cellClass isQuotientCoveringMap_coe 0) (smulMap_comp_vertexLift k a)

/-- The translation by `k` sends the class of the edge `[b, b + 1]` of the line to the class of
the edge `[k + b, k + b + 1]`. -/
theorem of_deck_smul_cellClass_edgeLift (k b : ℤ) :
    MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck k) •
        cellClass isQuotientCoveringMap_coe 1 (edgeLift b) =
      cellClass isQuotientCoveringMap_coe 1 (edgeLift (k + b)) := by
  rw [of_smul_cellClass]
  refine congrArg (cellClass isQuotientCoveringMap_coe 1) ?_
  ext x
  change deck k • edgeLift b x = edgeLift (k + b) x
  rw [deck_smul, edgeLift_apply, edgeLift_apply, Int.cast_add]
  ring

/-- The boundary of the edge `[b, b + 1]` of the line is its end minus its origin: the
differential sends the class of the edge to the class of the vertex `b + 1` minus the class of
the vertex `b`. -/
theorem d_cellClass_edgeLift_eq_sub (b : ℤ) :
    ((coveringCellularChainComplex isQuotientCoveringMap_coe).d 1 0).hom
        (cellClass isQuotientCoveringMap_coe 1 (edgeLift b)) =
      cellClass isQuotientCoveringMap_coe 0 (vertexLift (b + 1)) -
        cellClass isQuotientCoveringMap_coe 0 (vertexLift b) := by
  rw [d_cellClass_edgeLift, sub_smul, one_smul, of_deck_smul_cellClass_vertexLift, add_comm 1 b]

/-- In terms of the class of any vertex `a`, the differential of the class of the edge
`[b, b + 1]` is `(t - 1) t ^ (b - a)` times the class of `a`: the matrix of the differential
depends on the chosen cells through a unit `t ^ (b - a)` of the group ring. -/
theorem d_cellClass_edgeLift_vertexLift (a b : ℤ) :
    ((coveringCellularChainComplex isQuotientCoveringMap_coe).d 1 0).hom
        (cellClass isQuotientCoveringMap_coe 1 (edgeLift b)) =
      ((MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) *
        MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck (b - a))) •
        cellClass isQuotientCoveringMap_coe 0 (vertexLift a) :=
  d_equivariantCellClass_edgeLift ℤ a b

/-- The differential of the cellular chain complex of the line over the circle is injective in
degree `1`: the line has no first homology. -/
theorem d_injective_circle :
    Function.Injective ((coveringCellularChainComplex isQuotientCoveringMap_coe).d 1 0).hom := by
  intro x y hxy
  have h := (UnitAddCircle.equivariantCellularComplex_d_apply ℤ x).symm.trans
    (hxy.trans (UnitAddCircle.equivariantCellularComplex_d_apply ℤ y))
  exact UnitAddCircle.cellularChainComplex_d_injective ℤ h

/-- The differential of the cellular chain complex of the line over the circle is not
surjective in degree `1`: the class of a vertex is not a boundary, the line being non-empty
(its homology in degree `0` is `ℤ[t, t⁻¹] / (t - 1) = ℤ`). -/
theorem cellClass_vertexLift_notMem_range_d (a : ℤ) :
    cellClass isQuotientCoveringMap_coe 0 (vertexLift a) ∉
      LinearMap.range ((coveringCellularChainComplex isQuotientCoveringMap_coe).d 1 0).hom := by
  rintro ⟨x, hx⟩
  obtain ⟨B, hB0, hB1⟩ := exists_basis_circle a a
  have hx1 : x = (B 1).repr x edge • cellClass isQuotientCoveringMap_coe 1 (edgeLift a) := by
    conv_lhs => rw [← (B 1).sum_repr x, Fintype.sum_unique]
    rw [← hB1]
    congr 2
  rw [hx1, map_smul, d_cellClass_edgeLift, ← mul_smul, ← hB0] at hx
  have h2 := congrArg (fun y => (B 0).repr y vertex) hx
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at h2
  have h3 := congrArg (MonoidAlgebra.lift ℤ ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
    (1 : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →* ℤ)) h2
  rw [map_mul, map_sub, MonoidAlgebra.lift_of, MonoidHom.one_apply] at h3
  simp only [map_one, sub_self, mul_zero] at h3
  exact zero_ne_one h3

/-- Davis and Kirk's case on the circle: the line is simply connected, so the fundamental group
of the circle is the group of the translations by integers (its opposite, which is the same
group as it is commutative), and the complex `ℤ[t, t⁻¹] → ℤ[t, t⁻¹]` above is the cellular chain
complex of the universal covering of the circle over `ℤ[π₁]`. -/
theorem exists_basis_circle_of_simplyConnected (a b : ℤ) (n : ℕ) :
    Nonempty (FundamentalGroup UnitAddCircle ((0 : ℝ) : UnitAddCircle) ≃*
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))ᵐᵒᵖ) ∧
      ∃ B : Module.Basis (cell (univ : Set UnitAddCircle) n)
          (MonoidAlgebra ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
          ((coveringCellularChainComplex isQuotientCoveringMap_coe).X n),
        ∀ i, B i = cellClass isQuotientCoveringMap_coe n ((fundamentalFamily a b).lift n i) :=
  exists_basis_of_simplyConnected isQuotientCoveringMap_coe (fundamentalFamily a b) 0 n

end Circle

section CircleCoefficients

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.uniqueCellZero
  UnitAddCircle.uniqueCellOne UnitAddCircle.continuousConstSMul_deck

variable (R : Type v) [CommRing R]

/-- The cellular chain complex of the circle itself, with one vertex and one edge, over a
ring `R`: the classes of any characteristic maps of the vertex and of the edge are bases in
degrees `0` and `1`, and the modules of higher degree have the empty basis. -/
theorem cellularChainComplexB_circle_exists_basis
    (g : ∀ n, cell (univ : Set UnitAddCircle) n →
      C(Metric.closedBall (0 : Fin n → ℝ) 1, UnitAddCircle))
    (hg : ∀ n i v, g n i v = map (C := (univ : Set UnitAddCircle)) n i v) :
    ∃ B : ∀ n, Module.Basis (cell (univ : Set UnitAddCircle) n) R
        ((cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle)
          (univ : Set UnitAddCircle)).X n),
      ∀ n i, B n i = RelCWComplex.cellClass R (id : UnitAddCircle → UnitAddCircle)
        (univ : Set UnitAddCircle) n (g n i) :=
  exists_idCellBasis R g hg

/-- The differentials of the cellular chain complex of the circle vanish: the edge is a loop,
its end is its origin. The complex is `R → R` with the zero map, with homology `R` in the
degrees `0` and `1`. -/
theorem cellularChainComplexB_circle_d_eq_zero (i j : ℕ) :
    (cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle)).d i j = 0 :=
  idCellularChainComplex_d R i j

/-- The cellular chain complex of the line over the circle, without the action of the
translations: the boundary of the edge `[b, b + 1]` is the vertex `b + 1` minus the vertex
`b`. -/
theorem cellularChainComplexB_line_d_edgeLift (b : ℤ) :
    ((cellularChainComplexB R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle)).d 1 0).hom
        (RelCWComplex.cellClass R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1
          (edgeLift b)) =
      RelCWComplex.cellClass R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0
          (vertexLift (b + 1)) -
        RelCWComplex.cellClass R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0
          (vertexLift b) := by
  rw [← zeroBasis_apply, ← zeroBasis_apply]
  exact cellularChainComplex_d_edgeLift R b

/-- The differential of the cellular chain complex of the line over the circle is injective in
degree `1`, over every ring of coefficients: the line has no homology in degree `1`. -/
theorem cellularChainComplexB_line_d_injective :
    Function.Injective ((cellularChainComplexB R ((↑) : ℝ → UnitAddCircle)
      (univ : Set UnitAddCircle)).d 1 0).hom :=
  cellularChainComplex_d_injective R

/-- The classes of the vertices at the integers are a basis of the cellular `0`-chains of the
line over the circle, over every ring of coefficients. -/
theorem cellularChainComplexB_line_exists_basis_zero :
    ∃ B : Module.Basis ℤ R ((cellularChainComplexB R ((↑) : ℝ → UnitAddCircle)
        (univ : Set UnitAddCircle)).X 0),
      ∀ k, B k = RelCWComplex.cellClass R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0
        (vertexLift k) :=
  ⟨zeroBasis R, zeroBasis_apply R⟩

/-- The equivariant cellular chain complex of the line over the circle, over the group algebra
`R[t, t⁻¹]` of the translations by integers, for every ring `R`: the class of the vertex `a`
and the class of the edge `[b, b + 1]` are bases in degrees `0` and `1`. -/
theorem equivariantCellularComplex_line_exists_basis (a b : ℤ) :
    ∃ B : ∀ n, Module.Basis (cell (univ : Set UnitAddCircle) n)
        (MonoidAlgebra R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
        ((equivariantCellularComplex R (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).X n),
      B 0 vertex = equivariantCellClass R (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift a) ∧
        B 1 edge = equivariantCellClass R (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b) := by
  obtain ⟨B, hB⟩ := UnitAddCircle.exists_basis_equivariantCellClass R a b
  exact ⟨B, hB 0 vertex, hB 1 edge⟩

/-- Over every ring `R`, the differential of the equivariant cellular chain complex of the line
over the circle sends the class of the edge `[b, b + 1]` to `t - 1` times the class of the
vertex `b`, for the translation `t` by `1`. -/
theorem equivariantCellularComplex_line_d_edgeLift (b : ℤ) :
    ((equivariantCellularComplex R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom
        (equivariantCellClass R (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b)) =
      (MonoidAlgebra.of R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) •
        equivariantCellClass R (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift b) :=
  d_equivariantCellClass_edgeLift_self R b

/-- The modules of the equivariant cellular chain complex of the line over the circle vanish
in degrees at least `2`. -/
theorem equivariantCellularComplex_line_subsingleton (n : ℕ) :
    Subsingleton ((equivariantCellularComplex R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).X (n + 2)) :=
  subsingleton_equivariantCellularComplex_X R n

end CircleCoefficients

section CoveringSimplex

variable {X E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] {p : E → X}
  {G : Type w} [Group G] [MulAction G E]

/-- The differential of the cellular chain complex of a covering in every degree: for a regular
covering `p : E → X` of a triangulated space and a singular simplex `σ` of `E` over the
`(n + 1)`-simplex `q` of the triangulation, the differential sends the class of `σ` to the
alternating sum of the classes of the faces of `σ`. -/
theorem d_cellClass_simplex (T : TriangulationB X) {n : ℕ} (q : T.Simplex (n + 1))
    (σ : C(stdSimplex ℝ (Fin (n + 2)), E)) (hσ : ∀ x, p (σ x) = q.toSingular x) :
    letI := T.cwComplex
    ∀ hp : IsQuotientCoveringMap p G,
      ((coveringCellularChainComplex hp).d (n + 1) n).hom
          (cellClass hp (n + 1) (TriangulationB.ballLift σ)) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          cellClass hp n (TriangulationB.ballLift (σ.comp (stdFace i))) := by
  let _ := T.cwComplex
  intro hp
  have := hp.toContinuousConstSMul
  exact T.equivariantCellularComplex_d_cellClass_ballLift (fun g _ => hp.map_smul g) q σ hσ

/-- The coefficients in the group ring, in every degree: if the `i`-th face of a singular
simplex `σ` of `E` over a simplex of the triangulation is the translate by `g i` of a singular
simplex `τ i`, then the differential sends the class of `σ` to the sum of the
`(-1) ^ i • g i • [τ i]`. -/
theorem d_cellClass_simplex_of_faces (T : TriangulationB X) {n : ℕ} (q : T.Simplex (n + 1))
    (σ : C(stdSimplex ℝ (Fin (n + 2)), E)) (hσ : ∀ x, p (σ x) = q.toSingular x)
    (τ : Fin (n + 2) → C(stdSimplex ℝ (Fin (n + 1)), E)) (g : Fin (n + 2) → G)
    (hτ : ∀ i x, σ (stdFace i x) = g i • τ i x) :
    letI := T.cwComplex
    ∀ hp : IsQuotientCoveringMap p G,
      ((coveringCellularChainComplex hp).d (n + 1) n).hom
          (cellClass hp (n + 1) (TriangulationB.ballLift σ)) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          MonoidAlgebra.of ℤ G (g i) • cellClass hp n (TriangulationB.ballLift (τ i)) := by
  let _ := T.cwComplex
  intro hp
  refine (d_cellClass_simplex T q σ hσ hp).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [of_smul_cellClass]
  congr 2
  ext x
  exact hτ i _

end CoveringSimplex

section SimplicialCovering

open AbstractSimplicialComplex

variable {m : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
  (K : AbstractSimplicialComplex (Fin m)) {c : Fin m → Fin m → G}
  (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j * c j k = c i k)

/-- The complex of a simplicial covering is free on the simplices of the base. For a finite
simplicial complex `K` and a colouring `c` of its edges by a finite group `G` that is flat on
every face, the covering complex lies over the realisation of `K`, with group `G`. In every
degree `d` the module of cellular chains of the covering complex has a basis over `ℤ[G]`
indexed by the `d`-simplices of `K`: the vector of a simplex is the class of its lift through
the vertex `(v₀, 1)`, for its first vertex `v₀`. -/
theorem simplicialCovering_exists_basis (d : ℕ) :
    letI := (selfTriangulation K).cwComplex
    ∃ b : Module.Basis ((selfTriangulation K).Simplex d) (MonoidAlgebra ℤ G)
        ((coveringCellularChainComplex (isQuotientCoveringMap_coveringProj (K := K) hc)).X d),
      ∀ s, b s = simplexCell K hc s.vertex :=
  exists_basis_simplexCell K hc d

/-- The differential of the complex of a simplicial covering, on the basis of the lifted
simplices: for the vertices `v 0 < ⋯ < v (d + 1)` of a face of `K`, the boundary of the lift
through `(v 0, 1)` is the alternating sum of the lifts of the faces; the face opposite to `v 0`
starts at `v 1`, on the sheet of the colour of the edge `v 0, v 1`, and is multiplied by this
colour, and the other faces start at `v 0` and have the coefficient `1`. -/
theorem simplicialCovering_d_simplexCell {d : ℕ} (v : Fin (d + 2) → Fin m) (hmono : StrictMono v)
    (hv : Finset.univ.image v ∈ K.faces) :
    letI := (selfTriangulation K).cwComplex
    ((coveringCellularChainComplex (isQuotientCoveringMap_coveringProj (K := K) hc)).d
        (d + 1) d).hom (simplexCell K hc v) =
      ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
        MonoidAlgebra.of ℤ G (c (v 0) (v (i.succAbove 0))) •
          simplexCell K hc (v ∘ i.succAbove) :=
  d_simplexCell K hc v hmono hv

end SimplicialCovering

section ProjectivePlane

open AbstractSimplicialComplex

/-- The sphere over the real projective plane: for the triangulation of the projective plane
with six vertices and ten triangles, and the colouring of its edges by `ℤ/2` that is not `1` on
the five diagonals of the pentagon, the lifted simplices are a basis of the cellular chains of
the covering complex over `ℤ[ℤ/2]`: six vertices, fifteen edges and ten triangles. -/
theorem projectivePlane_exists_basis (d : ℕ) :
    letI := (selfTriangulation ProjectivePlane.complex).cwComplex
    ∃ b : Module.Basis ((selfTriangulation ProjectivePlane.complex).Simplex d)
        (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
        ((coveringCellularChainComplex (isQuotientCoveringMap_coveringProj
          (K := ProjectivePlane.complex) ProjectivePlane.colour_flat)).X d),
      ∀ s, b s = simplexCell ProjectivePlane.complex ProjectivePlane.colour_flat s.vertex :=
  exists_basis_simplexCell ProjectivePlane.complex ProjectivePlane.colour_flat d

/-- The differential of degree `2` over the projective plane is `1 + t`: the boundary of the
hemisphere, a sum of lifts of the ten triangles, is the half equator plus its translate by the
generator `t` of `ℤ/2`. -/
theorem projectivePlane_d_hemisphere :
    letI := (selfTriangulation ProjectivePlane.complex).cwComplex
    ((coveringCellularChainComplex (isQuotientCoveringMap_coveringProj
        (K := ProjectivePlane.complex) ProjectivePlane.colour_flat)).d 2 1).hom
        ProjectivePlane.hemisphere =
      (1 + MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) ProjectivePlane.t) •
        ProjectivePlane.equator :=
  ProjectivePlane.boundary_hemisphere

/-- The differential of degree `1` over the projective plane is `1 - t`: the boundary of the
half equator, a path of five lifted edges from the translate of a vertex to the vertex, is the
lifted vertex minus its translate. -/
theorem projectivePlane_d_equator :
    letI := (selfTriangulation ProjectivePlane.complex).cwComplex
    ((coveringCellularChainComplex (isQuotientCoveringMap_coveringProj
        (K := ProjectivePlane.complex) ProjectivePlane.colour_flat)).d 1 0).hom
        ProjectivePlane.equator =
      (1 - MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) ProjectivePlane.t) •
        ProjectivePlane.vertex :=
  ProjectivePlane.boundary_equator

/-- The hemisphere minus its translate, the whole sphere, is a cycle of the cellular chain
complex of the sphere over the projective plane. -/
theorem projectivePlane_d_one_sub_smul_hemisphere :
    letI := (selfTriangulation ProjectivePlane.complex).cwComplex
    ((coveringCellularChainComplex (isQuotientCoveringMap_coveringProj
        (K := ProjectivePlane.complex) ProjectivePlane.colour_flat)).d 2 1).hom
        ((1 - MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) ProjectivePlane.t) •
          ProjectivePlane.hemisphere) = 0 :=
  ProjectivePlane.boundary_one_sub_smul_hemisphere

/-- The hemisphere, the half equator and the lifted vertex each generate a free module of rank
one over `ℤ[ℤ/2]`: no element of the group ring other than `0` annihilates any of them. So on
these three chains the complex is `ℤ[ℤ/2] → ℤ[ℤ/2] → ℤ[ℤ/2]`, with the differentials `1 + t`
and `1 - t` of the two theorems above. -/
theorem projectivePlane_smul_eq_zero_iff (a : MonoidAlgebra ℤ (Multiplicative (ZMod 2))) :
    letI := (selfTriangulation ProjectivePlane.complex).cwComplex
    ((a • ProjectivePlane.hemisphere : (coveringCellularChainComplex
        (isQuotientCoveringMap_coveringProj (K := ProjectivePlane.complex)
          ProjectivePlane.colour_flat)).X 2) = 0 ↔ a = 0) ∧
      (a • ProjectivePlane.equator = 0 ↔ a = 0) ∧ (a • ProjectivePlane.vertex = 0 ↔ a = 0) :=
  ⟨ProjectivePlane.smul_hemisphere_eq_zero_iff a, ProjectivePlane.smul_equator_eq_zero_iff a,
    ProjectivePlane.smul_vertex_eq_zero_iff a⟩

end ProjectivePlane

section Augmentation

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]

/-- The complex of the base from the complex of the covering: for a regular covering
`p : E → X` with group `G`, the extension of scalars of the cellular chain complex of `E`
along the augmentation `ℤ[G] → ℤ`, which sends every element of `G` to `1`, is isomorphic to
the cellular chain complex of `X`, and the isomorphism sends `1 ⊗ ẽ`, for a cell `ẽ` of a
fundamental family, to the class of the cell `p ∘ ẽ` of `X` under it. -/
theorem exists_iso_extendScalars_augmentation (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) :
    ∃ Φ : ExtendScalars.complex
          ((MonoidAlgebra.lift ℤ ℤ G 1 : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ) : MonoidAlgebra ℤ G →+* ℤ)
          (coveringCellularChainComplex hp) ≅
        cellularChainComplexB ℤ (id : X → X) (univ : Set X),
      ∀ (n : ℕ) (i : cell (univ : Set X) n),
        (Φ.hom.f n).hom (ExtendScalars.mk
            ((MonoidAlgebra.lift ℤ ℤ G 1 : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ) : MonoidAlgebra ℤ G →+* ℤ)
            (cellClass hp n (f.lift n i))) =
          RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n
            ((⟨p, hp.continuous⟩ : C(E, X)).comp (f.lift n i)) := by
  obtain ⟨Φ, hΦ⟩ := exists_iso_extendScalars_coveringCellularChainComplex hp
    ((MonoidAlgebra.lift ℤ ℤ G 1 : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ) : MonoidAlgebra ℤ G →+* ℤ)
    (fun g => (MonoidAlgebra.lift_of (1 : G →* ℤ) g).trans rfl)
  refine ⟨Φ, fun n i => hΦ n (f.lift n i) (fun x => ?_) (fun x hx => ?_)⟩
  · unfold liftedSkeletonLT
    rw [mem_preimage, Nat.cast_add_one, f.apply_lift]
    exact closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩
  · unfold liftedSkeletonLT
    rw [mem_preimage, f.apply_lift]
    exact (map_mem_skeletonLT_iff i x.2).2 (mem_sphere_zero_iff_norm.2 hx)

/-- Turaev's induced basis: for a homomorphism `φ` from the group ring `ℤ[G]` to a ring `F`, the
cells `ẽ` of a fundamental family give the basis `1 ⊗ ẽ` of the module `F ⊗ C_n(E)` of the
complex over `F` obtained from the cellular chain complex of the covering by extension of
scalars along `φ`. -/
theorem exists_basis_extendScalars (hp : IsQuotientCoveringMap p G) (f : FundamentalFamily p)
    {F : Type v} [Ring F] (φ : MonoidAlgebra ℤ G →+* F) (n : ℕ) :
    ∃ b : Module.Basis (cell (univ : Set X) n) F
        ((ExtendScalars.complex φ (coveringCellularChainComplex hp)).X n),
      ∀ i, b i = ExtendScalars.mk φ (cellClass hp n (f.lift n i)) := by
  obtain ⟨B, hB⟩ := exists_basis_cellClass hp f n
  exact ⟨ExtendScalars.basis φ B, fun i =>
    (ExtendScalars.basis_apply φ B i).trans (congrArg (ExtendScalars.mk φ) (hB i))⟩

end Augmentation

section Lifts

variable (R : Type v) [CommRing R] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]

/-- The basis of lifted cells, with the lifts spelled out: for a regular covering `p : E → X`
of a CW complex with group `G`, choose for every cell of `X` a continuous lift `g n i` to `E` of
its characteristic map. The classes of the chosen lifts of the `n`-cells are a basis of the
module of cellular `n`-chains of `E` over `ℤ[G]`. -/
theorem exists_basis_cellClass_of_lifts (hp : IsQuotientCoveringMap p G)
    (g : ∀ n, cell (univ : Set X) n → C(Metric.closedBall (0 : Fin n → ℝ) 1, E))
    (hg : ∀ n i v, p (g n i v) = map (C := (univ : Set X)) n i v) (n : ℕ) :
    ∃ b : Module.Basis (cell (univ : Set X) n) (MonoidAlgebra ℤ G)
        ((coveringCellularChainComplex hp).X n),
      ∀ i, b i = cellClass hp n (g n i) :=
  exists_basis_cellClass hp (FundamentalFamily.mk hp.isCoveringMap g hg) n

variable [ContinuousConstSMul G E]

/-- The same basis over the group algebra `R[G]` of any ring of coefficients `R`, with the
lifts of the characteristic maps spelled out. -/
theorem equivariantCellularComplex_exists_basis_of_lifts (hp : IsQuotientCoveringMap p G)
    (g : ∀ n, cell (univ : Set X) n → C(Metric.closedBall (0 : Fin n → ℝ) 1, E))
    (hg : ∀ n i v, p (g n i v) = map (C := (univ : Set X)) n i v) (n : ℕ) :
    ∃ b : Module.Basis (cell (univ : Set X) n) (MonoidAlgebra R G)
        ((equivariantCellularComplex R (univ : Set X) G fun γ _ => hp.map_smul γ).X n),
      ∀ i, b i = equivariantCellClass R (univ : Set X) G (fun γ _ => hp.map_smul γ) n (g n i) :=
  equivariantCellularComplex_exists_basis R hp (FundamentalFamily.mk hp.isCoveringMap g hg) n

/-- Without the action of the group, and with the lifts of the characteristic maps spelled out:
the module of cellular `n`-chains of the covering space is free over `R` on the classes of all
the translates `γ • g n i` of the chosen lifts, one for each `n`-cell `i` of `X` and each
element `γ` of `G`. -/
theorem cellularChainComplexB_covering_exists_basis_of_lifts (hp : IsQuotientCoveringMap p G)
    (g : ∀ n, cell (univ : Set X) n → C(Metric.closedBall (0 : Fin n → ℝ) 1, E))
    (hg : ∀ n i v, p (g n i v) = map (C := (univ : Set X)) n i v) (n : ℕ) :
    ∃ b : Module.Basis (cell (univ : Set X) n × G) R
        ((cellularChainComplexB R p (univ : Set X)).X n),
      ∀ (i : cell (univ : Set X) n) (γ : G),
        b (i, γ) = RelCWComplex.cellClass R p (univ : Set X) n ((smulMap G γ).comp (g n i)) :=
  cellularChainComplexB_covering_exists_basis R hp (FundamentalFamily.mk hp.isCoveringMap g hg) n

end Lifts

section CircleCells

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.uniqueCellZero
  UnitAddCircle.uniqueCellOne UnitAddCircle.continuousConstSMul_deck

/-- The vertex `a` of the line, in the tests of the circle above, is the constant map at the
integer `a`. -/
theorem cellClass_vertexLift_eq_const (a : ℤ) :
    cellClass isQuotientCoveringMap_coe 0 (vertexLift a) =
      cellClass isQuotientCoveringMap_coe 0 (ContinuousMap.const _ (a : ℝ)) :=
  rfl

/-- The edge `[b, b + 1]` of the line, in the tests of the circle above, is the affine map
`x ↦ (x + 1) / 2 + b` of the interval `[-1, 1]`, the closed unit ball of `ℝ`, onto
`[b, b + 1]`. -/
theorem cellClass_edgeLift_eq_of_apply (b : ℤ) (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, ℝ))
    (hf : ∀ x, f x = (x.1 0 + 1) / 2 + b) :
    cellClass isQuotientCoveringMap_coe 1 (edgeLift b) = cellClass isQuotientCoveringMap_coe 1 f :=
  congrArg (cellClass isQuotientCoveringMap_coe 1) (ContinuousMap.ext fun x =>
    (edgeLift_apply b x).trans ((hf x).trans (by rw [div_eq_mul_inv])).symm)

/-- The element `deck k` of the group of the covering of the circle is the translation by the
integer `k`: it sends the class of a cell `f` of the line, of any dimension, to the class of
the cell `x ↦ k + f x`. -/
theorem of_deck_smul_cellClass_eq_add (k : ℤ) (n : ℕ)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, ℝ)) :
    MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck k) •
        cellClass isQuotientCoveringMap_coe n f =
      cellClass isQuotientCoveringMap_coe n (ContinuousMap.const _ (k : ℝ) + f) := by
  rw [of_smul_cellClass]
  exact congrArg (cellClass isQuotientCoveringMap_coe n)
    (ContinuousMap.ext fun v => deck_smul k (f v))

end CircleCells

section SimplexCoefficients

variable (R : Type v) [CommRing R] {X E : Type} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace E]

/-- The cell given by a singular simplex `σ`, in the tests on triangulated spaces:
`TriangulationB.ballLift σ` is `σ` reparametrised by the closed ball, so its cellular chain is
the relative homology class of the singular simplex `σ` itself. -/
theorem cellClass_ballLift (p : E → X) (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    (RelCWComplex.cellClass R p C n (TriangulationB.ballLift σ) :
        (cellularChainComplexB R p C).X n) =
      relativeHomology.ofSimplex R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n) n σ :=
  congrArg (relativeHomology.ofSimplex R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
    (liftedSkeletonLT_subset_succ p C n) n) (TriangulationB.ballLift_comp_toClosedBall σ)

/-- The boundary of a simplex over any ring of coefficients `R`, in every dimension: for a space
`E` over a triangulated space `X` and a singular simplex `σ` of `E` over the `(n + 1)`-simplex
`q` of the triangulation, the differential of the cellular chain complex with coefficients in
`R` sends the class of `σ` to the alternating sum of the classes of the faces of `σ`. -/
theorem cellularChainComplexB_d_cellClass_simplex_coefficients (T : TriangulationB X)
    (p : E → X) {n : ℕ} (q : T.Simplex (n + 1)) (σ : C(stdSimplex ℝ (Fin (n + 2)), E))
    (hσ : ∀ x, p (σ x) = q.toSingular x) :
    letI := T.cwComplex
    ((cellularChainComplexB R p (univ : Set X)).d (n + 1) n).hom
        (RelCWComplex.cellClass R p (univ : Set X) (n + 1) (TriangulationB.ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        RelCWComplex.cellClass R p (univ : Set X) n
          (TriangulationB.ballLift (σ.comp (stdFace i))) :=
  T.cellularChainComplexB_d_cellClass_ballLift R p q σ hσ

variable {p : E → X} {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- The differential of the complex over the group algebra `R[G]`, for any ring `R`, in every
degree: for a group `G` acting on `E` along the fibres of `p : E → X` over a triangulated space
and a singular simplex `σ` of `E` over the `(n + 1)`-simplex `q`, the differential sends the
class of `σ` to the alternating sum of the classes of the faces of `σ`. -/
theorem equivariantCellularComplex_d_cellClass_simplex (T : TriangulationB X)
    (hp : ∀ (γ : G) (e : E), p (γ • e) = p e) {n : ℕ} (q : T.Simplex (n + 1))
    (σ : C(stdSimplex ℝ (Fin (n + 2)), E)) (hσ : ∀ x, p (σ x) = q.toSingular x) :
    letI := T.cwComplex
    ((equivariantCellularComplex R (univ : Set X) G hp).d (n + 1) n).hom
        (equivariantCellClass R (univ : Set X) G hp (n + 1) (TriangulationB.ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        equivariantCellClass R (univ : Set X) G hp n
          (TriangulationB.ballLift (σ.comp (stdFace i))) :=
  T.equivariantCellularComplex_d_equivariantCellClass_ballLift R hp q σ hσ

/-- The coefficients in the group algebra `R[G]`, for any ring `R`, in every degree: if the
`i`-th face of a singular simplex `σ` of `E` over a simplex of the triangulation is the
translate by `g i` of a singular simplex `τ i`, then the differential sends the class of `σ` to
the sum of the `(-1) ^ i • g i • [τ i]`. -/
theorem equivariantCellularComplex_d_cellClass_simplex_of_faces (T : TriangulationB X)
    (hp : ∀ (γ : G) (e : E), p (γ • e) = p e) {n : ℕ} (q : T.Simplex (n + 1))
    (σ : C(stdSimplex ℝ (Fin (n + 2)), E)) (hσ : ∀ x, p (σ x) = q.toSingular x)
    (τ : Fin (n + 2) → C(stdSimplex ℝ (Fin (n + 1)), E)) (g : Fin (n + 2) → G)
    (hτ : ∀ i x, σ (stdFace i x) = g i • τ i x) :
    letI := T.cwComplex
    ((equivariantCellularComplex R (univ : Set X) G hp).d (n + 1) n).hom
        (equivariantCellClass R (univ : Set X) G hp (n + 1) (TriangulationB.ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        MonoidAlgebra.of R G (g i) •
          equivariantCellClass R (univ : Set X) G hp n (TriangulationB.ballLift (τ i)) := by
  let _ := T.cwComplex
  refine (equivariantCellularComplex_d_cellClass_simplex R T hp q σ hσ).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [equivariantCellularComplex_of_smul_cellClass]
  congr 2
  ext x
  exact hτ i _

end SimplexCoefficients

end Topology.CWComplex.CellularChainSanity
