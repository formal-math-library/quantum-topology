/-
Tests for combinatorial Euler structures.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.EulerStructure.Combinatorial
import Canon.Lemmas.ComplementaryLemmas.EulerStructure.Points
import Canon.Lemmas.CWComplex.CircleSubdivision
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.CWComplex.SubdivisionCount
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.EulerStructure.SubdivisionImage
import Canon.Lemmas.SingularHomology.EulerCover

/-!
# Tests for combinatorial Euler structures

For a finite CW complex `X` (a Mathlib CW structure on `Set.univ`):

* an Euler chain exists only if the alternating number of cells vanishes, and on a
  path-connected `X` exactly then; its points are distinct and are determined by its singular
  chain, the circle with one vertex and one edge carries an Euler chain, running from the point
  of the edge to the vertex, and a non-empty finite discrete space carries none;
* the alternating number of cells is the Euler characteristic of `X`, the alternating sum of the
  ranks of its singular homology groups, so a path-connected finite CW complex in a Hausdorff
  space has Euler structures exactly when `χ(X) = 0`;
* the quotient `ξ / η ∈ H₁(X)` of two Euler chains exists and is unique, it is trivial for
  `ξ = η`, and `η / ξ = (ξ / η)⁻¹`, `ξ / ζ = (ξ / η) (η / ζ)`, written additively;
* two Euler chains represent the same Euler structure exactly when their quotient is trivial, and
  every Euler structure is represented by a chain with given points in the open cells;
* there are Euler structures exactly when the Euler characteristic of every component vanishes;
* the class of a cycle `z` sends `[ξ]` to `[ξ + z]`, whatever cycle represents the class, this
  action of `H₁(X)` on the Euler structures is free and transitive, and `h +ᵥ [η] = [ξ]`
  exactly when `h = ξ / η`; the Euler structures of the circle are permuted simply transitively
  by the integers;
* two cycles added one after the other act by the sum of their classes, the opposite class takes
  a cycle away, distinct classes carry an Euler structure to distinct Euler structures, so an
  Euler structure identifies `Eul(X)` with `H₁(X)`, and `h +ᵥ [ξ] = h' +ᵥ [η]` exactly when
  `ξ / η = h' - h`; on the circle, adding a loop that winds `k` times acts by `k`, and the
  generator of `H₁(S¹)` fixes no Euler structure;
* for the trivial subdivision of `X`, the correspondence of Euler structures is the identity,
  and the correspondence of Euler structures of a subdivision commutes with the action of
  `H₁(X)` and preserves the class that carries one Euler structure to another;
* an Euler structure has at most one image among the Euler structures of a subdivision, and an
  Euler structure of the subdivision is the image of at most one Euler structure;
* for every cellular subdivision of a finite CW complex in a Hausdorff space, every Euler
  structure has an image and every Euler structure of the subdivision is an image, so the
  correspondence is a bijection: the cells of the subdivision inside a cell of dimension `n`
  have the alternating number `(-1) ^ n`;
* the correspondence is transitive: for a subdivision of a subdivision, the image of the image
  of an Euler structure is its image;
* the circle with two vertices and two edges is a cellular subdivision of the circle with one
  vertex and one edge, and not conversely; an Euler structure of the latter and its image among
  the Euler structures of the former are given by explicit Euler chains, and the Euler
  structures of the two correspond bijectively; where one CW structure is not a subdivision of
  another, no Euler structure is an image.

The general statements are proved in the lemma files `Canon.Lemmas.EulerStructure.Quotient` and
`Canon.Lemmas.EulerStructure.SubdivisionImage` and are restated here; the examples on the circle
are proved here.
-/

namespace Topology.CWComplex

universe u

open CategoryTheory AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

namespace EulerStructureSanity

section SignedSum

omit fin in
/-- The alternating sum over the cells, written out. -/
theorem signedCellSum_eq_finsum {M : Type*} [AddCommGroup M]
    (f : (Σ n, cell (Set.univ : Set X) n) → M) :
    signedCellSum f = ∑ᶠ c : Σ n, cell (Set.univ : Set X) n, (-1 : ℤ) ^ c.1 • f c :=
  Topology.CWComplex.signedCellSum_eq_finsum f

omit fin in
/-- The alternating sum of zeros vanishes. -/
theorem signedCellSum_zero {M : Type*} [AddCommGroup M] :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (0 : M)) = 0 :=
  Topology.CWComplex.signedCellSum_zero

/-- The alternating sum over the cells is additive. -/
theorem signedCellSum_add {M : Type*} [AddCommGroup M]
    (f g : (Σ n, cell (Set.univ : Set X) n) → M) :
    signedCellSum (fun c => f c + g c) = signedCellSum f + signedCellSum g :=
  Topology.CWComplex.signedCellSum_add f g

/-- The alternating sum over the cells commutes with differences. -/
theorem signedCellSum_sub {M : Type*} [AddCommGroup M]
    (f g : (Σ n, cell (Set.univ : Set X) n) → M) :
    signedCellSum (fun c => f c - g c) = signedCellSum f - signedCellSum g :=
  Topology.CWComplex.signedCellSum_sub f g

/-- Additive maps commute with the alternating sum over the cells. -/
theorem map_signedCellSum {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N)
    (f : (Σ n, cell (Set.univ : Set X) n) → M) :
    φ (signedCellSum f) = signedCellSum fun c => φ (f c) :=
  Topology.CWComplex.map_signedCellSum φ f

omit fin in
/-- A signed sum over the cells of boundaries is a boundary. -/
theorem signedCellSum_mem_range_d
    (f : (Σ n, cell (Set.univ : Set X) n) → (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 1)
    (hf : ∀ c, f c ∈ LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom) :
    signedCellSum f ∈
      LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom :=
  Topology.CWComplex.signedCellSum_mem_range_d f hf

/-- The alternating sum of a constant family is the alternating number of cells times the
constant. -/
theorem signedCellSum_const {M : Type*} [AddCommGroup M] (m : M) :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => m) =
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) • m :=
  Topology.CWComplex.signedCellSum_const m

/-- The boundary of a signed sum of arcs is the signed sum of their end points minus the signed
sum of their starting points. -/
theorem d_signedCellSum_simplexChain {Y : Type u} [TopologicalSpace Y]
    (τ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), Y)) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).d 1 0).hom
        (signedCellSum fun c => simplexChain (τ c)) =
      signedCellSum (fun c => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (τ c (stdSimplex.vertex 1)))) -
      signedCellSum (fun c => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (τ c (stdSimplex.vertex 0)))) :=
  Topology.CWComplex.d_signedCellSum_simplexChain τ

end SignedSum

section Chains

/-- If a finite CW complex carries an Euler chain, then the alternating number of its cells,
its Euler characteristic, vanishes. -/
theorem EulerChain.signedCellSum_one (ξ : EulerChain X) :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0 :=
  Topology.CWComplex.EulerChain.signedCellSum_one ξ

/-- The points of an Euler chain in distinct cells are distinct. -/
theorem EulerChain.point_injective (ξ : EulerChain X) : Function.Injective ξ.point :=
  Topology.CWComplex.EulerChain.point_injective ξ

/-- **An Euler chain is determined by its singular 1-chain**: the points are read off from the
boundary of the chain, each open cell containing exactly one of them. -/
theorem EulerChain.eq_of_chain_eq {ξ η : EulerChain X} (h : ξ.chain = η.chain) : ξ = η :=
  Topology.CWComplex.EulerChain.eq_of_chain_eq h

/-- A path-connected finite CW complex carries an Euler chain exactly when the alternating
number of its cells, its Euler characteristic, vanishes: the chain is a spider of arcs from one
point to the centres of the cells. -/
theorem nonempty_eulerChain_iff [PathConnectedSpace X] :
    Nonempty (EulerChain X) ↔
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0 :=
  Topology.CWComplex.nonempty_eulerChain_iff

/-- The chain `ξ - η + ∑ c, (-1) ^ dim c • γ c` built from two Euler chains and paths joining
their points has vanishing boundary. -/
theorem EulerChain.d_sub_add_signedCellSum (ξ η : EulerChain X)
    (γ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), X))
    (h0 : ∀ c, γ c (stdSimplex.vertex 0) = ξ.point c)
    (h1 : ∀ c, γ c (stdSimplex.vertex 1) = η.point c) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
        (ξ.chain - η.chain + signedCellSum fun c => simplexChain (γ c)) = 0 :=
  Topology.CWComplex.EulerChain.d_sub_add_signedCellSum ξ η γ h0 h1

/-- Any two Euler chains have a quotient. -/
theorem EulerChain.exists_isQuotient (ξ η : EulerChain X) : ∃ h, ξ.IsQuotient η h :=
  Topology.CWComplex.EulerChain.exists_isQuotient ξ η

/-- The quotient of two Euler chains is unique: it does not depend on the paths chosen inside
the cells. -/
theorem EulerChain.IsQuotient.unique {ξ η : EulerChain X}
    {h h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hq : ξ.IsQuotient η h) (hq' : ξ.IsQuotient η h') : h = h' :=
  Topology.CWComplex.EulerChain.IsQuotient.unique hq hq'

/-- The quotient of an Euler chain by itself is trivial. -/
theorem EulerChain.isQuotient_self (ξ : EulerChain X) : ξ.IsQuotient ξ 0 :=
  Topology.CWComplex.EulerChain.isQuotient_self ξ

/-- Exchanging two Euler chains changes their quotient into its opposite. -/
theorem EulerChain.IsQuotient.symm {ξ η : EulerChain X}
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hq : ξ.IsQuotient η h) : η.IsQuotient ξ (-h) :=
  Topology.CWComplex.EulerChain.IsQuotient.symm hq

/-- The quotients of Euler chains compose: `ξ / ζ = (ξ / η) (η / ζ)`, written additively. -/
theorem EulerChain.IsQuotient.trans {ξ η ζ : EulerChain X}
    {h h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hq : ξ.IsQuotient η h) (hq' : η.IsQuotient ζ h') : ξ.IsQuotient ζ (h + h') :=
  Topology.CWComplex.EulerChain.IsQuotient.trans hq hq'

/-- Two Euler chains have exactly one quotient. -/
theorem EulerChain.existsUnique_isQuotient (ξ η : EulerChain X) : ∃! h, ξ.IsQuotient η h :=
  Topology.CWComplex.EulerChain.existsUnique_isQuotient ξ η

end Chains

section Structures

/-- Two Euler chains represent the same Euler structure exactly when their quotient is
trivial. -/
theorem EulerStructure.mk_eq_mk_iff (ξ η : EulerChain X) :
    EulerStructure.mk ξ = EulerStructure.mk η ↔ ξ.IsQuotient η 0 :=
  Topology.CWComplex.EulerStructure.mk_eq_mk_iff ξ η

/-- Every Euler structure is represented by an Euler chain. -/
theorem EulerStructure.exists_mk_eq (e : EulerStructure X) : ∃ ξ, EulerStructure.mk ξ = e :=
  Topology.CWComplex.EulerStructure.exists_mk_eq e

/-- The points may be chosen freely: every Euler structure is represented by an Euler chain with
given points in the open cells. -/
theorem EulerStructure.exists_mk_eq_and_point_eq (e : EulerStructure X)
    (p : (Σ n, cell (Set.univ : Set X) n) → X) (hp : ∀ c, p c ∈ openCell c.1 c.2) :
    ∃ ξ : EulerChain X, EulerStructure.mk ξ = e ∧ ξ.point = p :=
  ComplementaryLemmas.exists_mk_eq_and_point_eq e p hp

/-- The set of Euler structures of a path-connected finite CW complex is non-void exactly when
the alternating number of its cells, its Euler characteristic, vanishes. -/
theorem nonempty_eulerStructure_iff [PathConnectedSpace X] :
    Nonempty (EulerStructure X) ↔
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0 :=
  Topology.CWComplex.nonempty_eulerStructure_iff

open Classical in
/-- The set of Euler structures of a finite CW complex is non-void exactly when the Euler
characteristic of each component, the alternating number of the cells in it, vanishes. -/
theorem nonempty_eulerStructure_iff_pathComponent :
    Nonempty (EulerStructure X) ↔
      ∀ x : X, signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n =>
        if openCell c.1 c.2 ⊆ pathComponent x then (1 : ℤ) else 0) = 0 :=
  ComplementaryLemmas.nonempty_eulerStructure_iff_pathComponent

/-- Adding a cycle `z` of class `h'` to the first of two Euler chains adds `h'` to their
quotient. -/
theorem EulerChain.IsQuotient.addCycle_left {ξ η : EulerChain X}
    {h h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hq : ξ.IsQuotient η h)
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h') :
    (ξ.addCycle z).IsQuotient η (h' + h) :=
  Topology.CWComplex.EulerChain.IsQuotient.addCycle_left hq z hz

/-- The quotient of `ξ + z` by `ξ` is the class of the cycle `z`. -/
theorem EulerChain.isQuotient_addCycle (ξ : EulerChain X)
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h) :
    (ξ.addCycle z).IsQuotient ξ h :=
  Topology.CWComplex.EulerChain.isQuotient_addCycle ξ z hz

/-- The action of `H₁(X)` on Euler structures does not depend on the cycle chosen to represent
a homology class: the class `h` of a cycle `z` sends `[ξ]` to `[ξ + z]`. -/
theorem EulerStructure.vadd_mk (ξ : EulerChain X)
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h) :
    h +ᵥ EulerStructure.mk ξ = EulerStructure.mk (ξ.addCycle z) :=
  Topology.CWComplex.EulerStructure.vadd_mk ξ z hz

/-- The class `h` sends `[η]` to `[ξ]` exactly when `h` is the quotient of `ξ` by `η`. -/
theorem EulerStructure.vadd_mk_eq_mk_iff (ξ η : EulerChain X)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    h +ᵥ EulerStructure.mk η = EulerStructure.mk ξ ↔ ξ.IsQuotient η h :=
  Topology.CWComplex.EulerStructure.vadd_mk_eq_mk_iff ξ η h

/-- The action of `H₁(X)` on Euler structures is free. -/
theorem EulerStructure.eq_zero_of_vadd_eq
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)} {e : EulerStructure X}
    (he : h +ᵥ e = e) : h = 0 :=
  Topology.CWComplex.EulerStructure.eq_zero_of_vadd_eq he

/-- The action of `H₁(X)` on Euler structures is transitive. -/
theorem EulerStructure.exists_vadd_eq (e e' : EulerStructure X) :
    ∃ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), h +ᵥ e = e' :=
  Topology.CWComplex.EulerStructure.exists_vadd_eq e e'

/-- The action of `H₁(X)` on the Euler structures of `X` is free and transitive: any Euler
structure is carried to any other by exactly one class. -/
theorem EulerStructure.existsUnique_vadd_eq (e e' : EulerStructure X) :
    ∃! h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), h +ᵥ e = e' :=
  Topology.CWComplex.EulerStructure.existsUnique_vadd_eq e e'

/-- Adding two cycles one after the other acts by the sum of their classes:
`[h'] [h] [ξ] = [ξ + z + z']` for cycles `z`, `z'` of classes `h`, `h'`. -/
theorem EulerStructure.add_vadd_mk (ξ : EulerChain X)
    {h h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (z z' : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h)
    (hz' : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z' = h') :
    (h' + h) +ᵥ EulerStructure.mk ξ = EulerStructure.mk ((ξ.addCycle z).addCycle z') := by
  rw [add_vadd, EulerStructure.vadd_mk ξ z hz, EulerStructure.vadd_mk _ z' hz']

/-- Taking a cycle away: the opposite of the class `h` of a cycle `z` sends `[ξ + z]` back to
`[ξ]`. -/
theorem EulerStructure.neg_vadd_mk_addCycle (ξ : EulerChain X)
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h) :
    -h +ᵥ EulerStructure.mk (ξ.addCycle z) = EulerStructure.mk ξ := by
  rw [← EulerStructure.vadd_mk ξ z hz, neg_vadd_vadd]

/-- Distinct classes of `H₁(X)` carry an Euler structure to distinct Euler structures. -/
theorem EulerStructure.vadd_eq_vadd_iff
    (h h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (e : EulerStructure X) :
    h +ᵥ e = h' +ᵥ e ↔ h = h' := by
  refine ⟨fun he => ?_, fun hh => by rw [hh]⟩
  have h0 : (-h' + h) +ᵥ e = e := by rw [add_vadd, he, neg_vadd_vadd]
  exact (neg_add_eq_zero.1 (EulerStructure.eq_zero_of_vadd_eq h0)).symm

/-- An Euler structure `e` identifies the set `Eul(X)` with the group `H₁(X)`: the map
`h ↦ h +ᵥ e` is a bijection. -/
theorem EulerStructure.bijective_vadd (e : EulerStructure X) :
    Function.Bijective fun h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) => h +ᵥ e :=
  ⟨fun h h' he => (EulerStructure.vadd_eq_vadd_iff h h' e).1 he,
    fun e' => EulerStructure.exists_vadd_eq e e'⟩

/-- Translates of two Euler structures: `h +ᵥ [ξ] = h' +ᵥ [η]` exactly when the quotient of `ξ`
by `η` is `h' - h`. -/
theorem EulerStructure.vadd_mk_eq_vadd_mk_iff (ξ η : EulerChain X)
    (h h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    h +ᵥ EulerStructure.mk ξ = h' +ᵥ EulerStructure.mk η ↔ ξ.IsQuotient η (h' - h) := by
  rw [← EulerStructure.vadd_mk_eq_mk_iff ξ η (h' - h)]
  constructor
  · intro he
    rw [sub_eq_add_neg, add_comm, add_vadd, ← he, neg_vadd_vadd]
  · intro he
    rw [← he, ← add_vadd, add_sub_cancel]

end Structures

section Subdivision

omit cw fin in
/-- A CW structure is a cellular subdivision of itself. -/
theorem isSubdivision_refl (cw : CWComplex (Set.univ : Set X)) : IsSubdivision cw cw :=
  Topology.CWComplex.isSubdivision_refl cw

omit cw fin in
/-- A subdivision of a subdivision is a subdivision. -/
theorem IsSubdivision.trans {cw'' cw' cw : CWComplex (Set.univ : Set X)}
    (h : IsSubdivision cw'' cw') (h' : IsSubdivision cw' cw) : IsSubdivision cw'' cw :=
  Topology.CWComplex.IsSubdivision.trans h h'

omit cw fin in
/-- In a cellular subdivision, every open cell of the first structure is the union of the open
cells of the subdivision that it contains. -/
theorem IsSubdivision.image_ball_eq_iUnion {cw' cw : CWComplex (Set.univ : Set X)}
    (h : IsSubdivision cw' cw) (n : ℕ) (i : cw.cell n) :
    cw.map n i '' Metric.ball 0 1 = ⋃ (c' : Σ n', cw'.cell n')
      (_ : cw'.map c'.1 c'.2 '' Metric.ball 0 1 ⊆ cw.map n i '' Metric.ball 0 1),
        cw'.map c'.1 c'.2 '' Metric.ball 0 1 :=
  Topology.CWComplex.IsSubdivision.image_ball_eq_iUnion h n i

/-- For the trivial subdivision of `X` by itself, the Euler structure that corresponds to `e`
is `e`. -/
theorem EulerStructure.isSubdivisionImage_self_iff (e e' : EulerStructure X) :
    e.IsSubdivisionImage e' ↔ e' = e :=
  Topology.CWComplex.EulerStructure.isSubdivisionImage_self_iff e e'

/-- The correspondence of Euler structures under subdivision is equivariant: if `e'`
corresponds to `e`, then `h +ᵥ e'` corresponds to `h +ᵥ e`, for every class `h` of `H₁(X)`. -/
theorem EulerStructure.IsSubdivisionImage.vadd {cw' : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {e : @EulerStructure X _ cw fin} {e' : @EulerStructure X _ cw' fin'}
    (he : EulerStructure.IsSubdivisionImage e e')
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    EulerStructure.IsSubdivisionImage (h +ᵥ e) (h +ᵥ e') :=
  Topology.CWComplex.EulerStructure.IsSubdivisionImage.vadd (cw := cw) (fin := fin) he h

omit cw fin in
/-- If an Euler chain `ξ'` of a second CW structure on `X` is an Euler chain `ξ` plus the signed
sum of paths `γ c'` from the point of `ξ` in a cell `par c'` to the point of `ξ'` in the cell
`c'`, then an alternating sum over the cells of the first structure equals the alternating sum,
over the cells `c'` of the second structure, of the term of `par c'`: every cell of the first
structure is `par c'` for cells `c'` whose signs add up to its own sign. -/
theorem EulerChain.signedCellSum_eq_of_chain_eq {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (ξ : @EulerChain X _ cw fin) (ξ' : @EulerChain X _ cw' fin')
    (γ : (Σ n, cw'.cell n) → C(stdSimplex ℝ (Fin 2), X))
    (par : (Σ n, cw'.cell n) → Σ n, cw.cell n)
    (h0 : ∀ c', γ c' (stdSimplex.vertex 0) = @EulerChain.point X _ cw fin ξ (par c'))
    (h1 : ∀ c', γ c' (stdSimplex.vertex 1) = @EulerChain.point X _ cw' fin' ξ' c')
    (hc : @EulerChain.chain X _ cw' fin' ξ' = @EulerChain.chain X _ cw fin ξ +
      @signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c')))
    {M : Type u} [AddCommGroup M] (m : (Σ n, cw.cell n) → M) :
    @signedCellSum X _ cw M _ m = @signedCellSum X _ cw' M _ (fun c' => m (par c')) :=
  Topology.CWComplex.EulerChain.signedCellSum_eq_of_chain_eq ξ ξ' γ par h0 h1 hc m

omit cw fin in
/-- **An Euler structure has at most one image among the Euler structures of a subdivision**:
the image does not depend on the Euler chains and the paths used to form it. -/
theorem EulerStructure.IsSubdivisionImage.unique {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e : @EulerStructure X _ cw fin} {e' e'' : @EulerStructure X _ cw' fin'}
    (h : EulerStructure.IsSubdivisionImage e e') (h' : EulerStructure.IsSubdivisionImage e e'') :
    e' = e'' :=
  Topology.CWComplex.EulerStructure.IsSubdivisionImage.unique h h'

omit cw fin in
/-- An Euler structure of a subdivision is the image of at most one Euler structure. -/
theorem EulerStructure.IsSubdivisionImage.injective {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e₁ e₂ : @EulerStructure X _ cw fin} {e' : @EulerStructure X _ cw' fin'}
    (h₁ : EulerStructure.IsSubdivisionImage e₁ e') (h₂ : EulerStructure.IsSubdivisionImage e₂ e') :
    e₁ = e₂ :=
  Topology.CWComplex.EulerStructure.IsSubdivisionImage.injective h₁ h₂

omit cw fin in
/-- **The correspondence of Euler structures under subdivision is a bijection** as soon as one
Euler structure has an image: then every Euler structure of the first CW structure has exactly
one image, and every Euler structure of the subdivision is the image of exactly one Euler
structure. -/
theorem EulerStructure.IsSubdivisionImage.existsUnique {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e₀ : @EulerStructure X _ cw fin} {e₀' : @EulerStructure X _ cw' fin'}
    (h₀ : EulerStructure.IsSubdivisionImage e₀ e₀') :
    (∀ e : @EulerStructure X _ cw fin, ∃! e' : @EulerStructure X _ cw' fin',
      EulerStructure.IsSubdivisionImage e e') ∧
    (∀ e' : @EulerStructure X _ cw' fin', ∃! e : @EulerStructure X _ cw fin,
      EulerStructure.IsSubdivisionImage e e') :=
  Topology.CWComplex.EulerStructure.IsSubdivisionImage.existsUnique h₀

omit cw fin in
/-- **A non-example**: if `e'` is the image of `e`, then `h +ᵥ e'` is the image of `e` only for
`h = 0`. -/
theorem EulerStructure.IsSubdivisionImage.vadd_right_iff
    {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e : @EulerStructure X _ cw fin} {e' : @EulerStructure X _ cw' fin'}
    (he : EulerStructure.IsSubdivisionImage e e')
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    EulerStructure.IsSubdivisionImage e (h +ᵥ e') ↔ h = 0 :=
  Topology.CWComplex.EulerStructure.IsSubdivisionImage.vadd_right_iff he h

omit cw fin in
/-- The correspondence of Euler structures under subdivision preserves the class that carries
one Euler structure to another: if `e'` and `f'` correspond to `e` and `f`, then `h +ᵥ e = f`
exactly when `h +ᵥ e' = f'`. -/
theorem EulerStructure.IsSubdivisionImage.vadd_eq_iff {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e f : @EulerStructure X _ cw fin} {e' f' : @EulerStructure X _ cw' fin'}
    (he : EulerStructure.IsSubdivisionImage e e') (hf : EulerStructure.IsSubdivisionImage f f')
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    h +ᵥ e = f ↔ h +ᵥ e' = f' := by
  have hv := EulerStructure.IsSubdivisionImage.vadd (cw := cw) (fin := fin) he h
  constructor
  · intro hef
    rw [hef] at hv
    exact EulerStructure.IsSubdivisionImage.unique hv hf
  · intro hef
    rw [hef] at hv
    exact EulerStructure.IsSubdivisionImage.injective hv hf

omit cw fin in
/-- **A non-example.** Without a subdivision there are no images: when the CW structure `cw'` is
not a cellular subdivision of the CW structure `cw` of the same space, no Euler structure of
`cw'` is the image of an Euler structure of `cw`.  For instance the circle with one vertex and
one edge is not a subdivision of the circle with two vertices and two edges
(`not_isSubdivision_circle` below). -/
theorem EulerStructure.IsSubdivisionImage.not_of_not_isSubdivision
    {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (h : ¬ IsSubdivision cw' cw) (e : @EulerStructure X _ cw fin)
    (e' : @EulerStructure X _ cw' fin') : ¬ EulerStructure.IsSubdivisionImage e e' :=
  fun he => h he.1

omit cw fin in
/-- **Arcs from the cells to the cells of a subdivision.** Choose a point in every open cell of
a finite CW structure and a point in every open cell of a cellular subdivision.  Then every
cell `c'` of the subdivision carries an arc inside the open cell `c` that contains it, from the
point of `c` to the point of `c'`, and the boundary of the alternating sum of these arcs is the
alternating sum of the points of the subdivision minus the alternating sum of the points of the
first structure: the cells of the subdivision inside a cell of dimension `n` have the
alternating number `(-1) ^ n`. -/
theorem IsSubdivision.exists_arcs [T2Space X] {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (hsub : IsSubdivision cw' cw)
    (pt : (Σ n, cw.cell n) → X)
    (hpt : ∀ c, pt c ∈ @openCell X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw) c.1 c.2)
    (pt' : (Σ n, cw'.cell n) → X)
    (hpt' : ∀ c', pt' c' ∈
      @openCell X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw') c'.1 c'.2) :
    ∃ γ : (Σ n, cw'.cell n) → C(stdSimplex ℝ (Fin 2), X),
      (∀ c' : Σ n, cw'.cell n, ∃ c : Σ n, cw.cell n,
        Set.range (γ c') ⊆ @openCell X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw) c.1 c.2 ∧
        γ c' (stdSimplex.vertex 0) = pt c ∧ γ c' (stdSimplex.vertex 1) = pt' c') ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
          (@signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c'))) =
        @signedCellSum X _ cw' _ _ (fun c' => simplexChain
          (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (pt' c'))) -
        @signedCellSum X _ cw _ _ (fun c => simplexChain
          (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (pt c))) :=
  Topology.CWComplex.IsSubdivision.exists_arcs (fin' := fin') (fin := fin) hsub pt hpt pt' hpt'

omit cw fin in
/-- **Every Euler structure has an image among the Euler structures of a cellular
subdivision.** -/
theorem EulerStructure.exists_isSubdivisionImage [T2Space X]
    {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (hsub : IsSubdivision cw' cw) (e : @EulerStructure X _ cw fin) :
    ∃ e' : @EulerStructure X _ cw' fin', EulerStructure.IsSubdivisionImage e e' :=
  Topology.CWComplex.EulerStructure.exists_isSubdivisionImage hsub e

omit cw fin in
/-- **Every Euler structure of a cellular subdivision is the image of an Euler structure.** -/
theorem EulerStructure.exists_isSubdivisionImage_right [T2Space X]
    {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (hsub : IsSubdivision cw' cw) (e' : @EulerStructure X _ cw' fin') :
    ∃ e : @EulerStructure X _ cw fin, EulerStructure.IsSubdivisionImage e e' :=
  Topology.CWComplex.EulerStructure.exists_isSubdivisionImage_right hsub e'

omit cw fin in
/-- **The canonical bijection of Euler structures under cellular subdivision**: for a cellular
subdivision of a finite CW complex, every Euler structure of the complex has exactly one image
among the Euler structures of the subdivision, and every Euler structure of the subdivision is
the image of exactly one Euler structure. -/
theorem EulerStructure.existsUnique_isSubdivisionImage [T2Space X]
    {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (hsub : IsSubdivision cw' cw) :
    (∀ e : @EulerStructure X _ cw fin, ∃! e' : @EulerStructure X _ cw' fin',
      EulerStructure.IsSubdivisionImage e e') ∧
    (∀ e' : @EulerStructure X _ cw' fin', ∃! e : @EulerStructure X _ cw fin,
      EulerStructure.IsSubdivisionImage e e') :=
  Topology.CWComplex.EulerStructure.existsUnique_isSubdivisionImage hsub

omit cw fin in
/-- The correspondence of Euler structures under subdivision is transitive: the image, among
the Euler structures of a subdivision of a subdivision, of the image of an Euler structure is
its image. -/
theorem EulerStructure.IsSubdivisionImage.trans [T2Space X]
    {cw'' cw' cw : CWComplex (Set.univ : Set X)}
    {fin'' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw'')}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e : @EulerStructure X _ cw fin} {e' : @EulerStructure X _ cw' fin'}
    {e'' : @EulerStructure X _ cw'' fin''}
    (h : EulerStructure.IsSubdivisionImage e e') (h' : EulerStructure.IsSubdivisionImage e' e'') :
    EulerStructure.IsSubdivisionImage e e'' :=
  Topology.CWComplex.EulerStructure.IsSubdivisionImage.trans h h'

end Subdivision

end EulerStructureSanity

section Circle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- On the circle with one vertex and one edge, the alternating sum over the cells is the term
of the vertex minus the term of the edge. -/
theorem signedCellSum_circle {M : Type*} [AddCommGroup M]
    (f : (Σ n, cell (Set.univ : Set UnitAddCircle) n) → M) :
    signedCellSum f = f ⟨0, UnitAddCircle.vertex⟩ - f ⟨1, UnitAddCircle.edge⟩ := by
  rw [signedCellSum_eq_finsum, UnitAddCircle.finsum_cell]
  simp [sub_eq_add_neg]

/-- An Euler chain on the circle with one vertex and one edge: half of the edge, running from
the point `1 / 2` of the open edge to the vertex. -/
noncomputable def circleEulerChain : EulerChain UnitAddCircle where
  chain := simplexChain UnitAddCircle.halfEdge
  point c := match c with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => ((2⁻¹ : ℝ) : UnitAddCircle)
    | ⟨_ + 2, i⟩ => i.elim
  point_mem c := match c with
    | ⟨0, i⟩ => by rw [UnitAddCircle.openCell_vertex]; rfl
    | ⟨1, i⟩ => by rw [UnitAddCircle.openCell_edge]; exact UnitAddCircle.half_ne_zero
    | ⟨_ + 2, i⟩ => i.elim
  d_chain := by
    rw [signedCellSum_circle, d_simplexChain_one, UnitAddCircle.halfEdge_vertex_zero,
      UnitAddCircle.halfEdge_vertex_one]

/-- The Euler chain `circleEulerChain` runs from the point `1 / 2` of the open edge to the
vertex `0`: its boundary is the vertex minus the point of the edge. -/
theorem d_circleEulerChain :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 1 0).hom
        circleEulerChain.chain =
      simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (0 : UnitAddCircle)) -
        simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
          ((2⁻¹ : ℝ) : UnitAddCircle)) := by
  show ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 1 0).hom
        (simplexChain UnitAddCircle.halfEdge) = _
  rw [d_simplexChain_one, UnitAddCircle.halfEdge_vertex_zero, UnitAddCircle.halfEdge_vertex_one]

/-- The circle with one vertex and one edge carries an Euler chain. -/
theorem nonempty_eulerChain_circle : Nonempty (EulerChain UnitAddCircle) :=
  ⟨circleEulerChain⟩

/-- The circle with one vertex and one edge carries an Euler structure. -/
theorem nonempty_eulerStructure_circle : Nonempty (EulerStructure UnitAddCircle) :=
  ⟨EulerStructure.mk circleEulerChain⟩

/-- The Euler structures of the circle with one vertex and one edge are permuted simply
transitively by the integers, through the isomorphism `H₁(S¹) ≅ ℤ`. -/
theorem existsUnique_vadd_eq_circle (e e' : EulerStructure UnitAddCircle) :
    ∃! k : ℤ, UnitAddCircle.homologyOneEquiv.symm k +ᵥ e = e' := by
  obtain ⟨h, hh, hu⟩ := EulerStructure.existsUnique_vadd_eq e e'
  refine ⟨UnitAddCircle.homologyOneEquiv h, by simpa using hh, fun k hk => ?_⟩
  rw [← hu _ hk, LinearEquiv.apply_symm_apply]

/-- **The action on the circle.** Adding to an Euler chain `ξ` of the circle the projection of a
path of the line from a point `a` to `a + k`, a loop that winds `k` times around the circle, acts
on `[ξ]` by the integer `k`, through the isomorphism `H₁(S¹) ≅ ℤ`; the Euler structure is
unchanged only for `k = 0`. -/
theorem vadd_mk_circle (ξ : EulerChain UnitAddCircle) (σ : C(stdSimplex ℝ (Fin 2), ℝ)) (k : ℤ)
    (h : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) + k) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
          simplexChain (UnitAddCircle.coeMap.comp σ) ∧
      UnitAddCircle.homologyOneEquiv.symm k +ᵥ EulerStructure.mk ξ =
        EulerStructure.mk (ξ.addCycle z) ∧
      (EulerStructure.mk (ξ.addCycle z) = EulerStructure.mk ξ ↔ k = 0) := by
  obtain ⟨z, hz, hk⟩ := UnitAddCircle.exists_cycles_coeMap_comp σ k h
  have hv : UnitAddCircle.homologyOneEquiv.symm k +ᵥ EulerStructure.mk ξ =
      EulerStructure.mk (ξ.addCycle z) :=
    EulerStructure.vadd_mk ξ z ((LinearEquiv.eq_symm_apply _).2 hk)
  refine ⟨z, hz, hv, ?_⟩
  rw [← hv]
  constructor
  · intro he
    have h0 := EulerStructure.eq_zero_of_vadd_eq he
    simpa using congrArg UnitAddCircle.homologyOneEquiv h0
  · rintro rfl
    rw [map_zero, zero_vadd]

/-- The generator of `H₁(S¹)` of winding number `1` fixes no Euler structure of the circle. -/
theorem generator_vadd_ne_circle (e : EulerStructure UnitAddCircle) :
    UnitAddCircle.homologyOneEquiv.symm 1 +ᵥ e ≠ e := by
  intro he
  have h0 := EulerStructure.eq_zero_of_vadd_eq he
  have h1 : (1 : ℤ) = 0 := by simpa using congrArg UnitAddCircle.homologyOneEquiv h0
  exact one_ne_zero h1

end Circle

section CircleSubdivision

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- **A cellular subdivision.** The circle with the two vertices `0` and `1 / 2` and the two
edges between them is a cellular subdivision of the circle with one vertex and one edge. -/
theorem isSubdivision_circle : IsSubdivision subdividedCWComplex cwComplex := by
  have hv : ∀ b : Bool, ∃ (n : ℕ) (i : cwComplex.cell n),
      subdividedCWComplex.map 0 (subdividedVertex b) '' Metric.ball 0 1 ⊆
        cwComplex.map n i '' Metric.ball 0 1 := by
    intro b
    cases b
    · refine ⟨0, vertex, ?_⟩
      change _ ⊆ openCell 0 vertex
      rw [image_map_subdividedVertex_ball, openCell_vertex]
      simp
    · refine ⟨1, edge, ?_⟩
      change _ ⊆ openCell 1 edge
      rw [image_map_subdividedVertex_ball, openCell_edge]
      rintro _ rfl
      exact half_ne_zero
  have he : ∀ b : Bool, ∃ (n : ℕ) (i : cwComplex.cell n),
      subdividedCWComplex.map 1 (subdividedEdge b) '' Metric.ball 0 1 ⊆
        cwComplex.map n i '' Metric.ball 0 1 := by
    intro b
    refine ⟨1, edge, ?_⟩
    change _ ⊆ openCell 1 edge
    rw [image_map_subdividedEdge_ball, openCell_edge]
    rintro _ ⟨t, ht, rfl⟩
    refine coe_ne_zero_of_mem_Ioo ?_
    cases b
    · exact ⟨ht.1, by have := ht.2; simp at this; linarith⟩
    · exact ⟨by have := ht.1; simp at this; linarith, ht.2⟩
  rintro (_ | _ | n') i'
  · exact hv i'
  · exact he i'
  · exact (i' : Empty).elim

/-- **A non-example.** The circle with one vertex and one edge is not a cellular subdivision of
the circle with two vertices and two edges: its open edge contains the points `1 / 4` and
`1 / 2`, which lie in different cells of the latter. -/
theorem not_isSubdivision_circle : ¬ IsSubdivision cwComplex subdividedCWComplex := by
  intro h
  obtain ⟨n, i, hni⟩ := h 1 edge
  change openCell 1 edge ⊆ _ at hni
  rw [openCell_edge, image_map_subdividedCWComplex_ball] at hni
  have h2 : (2⁻¹ : ℝ) ∈ subdividedCellSet ⟨n, i⟩ :=
    mem_subdividedCellSet_of_coe_mem ⟨by norm_num, by norm_num⟩ (hni half_ne_zero)
  have h4 : (4⁻¹ : ℝ) ∈ subdividedCellSet ⟨n, i⟩ :=
    mem_subdividedCellSet_of_coe_mem ⟨by norm_num, by norm_num⟩
      (hni (coe_ne_zero_of_mem_Ioo ⟨by norm_num, by norm_num⟩))
  match n, i with
  | 0, i =>
    have e2 : (2⁻¹ : ℝ) = cond i 2⁻¹ 0 := h2
    have e4 : (4⁻¹ : ℝ) = cond i 2⁻¹ 0 := h4
    rw [← e2] at e4
    norm_num at e4
  | 1, i =>
    cases i
    · have := h2.2
      norm_num at this
    · have := h2.1
      norm_num at this
  | _ + 2, i => exact (i : Empty).elim

/-- On the circle with two vertices and two edges, the alternating sum over the cells has the
terms of the two vertices with the sign `+` and the terms of the two edges with the sign `-`. -/
theorem signedCellSum_subdividedCircle {M : Type*} [AddCommGroup M]
    (f : (Σ n, subdividedCWComplex.cell n) → M) :
    @signedCellSum UnitAddCircle _ subdividedCWComplex M _ f =
      f ⟨0, subdividedVertex false⟩ + f ⟨0, subdividedVertex true⟩ -
        f ⟨1, subdividedEdge false⟩ - f ⟨1, subdividedEdge true⟩ := by
  refine (finsum_subdividedCell (fun c => ((-1) ^ c.1 : ℤ) • f c)).trans ?_
  simp [sub_eq_add_neg]

/-- An Euler chain on the circle with two vertices and two edges: the Euler chain
`circleEulerChain` of the circle with one vertex and one edge, plus the paths from its two
points to the vertices `0`, `1 / 2` and to the midpoints `1 / 4`, `3 / 4` of the edges. -/
noncomputable def subdividedCircleEulerChain :
    @EulerChain UnitAddCircle _ subdividedCWComplex finite_subdividedCWComplex :=
  @EulerChain.mk UnitAddCircle _ subdividedCWComplex finite_subdividedCWComplex
    (circleEulerChain.chain + @signedCellSum UnitAddCircle _ subdividedCWComplex _ _
      (fun c => simplexChain (subdividedPath c)))
    subdividedPoint subdividedPoint_mem
    (by
      rw [map_add, circleEulerChain.d_chain, signedCellSum_circle,
        @d_signedCellSum_simplexChain UnitAddCircle _ subdividedCWComplex
          finite_subdividedCWComplex,
        signedCellSum_subdividedCircle, signedCellSum_subdividedCircle,
        signedCellSum_subdividedCircle]
      simp only [subdividedPath_vertex_one]
      rw [show subdividedPath ⟨0, subdividedVertex false⟩ (stdSimplex.vertex 0) = _ from
          subdividedPath_zero_vertex_zero false,
        show subdividedPath ⟨0, subdividedVertex true⟩ (stdSimplex.vertex 0) = _ from
          subdividedPath_zero_vertex_zero true,
        show subdividedPath ⟨1, subdividedEdge false⟩ (stdSimplex.vertex 0) = _ from
          subdividedPath_one_vertex_zero false,
        show subdividedPath ⟨1, subdividedEdge true⟩ (stdSimplex.vertex 0) = _ from
          subdividedPath_one_vertex_zero true]
      show simplexChain (ContinuousMap.const _ (0 : UnitAddCircle)) -
          simplexChain (ContinuousMap.const _ ((2⁻¹ : ℝ) : UnitAddCircle)) + _ = _
      have e0 : subdividedPoint ⟨0, subdividedVertex false⟩ = 0 := rfl
      have e1 : subdividedPoint ⟨0, subdividedVertex true⟩ = ((2⁻¹ : ℝ) : UnitAddCircle) := rfl
      rw [e0, e1]
      simp only [cond_true, cond_false]
      rw [show (((0 : ℝ) : UnitAddCircle)) = 0 from rfl]
      abel)

/-- **The image of an Euler structure in a subdivision.** The Euler structure of the Euler
chain `subdividedCircleEulerChain` of the circle with two vertices and two edges is the image of
the Euler structure of the Euler chain `circleEulerChain` of the circle with one vertex and one
edge. -/
theorem isSubdivisionImage_circle :
    EulerStructure.IsSubdivisionImage (cw' := subdividedCWComplex) (cw := cwComplex)
      (fin' := finite_subdividedCWComplex) (fin := finite_cwComplex)
      (EulerStructure.mk circleEulerChain)
      (@EulerStructure.mk UnitAddCircle _ subdividedCWComplex finite_subdividedCWComplex
        subdividedCircleEulerChain) := by
  have hv : ∀ b : Bool, ∃ c : Σ n, cwComplex.cell n,
      Set.range (subdividedPath ⟨0, b⟩) ⊆ cwComplex.map c.1 c.2 '' Metric.ball 0 1 ∧
      subdividedPath ⟨0, b⟩ (stdSimplex.vertex 0) = circleEulerChain.point c ∧
      subdividedPath ⟨0, b⟩ (stdSimplex.vertex 1) = subdividedPoint ⟨0, b⟩ := by
    intro b
    cases b
    · refine ⟨⟨0, vertex⟩, ?_, rfl, rfl⟩
      change _ ⊆ openCell 0 vertex
      rw [openCell_vertex]
      rintro _ ⟨s, rfl⟩
      rfl
    · refine ⟨⟨1, edge⟩, ?_, rfl, rfl⟩
      change _ ⊆ openCell 1 edge
      rw [openCell_edge]
      rintro _ ⟨s, rfl⟩
      exact half_ne_zero
  have he : ∀ b : Bool, ∃ c : Σ n, cwComplex.cell n,
      Set.range (subdividedPath ⟨1, b⟩) ⊆ cwComplex.map c.1 c.2 '' Metric.ball 0 1 ∧
      subdividedPath ⟨1, b⟩ (stdSimplex.vertex 0) = circleEulerChain.point c ∧
      subdividedPath ⟨1, b⟩ (stdSimplex.vertex 1) = subdividedPoint ⟨1, b⟩ := by
    intro b
    refine ⟨⟨1, edge⟩, ?_, subdividedPath_one_vertex_zero b, subdividedPath_vertex_one _⟩
    change _ ⊆ openCell 1 edge
    rw [openCell_edge]
    rintro _ ⟨s, rfl⟩
    exact subdividedPath_one_ne_zero b s
  refine ⟨isSubdivision_circle, circleEulerChain, subdividedCircleEulerChain, subdividedPath,
    rfl, rfl, ?_, rfl⟩
  rintro ⟨_ | _ | n, i⟩
  · exact hv i
  · exact he i
  · exact (i : Empty).elim

/-- **The Euler structures of the circle and of its subdivision correspond bijectively**:
every Euler structure of the circle with one vertex and one edge has exactly one image among the
Euler structures of the circle with two vertices and two edges, and every Euler structure of the
latter is the image of exactly one Euler structure. -/
theorem existsUnique_isSubdivisionImage_circle :
    (∀ e : EulerStructure UnitAddCircle, ∃! e' : @EulerStructure UnitAddCircle _
        subdividedCWComplex finite_subdividedCWComplex,
      EulerStructure.IsSubdivisionImage e e') ∧
    (∀ e' : @EulerStructure UnitAddCircle _ subdividedCWComplex finite_subdividedCWComplex,
      ∃! e : EulerStructure UnitAddCircle, EulerStructure.IsSubdivisionImage e e') :=
  isSubdivisionImage_circle.existsUnique

end CircleSubdivision

section Discrete

/-- A non-empty discrete space with finitely many points, with its CW structure of points,
carries no Euler chain: its Euler characteristic is positive. -/
theorem isEmpty_eulerChain_of_discreteTopology {Y : Type u} [TopologicalSpace Y]
    [DiscreteTopology Y] [Nonempty Y] [fin : Finite (Set.univ : Set Y)] :
    IsEmpty (EulerChain Y) := by
  refine ⟨fun ξ => ?_⟩
  have h := ξ.signedCellSum_one
  have : _root_.Finite (Σ n, cell (Set.univ : Set Y) n) := RelCWComplex.finite_cells_of_finite
  let _ : Fintype (Σ n, cell (Set.univ : Set Y) n) := Fintype.ofFinite _
  have h1 : ∀ c : Σ n, cell (Set.univ : Set Y) n, (-1 : ℤ) ^ c.1 • (1 : ℤ) = 1 := by
    rintro ⟨_ | n, i⟩
    · simp
    · exact i.elim
  rw [signedCellSum_eq_finsum, finsum_eq_sum_of_fintype] at h
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hne : Nonempty (Σ n, cell (Set.univ : Set Y) n) :=
    ⟨⟨0, ⟨Classical.arbitrary Y, Set.mem_univ _⟩⟩⟩
  have hpos : 0 < Fintype.card (Σ n, cell (Set.univ : Set Y) n) := Fintype.card_pos
  omega

end Discrete

section EulerPoincare

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

/-- The alternating number of cells of a finite CW complex is its Euler characteristic, the
alternating sum of the ranks of its singular homology groups (the Euler–Poincaré formula). -/
theorem signedCellSum_one_eq_eulerCharacteristic :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) =
      AlgebraicTopology.eulerCharacteristic X := by
  have h1 : signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) =
      ∑ᶠ c : Σ n, cell (Set.univ : Set X) n, (-1 : ℤ) ^ c.1 :=
    finsum_congr fun c => by rw [smul_eq_mul, mul_one]
  rw [h1, finsum_sigma_cell_neg_one_pow]
  exact ((AlgebraicTopology.eulerCharacteristic_eq_finsum_finrank X).trans
    (finsum_finrank_singularHomology_univ (X := X))).symm

/-- A finite CW complex that carries an Euler structure has Euler characteristic `0`. -/
theorem eulerCharacteristic_eq_zero_of_eulerStructure (e : EulerStructure X) :
    AlgebraicTopology.eulerCharacteristic X = 0 := by
  obtain ⟨ξ, -⟩ := e.exists_mk_eq
  rw [← signedCellSum_one_eq_eulerCharacteristic]
  exact ξ.signedCellSum_one

/-- The set of Euler structures of a path-connected finite CW complex is non-void exactly when
its Euler characteristic, the alternating sum of its Betti numbers, vanishes. -/
theorem nonempty_eulerStructure_iff_eulerCharacteristic [PathConnectedSpace X] :
    Nonempty (EulerStructure X) ↔ AlgebraicTopology.eulerCharacteristic X = 0 := by
  rw [nonempty_eulerStructure_iff, signedCellSum_one_eq_eulerCharacteristic]

end EulerPoincare

end Topology.CWComplex
