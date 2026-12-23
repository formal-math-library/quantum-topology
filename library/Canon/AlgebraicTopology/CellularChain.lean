import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Topology.SimplexBall
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Cellular chain complexes of CW complexes and of their coverings

Let `C` be a (relative) CW complex in a space `X`, in the sense of Mathlib's
`Topology.RelCWComplex`, and let `p : E → X` be a map, typically a covering projection. The
preimages under `p` of the skeleta of `C` filter `E`; for a covering they are the skeleta of the
lifted CW structure. The cellular chain complex of this filtration has
`C_n = H_n(p⁻¹ X^n, p⁻¹ X^(n-1); R)` in degree `n`, and its differential is the connecting map of
the triple `(p⁻¹ X^(n+1), p⁻¹ X^n, p⁻¹ X^(n-1))`. For `p` the identity this is the cellular chain
complex of the CW complex itself.

When a group `G` acts on `E` by homeomorphisms preserving the fibres of `p`, the chain groups
become modules over the group algebra `R[G]` and the differentials are `R[G]`-linear.

## Main definitions

* `Topology.RelCWComplex.cellularChainComplexB R p C`: the cellular chain complex over `R`.
* `Topology.RelCWComplex.equivariantCellularComplex R C G hp`: the same complex over
  `R[G]`.
* `Topology.CWComplex.coveringCellularChainComplex hp`: the cellular chain complex `C_*(E)` of
  the total space of a regular covering `p : E → X` of a CW complex with group `G`, over the
  group ring `ℤ[G]`.
* `Topology.RelCWComplex.cellClass R p C n f`: the cellular chain carried by a lifted `n`-cell
  `f`, a map from the closed unit ball to `E`.
* `Topology.RelCWComplex.IsCellularRepresentative R p n a ξ`: the class `a` of the cellular
  homology and the class `ξ` of the singular homology of `E` correspond to each other.
-/

open CategoryTheory Limits AlgebraicTopology

universe u u' v w

namespace Topology.RelCWComplex

variable (R : Type v) [CommRing R] {E : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace X] [T2Space X] (p : E → X) (C : Set X) {D : Set X} [RelCWComplex C D]

/-- The preimage in `E`, under a map `p : E → X`, of the union of the base of a relative CW
complex `C` in `X` with its cells of dimension less than `n`. -/
def liftedSkeletonLT (n : ℕ) : Set E := p ⁻¹' (skeletonLT C (n : ℕ∞) : Set X)

omit [TopologicalSpace E] in
/-- The preimages of the skeleta increase with the dimension. -/
theorem liftedSkeletonLT_subset_succ (n : ℕ) :
    liftedSkeletonLT p C n ⊆ liftedSkeletonLT p C (n + 1) :=
  Set.preimage_mono (skeletonLT_mono (by exact_mod_cast Nat.le_succ _))

/-- The group of cellular `n`-chains: the relative homology `H_n(p⁻¹ X^n, p⁻¹ X^(n-1); R)` of
the preimages of two consecutive skeleta. -/
noncomputable def cellularChainGroup (n : ℕ) : ModuleCat.{max u v} R :=
  relativeHomology R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
    (liftedSkeletonLT_subset_succ p C n) n

/-- The cellular differential `C_(n+1) → C_n`: the connecting map
`H_(n+1)(p⁻¹ X^(n+1), p⁻¹ X^n) → H_n(p⁻¹ X^n)` followed by the map to the homology relative to
`p⁻¹ X^(n-1)`. -/
noncomputable def cellularDifferential (n : ℕ) :
    cellularChainGroup R p C (n + 1) ⟶ cellularChainGroup R p C n :=
  relativeHomology.boundary R (liftedSkeletonLT p C (n + 2)) (liftedSkeletonLT p C (n + 1))
      (liftedSkeletonLT_subset_succ p C (n + 1)) n ≫
    relativeHomology.fromAbsolute R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
      (liftedSkeletonLT_subset_succ p C n) n

/-- A composite of four morphisms vanishes when the composite of the two middle ones does. -/
theorem comp_comp_eq_zero_of_middle {V : Type*} [Category V] [HasZeroMorphisms V]
    {W X Y Z T : V} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (d : Z ⟶ T) (h : b ≫ c = 0) :
    (a ≫ b) ≫ (c ≫ d) = 0 := by
  rw [Category.assoc, ← Category.assoc b, h, zero_comp, comp_zero]

/-- Two consecutive cellular differentials compose to zero. -/
theorem cellularDifferential_comp (n : ℕ) :
    cellularDifferential R p C (n + 1) ≫ cellularDifferential R p C n = 0 :=
  comp_comp_eq_zero_of_middle _ _ _ _ (relativeHomology.fromAbsolute_comp_boundary R _ _ _ n)

/-- The **cellular chain complex** over a commutative ring `R` of a space `E` filtered by the
preimages, under a map `p : E → X`, of the skeleta of a (relative) CW complex `C` in `X`. Its
group of `n`-chains is the relative singular homology `H_n(p⁻¹ X^n, p⁻¹ X^(n-1); R)`, where
`X^k` is the union of the base with the cells of dimension at most `k`, and the differential is
the connecting map `H_(n+1)(p⁻¹ X^(n+1), p⁻¹ X^n) → H_n(p⁻¹ X^n)` followed by the map to the
homology relative to `p⁻¹ X^(n-1)`. For `p` the identity map this is the cellular chain complex
of the CW complex `C`; for `p` a covering projection it is the cellular chain complex of the
covering space with the lifted CW structure. Here a CW complex is one in the sense of Mathlib: a
subset of a Hausdorff space with characteristic maps. -/
noncomputable def cellularChainComplexB : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (cellularChainGroup R p C) (cellularDifferential R p C)
    (cellularDifferential_comp R p C)

/-- The **cellular chain of a lifted cell**. For a continuous map `f` from the closed unit ball
of `ℝ^n` to `E` which sends the ball into `p⁻¹ X^n` and whose boundary, as a singular chain,
lies in `p⁻¹ X^(n-1)` (for instance a lift to a covering space of a characteristic map of an
`n`-cell), this is the class in `C_n = H_n(p⁻¹ X^n, p⁻¹ X^(n-1); R)` of the singular simplex
obtained by composing `f` with the radial map `stdSimplex.toClosedBall n` from the standard
`n`-simplex onto the ball. The opposite orientation of the cell is carried by the negative of
this class. For every other `f` the value is `0`. -/
noncomputable def cellClass (n : ℕ) (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    (cellularChainComplexB R p C).X n :=
  relativeHomology.ofSimplex R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
    (liftedSkeletonLT_subset_succ p C n) n (f.comp (stdSimplex.toClosedBall n))

section Equivariant

variable (G : Type w) [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- The action of a group element on `E`, as a continuous self-map. -/
def smulMap (g : G) : C(E, E) := ⟨fun e => g • e, continuous_const_smul g⟩

variable {p}

omit [TopologicalSpace E] [ContinuousConstSMul G E] in
/-- A fibre-preserving action preserves the preimages of the skeleta. -/
theorem mapsTo_smul_liftedSkeletonLT (hp : ∀ (g : G) (e : E), p (g • e) = p e) (g : G) (n : ℕ) :
    Set.MapsTo (fun e : E => g • e) (liftedSkeletonLT p C n) (liftedSkeletonLT p C n) := by
  intro e he
  unfold liftedSkeletonLT at he ⊢
  rw [Set.mem_preimage, hp]
  exact he

/-- The map induced on cellular `n`-chains by the action of a group element `g`. -/
noncomputable def deckMap (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) (g : G) :
    cellularChainGroup R p C n ⟶ cellularChainGroup R p C n :=
  relativeHomology.map R (smulMap G g) _ _ (mapsTo_smul_liftedSkeletonLT C G hp g (n + 1))
    (mapsTo_smul_liftedSkeletonLT C G hp g n) n

/-- The unit of the group acts by the identity on cellular chains. -/
theorem deckMap_one (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) :
    deckMap R C G hp n 1 = 𝟙 _ := by
  have h1 : (smulMap G (1 : G) : C(E, E)) = ContinuousMap.id E := by
    ext e
    exact one_smul G e
  exact (relativeHomology.map_congr R h1 _ _ _ _ (Set.mapsTo_id _) (Set.mapsTo_id _) n).trans
    (relativeHomology.map_id R _ _ _ n)

/-- A product `g * g'` acts on cellular chains as `g'` followed by `g`. -/
theorem deckMap_mul (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) (g g' : G) :
    deckMap R C G hp n (g * g') = deckMap R C G hp n g' ≫ deckMap R C G hp n g := by
  have h1 : (smulMap G (g * g') : C(E, E)) = (smulMap G g).comp (smulMap G g') := by
    ext e
    exact mul_smul g g' e
  exact (relativeHomology.map_congr R h1 _ _ _ _
    ((mapsTo_smul_liftedSkeletonLT C G hp g (n + 1)).comp
      (mapsTo_smul_liftedSkeletonLT C G hp g' (n + 1)))
    ((mapsTo_smul_liftedSkeletonLT C G hp g n).comp
      (mapsTo_smul_liftedSkeletonLT C G hp g' n)) n).trans
    (relativeHomology.map_comp R _ _ _ _ _ _ _ _ _ n)

/-- The representation of `G` on the cellular `n`-chains induced by a fibre-preserving action
of `G` on `E`: the element `g` acts by the map induced by `e ↦ g • e`. -/
noncomputable def deckRepresentation (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) :
    Representation R G (cellularChainGroup R p C n) where
  toFun g := (deckMap R C G hp n g).hom
  map_one' := by
    rw [deckMap_one]
    rfl
  map_mul' g g' := by
    rw [deckMap_mul]
    rfl

/-- The cellular differential commutes with the action of the group. -/
theorem cellularDifferential_deckMap (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) (g : G) :
    cellularDifferential R p C n ≫ deckMap R C G hp n g =
      deckMap R C G hp (n + 1) g ≫ cellularDifferential R p C n := by
  have h1 := relativeHomology.boundary_naturality R (smulMap G g)
    (liftedSkeletonLT_subset_succ p C (n + 1)) (liftedSkeletonLT_subset_succ p C (n + 1))
    (mapsTo_smul_liftedSkeletonLT C G hp g (n + 2)) (mapsTo_smul_liftedSkeletonLT C G hp g (n + 1))
    n
  have h2 := relativeHomology.fromAbsolute_naturality R (smulMap G g)
    (liftedSkeletonLT_subset_succ p C n) (liftedSkeletonLT_subset_succ p C n)
    (mapsTo_smul_liftedSkeletonLT C G hp g (n + 1)) (mapsTo_smul_liftedSkeletonLT C G hp g n) n
  exact ((Category.assoc _ _ _).trans ((congrArg (fun f => _ ≫ f) h2).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ _) h1).trans
      (Category.assoc _ _ _)))))

/-- The cellular chain complex of `E`, filtered by the preimages under `p : E → X` of the skeleta
of a (relative) CW complex `C`, as a complex of modules over the group algebra `R[G]` of a group
`G` acting on the left of `E` by homeomorphisms that preserve the fibres of `p`. Its `n`-th
module is `H_n(p⁻¹ X^n, p⁻¹ X^(n-1); R)`, on which an element `g` of `G` acts by the map induced
by `e ↦ g • e`, and its differentials are the cellular differentials. It is used for the group
of covering transformations of a regular covering `p`, where it is the cellular chain complex
of the covering space, with the CW structure lifted from `X`, as a complex of modules over the
group ring: see `Topology.CWComplex.coveringCellularChainComplex`. -/
noncomputable def equivariantCellularComplex (hp : ∀ (g : G) (e : E), p (g • e) = p e) :
    ChainComplex (ModuleCat.{max u v} (MonoidAlgebra R G)) ℕ :=
  ChainComplex.of
    (fun n => ModuleCat.of (MonoidAlgebra R G) (deckRepresentation R C G hp n).asModule)
    (fun n => ModuleCat.ofHom
      { toFun := fun x => (cellularDifferential R p C n).hom x
        map_add' := fun x y => map_add _ x y
        map_smul' := fun r x =>
          Rep.to_Module_monoidAlgebra_map_aux _ _ (deckRepresentation R C G hp (n + 1))
            (deckRepresentation R C G hp n) (cellularDifferential R p C n).hom
            (fun g => congrArg ModuleCat.Hom.hom (cellularDifferential_deckMap R C G hp n g).symm)
            r x })
    (fun n => by
      ext x
      exact congrArg (fun f => f.hom x) (cellularDifferential_comp R p C n))

/-- The cellular chain of a lifted cell (see `cellClass`), as an element of the equivariant
cellular chain complex over the group algebra `R[G]`. -/
noncomputable def equivariantCellClass (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    (equivariantCellularComplex R C G hp).X n :=
  (deckRepresentation R C G hp n).asModuleEquiv.symm (cellClass R p C n f)

end Equivariant

section Comparison

variable [CWComplex (Set.univ : Set X)]

/-- The relation between the homology of the cellular chain complex and singular homology, for
a CW structure on the whole space `X` and the filtration of `E` by the preimages `p⁻¹ X^n` of
its skeleta. A class `a` of the `n`-th homology of the cellular chain complex and a class `ξ`
of the singular homology `H_n(E; R)` **correspond** when some class `y` in `H_n(p⁻¹ X^n; R)` is
sent to `ξ` by the map induced by the inclusion into `E`, and to a cellular cycle with homology
class `a` by the map to `C_n = H_n(p⁻¹ X^n, p⁻¹ X^(n-1); R)`. For `p` the identity of a CW
complex (or a covering projection onto one) this is the graph of the standard isomorphism
between cellular and singular homology. -/
def IsCellularRepresentative (n : ℕ)
    (a : (cellularChainComplexB R p (Set.univ : Set X)).homology n)
    (ξ : (singularChainComplexB R E).homology n) : Prop :=
  ∃ y : (singularChainComplexB R (liftedSkeletonLT p (Set.univ : Set X) (n + 1))).homology n,
    cycleClass R (cellularChainComplexB R p (Set.univ : Set X)) n
        ((relativeHomology.fromAbsolute R (liftedSkeletonLT p (Set.univ : Set X) (n + 1))
          (liftedSkeletonLT p (Set.univ : Set X) n)
          (liftedSkeletonLT_subset_succ p (Set.univ : Set X) n) n).hom y) = a ∧
      (HomologicalComplex.homologyMap
        (singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ :
          C(liftedSkeletonLT p (Set.univ : Set X) (n + 1), E))) n).hom y = ξ

end Comparison

end Topology.RelCWComplex

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]

/-- The **cellular chain complex of a regular covering** `p : E → X` of a CW complex `X` with
group `G`: the cellular chain complex `C_*(E)` of the covering space, with integer coefficients,
as a chain complex of modules over the group ring `ℤ[G]`.  As in Mathlib, the covering is given
by an action of `G` on `E` for which `p` is a quotient covering map: `G` acts by covering
transformations, freely and transitively on every fibre.  The CW structure of `E` is the one
lifted from `X`: its `n`-skeleton `E^n` is the preimage of the `n`-skeleton of `X`.  The module
of cellular `n`-chains is the relative singular homology `H_n(E^n, E^(n-1); ℤ)`, on which an
element `g` of `G` acts by the map induced by the covering transformation `e ↦ g • e`, and the
differential is the connecting map `H_(n+1)(E^(n+1), E^n) → H_n(E^n)` followed by the map to the
homology relative to `E^(n-1)`.  For the universal covering, `G` is the fundamental group of
`X` (its opposite group, with Mathlib's product of paths); for the maximal abelian covering,
`G = H₁(X)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.113.
See more: Lück, A Basic Introduction to Surgery Theory, §1.2 (cellular Zπ-chain complex); Löh, Group
Cohomology & Bounded Cohomology
See more: turaev-surgery-formula-torsions-sw p.15
Convention: stated for every regular covering with group `G`; Davis and Kirk's is the universal one, `G = π₁(X)`, Turaev's the maximal abelian one, `G = H₁(X)`. The group acts on the left, `g` by the map that `e ↦ g • e` induces on chains. -/
noncomputable abbrev coveringCellularChainComplex (hp : IsQuotientCoveringMap p G) :
    ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ :=
  haveI := hp.toContinuousConstSMul
  RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G fun g _ => hp.map_smul g

end Topology.CWComplex
