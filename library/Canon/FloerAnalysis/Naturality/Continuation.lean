/-
The continuation map between two paths of nearly symmetric structures of one diagram.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.FloerAnalysis.Continuation
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.HeegaardFloer.Invariance

/-!
# Continuation maps

Two paths of nearly symmetric almost complex structures are joined by families depending on both
coordinates of the strip, equal to the first path near the end `t = -∞` and to the second near the
end `t = ∞`, with values in a given set `U` of structures.  Each family has a map of complexes,
which counts its holomorphic strips of index zero.  When these strips are cut out transversally
and are finitely many in each class, the map that it induces is the continuation map of Floer
groups.

## Main definitions

* `FloerAnalysis.IsStripFamily`: families over the strip with given ends.
* `FloerAnalysis.IsRegularStripFamily`: families whose strips are cut out transversally, those of
  index zero being finitely many in each class.
* `FloerAnalysis.continuationCount`: the count of the holomorphic strips of index zero.
* `FloerAnalysis.continuationChainMap`: the map of complexes of a family.
* `FloerAnalysis.IsContinuationMap`: the continuation map of Floer groups.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

namespace FloerAnalysis

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The families of endomorphisms of the tangent spaces of `X` indexed by the two coordinates
`(s, t)` of the strip. -/
abbrev StripFamily (X : Type*) [TopologicalSpace X] [ChartedSpace H X] : Type _ :=
  ℝ → ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x

end Families

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The family `K = K_{s,t}` over the strip `[0, 1] × ℝ` is a *family in `U` of nearly symmetric
structures from the path `J` to the path `J'`*, for the curves `a`, `b` and the data `B`, `V`,
`g`: it is a smooth family of almost complex structures, each of them nearly symmetric and a
member of the set `U`, it is `J_s` for `t < -T` and `J'_s` for `t > T`.  So it is a path in the
space of paths of such structures in `U`, constant near both of its ends.  Any two generic paths in
a neighbourhood `U` as in the source are joined by such a family in `U`
(`Supplements.StructureJoinings.exists_isRegularStripFamily_mem`).  Two paths are the ends of such
a family with values in a connected open set of structures exactly when they are paths of structures
of this set (`FloerAnalysis.exists_isStripFamily_iff`).

See more: ozsvath-szabo-holomorphic-disks p.48
Convention: `U` is an argument, any set of fields: the source's is the simply connected open set about Sym^g(j) of its Theorem 3.15, and `U = univ` puts no restriction; the family is independent of `t` outside `|t| ≤ T` for a given number `T`. -/
def IsStripFamily (a b : Fin d → Set S) (B : Set S) (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
    (J J' : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (T : ℝ)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop :=
  IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, (IsNearlySymmetric a b B V g (K s t) ∧ K s t ∈ U) ∧
      (t < -T → K s t = J s) ∧ (T < t → K s t = J' s)

/-- The family `K` over the strip is *regular* for the curves `a` and `b`: between points of
`T_α ∩ T_β` its moduli spaces of strips are cut out transversally, and those of the classes of
index zero, the components of dimension zero, are finite. Any two generic paths of structures are
joined by such a family (`Supplements.StructureJoinings.exists_isRegularStripFamily_mem`). Onto is
asked between smooth sections that decay exponentially; for a family between two generic paths this
is the same as onto `L^p` from the sections of class `W^{1,p}`, for every `2 < p < ∞`, and the
finiteness follows: `FloerAnalysis.isRegularStripFamily_iff_sobolev`.

See more: ozsvath-szabo-holomorphic-disks p.48
Convention: transversality is asked in every class, as holds for a generic family, not only where the index is at most zero; compactness of a space of dimension zero is read as finiteness. -/
def IsRegularStripFamily (a b : Fin d → Set S)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop :=
  IsTransverseStripFamily K (torus a) (torus b) ∧
    ∀ x ∈ torus a ∩ torus b, ∀ y ∈ torus a ∩ torus b,
      ∀ φ : WhitneyClass (torus a) (torus b) x y,
        HasClassMaslovIndex SymmetricProductSpace.mk a b φ 0 →
          (continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ).Finite

/-- The number modulo two of the strips from `x` to `y` that are holomorphic for the family `K`
and lie in classes of Maslov index zero with multiplicity `n` at `z`. If these are finitely many
strips, it is the sum of their numbers over the classes
(`FloerAnalysis.continuationCount_eq_finsum`). For a regular family between two generic paths of an
admissible diagram this holds without an assumption on finiteness:
`FloerAnalysis.IsRegularStripFamily.continuationCount_eq_finsum`.

See more: ozsvath-szabo-holomorphic-disks p.48
Convention: no translation is divided out; a class is counted when zero is its one index and `n` its one multiplicity; an infinite number counts as zero. -/
noncomputable def continuationCount (a b : Fin d → Set S) (z : S)
    (K : ℝ → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : SymmetricProductSpace S d) (n : ℤ) : ZMod 2 :=
  ({u | ∃ φ : WhitneyClass (torus a) (torus b) x y,
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
      (∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n) ∧
      u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ} :
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)).ncard

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The *map of complexes* `Φ_K` *of the family* `K` over the strip, on the complex of flavour `f`
and of the generators of the `Spin^c` structure `s` of the diagram `D`:
`[x, i] ↦ ∑ #M_K(φ) [y, i - n_z(φ)]`, the sum over the classes `φ` from `x` to `y` of Maslov
index zero for which the level on the right is one of the flavour. For a regular family between
regular paths of an admissible diagram it is a chain map, and bijective on homology:
`FloerTheory.ContinuationEdge.exists_bijective_inducesOnHomology`. Any two generic paths of an
admissible diagram of positive genus are joined by such a family
(`FloerTheory.ContinuationEdge.exists_regular_bijective_chainMap`). All regular families between two
generic paths give one and the same isomorphism
(`Supplements.StructureJoinings.exists_bijective_forall_inducesOnHomology`).

See more: ozsvath-szabo-holomorphic-disks p.48 ; ozsvath-szabo-holomorphic-disks p.49
Convention: over F₂; the formula makes sense for any family, that it commutes with the differentials for a regular one between admissible ends is a theorem; an infinite sum is zero. -/
noncomputable def continuationChainMap (D : AnalyticDiagram o) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))) :
    (↥(D.spinGenerators s) × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(D.spinGenerators s) × f.levels →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun p : D.spinGenerators s × f.levels =>
    ∑ᶠ q : D.spinGenerators s × f.levels, Finsupp.single q (continuationCount (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint K p.1.1.1 q.1.1.1 ((p.2 : ℤ) - q.2))

/-- The *continuation map* of Floer groups of flavour `f`, on the generators of the `Spin^c`
structure `s`, from the path `J` to the path `J'` of the diagram `D`, both in the set `U` of
structures: a regular family in `U` from `J` to `J'` exists, and `m` is the map that its map of
complexes induces. Between two generic paths there is exactly one such map, and it is bijective:
`Supplements.StructureJoinings.exists_isContinuationMap_iff_eq`.

See more: ozsvath-szabo-holomorphic-disks p.48 ; ozsvath-szabo-holomorphic-disks p.49 ; ozsvath-szabo-holomorphic-disks p.50
Convention: a relation, as independence of the family is the homotopy argument of p.49; `U` is an argument, as for `IsStripFamily`; any first Betti number, p.50 needing strong admissibility for the sums to be finite, which is left to the statements. -/
def IsContinuationMap (D : AnalyticDiagram o)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))))
    (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (J J' : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J' f (D.spinGenerators s)) : Prop :=
  ∃ (T : ℝ) (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))),
    IsStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K ∧
    IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) K ∧
      InducesOnHomology (continuationChainMap D f s K) m

end Diagram

end FloerAnalysis
