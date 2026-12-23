/-
The maps of Heegaard Floer homology that belong to a one-handle and to a three-handle.
-/
import Canon.Bordism.Reverse
import Canon.FloerAnalysis.BasedCobordism
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.HeegaardFloer.AbsoluteGrading

/-!
# The maps of a one-handle and of a three-handle

A one-handle on a three-manifold `Y` gives the connected sum of `Y` with `S¹ × S²`.  When its feet
meet the surface of a diagram of `Y` in two discs, a tube joins them, and with two circles around
the tube, which are translates of one another and meet in two points `θ⁺` and `θ⁻`, there is a
diagram of the new manifold.  For a long neck between the tube and the rest of the surface the map
of the one-handle is `x ↦ x × θ⁺`.  A three-handle is a one-handle turned around, and its map is
`x × θ⁻ ↦ x`, `x × θ⁺ ↦ 0`.

## Main definitions

* `FloerAnalysis.IsLongSumNeck K τ s ε`: the neck with parameter `ε` is long.
* `FloerAnalysis.OneHandleSum R s D J D' J'`: the diagram `D'` comes from `D` by a tube with two
  circles, and the path `J'` from `J` by a long neck.
* `FloerAnalysis.IsNeckContinuationMap D f s J J' m`: `m` is the continuation map between two paths
  of one diagram, of which one is that of a long neck.
* `FloerAnalysis.IsOneHandleMap W n n' F`: `F` is the map of the one-handle cobordism `W`.
* `FloerAnalysis.IsThreeHandleMap W n n' F`: `F` is the map of the three-handle cobordism `W`.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer Metric Set

namespace FloerAnalysis

/-- The tuple `x'` consists of the point `θ` and the images of the points of `x` under `e`. -/
def AddsPoint {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d d' : ℕ} (e : S → S')
    (θ : S') (x : SymmetricProductSpace S d) (x' : SymmetricProductSpace S' d') : Prop :=
  SymmetricProductSpace.points x' = θ ::ₘ (SymmetricProductSpace.points x).map e

variable {X X' : BasedThreeManifold}

/-- The points on the circles of a diagram. -/
def circlePoints (D : AnalyticDiagram X.orientation) : Set D.Surface :=
  (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)

/-- The neck with parameter `ε` of the connected sums of the datum `K` is *long* for the structure
`s`, when the new upper circle is `τ` in place of the one of `K`: for it and for every longer neck
the discs of Maslov index at most one between the sums of the generators of `s` with a common point
of the two new circles are cut out transversally.  So none of them is born and none dies when the
neck is stretched.

See more: ozsvath-szabo-holomorphic-disks-three p.34
Convention: long enough is read as a property of the neck, which the source has for all necks from some length on; the sum is glued by `z w = ε`, so a small `ε` gives a long neck. -/
def IsLongSumNeck {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    (K : StabilisationDatum D J) (τ : Set K.Torus) (s : X.SpinClass) (ε : Ioo (0 : ℝ) (1 / 4)) :
    Prop :=
  ∀ η : Ioo (0 : ℝ) (1 / 4), η ≤ ε →
    HasRegularLowDiscs (K.lowerCurves η)
      (Fin.cons (K.newPart η '' τ) fun k : Fin D.genus => K.oldPart η '' range (D.upper k))
      {x' | ∃ x ∈ D.spinGenerators s, ∃ θ ∈ range K.lowerCircle ∩ τ,
        AddsPoint (K.oldPart η) (K.newPart η θ) x.1 x'} (K.path η)

/-- A *stretched sum with* `S¹ × S²`: the diagram `D'` of `Y'` comes from the diagram `D` of `Y` by
a tube with two circles, and the path `J'` on it from the path `J` by a long neck.  Here `Y'` is
the result of a surgery on `Y` along a zero-sphere, and `R y y'` says that the point `y` of `Y`,
not in the feet, is the point `y'` of `Y'`.

* The surface of `D'` is that of `D` with a tube in the region of the basepoint; around the tube
  run a new lower and a new upper circle, translates of one another, which meet in the two points
  `θ⁺` and `θ⁻`; the old circles and the basepoint keep their places in the manifold, and off the
  feet the two splittings agree.
* The tube and a disc around its two ends form a torus without a disc.  So the surface is a
  connected sum of that of `D` with a torus, and its complex structure and the path `J'` are those
  of a long neck, as for a stabilisation.
* Near the new circles a class of discs of index one leads from `x × θ⁺` to `x × θ⁻`.

See more: ozsvath-szabo-holomorphic-disks-three p.34 ; zemke-link-cobordisms-functoriality p.42
Convention: the feet lie in the region of the basepoint; the neck is that of a datum for a stabilisation, whose own upper circle plays no part; the two splittings are compared by the places of the circles, of the basepoint and of the bodies. -/
structure OneHandleSum (R : X.carrier → X'.carrier → Prop) (s : X.SpinClass)
    (D : AnalyticDiagram X.orientation) (J : D.StructurePath) (D' : AnalyticDiagram X'.orientation)
    (J' : D'.StructurePath) where
  /-- The map of the old surface without two points onto the new one without the tube. -/
  oldMap : OpenPartialHomeomorph D.Surface D'.Surface
  /-- The number of the new lower circle. -/
  lowerIndex : Fin (D'.genus + 1 - 1)
  /-- The number of the new upper circle. -/
  upperIndex : Fin (D'.genus + 1 - 1)
  /-- The circles of the second diagram are those of the first and the two new ones. -/
  isSum : IsOneHandleSum D D' oldMap lowerIndex upperIndex
  /-- The old circles and the basepoint keep their places in the manifold. -/
  isPlaced : ∀ x ∈ insert D.basepoint (circlePoints D),
    R (D.inclusion x) (D'.inclusion (oldMap x))
  /-- The common points of the two manifolds lie in the same bodies of the two splittings. -/
  bodies_iff : ∀ y y', R y y' →
    (y' ∈ D'.lowerBody ↔ y ∈ D.lowerBody) ∧ (y' ∈ D'.upperBody ↔ y ∈ D.upperBody)
  /-- A torus with the new lower circle, its connected sums with the old surface for all necks and
  their paths. -/
  neck : StabilisationDatum D J
  /-- The new upper circle on the torus. -/
  translate : Set neck.Torus
  /-- It misses the disc at which the sum is formed. -/
  disjoint_translate : Disjoint (neck.torusChart.symm '' closedBall 0 1) translate
  /-- The parameter of the neck. -/
  parameter : Ioo (0 : ℝ) (1 / 4)
  /-- The identification of the connected sum with the surface of the second diagram. -/
  placing : neck.ConnectedSum parameter ≃ₜ D'.Surface
  /-- It is holomorphic in both directions and carries the path of the neck to `J'`. -/
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) placing ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) placing.symm ∧
    IntertwinesPaths placing (neck.path parameter) J'
  /-- It carries the old circles and the basepoint to their places. -/
  placing_eq : ∀ x ∈ insert D.basepoint (circlePoints D),
    placing (neck.oldPart parameter x) = oldMap x
  /-- It carries the new circles to the new circles. -/
  circles_eq : range (D'.lower lowerIndex) =
      placing ∘ neck.newPart parameter '' range neck.lowerCircle ∧
    range (D'.upper upperIndex) = placing ∘ neck.newPart parameter '' translate
  /-- The neck is long. -/
  isLong : IsLongSumNeck neck translate s parameter
  /-- The upper common point `θ⁺` of the new circles. -/
  top : D'.Surface
  /-- The lower common point `θ⁻` of the new circles. -/
  bottom : D'.Surface
  /-- These are the two common points of the new circles. -/
  inter_eq : top ≠ bottom ∧
    {top, bottom} = range (D'.lower lowerIndex) ∩ range (D'.upper upperIndex)
  /-- A class of discs of index one near the new circles leads from the upper point to the lower. -/
  exists_class : ∀ (x : D.Generator) (x₁ x₂ : D'.Generator), AddsPoint oldMap top x.1 x₁.1 →
    AddsPoint oldMap bottom x.1 x₂.1 →
      ∃ φ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) x₁.1 x₂.1,
        IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ 1 ∧
          ∀ p ∈ oldMap.source \ circlePoints D,
            IsClassMultiplicity (range ∘ D'.lower) (range ∘ D'.upper) (oldMap p) φ 0

/-- The *divisor of the point* `z`, the set of the tuples that contain `z`, *is complex* for the
almost complex structure `F` of the symmetric product: at every tuple of distinct points with `z`
among them, `F` maps the vectors along which `z` stays to such vectors. -/
def HasComplexDivisor {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (z : S)
    (F : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop :=
  ∀ p : Fin d → S, Function.Injective p → ∀ k, p k = z → ∀ v : Fin d → ℂ, v k = 0 →
    ∃ w : Fin d → ℂ, w k = 0 ∧
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk p w =
        F (SymmetricProductSpace.mk p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk p v)

/-- The linear map `m` of Floer groups is the *continuation map* from the path `J` to the path `J'`
of the diagram `D`, one of which is the path of a long neck.

Where one point lies on the torus beyond the neck, such a path is the product of a path of the old
diagram with the complex structure of the torus.  So near the tuples with a marked point between the
two new circles it is not the complex structure, as the nearly symmetric structures of `D` are.
Hence the members of the family over the strip are asked to be nearly symmetric for an open set `V`
that need not contain these tuples, and the divisors of the marked points to be complex for them, so
that their discs have no negative multiplicities. -/
def IsNeckContinuationMap (D : AnalyticDiagram X.orientation) (f : Flavour) (s : X.SpinClass)
    (J J' : D.StructurePath)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J' f (D.spinGenerators s)) : Prop :=
  ∃ (V : Set D.SymProduct) (T : ℝ)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct),
    IsStripFamily (range ∘ D.lower) (range ∘ D.upper) ∅ V D.metric univ J J' T K ∧
      (∀ z ∈ D.marked, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, HasComplexDivisor z (K r t)) ∧
      IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K ∧
      InducesOnHomology (continuationChainMap D f s K) m

variable {f : Flavour} {t : X.SpinClass} {t' : X'.SpinClass}

/-- The linear map `F` of Floer groups is the *map of the one-handle cobordism* `W` from `Y` to
`Y'`: `W` is the trace of a surgery along a zero-sphere in `Y`, a stretched sum of the diagram of
`n` with `S¹ × S²` is, at its place in `Y'`, the diagram of `n'`, and `F` is the map induced by
`[x, i] ↦ [x × θ⁺, i]`, followed by the continuation map from the path of the long neck to that of
`n'`.

See more: zemke-link-cobordisms-functoriality p.42 ; hendricks-manolescu-involutive-heegaard-floer p.25
Convention: over F₂ and for any flavour; a relation, since diagrams, necks and paths are chosen; that the formula gives a map of complexes, a theorem for a long neck, is asked of the map; other diagrams are reached by Heegaard moves; the structures of the continuation need not be the complex one near the tuples with a marked point, whose divisors they keep. -/
def IsOneHandleMap (W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold)
    (n : FloerVertex X f t) (n' : FloerVertex X' f t')
    (F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop :=
  ∃ (S : Manifold.FramedSphere.Embedding X.orientation 0 3)
    (c : X.carrier × unitInterval → W.carrier)
    (h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) → W.carrier)
    (J : n'.diagram.StructurePath)
    (G : OneHandleSum (fun y y' => W.outEnd y' = c (y, 1)) t n.diagram n.path n'.diagram J)
    (σ : n.floerGroup →ₗ[(ZMod 2)[X]] n'.diagram.homology J f (n'.diagram.spinGenerators t'))
    (m : n'.diagram.homology J f (n'.diagram.spinGenerators t') →ₗ[(ZMod 2)[X]] n'.floerGroup),
    S.IsTraceWith X'.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h ∧
      InducesOnHomology (levelMap (pointCoefficient fun (x : n.diagram.spinGenerators t)
        (y : n'.diagram.spinGenerators t') => AddsPoint G.oldMap G.top x.1.1 y.1.1) f.levels) σ ∧
      IsNeckContinuationMap n'.diagram f t' J n'.path m ∧ F = m ∘ₗ σ

/-- The linear map `F` of Floer groups is the *map of the three-handle cobordism* `W` from `Y` to
`Y'`: `W` turned around is the trace of a surgery along a zero-sphere in `Y'`, a stretched sum of
the diagram of `n'` with `S¹ × S²` is, at its place in `Y`, the diagram of `n`, and `F` is the
continuation map from the path of `n` to that of the long neck, followed by the map induced by
`[x × θ⁻, i] ↦ [x, i]` and `[x × θ⁺, i] ↦ 0`.

See more: zemke-link-cobordisms-functoriality p.42 ; hendricks-manolescu-involutive-heegaard-floer p.25
Convention: over F₂ and for any flavour; a relation, as for the one-handle; the source's surgery on a two-sphere in `Y` is read backwards, as the surgery on a zero-sphere in `Y'`; the continuation is one as for the one-handle. -/
def IsThreeHandleMap (W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold)
    (n : FloerVertex X f t) (n' : FloerVertex X' f t')
    (F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop :=
  ∃ (S : Manifold.FramedSphere.Embedding X'.orientation 0 3)
    (c : X'.carrier × unitInterval → W.carrier)
    (h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) → W.carrier)
    (J : n.diagram.StructurePath)
    (G : OneHandleSum (fun y' y => W.inEnd y = c (y', 1)) t' n'.diagram n'.path n.diagram J)
    (m : n.floerGroup →ₗ[(ZMod 2)[X]] n.diagram.homology J f (n.diagram.spinGenerators t))
    (σ : n.diagram.homology J f (n.diagram.spinGenerators t) →ₗ[(ZMod 2)[X]] n'.floerGroup),
    S.IsTraceWith X.orientation W.reverse.orientation (Sum.elim W.outEnd W.inEnd) c h ∧
      IsNeckContinuationMap n.diagram f t n.path J m ∧
      InducesOnHomology (levelMap (pointCoefficient fun (x : n.diagram.spinGenerators t)
        (y : n'.diagram.spinGenerators t') => AddsPoint G.oldMap G.bottom y.1.1 x.1.1)
          f.levels) σ ∧ F = σ ∘ₗ m

end FloerAnalysis
