/-
Stretched stabilisations of embedded diagrams and the stabilisation maps of Floer groups.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Surface.Basic

/-!
# Stabilisation maps

A stabilisation takes the connected sum of an embedded diagram with a torus that carries two
circles meeting once, inside a ball of the manifold.  With the complex structure of a thin neck
and the paths of almost complex structures built from those of the two summands, the Floer
complexes of the two diagrams are identified by `x ↦ x × {c}`.

## Main definitions

* `FloerAnalysis.StabilisationDatum D J`: the torus summand, the connected sums for all neck
  parameters and the paths on their symmetric products that are built from `J`.
* `FloerAnalysis.StabilisationDatum.IsGeneralPosition K s`: the point of the connected sum is in
  general position for the index one discs of the `Spin^c` structure `s`.
* `FloerAnalysis.IsStretchedStabilisation K ε D' J'`: the embedded diagram `D'` with the path `J'`
  is the member of `K` with neck parameter `ε`, placed in the manifold.
* `FloerAnalysis.IsStabilisationMap K ε f s D' J' m`: `m` is the stabilisation map.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

namespace FloerAnalysis

section Neck

variable {S T S' : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace S']

/-- The radius, between `0` and `1`, of a point of `T` in the closed unit disc of the chart `w`,
and `1` outside this disc. -/
noncomputable def neckRadius (w : OpenPartialHomeomorph T ℂ) (y : T) : ℝ :=
  open Classical in
  if y ∈ w.symm '' Metric.closedBall 0 1 then ‖w y‖ else 1

/-- The tuple on a connected sum of a tuple of the one summand and a point of the other, read
through the maps of the two summands and a numbering. -/
def joinTuple {X Y Z : Type*} (e₁ : X → Z) (e₂ : Y → Z) {d d' : ℕ}
    (σ : Fin d' ≃ Option (Fin d)) (a : (Fin d → X) × Y) : Fin d' → Z :=
  fun i => (σ i).elim (e₂ a.2) fun k => e₁ (a.1 k)

/-- The surface `S'` is the connected sum of `S` and `T` at the centres of the charts `z` and `w`
with neck parameter `ε`, by the maps `e₁`, `e₂`: these are biholomorphic on the two summands
without the closed discs of radius `ε`, cover the surface, and identify a point of the one with a
point of the other exactly when their coordinates satisfy `z w = ε`. -/
def IsPlumbing [ChartedSpace ℂ S] [ChartedSpace ℂ T] [ChartedSpace ℂ S']
    (z : OpenPartialHomeomorph S ℂ) (w : OpenPartialHomeomorph T ℂ) (ε : ℝ)
    (e₁ : OpenPartialHomeomorph S S') (e₂ : OpenPartialHomeomorph T S') : Prop :=
  e₁.source = (z.symm '' Metric.closedBall 0 ε)ᶜ ∧
    e₂.source = (w.symm '' Metric.closedBall 0 ε)ᶜ ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₁ e₁.source ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₂ e₂.source ∧
    e₁.target ∪ e₂.target = Set.univ ∧
    ∀ x ∈ e₁.source, ∀ y ∈ e₂.source, e₁ x = e₂ y ↔
      x ∈ z.source ∧ y ∈ w.source ∧ ‖z x‖ < 1 ∧ z x * w y = (ε : ℂ)

/-- The path `J'` on the symmetric product of the connected sum is the one built from the
interpolation: where one point lies in `T` off the disc of radius `√ε` and the others in `S` off
the disc of that radius it is `interp r × i`, `r` the radius of the point of `T`, and elsewhere it
is multiplication by `i`. -/
def IsJoinedPath [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ T]
    [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
    (z : OpenPartialHomeomorph S ℂ) (w : OpenPartialHomeomorph T ℂ) (ε : ℝ)
    (interp : ℝ → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (e₁ : S → S') (e₂ : T → S')
    (J' : ℝ → ∀ x : SymmetricProductSpace S' d',
      TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x) : Prop :=
  IsAlmostComplexPath 𝓘(ℝ, Fin d' → ℂ) J' ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∀ (p : Fin d → S) (y : T) (σ : Fin d' ≃ Option (Fin d)),
        (∀ k, p k ∉ z.symm '' Metric.closedBall 0 (Real.sqrt ε)) →
        y ∉ w.symm '' Metric.closedBall 0 (Real.sqrt ε) →
        ∀ (v v₂ : Fin d → ℂ) (u : ℂ),
          mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
              𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v₂ =
            interp (neckRadius w y) s (SymmetricProductSpace.mk p)
              (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
                𝓘(ℝ, Fin d → ℂ) SymmetricProductSpace.mk p v) →
          mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
              𝓘(ℝ, Fin d' → ℂ) (fun a => SymmetricProductSpace.mk (joinTuple e₁ e₂ σ a))
              (p, y) (v₂, Complex.I * u) =
            J' s (SymmetricProductSpace.mk (joinTuple e₁ e₂ σ (p, y)))
              (mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
                𝓘(ℝ, Fin d' → ℂ) (fun a => SymmetricProductSpace.mk (joinTuple e₁ e₂ σ a))
                (p, y) (v, u))) ∧
      ∀ x' : SymmetricProductSpace S' d',
        (¬ ∃ (p : Fin d → S) (y : T) (σ : Fin d' ≃ Option (Fin d)),
          (∀ k, p k ∉ z.symm '' Metric.closedBall 0 (Real.sqrt ε)) ∧
          y ∉ w.symm '' Metric.closedBall 0 (Real.sqrt ε) ∧
          SymmetricProductSpace.mk (joinTuple e₁ e₂ σ (p, y)) = x') →
        ∀ v : Fin d' → ℂ, J' s x' v = Complex.I • v

end Neck

variable {X : BasedThreeManifold}

/-- The *stretched stabilisations* of the diagram `D` with the path `J`, as abstract diagrams, for
all necks at once:

* a point `σ` of the surface `Σ`, the centre of a holomorphic chart whose closed unit disc misses
  the circles and the basepoint and is such that every tuple with a point in it lies in the open
  set of the data of `D`;
* a torus `E`, with a lower and an upper circle meeting transversally and positively in one point
  `c`, and a holomorphic chart whose closed unit disc misses both;
* for each neck parameter `0 < ε < 1/4` the connected sum `Σ' = Σ #_ε E`, a Riemann surface with
  the maps of both summands without their discs into it, the neck glued by `z w = ε`;
* a family of nearly symmetric paths, jointly smooth in the radius `r`, equal to the complex
  structure for `r ≤ 1/2` and to `J` for `r ≥ 1`, and for each `ε` its path `J'(ε)` on
  `Sym^{g+1}(Σ')`: `J × j_E` where the point in `E` has radius at least `1`, the member times
  `j_E` in the rest of the product region, `Sym^{g+1}(j')` outside it.

The circles of `Σ'` are those of `Σ` and `E`, and its basepoint is that of `Σ`.

See more: ozsvath-szabo-holomorphic-disks p.91 ; ozsvath-szabo-holomorphic-disks p.94
Convention: `σ` may lie in any region (the source takes `z`'s, for simplicity); positive is for the complex orientation and the circles' parameters; in the charts `R₁ = R₂ = 1` and `r₁ = r₂ = √ε`, the interpolation ending at radius `1/2`; neck length `T` is given by `ε`, long necks being small `ε`. -/
structure StabilisationDatum (D : AnalyticDiagram X.orientation)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) where
  /-- The holomorphic chart about the point of the connected sum, its centre. -/
  chart : OpenPartialHomeomorph D.Surface ℂ
  chart_mem : chart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface
  /-- The target of the chart contains the closed unit disc. -/
  closedBall_subset : Metric.closedBall 0 1 ⊆ chart.target
  /-- The closed unit disc of the chart misses the circles and the basepoint. -/
  disjoint_disc : Disjoint (chart.symm '' Metric.closedBall 0 1)
    ((⋃ i, Set.range (D.lower i)) ∪ (⋃ i, Set.range (D.upper i)) ∪ {D.basepoint})
  /-- The tuples with a point in the disc lie in the open set of the triple. -/
  mem_nearDiagonal : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
    (∃ k, p k ∈ chart.symm '' Metric.closedBall 0 1) →
      SymmetricProductSpace.mk p ∈ D.nearDiagonal
  /-- The torus summand. -/
  Torus : Type
  [topology : TopologicalSpace Torus]
  [chartedSpace : ChartedSpace ℂ Torus]
  [riemannSurface : RiemannSurface Torus]
  /-- The summand is a closed surface of genus one. -/
  isOfType : Surface.IsOfType Torus 1 0 0
  /-- The new lower circle. -/
  lowerCircle : Circle → Torus
  /-- The new upper circle. -/
  upperCircle : Circle → Torus
  isSmoothEmbedding_lowerCircle : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ lowerCircle
  isSmoothEmbedding_upperCircle : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ upperCircle
  /-- The intersection point of the two new circles. -/
  crossing : Torus
  inter_eq : Set.range lowerCircle ∩ Set.range upperCircle = {crossing}
  /-- The two new circles cross transversally and positively: the velocity of the lower and that
  of the upper are a positive frame. -/
  positive : ∀ s t : Circle, lowerCircle s = upperCircle t →
    0 < ((starRingEnd ℂ) (velocity lowerCircle s) * velocity upperCircle t).im
  /-- The holomorphic chart about the point of the torus at which the sum is formed. -/
  torusChart : OpenPartialHomeomorph Torus ℂ
  torusChart_mem : torusChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Torus
  closedBall_subset_torusChart : Metric.closedBall 0 1 ⊆ torusChart.target
  disjoint_torusDisc : Disjoint (torusChart.symm '' Metric.closedBall 0 1)
    (Set.range lowerCircle ∪ Set.range upperCircle)
  /-- The paths that join the complex structure to `J`, indexed by the radius in the neck. -/
  interp : ℝ → ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x
  contMDiffOn_interp :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent)
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace D.Surface (D.genus + 1 - 1)) =>
        (⟨a.2.1, interp a.1.1 a.1.2 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
            (SymmetricProductSpace D.Surface (D.genus + 1 - 1))))
      ((Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.univ)
  isNearlySymmetric_interp : ∀ r : ℝ,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric (interp r)
  interp_of_one_le : ∀ r : ℝ, 1 ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) 1, interp r s = J s
  interp_of_le_half : ∀ r : ℝ, r ≤ 1 / 2 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
    interp r s = complexStructure (SymmetricProductSpace D.Surface (D.genus + 1 - 1))
  /-- The connected sum with each neck parameter. -/
  ConnectedSum : Set.Ioo (0 : ℝ) (1 / 4) → Type
  [sumTopology : ∀ ε, TopologicalSpace (ConnectedSum ε)]
  [sumChartedSpace : ∀ ε, ChartedSpace ℂ (ConnectedSum ε)]
  [sumRiemannSurface : ∀ ε, RiemannSurface (ConnectedSum ε)]
  [nonemptyConnectedSum : ∀ ε, Nonempty (ConnectedSum ε)]
  /-- The map of the surface of `D` without the disc into the connected sum. -/
  oldPart : ∀ ε, OpenPartialHomeomorph D.Surface (ConnectedSum ε)
  /-- The map of the torus without the disc into the connected sum. -/
  newPart : ∀ ε, OpenPartialHomeomorph Torus (ConnectedSum ε)
  /-- The connected sum is glued in the neck by `z w = ε`. -/
  isPlumbing : ∀ ε, IsPlumbing chart torusChart ε.1 (oldPart ε) (newPart ε)
  /-- The path on the symmetric product of the connected sum. -/
  path : ∀ ε, ℝ → ∀ x : SymmetricProductSpace (ConnectedSum ε) (D.genus + 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.genus + 1) → ℂ) x
  /-- The path is built from `J` and the complex structures by the interpolation. -/
  isJoinedPath : ∀ ε, IsJoinedPath chart torusChart ε.1 interp (oldPart ε) (newPart ε) (path ε)

namespace StabilisationDatum

variable {D : AnalyticDiagram X.orientation}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
  (K : StabilisationDatum D J)

instance : TopologicalSpace K.Torus := K.topology

instance : ChartedSpace ℂ K.Torus := K.chartedSpace

instance : RiemannSurface K.Torus := K.riemannSurface

instance (ε : Set.Ioo (0 : ℝ) (1 / 4)) : TopologicalSpace (K.ConnectedSum ε) := K.sumTopology ε

instance (ε : Set.Ioo (0 : ℝ) (1 / 4)) : ChartedSpace ℂ (K.ConnectedSum ε) := K.sumChartedSpace ε

instance (ε : Set.Ioo (0 : ℝ) (1 / 4)) : RiemannSurface (K.ConnectedSum ε) :=
  K.sumRiemannSurface ε

instance (ε : Set.Ioo (0 : ℝ) (1 / 4)) : Nonempty (K.ConnectedSum ε) := K.nonemptyConnectedSum ε

/-- The point `σ` of the connected sum is in *general position* for the `Spin^c` structure `s`:
each holomorphic disc of a class of Maslov index one between generators of `s` meets the divisor
`{σ} × Sym^{g-1}(Σ)` transversally and misses the tuples that contain `σ` more than once.

See more: ozsvath-szabo-holomorphic-disks p.92 ; ozsvath-szabo-holomorphic-disks p.94
Convention: a class has Maslov index one when one is its only index; discs missing the divisor satisfy the condition. -/
def IsGeneralPosition (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) : Prop :=
  ∀ (x y : D.spinGenerators s)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1.1 y.1.1),
    (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) φ μ ↔ μ = 1) →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) x.1.1 y.1.1 φ,
      ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1,
        (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = K.chart.symm 0) →
          ∃ ε : ℤ, IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ ε

/-- The biholomorphism `h` places the connected sum with parameter `ε` in the manifold as the
surface of `D'`: it carries the circles, the basepoint and the path; and outside a closed ball
that meets the old surface in the disc of the chart, the diagrams `D` and `D'` agree. -/
def IsPlacedBy (ε : Set.Ioo (0 : ℝ) (1 / 4)) (D' : AnalyticDiagram X.orientation)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x)
    (h : K.ConnectedSum ε ≃ₜ D'.Surface) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm ∧
    IntertwinesPaths h (K.path ε) J' ∧
    Set.range (Set.range ∘ D'.lower) =
      insert (h ∘ K.newPart ε '' Set.range K.lowerCircle)
        (Set.range fun i => h ∘ K.oldPart ε '' Set.range (D.lower i)) ∧
    Set.range (Set.range ∘ D'.upper) =
      insert (h ∘ K.newPart ε '' Set.range K.upperCircle)
        (Set.range fun i => h ∘ K.oldPart ε '' Set.range (D.upper i)) ∧
    D'.basepoint = h (K.oldPart ε D.basepoint) ∧
    ∃ c : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3)),
      c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier ∧
      Metric.closedBall 0 1 ⊆ c.target ∧
      (c.symm '' Metric.closedBall 0 1) ∩ Set.range D.inclusion =
        D.inclusion '' (K.chart.symm '' Metric.closedBall 0 1) ∧
      (∀ x ∉ K.chart.symm '' Metric.closedBall 0 1,
        D'.inclusion (h (K.oldPart ε x)) = D.inclusion x) ∧
      (∀ q ∉ K.oldPart ε '' (K.chart.symm '' Metric.closedBall 0 1)ᶜ,
        D'.inclusion (h q) ∈ c.symm '' Metric.closedBall 0 1) ∧
      D'.lowerBody \ (c.symm '' Metric.closedBall 0 1) =
        D.lowerBody \ (c.symm '' Metric.closedBall 0 1) ∧
      D'.upperBody \ (c.symm '' Metric.closedBall 0 1) =
        D.upperBody \ (c.symm '' Metric.closedBall 0 1)

/-- The tuple `x'` on a placed connected sum is `x × {c}`, `c` the crossing of the new circles. -/
def AppendsCrossing (ε : Set.Ioo (0 : ℝ) (1 / 4)) {S' : Type*} [TopologicalSpace S'] {d' : ℕ}
    (h : K.ConnectedSum ε → S') (x : SymmetricProductSpace D.Surface (D.genus + 1 - 1))
    (x' : SymmetricProductSpace S' d') : Prop :=
  ∃ (p : Fin (D.genus + 1 - 1) → D.Surface) (σ : Fin d' ≃ Option (Fin (D.genus + 1 - 1))),
    SymmetricProductSpace.mk p = x ∧
      SymmetricProductSpace.mk (h ∘ joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing)) = x'

end StabilisationDatum

/-- The diagram with analytic data `D'` and the path `J'` are the *stretched stabilisation* of
`(D, J)` by the datum `K` with neck parameter `ε`, as a diagram embedded in the manifold: the genus
is one more; the surface is biholomorphic to the connected sum `Σ #_ε E` of `K`, and so carries
the old circles, the two new ones and the old basepoint; `J'` is the path `J'(ε)` of `K`; and
inside the manifold the two diagrams agree outside a closed ball that meets the old surface in
the disc at which the sum is formed.

See more: ozsvath-szabo-holomorphic-disks p.92 ; ozsvath-szabo-holomorphic-disks p.94 ; jtz-naturality-mapping-class p.113
Convention: the neck length `T` is given by `ε` between `0` and `1/4`, long necks being small `ε`; circles are compared as sets of unparametrised circles; the marked points, open set and metric of `D'` are not compared. -/
def IsStretchedStabilisation {D : AnalyticDiagram X.orientation}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
    (K : StabilisationDatum D J) (ε : ℝ) (D' : AnalyticDiagram X.orientation)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x) : Prop :=
  D'.genus = D.genus + 1 ∧
    ∃ (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) (h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ D'.Surface),
      K.IsPlacedBy ⟨ε, hε⟩ D' J' h

/-- The linear map `m` of Floer groups of flavour `f` in the `Spin^c` structure `s` is the
*stabilisation map* from `(D, J)` to its stretched stabilisation `(D', J')` by the datum `K` with
neck parameter `ε`: it is induced by `[x, i] ↦ [x × {c}, i]`, `c` the common point of the two new
circles.

See more: ozsvath-szabo-holomorphic-disks p.91 ; ozsvath-szabo-holomorphic-disks p.92 ; jtz-naturality-mapping-class p.113
Convention: that `x ↦ x × {c}` is a chain map, bijective on homology, for strongly admissible diagrams, a point in general position and small `ε`, is a theorem; the definition asks that it be a chain map commuting with `U` that takes cycles to cycles and induces `m`, not that it be bijective. -/
def IsStabilisationMap {D : AnalyticDiagram X.orientation}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
    (K : StabilisationDatum D J) (ε : ℝ) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (D' : AnalyticDiagram X.orientation)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)) : Prop :=
  D'.genus = D.genus + 1 ∧
    ∃ (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) (h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ D'.Surface),
      K.IsPlacedBy ⟨ε, hε⟩ D' J' h ∧
        InducesOnHomology (Finsupp.linearCombination (ZMod 2)
          fun p : D.spinGenerators s × f.levels => ∑ᶠ q : D'.spinGenerators s × f.levels,
            Finsupp.single q (pointCoefficient
              (fun x y => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) p.1 q.1 ((p.2 : ℤ) - q.2))) m

end FloerAnalysis
