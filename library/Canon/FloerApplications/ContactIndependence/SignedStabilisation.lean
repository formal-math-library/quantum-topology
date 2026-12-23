/-
The map of a stabilisation over the integers.
-/
import Canon.FloerApplications.ContactIndependence.SignedSystem

/-!
# The stabilisation map over the integers

A stabilisation adds a pair of circles that meet in one point `c`.  A system of orientations of a
diagram induces one on its stabilisation, as a disc and its product with `c` have the same
determinant line.  For these two systems the stabilisation has a map over the integers, which
appends `c` to the generators.

## Main definitions

* `FarFloer.ContactIndependence.IsStabilisedOrientation`: the system of orientations that a system
  of a diagram induces on the stabilisation.
* `FarFloer.ContactIndependence.IsSignedStabilisationMap`: the stabilisation map over the integers.
-/

open scoped Manifold ContDiff Polynomial
open Set SingularInstanton HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.ContactIndependence

section Product

variable {d d' : ℕ} {M M' : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace M'] [ChartedSpace (Fin d' → ℂ) M']
  [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ M'] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) M')} {Tα Tβ : Set M} {Tα' Tβ' : Set M'}

/-- For a map `F` that sends the points `x` of the set `U` to `x × c`, with a fixed point `c`: the
system `o'` orients a class `φ × c` of discs as the system `o` orients `φ`.

Let `r` be a representative of `φ` and `r'` one that is its product with `c` wherever `r` is in `U`;
elsewhere spheres may be spliced in.  The operator of `r'` is the sum of that of `r` and an
invertible one in the added coordinate.  So a framing `b` of the first is, with no section added,
one of the second.  Both have the same sign. -/
def IsStabilisedOrientation.HasProductSigns (U : Set M) (F : M → M')
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) M')
    (o : CoherentOrientation 𝒥 Tα Tβ) (o' : CoherentOrientation 𝒥' Tα' Tβ') : Prop :=
  ∀ (x y : ↥(Tα ∩ Tβ)) (x' y' : ↥(Tα' ∩ Tβ')), F x = x' → F y = y' →
    ∀ (φ : WhitneyClass Tα Tβ (x : M) y) (φ' : WhitneyClass Tα' Tβ' (x' : M') y')
      (e : Fin d ↪ Fin d') (r : StripRep d M) (r' : StripRep d' M') (b : StripBorder d),
      r.IsOver φ → r'.IsOver φ' →
      (∀ p ∈ strip, r.map p ∈ U → r'.map p = F (r.map p) ∧ ∀ v, r'.frame p (extendCoord e v) =
        (show Fin d' → ℂ from
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) F (r.map p) (r.frame p v))) →
      IsSplitOff e (r.operator J) (r'.operator J') →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      (extendBorder e b).IsFraming (r'.operator J') (stripSections d') (stripTargets d')
        (stripForms d') →
        o'.sign φ' J' r' (extendBorder e b) = o.sign φ J r b

end Product

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}

/-- The system `o'` of orientations of a stabilisation `D'` of the diagram `D` is *induced* by the
system `o` of `D`: it orients the classes of discs `φ × {c}`, `c` the common point of the two new
circles, as `o` orients the classes `φ`.  Every system of a diagram of positive genus induces one on
each of its stabilisations, by theorem
`Supplements.ContactIndependence.exists_isStabilisedOrientation`.  The surface of `D'` is, through
`h`, that of `D` with the disc of the datum `K` replaced by a torus without a disc.  A disc whose
points enter the disc of `K` has spheres spliced in there.

See more: ozsvath-szabo-holomorphic-disks p.91 ; ozsvath-szabo-holomorphic-disks p.93
Convention: orientations are compared at the complex structures, over discs that are products with `c` off the disc of `K` and free over it; those of the other classes follow, since a system is coherent. -/
def IsStabilisedOrientation (K : StabilisationDatum D J) (ε : Ioo (0 : ℝ) (1 / 4))
    (h : K.ConnectedSum ε ≃ₜ D'.Surface) (o : D.Orientations) (o' : D'.Orientations) : Prop :=
  let U : Set D.SymProduct :=
    {x | ∀ q ∈ SymmetricProductSpace.points x, q ∉ K.chart.symm '' Metric.closedBall 0 1}
  ∃ F : D.SymProduct → D'.SymProduct, (∀ x ∈ U, K.AppendsCrossing ε h x (F x)) ∧
    IsStabilisedOrientation.HasProductSigns U F (complexStructurePath D.SymProduct)
      (complexStructurePath D'.SymProduct) o o'

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The linear map `m` of Floer groups over the integers is the *stabilisation map* from `(D, J)` to
its stretched stabilisation `(D', J')` by the datum `K` with neck parameter `ε`, for a system `o` of
orientations of `D` and the system `o'` that it induces on `D'`: it is induced by
`[x, i] ↦ [x × {c}, i]`, `c` the common point of the two new circles. In the flavour with hat such a
map exists and is an isomorphism: where the disc of the stabilisation has long necks, every system
of orientations of `D` induces one of `D'`, every one of `D'` is induced, and each such pair has a
stabilisation map that is bijective
(`FurtherProofs.ContactClass.exists_isSignedStabilisationMap`).

See more: jtz-naturality-mapping-class p.113 ; ozsvath-szabo-holomorphic-disks p.91 ; ozsvath-szabo-holomorphic-disks p.92
Convention: every flavour; that `x ↦ x × {c}` is a chain map, bijective on homology, for strongly admissible diagrams, a point in general position and small `ε`, is a theorem. -/
def IsSignedStabilisationMap (K : StabilisationDatum D J) (ε : ℝ) (J' : D'.StructurePath)
    (o : D.Orientations) (o' : D'.Orientations)
    (m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)) : Prop :=
  D'.genus = D.genus + 1 ∧
    ∃ (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ D'.Surface),
      K.IsPlacedBy ⟨ε, hε⟩ D' J' h ∧ IsStabilisedOrientation K ⟨ε, hε⟩ h o o' ∧
        IsInducedBySignedRelation (K.AppendsCrossing ⟨ε, hε⟩ h) 1 o o' f J J' (D.spinGenerators s)
          (D'.spinGenerators s) m

end FarFloer.ContactIndependence

end
