/-
The conjugate of a pointed Heegaard diagram and the conjugation map of its Floer complex.
-/
import Canon.EulerStructure.Opposite
import Canon.FloerAnalysis.Naturality.ChainSystem
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The conjugation symmetry at the chain level

The conjugate of a pointed diagram `(Σ, α, β, z)` is `(-Σ, β, α, z)`, a diagram of the same based
three-manifold.  With the conjugate path of almost complex structures the identity of intersection
points is an isomorphism `η` of Floer complexes, and following it by the map of a chain of
elementary moves back to the first diagram gives the conjugation map `ι`.

## Main definitions

* `HeegaardFloer.IsConjugateDiagram D D' h`: `D'` is the conjugate of `D`.
* `FloerAnalysis.FloerVertex.IsConjugate n n' h`: the same for vertices, with conjugate paths.
* `FloerAnalysis.FloerVertex.conjugationIso n n' h`: the map `η`.
* `FloerAnalysis.FloerVertex.IsConjugationMapTo n m φ`: `φ` is a conjugation map `ι` from the
  structure of `n` to the conjugate one, at the same Heegaard pair.
* `FloerAnalysis.FloerVertex.IsConjugationMap n φ`: `φ` is a conjugation map `ι` at `n`.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace HeegaardFloer

/-- The map `h` of Riemann surfaces is *antiholomorphic*: smooth, with differential anticommuting
with multiplication by `i`. -/
def IsAntiholomorphic {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
    [ChartedSpace ℂ S'] (h : S → S') : Prop :=
  ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h ∧ ∀ (p : S) (v : ℂ),
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p (Complex.I * v)) =
      -(Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p v))

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The diagram `D'` is the *conjugate* `(-Σ, β, α, z)` of the diagram `D = (Σ, α, β, z)` of the
same oriented manifold, `h` being the identity of the surface: `h` reverses the complex structure,
the two handlebodies change places, the lower circles of `D'` are the upper circles of `D` and the
upper circles the lower ones, and the basepoint is the same.

See more: hendricks-manolescu-involutive-heegaard-floer p.11 ; hendricks-manolescu-involutive-heegaard-floer p.4
Convention: diagrams are embedded in the manifold, so the identity of the surface is the map `h` over the inclusions; circles are compared as sets of unparametrised circles; marked points, open sets and metrics are not compared, as the complexes do not depend on them. -/
def IsConjugateDiagram (D D' : AnalyticDiagram o) (h : D.Surface ≃ₜ D'.Surface) : Prop :=
  D'.genus = D.genus ∧ D'.lowerBody = D.upperBody ∧ D'.upperBody = D.lowerBody ∧
    D'.inclusion ∘ h = D.inclusion ∧ IsAntiholomorphic h ∧
    (Set.range fun i => Set.range (D'.inclusion ∘ D'.lower i)) =
      (Set.range fun i => Set.range (D.inclusion ∘ D.upper i)) ∧
    (Set.range fun i => Set.range (D'.inclusion ∘ D'.upper i)) =
      (Set.range fun i => Set.range (D.inclusion ∘ D.lower i)) ∧
    h D.basepoint = D'.basepoint

end HeegaardFloer

namespace FloerAnalysis

/-- The underlying space of a based three-manifold is metrisable, being a compact manifold. -/
instance BasedThreeManifold.metrizableSpace (X : BasedThreeManifold) :
    TopologicalSpace.MetrizableSpace X.carrier :=
  Manifold.metrizableSpace (𝓡 3) X.carrier

/-- The path `J'` is, over the map `h` of surfaces, the conjugate `J̄_r = -J_{1-r}` of the path
`J`. -/
def IsConjugatePath {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
    {d d' : ℕ} (h : S → S')
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J' : ℝ → ∀ x : SymmetricProductSpace S' d',
      TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x) : Prop :=
  IntertwinesPaths h J fun r x => -J' (1 - r) x

namespace FloerVertex

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The vertex `n'` is the *conjugate pair* `H̄ = (-Σ, β, α, z; J̄)` of the vertex `n`, by the
identity `h` of the surface, an antiholomorphic diffeomorphism: conjugate diagrams, the path on
the second being, through the differential of the diffeomorphism that `h` induces on symmetric
products, the conjugate `J̄_r = -J_{1-r}` of that on the first, hence determined by it on `[0, 1]`.

See more: hendricks-manolescu-involutive-heegaard-floer p.11
Convention: `h` is antiholomorphic by the first clause, so `Sym h` is a diffeomorphism and the second path is determined by the first on `[0, 1]`; exchanging the tori reverses the coordinate of `[0, 1]`, hence `1 - r`; the vertices may be of any `Spin^c` structures. -/
def IsConjugate (n : FloerVertex X f s) (n' : FloerVertex X f s')
    (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) : Prop :=
  IsConjugateDiagram n.diagram n'.diagram h ∧
    IsConjugatePath h n.path n'.path

/-- The map of the complexes at two vertices that sends `[x, i]` to `[y, i]` for the tuple `y` of the
points to which the map `h` of surfaces carries those of `x`, and to zero where there is none. -/
noncomputable def carryTuples (n : FloerVertex X f s) (n' : FloerVertex X f s')
    (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) : n.Chains →ₗ[ZMod 2] n'.Chains :=
  Finsupp.linearCombination (ZMod 2) fun p => ∑ᶠ q, Finsupp.single q (pointCoefficient
    (fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s') =>
      Carries h x.1.1 y.1.1) p.1 q.1 ((p.2 : ℤ) - q.2))

open Classical in
/-- The *canonical isomorphism* `η : CF(H, s) → CF(H̄, s̄)` from the complex of the pair `H` at `n` to
that of its conjugate `H̄` at `n'`, `h` being the identity of the surface and `s̄` the conjugate
structure: it sends `[x, i]` to `[x, i]`, the same intersection points read on the conjugate diagram.

See more: hendricks-manolescu-involutive-heegaard-floer p.11
Convention: any conjugate pair `n'` of `n` may serve as `H̄`, since pairs record more than the source's; where `n'` is not the conjugate of `n` by `h`, or its structure not the conjugate one, the map is zero by default. -/
noncomputable def conjugationIso (n : FloerVertex X f s) (n' : FloerVertex X f s')
    (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) : n.Chains →ₗ[ZMod 2] n'.Chains :=
  if n.IsConjugate n' h ∧ SmoothEulerStructure.conj s = s' then n.carryTuples n' h else 0

/-- The map `φ` from the complex at `n` to the complex at `m` is, up to equivariant chain homotopy,
`η` to a conjugate pair of `n` followed by the composite `Φ` along a chain of elementary moves from
that pair to `m`. -/
def IsEtaFollowedByMoves (n : FloerVertex X f s) (m : FloerVertex X f s')
    (φ : n.Chains →ₗ[ZMod 2] m.Chains) : Prop :=
  ∃ (n' : FloerVertex X f s') (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
    (Φ : n'.Chains →ₗ[ZMod 2] m.Chains),
    n.IsConjugate n' h ∧ IsChainMoveComposite n' m Φ ∧
      n.AreHomotopic m φ (Φ ∘ₗ n.conjugationIso n' h)

/-- The map `φ` is a *conjugation map* `ι = Φ ∘ η` from `CF(H, s)` to `CF(H, s̄)`, for any `Spin^c`
structure `s`: `n` and `m` are one Heegaard pair `H` read at `s` and at its conjugate, and `φ` is
equivariantly chain homotopic to `η` followed by the composite `Φ` along a chain of elementary
moves from a conjugate pair of `H` back to `H`.

See more: hendricks-manolescu-involutive-heegaard-floer p.12 ; hendricks-manolescu-involutive-heegaard-floer p.11
Convention: a class up to homotopy, so every map homotopic to one is one; that all are homotopic is the theorem on well-definedness, not part of it. -/
def IsConjugationMapTo (n : FloerVertex X f s) (m : FloerVertex X f s')
    (φ : n.Chains →ₗ[ZMod 2] m.Chains) : Prop :=
  SmoothEulerStructure.conj s = s' ∧
    (⟨m.diagram, m.path⟩ : (D : AnalyticDiagram X.orientation) × D.StructurePath) =
      ⟨n.diagram, n.path⟩ ∧
    n.IsEtaFollowedByMoves m φ

/-- The map `φ` of the complex at `n` is a *conjugation map* `ι = Φ ∘ η` of the self-conjugate
`Spin^c` structure `s`: the case `s̄ = s` of `FloerAnalysis.FloerVertex.IsConjugationMapTo`, in
which the map goes from the complex at `n` to itself and is equivariantly chain homotopic to `η`
followed by the composite `Φ` along a chain of elementary moves from a conjugate of `n` back to
`n`.

See more: hendricks-manolescu-involutive-heegaard-floer p.12 ; hendricks-manolescu-involutive-heegaard-floer p.4
Convention: only for `s` equal to its conjugate, the orbits of one structure, where the map is an endomorphism, the general `s` being `IsConjugationMapTo`; a class up to homotopy, so every map homotopic to one is one; that all are homotopic is the theorem on well-definedness, not part of it. -/
def IsConjugationMap (n : FloerVertex X f s)
    (φ : n.Chains →ₗ[ZMod 2] n.Chains) : Prop :=
  SmoothEulerStructure.conj s = s ∧ n.IsEtaFollowedByMoves n φ

end FloerVertex

end FloerAnalysis
