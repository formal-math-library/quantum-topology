/-
The image of an embedded Heegaard diagram under a diffeomorphism and the tautological map.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.HeegaardFloer.Invariance

/-!
# Images of diagrams

A diagram with analytic data is embedded in its manifold; a diffeomorphism `d` of the manifolds
carries its surface, circles and basepoint, and, transported along the identification of the
surfaces, its complex structure and paths of almost complex structures.

## Main definitions

* `FloerAnalysis.IsImageDiagram d D D' h`: `D'` is `d(D)`, by the identification `h`.
* `FloerAnalysis.Carries h x x'`: `h` carries the tuple `x` to `x'`.
* `FloerAnalysis.IsTransport d D J D' J' h`: the data `J'` on `d(D)` are those of `J`.
* `FloerAnalysis.pointCoefficient r`: the coefficients of a map given by a matching of
  generators.
* `FloerAnalysis.IsTautologicalMap`: the tautological map of Floer groups.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

namespace FloerAnalysis

variable {X X' : BasedThreeManifold}

/-- The diagram `D'` of `Y'` is the *image* `d(D)` of the diagram `D` of `Y` under the
diffeomorphism `d` of the manifolds, as diagrams embedded in them, and `h` is the identification of
their surfaces: the two handlebodies, the surface, the set of the lower circles, the set of the
upper circles and the basepoint of `D` go to those of `D'`.

See more: jtz-naturality-mapping-class p.114 ; jtz-naturality-mapping-class p.109
Convention: d is a diffeomorphism of the manifolds, as on p.114, and h the map p.109 calls d, so determined by it and smooth, both inclusions being smooth embeddings; circles are compared as sets of unparametrised circles; the complex structures and other analytic data are not compared. -/
def IsImageDiagram (d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier) (D : AnalyticDiagram X.orientation)
    (D' : AnalyticDiagram X'.orientation) (h : D.Surface ≃ₜ D'.Surface) : Prop :=
  D'.genus = D.genus ∧
    d '' D.lowerBody = D'.lowerBody ∧ d '' D.upperBody = D'.upperBody ∧
    D'.inclusion ∘ h = d ∘ D.inclusion ∧
    (Set.range fun i => d '' Set.range (D.inclusion ∘ D.lower i)) =
      (Set.range fun i => Set.range (D'.inclusion ∘ D'.lower i)) ∧
    (Set.range fun i => d '' Set.range (D.inclusion ∘ D.upper i)) =
      (Set.range fun i => Set.range (D'.inclusion ∘ D'.upper i)) ∧
    h D.basepoint = D'.basepoint

/-- The map `h` of surfaces *carries* the unordered tuple `x` to the unordered tuple `x'`: for
some numbering of the points, those of `x'` are the images of those of `x`.

See more: jtz-naturality-mapping-class p.109
Convention: stated through tuples, so that the numbers of points of the two tuples need to be equal only up to a bijection of their index sets. -/
def Carries {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n n' : ℕ} (h : S → S')
    (x : SymmetricProductSpace S n) (x' : SymmetricProductSpace S' n') : Prop :=
  ∃ (p : Fin n → S) (σ : Fin n' ≃ Fin n),
    SymmetricProductSpace.mk p = x ∧ SymmetricProductSpace.mk (h ∘ p ∘ σ) = x'

/-- The map induced by `h` on symmetric products intertwines the paths `J` and `J'` at the times
`0 ≤ r ≤ 1`. -/
def IntertwinesPaths {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
    {n n' : ℕ} (h : S → S')
    (J : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x)
    (J' : ℝ → ∀ x : SymmetricProductSpace S' n',
      TangentSpace 𝓘(ℝ, Fin n' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n' → ℂ) x) : Prop :=
  ∃ F : SymmetricProductSpace S n → SymmetricProductSpace S' n',
    (∀ x, Carries h x (F x)) ∧
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n' → ℂ) F x (J r x v) =
        J' r (F x) (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n' → ℂ) F x v)

/-- The path `J'` on the image diagram `D'` is the *transport* of the path `J` on `D` by the
diffeomorphism `d`: the identification `h` of the surfaces is biholomorphic and the differential
of the map that it induces on symmetric products intertwines `J_s` with `J'_s`.

See more: jtz-naturality-mapping-class p.109
Convention: only the times `0 ≤ s ≤ 1` matter; the open sets, marked points and metrics of the two diagrams are not compared, as the complexes do not depend on them. -/
def IsTransport (d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier) (D : AnalyticDiagram X.orientation)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (D' : AnalyticDiagram X'.orientation)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x)
    (h : D.Surface ≃ₜ D'.Surface) : Prop :=
  IsImageDiagram d D D' h ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm ∧
    IntertwinesPaths h J J'

/-- The coefficients of the map of complexes `[x, i] ↦ [x', i]` for a matching `r` of generators:
one at level difference zero for matched generators and zero otherwise. -/
noncomputable def pointCoefficient {G G' : Type*} (r : G → G' → Prop) (x : G) (y : G') (n : ℤ) :
    ZMod 2 :=
  open Classical in if n = 0 ∧ r x y then 1 else 0

/-- The *tautological map* `d_{J, J'}` of Floer groups of flavour `f`, from the group of `(D, J)`
in the `Spin^c` structure `s` to that of its transport `(D', J')` in `s' = d_* s`, for a
diffeomorphism `d` of based manifolds: the map `m` induced by `[x, i] ↦ [d(x), i]`.

See more: jtz-naturality-mapping-class p.109 ; jtz-naturality-mapping-class p.114
Convention: this is d_{J,J'} of p.109 for one path and one Spin^c summand, with d(x) formed by the map of surfaces that d induces; the descent to the limit over the paths is `IsInducedMap`. -/
def IsTautologicalMap (d : BasedDiffeomorphism X X') (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier) (D : AnalyticDiagram X.orientation)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (D' : AnalyticDiagram X'.orientation)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s')) : Prop :=
  d.PushesForward s s' ∧ ∃ h : D.Surface ≃ₜ D'.Surface, IsTransport d.toDiffeomorph D J D' J' h ∧
    InducesOnHomology (Finsupp.linearCombination (ZMod 2)
      fun p : D.spinGenerators s × f.levels => ∑ᶠ q : D'.spinGenerators s' × f.levels,
        Finsupp.single q (pointCoefficient (fun x y => Carries h x.1.1 y.1.1) p.1 q.1
          ((p.2 : ℤ) - q.2))) m

end FloerAnalysis
