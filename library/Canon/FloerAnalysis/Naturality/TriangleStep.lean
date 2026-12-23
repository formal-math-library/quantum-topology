/-
The maps of isotopies and handleslides: counts of holomorphic triangles with the top generator.
-/
import Canon.FloerAnalysis.Moves
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.FloerAnalysis.Naturality.TriangleStep.Admissible
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount

/-!
# Triangle maps

When the upper circles `β` of an embedded diagram and a family `γ` are related by isotopies and
handleslides away from the basepoint and the triple `(α, β, γ)` is admissible, the map of Floer
groups is the count of holomorphic triangles with the top generator of `(β, γ)` in one corner; a
change of the lower circles is treated in the same way.

## Main definitions

* `FloerAnalysis.IsCircleMove`: an isotopy or handleslide of one family avoiding a point.
* `FloerAnalysis.AreEquivalentFamilies`: the relation `β ∼ γ` of two families.
* `FloerAnalysis.UpperTriangleStep`, `FloerAnalysis.LowerTriangleStep`: admissible triples with
  `β ∼ γ`, respectively `α' ∼ α`, and the two diagrams that their maps connect.
* `FloerAnalysis.UpperTriangleStep.IsMap`, `FloerAnalysis.LowerTriangleStep.IsMap`: their maps.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

namespace FloerAnalysis

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The family `γ'` of circles comes from the family `γ` by an *elementary move of one family*
away from the point `z`: an isotopy through disjoint circles, or a handleslide followed by such an
isotopy, all in the surface without `z`.

See more: jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.6 ; ozsvath-szabo-holomorphic-disks p.84
Convention: a handleslide is taken up to an isotopy avoiding `z`, so that all the new circles can be transverse to the old ones, as the triangle maps need. -/
def IsCircleMove (z : S) (γ γ' : Fin d → Circle → S) : Prop :=
  IsSmoothCircleIsotopy {z} γ γ' ∨
    ∃ δ : Fin d → Circle → S,
      IsSmoothHandleslide {z} γ δ ∧ IsSmoothCircleIsotopy {z} δ γ'

/-- The families `γ` and `γ'` of attaching circles are *equivalent*, `γ ∼ γ'`, on the surface
pointed at `z`: a finite sequence of isotopies and handleslides away from `z` leads from the first
to the second.

See more: jtz-naturality-mapping-class p.12 ; jtz-naturality-mapping-class p.101
Convention: the relation is taken through sequences of moves, to which the compression body definition is equivalent by the lemma on handleslides of that page; meant for attaching circles, and as a relation it holds of every family with itself. -/
def AreEquivalentFamilies (z : S) (γ γ' : Fin d → Circle → S) : Prop :=
  Relation.ReflTransGen (IsCircleMove z) γ γ'

end Surface

variable {X : BasedThreeManifold}

section Structure

variable {D : AnalyticDiagram X.orientation} {a b c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
  (K : CharacteristicVector a b c D.basepoint)
  (a' b' : Fin (D.genus + 1 - 1) → Circle → D.Surface)

/-- The `Spin^c` structure with the first Chern class `K` restricts to one with the first Chern
class of `s` on the manifold of which the families `a'`, `b'` are a diagram: on the periodic domains
of this pair the two classes have the same values. -/
def HasRestriction (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) : Prop :=
  ∀ (P : X.carrier → ℤ) (k : ℤ),
    Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ a' i)
      (Manifold3.circleSet fun i => D.inclusion ∘ b' i) {D.inclusion D.basepoint} P →
    HasChernPairing X.orientation D.lowerBody D.upperBody (fun i => D.inclusion ∘ a' i)
      (fun i => D.inclusion ∘ b' i) P s k → K (P ∘ D.inclusion) = k

/-- The `Spin^c` structure with the first Chern class `K` restricts to a torsion one on the
three-manifold of the families `a'`, `b'`. -/
def IsTorsionOn : Prop :=
  ∀ P, IsDoublyPeriodicDomain a' b' D.basepoint P → K P = 0

end Structure

/-- An *admissible triple diagram* `(Σ, α, β, γ)` *with* `β ∼ γ`, the setting of the map `Ψ` from
the group of `(D, J)`, the diagram `(Σ, α, β)`, to that of `(D', J')`, the diagram `(Σ, α, γ)`: the
two diagrams have one embedded Riemann surface, one splitting and one set of lower circles; the
upper circles of `D'` are the third family `γ`, equivalent to `β`; the triple is admissible for the
`Spin^c` structure on its four-manifold that restricts to `s` on the pairs with `α` and to the
torsion one on `(β, γ)`; and `J` and, carried to `D`, `J'` are nearly symmetric for common triangle
data, as choices of `(j, J_s)` for the two groups.
The map itself is given by `UpperTriangleStep.IsMap`.

See more: jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.84
Convention: the hypothesis of the lemma, with the two groups of its map; the map is `UpperTriangleStep.IsMap`; F₂, no orientations; both diagrams are records, identified by inclusions; paths `(j, J_s)` as groups and triangles need (others are continued first); isotopies too get triangle maps, equal to continuation maps where both exist (JTZ p.100); an isotopy with inadmissible triple is a chain of steps; weak admissibility is meant as in OS Def 4.10 (JTZ p.97), that is for `s`. -/
structure UpperTriangleStep (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (D : AnalyticDiagram X.orientation)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (D' : AnalyticDiagram X.orientation)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x)
    extends TripleData D where
  /-- The identification of the surfaces. -/
  surfaceEquiv : D.Surface ≃ₜ D'.Surface
  /-- It is holomorphic in both directions. -/
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) surfaceEquiv ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) surfaceEquiv.symm
  /-- The splitting is the same. -/
  bodies_eq : D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody
  /-- The surface and the basepoint are the same in the manifold. -/
  inclusion_eq : D'.inclusion ∘ surfaceEquiv = D.inclusion ∧
    surfaceEquiv D.basepoint = D'.basepoint
  /-- The lower circles are the same. -/
  lower_eq : (Set.range fun i => Set.range (surfaceEquiv ∘ D.lower i)) =
    Set.range (Set.range ∘ D'.lower)
  /-- The upper circles of the second diagram are those of the third family. -/
  upper_eq : (Set.range fun i => Set.range (surfaceEquiv ∘ third i)) =
    Set.range (Set.range ∘ D'.upper)
  /-- The third family is equivalent to the upper circles. -/
  isEquivalent : AreEquivalentFamilies D.basepoint D.upper third
  /-- The triple is admissible for a `Spin^c` structure on its four-manifold that restricts to `s`
  on the pairs with the lower circles and to the torsion one on the other pair; weak admissibility
  is relative to this structure, as it is for the two diagrams. -/
  isAdmissible : ∃ K : CharacteristicVector D.lower D.upper third D.basepoint,
    HasRestriction K D.lower D.upper s ∧ HasRestriction K D.lower third s ∧
      IsTorsionOn K D.upper third ∧ IsTriangleAdmissibleFor K f (relative := true)
  /-- The path on the surface of the first diagram that the output corner carries. -/
  output : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x
  /-- It is the path of the second diagram. -/
  intertwines : IntertwinesPaths surfaceEquiv output J'
  /-- Both paths are nearly symmetric for the triangle data. -/
  isNearlySymmetric :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk nearDiagonal metric J ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk nearDiagonal metric output

/-- An *admissible triple diagram* `(Σ, α', α, β)` *with* `α' ∼ α`, the setting of the map `Ψ`
from the group of `(D, J)`, the diagram `(Σ, α, β)`, to that of `(D', J')`, the diagram
`(Σ, α', β)`: as for the upper circles, with the parts of the two kinds of circles exchanged.  The
map itself is given by `LowerTriangleStep.IsMap`.

See more: jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.84
Convention: as for the upper circles: F₂, no orientations; both diagrams are records, identified by inclusions; paths `(j, J_s)` as groups and triangles need (others are continued first); isotopies too get triangle maps (JTZ p.100); an isotopy with inadmissible triple is a chain of steps; weak admissibility is meant as in OS Def 4.10 (JTZ p.97), that is for `s`. -/
structure LowerTriangleStep (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (D : AnalyticDiagram X.orientation)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (D' : AnalyticDiagram X.orientation)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x)
    extends TripleData D where
  /-- The identification of the surfaces. -/
  surfaceEquiv : D.Surface ≃ₜ D'.Surface
  /-- It is holomorphic in both directions. -/
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) surfaceEquiv ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) surfaceEquiv.symm
  /-- The splitting is the same. -/
  bodies_eq : D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody
  /-- The surface and the basepoint are the same in the manifold. -/
  inclusion_eq : D'.inclusion ∘ surfaceEquiv = D.inclusion ∧
    surfaceEquiv D.basepoint = D'.basepoint
  /-- The lower circles of the second diagram are those of the third family. -/
  lower_eq : (Set.range fun i => Set.range (surfaceEquiv ∘ third i)) =
    Set.range (Set.range ∘ D'.lower)
  /-- The upper circles are the same. -/
  upper_eq : (Set.range fun i => Set.range (surfaceEquiv ∘ D.upper i)) =
    Set.range (Set.range ∘ D'.upper)
  /-- The third family is equivalent to the lower circles. -/
  isEquivalent : AreEquivalentFamilies D.basepoint D.lower third
  /-- The triple is admissible for a `Spin^c` structure on its four-manifold that restricts to `s`
  on the pairs with the upper circles and to the torsion one on the other pair; weak admissibility
  is relative to this structure, as it is for the two diagrams. -/
  isAdmissible : ∃ K : CharacteristicVector D.upper D.lower third D.basepoint,
    HasRestriction K D.lower D.upper s ∧ HasRestriction K third D.upper s ∧
      IsTorsionOn K D.lower third ∧ IsTriangleAdmissibleFor K f (relative := true)
  /-- The path on the surface of the first diagram that the output corner carries. -/
  output : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x
  /-- It is the path of the second diagram. -/
  intertwines : IntertwinesPaths surfaceEquiv output J'
  /-- Both paths are nearly symmetric for the triangle data. -/
  isNearlySymmetric :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk nearDiagonal metric J ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk nearDiagonal metric output

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
  {D' : AnalyticDiagram X.orientation}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}

/-- The coefficients of `[x, i] ↦ f([x, i] ⊗ θ)`: from `x` to the generator `y` of `D'` at level
difference `n`, the sum over the terms `[p, k]` of `θ` and the points `v` that correspond to `y` of
the number of triangles connecting `x`, `p`, `v` with multiplicity `n + k`. -/
noncomputable def UpperTriangleStep.coefficient (σ : UpperTriangleStep f s D J D' J')
    (K : ℂ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (θ : ↥(torus (Set.range ∘ D.upper) ∩ torus (Set.range ∘ σ.third)) × ↥(Set.Iic (0 : ℤ)) →₀
      ZMod 2)
    (x : D.spinGenerators s) (y : D'.spinGenerators s) (n : ℤ) : ZMod 2 :=
  open Classical in
  ∑ᶠ v : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ σ.third)),
    if Carries σ.surfaceEquiv v.1 y.1.1 then
      θ.sum fun q e => e * triangleLevelCount (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        (Set.range ∘ σ.third) D.basepoint K x.1.1 q.1.1 v.1 (n + (q.2 : ℤ))
    else 0

/-- The coefficients of `[y, i] ↦ f(θ ⊗ [y, i])` for a change of the lower circles. -/
noncomputable def LowerTriangleStep.coefficient (σ : LowerTriangleStep f s D J D' J')
    (K : ℂ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x)
    (θ : ↥(torus (Set.range ∘ σ.third) ∩ torus (Set.range ∘ D.lower)) × ↥(Set.Iic (0 : ℤ)) →₀
      ZMod 2)
    (x : D.spinGenerators s) (y : D'.spinGenerators s) (n : ℤ) : ZMod 2 :=
  open Classical in
  ∑ᶠ v : ↥(torus (Set.range ∘ σ.third) ∩ torus (Set.range ∘ D.upper)),
    if Carries σ.surfaceEquiv v.1 y.1.1 then
      θ.sum fun q e => e * triangleLevelCount (Set.range ∘ σ.third) (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint K q.1.1 x.1.1 v.1 (n + (q.2 : ℤ))
    else 0

/-- The *triangle map* `Ψ` of the triple of a change of the upper circles: for a generic path on the
pair `(β, γ)` a cycle represents the top generator, and for every such cycle and a generic family of
structures over the triangle `m` is induced by the count of triangles with that cycle in the corner
of `(β, γ)`.

See more: jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.84
Convention: generic families are taken with each corner size `T ≥ 1`; that they and the top generator exist is asked, the former as part of the meaning of generic, so that the condition is not empty; sums are finite, as the step is admissible, else 0. -/
def UpperTriangleStep.IsMap (σ : UpperTriangleStep f s D J D' J')
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)) : Prop :=
  HeegaardFloer.HoldsForGenericPath (a := Set.range ∘ D.upper) (b := Set.range ∘ σ.third)
    (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) fun J₂ =>
      (∃ θ, IsTopGenerator (Set.range ∘ D.upper) (Set.range ∘ σ.third) D.basepoint J₂ θ) ∧
      ∀ θ, IsTopGenerator (Set.range ∘ D.upper) (Set.range ∘ σ.third) D.basepoint J₂ θ →
        HoldsForGenericTriangleFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper)
          (Set.range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric J J₂ σ.output fun K =>
            InducesOnHomology (Finsupp.linearCombination (ZMod 2)
              fun p : D.spinGenerators s × f.levels => ∑ᶠ q : D'.spinGenerators s × f.levels,
                Finsupp.single q (σ.coefficient K θ p.1 q.1 ((p.2 : ℤ) - q.2))) m

/-- The *triangle map* `Ψ` of the triple of a change of the lower circles, with the top generator of
`(α', α)` in its corner.

See more: jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.84
Convention: the top generator is that of `(α', α)`, which fits the groups; else as for the upper circles: generic families with each corner size `T ≥ 1`; that they and the top generator exist is asked, the former as part of the meaning of generic, so that the condition is not empty; sums are finite, else 0. -/
def LowerTriangleStep.IsMap (σ : LowerTriangleStep f s D J D' J')
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)) : Prop :=
  HeegaardFloer.HoldsForGenericPath (a := Set.range ∘ σ.third) (b := Set.range ∘ D.lower)
    (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.2) fun J₂ =>
      (∃ θ, IsTopGenerator (Set.range ∘ σ.third) (Set.range ∘ D.lower) D.basepoint J₂ θ) ∧
      ∀ θ, IsTopGenerator (Set.range ∘ σ.third) (Set.range ∘ D.lower) D.basepoint J₂ θ →
        HoldsForGenericTriangleFamily (Set.range ∘ σ.third) (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) σ.marked σ.nearDiagonal σ.metric J₂ J σ.output fun K =>
            InducesOnHomology (Finsupp.linearCombination (ZMod 2)
              fun p : D.spinGenerators s × f.levels => ∑ᶠ q : D'.spinGenerators s × f.levels,
                Finsupp.single q (σ.coefficient K θ p.1 q.1 ((p.2 : ℤ) - q.2))) m

end FloerAnalysis
