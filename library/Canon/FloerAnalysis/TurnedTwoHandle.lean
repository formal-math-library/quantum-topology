/-
Heegaard triples of two-handle cobordisms turned around, and their triangle maps.
-/
import Canon.FloerAnalysis.BasedCobordism
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.HeegaardFloer.TwoHandleTriple

/-!
# The map of a two-handle cobordism turned around

A two-handle cobordism `W` from `(Y, w)` to `(Y₀, w₀)` along a framed knot, read backwards, is one
from `-Y₀` to `-Y`.  A Heegaard triple subordinate to the knot has a common Heegaard surface in
the exterior: its circles `(α, γ)` give `-Y₀` and `(α, β)` give `-Y`.  The map of the cobordism in
hat Floer homology is the count of holomorphic triangles with the top generator of `(γ, β)`.

## Main definitions

* `FloerAnalysis.TurnedTwoHandleTriple h D₀ J₀ D J`: such a triple with data for triangles.
* `FloerAnalysis.TurnedTwoHandleTriple.IsMap`: its map over the field with two elements.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The based manifold with the opposite orientation. -/
abbrev TurnedTwoHandleTriple.reversed (X : BasedThreeManifold) : BasedThreeManifold :=
  ⟨X.carrier, -X.orientation, X.basepoint⟩

/-- The discs exhibit the knot `K` as the core dual to one of the circles `β i` in the handlebody
`H`: each `β i` bounds an embedded disc in `H`, and an annulus in `H` joins the knot to a curve on
the boundary of `H`.  The annulus meets one of the discs in a radius, at whose end the curve crosses
the circle, and it misses the other discs. -/
def TurnedTwoHandleTriple.IsDualCore {M : Type*} [TopologicalSpace M] {d : ℕ} (H : Set M)
    (β : Fin d → Circle → M) (K : Set M) : Prop :=
  ∃ (F : Fin d → Metric.closedBall (0 : ℂ) 1 → M) (A : unitInterval × Circle → M),
    (∀ i, Topology.IsEmbedding (F i) ∧ Set.range (F i) ⊆ H ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F i z = β i u) ∧
    Topology.IsEmbedding A ∧ Set.range A ⊆ H ∧ (Set.range fun u => A (0, u)) = K ∧
    (Set.range fun u => A (1, u)) ⊆ frontier H ∧
    ∃ i₀ v, (∀ i, i ≠ i₀ → Disjoint (Set.range (F i)) (Set.range A)) ∧
      Set.range (F i₀) ∩ Set.range A = (Set.range fun r => A (r, v)) ∧
      ∃ c, Manifold3.IsCrossingChart (frontier H) (Set.range (β i₀)) (Set.range fun u => A (1, u))
        (A (1, v)) c

/-- For the maps `out`, `top` of the two ends into the cobordism: `e` identifies the surfaces
holomorphically in both directions, compatibly with their inclusions, the lower bodies `H₀`, `H`,
the basepoints `z₀`, `z`, and carries the circles `a₀` onto `a` and `b₀` onto `b`. -/
def TurnedTwoHandleTriple.IsCommonSurface {S₀ S M₀ M N : Type*} [TopologicalSpace S₀]
    [ChartedSpace ℂ S₀] [TopologicalSpace S] [ChartedSpace ℂ S] (out : M₀ → N) (top : M → N)
    (ι₀ : S₀ → M₀) (ι : S → M) (H₀ : Set M₀) (H : Set M) (z₀ : S₀) (z : S) {d₀ d : ℕ}
    (a₀ : Fin d₀ → Circle → S₀) (a : Fin d → Circle → S) (b₀ : Fin d₀ → Circle → S₀)
    (b : Fin d → Circle → S) (e : S₀ ≃ₜ S) : Prop :=
  (Set.range fun i => Set.range (e ∘ a₀ i)) = Set.range (Set.range ∘ a) ∧
  (Set.range fun i => Set.range (e ∘ b₀ i)) = Set.range (Set.range ∘ b) ∧
  (∀ p, out (ι₀ p) = top (ι (e p))) ∧ e z₀ = z ∧ out '' H₀ = top '' H ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm

/-- The three families `a₀`, `b₀`, `third` on the surface `S₀` form an admissible triple of
surgery on one component, which is subordinate to the knot `K` with closed `tube`: the surface is
common, `third` going to the circles `b` in the handlebody `U`; the tube is in `U` off the lower
body, and the knot is the core dual to one circle of `third`. -/
def TurnedTwoHandleTriple.IsSubordinate {S₀ S M₀ M N : Type*} [TopologicalSpace S₀]
    [ChartedSpace ℂ S₀] [RiemannSurface S₀] [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace M] (out : M₀ → N) (top : M → N) (ι₀ : S₀ → M₀) (ι : S → M) (H₀ : Set M₀)
    (H U tube K : Set M) (z₀ : S₀) (z : S) {d₀ d : ℕ} (a₀ : Fin d₀ → Circle → S₀)
    (a : Fin d → Circle → S) (b₀ third : Fin d₀ → Circle → S₀) (b : Fin d → Circle → S)
    (e : S₀ ≃ₜ S) : Prop :=
  IsCommonSurface out top ι₀ ι H₀ H z₀ z a₀ a third b e ∧
    tube ⊆ U \ H ∧ IsDualCore U (fun i => ι ∘ e ∘ third i) K ∧
    IsTwoHandleTriple a₀ third b₀ z₀ 1 ∧
    ∀ P, IsTriplyPeriodicDomain a₀ b₀ third z₀ P →
      (∀ p ∈ (Manifold3.circleSet a₀ ∪ Manifold3.circleSet b₀ ∪ Manifold3.circleSet third)ᶜ,
        0 ≤ P p) →
      ∀ p ∈ (Manifold3.circleSet a₀ ∪ Manifold3.circleSet b₀ ∪ Manifold3.circleSet third)ᶜ,
        P p = 0

variable {X X₀ : BasedThreeManifold}

/-- A *Heegaard triple*, together with almost complex structures, *subordinate to a two-handle
cobordism* `W` along the knot framed by `T` (`h`), *turned around*; the diagrams and paths that it
restricts to are `D₀`, `J₀` for `-Y₀` and `D`, `J` for `-Y`.  These two share the surface, placed in
the exterior by the cylinder `c`, the lower body and the one basepoint.  The tube is in the upper
body of `D`, with the knot the core dual to one upper circle, and the upper circles of `D₀` and of
`D` are a triple of one component.  The triple is admissible.  These are the triples subordinate to
a bouquet of the framed knot, in the sense of Ozsváth and Szabó:
`FurtherProofs.ContactClass.DualCore.exists_turnedTwoHandleTriple_iff_bouquet`.

See more: hendricks-manolescu-involutive-heegaard-floer p.25 ; ozsvath-szabo-branched-double-covers p.21 ; hendricks-manolescu-involutive-heegaard-floer p.41
Convention: one basepoint, as cobordism maps need (a second serves relative `Spin^c` structures); `-Y₀` comes first, so the framing circles are the upper circles of `D₀`, the meridians those of `D`; weakly admissible for all `Spin^c` structures; in place of a bouquet, discs and an annulus show that the knot is the dual core. -/
structure TurnedTwoHandleTriple {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
    {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier}
    (h : W.IsTwoHandle T c) (D₀ : AnalyticDiagram (-X₀.orientation)) (J₀ : D₀.StructurePath)
    (D : AnalyticDiagram (-X.orientation)) (J : D.StructurePath)
    extends TripleData (X := TurnedTwoHandleTriple.reversed X₀) D₀ where
  /-- The identification of the surfaces, for which the triple is subordinate to the knot. -/
  surfaceEquiv : {e : D₀.Surface ≃ₜ D.Surface //
    TurnedTwoHandleTriple.IsSubordinate W.bordism.outEnd (fun x => c (x, 1)) D₀.inclusion
      D.inclusion D₀.lowerBody D.lowerBody D.upperBody T.closedTube (Set.range (K 0))
      D₀.basepoint D.basepoint D₀.lower D.lower D₀.upper third D.upper e}
  /-- The path on the surface of `D₀` that the output corner carries. -/
  output : D₀.StructurePath
  /-- It is the path of `D`. -/
  intertwines : IntertwinesPaths surfaceEquiv.1 output J
  /-- Both paths are nearly symmetric for the triangle data. -/
  isNearlySymmetric :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk nearDiagonal metric J₀ ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk nearDiagonal metric output

variable {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀} {T : Knot.Tube K}
  {c : X.carrier × unitInterval → W.bordism.carrier}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- For counts by a corner and a multiplicity: the sum over the terms `[p, k]` of `θ` of the
count at `p` in multiplicity `n + k`. -/
def TurnedTwoHandleTriple.cornerSum {P : Type*} (count : P → ℤ → ZMod 2)
    (θ : P × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) (n : ℤ) : ZMod 2 :=
  θ.sum fun q e => e * count q.1 (n + (q.2 : ℤ))

/-- The coefficients of `[x, i] ↦ f([x, i] ⊗ θ; s)`: the sum over the terms `[p, k]` of `θ` and the
points `v` carried to `y` of the number of triangles connecting `x`, `p`, `v` with multiplicity
`n + k`, in the structure `s` if one is given. -/
def TurnedTwoHandleTriple.coefficient {h : W.IsTwoHandle T c}
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (L : ℂ → ∀ x : D₀.SymProduct, TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x)
    (θ : ↥(torus (Set.range ∘ D₀.upper) ∩ torus (Set.range ∘ σ.third)) × ↥(Set.Iic (0 : ℤ)) →₀
      ZMod 2)
    (G₀ : Set D₀.Generator) (G : Set D.Generator) (x : G₀) (y : G) (n : ℤ)
    (s : Option (TriangleSpinClass (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper)
      (Set.range ∘ σ.third)) := none) : ZMod 2 :=
  open Classical in
  ∑ᶠ v : ↥(torus (Set.range ∘ D₀.lower) ∩ torus (Set.range ∘ σ.third)),
    if Carries σ.surfaceEquiv.1 v.1 y.1.1 then
      cornerSum (fun p k => triangleLevelCount (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper)
        (Set.range ∘ σ.third) D₀.basepoint L x.1.1 p.1 v.1 k s) θ n
    else 0

/-- The linear map `m` is the *map induced by the two-handle cobordism turned around*,
`ĤF(-Y₀) → ĤF(-Y)`, on the generators in `G₀` and `G`, over the field with two elements: for a
generic path on the pair of upper families a cycle `Θ` represents the top generator, and for each
such cycle and a generic family of structures over the triangle `m` is induced by
`ξ ↦ f(ξ ⊗ Θ; s)`, the count of the rigid triangles in the `Spin^c` structure `s` that avoid the
basepoint and have the cycle in their middle corner.  When no `s` is given the structure is
arbitrary: this is the sum of these maps.  A triple has at most one such map
(`FurtherProofs.ContactClass.isMap_unique_turned`), and for generic paths it has one in every
`Spin^c` structure of `-Y₀` (`FurtherProofs.ContactClass.holdsForGenericPath_exists_isMap`).  For
the zero-framed unknot it is `ĤF(S² × S¹) → ĤF(S³)` with a kernel and onto
(`FloerAnalysis.TurnedTwoHandleSanity.isMap_unknotTriple`).

See more: ozsvath-szabo-branched-double-covers p.22 ; ozsvath-szabo-branched-double-covers p.21 ; ozsvath-szabo-genus-bounds p.16
Convention: coefficients F₂, so no orientations enter; by default all classes of triangles are counted, which is the sum over the `Spin^c` structures of the cobordism restricting to those of `G₀` and `G`; that a top cycle exists is asked; generic includes existence; sums are finite, as the triple is admissible. -/
def TurnedTwoHandleTriple.IsMap {h : W.IsTwoHandle T c}
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (G₀ : Set D₀.Generator) (G : Set D.Generator)
    (m : D₀.homology J₀ Flavour.hat G₀ →ₗ[(ZMod 2)[X]] D.homology J Flavour.hat G)
    (s : Option (TriangleSpinClass (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper)
      (Set.range ∘ σ.third)) := none) : Prop :=
  HeegaardFloer.HoldsForGenericPath (a := Set.range ∘ D₀.upper) (b := Set.range ∘ σ.third)
    (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) fun J₂ =>
      (∃ θ, IsTopGenerator (Set.range ∘ D₀.upper) (Set.range ∘ σ.third) D₀.basepoint J₂ θ) ∧
      ∀ θ, IsTopGenerator (Set.range ∘ D₀.upper) (Set.range ∘ σ.third) D₀.basepoint J₂ θ →
        HoldsForGenericTriangleFamily (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper)
          (Set.range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric J₀ J₂ σ.output fun L =>
            InducesOnHomology (Finsupp.linearCombination (ZMod 2)
              fun p : G₀ × Flavour.hat.levels => ∑ᶠ q : G × Flavour.hat.levels,
                Finsupp.single q (σ.coefficient L θ G₀ G p.1 q.1 ((p.2 : ℤ) - q.2) s)) m

end FloerAnalysis
