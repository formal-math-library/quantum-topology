/-
Families of holomorphic maps of a surface with boundary, with parameters.
-/
import Canon.Lemmas.BareCurves.CurveCharts
import Canon.Lemmas.BareCurves.Linear.LinearisedEquation

/-!
# Families of holomorphic maps

A surface with boundary is mapped to a manifold `X`, with its boundary on a submanifold.  The
complex structure of the surface and the almost complex structures of `X`, which may differ on the
sheets of the map, depend on parameters.  The solutions near a given one form a smooth family if the
linearised equation is onto.

## Main definitions

* `BareCurves.IsFlatSet`: submanifolds of `X`, with their tangent vectors.
* `BareCurves.IsSurfaceFamily`: families of complex structures of the surface.
* `BareCurves.IsMapSolution`: holomorphic maps.
* `BareCurves.mapVariation`: the linearised equation.
* `BareCurves.IsSolutionFamily`: smooth families of all solutions near a given one.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The subset `L` of `X`, with the tangent vectors `T`, is flat in charts. -/
def IsFlatSet (L : Set X) (T : X → Set E) : Prop :=
  ∀ x ∈ L, ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, x ∈ c.source ∧ ∃ V : Submodule ℝ E,
    ∀ᶠ y in 𝓝 x, (y ∈ L ↔ c y - c x ∈ V) ∧
      (y ∈ L → ∀ e : E, e ∈ T y ↔ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c y e ∈ V)

variable [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The complex structures `j q` of the surface depend smoothly on the parameter `q` near zero, and
for `q = 0` the structure is the given one. -/
structure IsSurfaceFamily [IsManifold (𝓡∂ 2) ∞ S]
    (j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop where
  apply_zero : ∀ p, j 0 p = turn
  exists_nhds : ∃ O ∈ 𝓝 (0 : Q), (∀ q ∈ O, ∀ p v, j q p (j q p v) = -v) ∧
    ContMDiffOn (𝓘(ℝ, Q).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
      (fun x : Q × TangentBundle (𝓡∂ 2) S => (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S))
      (O ×ˢ univ)

/-- The smooth map `w` has its boundary in `L` and is holomorphic for the complex structure `j` of
the surface and the structures `J p` of `X`. -/
structure IsMapSolution (L : Set X) (J : S → EndoField E X)
    (j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (w : S → X) : Prop where
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w
  mapsTo : MapsTo w ((𝓡∂ 2).boundary S) L
  isHolomorphic : ∀ p v,
    curveDeriv (E := E) w p (j p v) = structureAt (J p) (w p) (curveDeriv w p v)

/-- The smooth fields along `w` that are in `T` at the boundary. -/
def borderedFields (T : X → Set E) (w : S → X) : Set (S → E) :=
  {ξ | IsSmoothAlong w ξ ∧ ∀ p ∈ (𝓡∂ 2).boundary S, ξ p ∈ T (w p)}

/-- The derivative of `dw v + J (dw (j v))` when the parameter `q` moves with the velocity `c` and
the map `w` along the field `ξ`. -/
def mapVariation (J' : Q → S → EndoField E X)
    (j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (q : Q) (w : S → X)
    (c : Q) (ξ : S → E) (p : S) (v : EuclideanSpace ℝ (Fin 2)) : E :=
  variation (J' q p) w ξ p v (j q p v) +
    fderiv ℝ (fun q => structureAt (J' q p) (w p) (curveDeriv w p (j q p v))) q c

variable {P Y V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linearised equation of the map `w` is onto, also without changes of the parameters `P`. -/
def IsOntoAt [IsManifold (𝓡∂ 2) ∞ S] (T : X → Set E) (J' : P × Y → S → EndoField E X)
    (j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (q : P × Y)
    (w : S → X) : Prop :=
  ∀ f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) S =>
      (⟨w b.1, f b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
    (∀ p v, f p (j q p v) = -structureAt (J' q p) (w p) (f p v)) →
      ∃ c, ∃ ξ ∈ borderedFields T w, ∀ p v, mapVariation J' j q w (0, c) ξ p v = f p v

/-- **A smooth family of solutions** near the map `u`: for `x` in the ball, `w x` is a solution for
the parameter `(x.1, y x)`. -/
structure IsSolutionFamily [IsManifold (𝓡∂ 2) ∞ S] (L : Set X) (T : X → Set E)
    (J' : P × Y → S → EndoField E X)
    (j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (u : S → X) (r : ℝ)
    (y : P × V → Y) (w : P × V → S → X) : Prop where
  pos : 0 < r
  apply_zero : y 0 = 0 ∧ w 0 = u
  contDiffOn : ContDiffOn ℝ ∞ y (ball 0 r)
  contMDiffOn : ContMDiffOn (𝓘(ℝ, P × V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
    (fun x : (P × V) × S => w x.1 x.2) (ball 0 r ×ˢ univ)
  isMapSolution : ∀ x ∈ ball (0 : P × V) r, IsMapSolution L (J' (x.1, y x)) (j (x.1, y x)) (w x)
  isOntoAt : ∀ x ∈ ball (0 : P × V) r, IsOntoAt T J' j (x.1, y x) (w x)
  /-- The derivatives of the family solve the linearised equation. -/
  isTangent : ∀ x ∈ ball (0 : P × V) r, ∀ b : P × V,
    let ξ : S → E := fun p => mfderiv 𝓘(ℝ, P × V) 𝓘(ℝ, E) (fun x => w x p) x b
    ξ ∈ borderedFields T (w x) ∧
      ∀ p v, mapVariation J' j (x.1, y x) (w x) (b.1, fderiv ℝ y x b) ξ p v = 0
  /-- All solutions of the linearised equation are such derivatives. -/
  existsUnique_tangent : ∀ x ∈ ball (0 : P × V) r, ∀ e c, ∀ ξ ∈ borderedFields T (w x),
    (∀ p v, mapVariation J' j (x.1, y x) (w x) (e, c) ξ p v = 0) →
      ∃! a : V, fderiv ℝ y x (e, a) = c ∧
        ∀ p, ξ p = mfderiv 𝓘(ℝ, P × V) 𝓘(ℝ, E) (fun x => w x p) x (e, a)
  /-- Each solution near one of the family is in the family, near that one. -/
  exists_mem : ∀ x ∈ ball (0 : P × V) r, ∀ O ∈ 𝓝 x, ∃ D ∈ 𝓝ˢ (range fun p => (p, w x p)),
    ∀ᶠ q in 𝓝 (x.1, y x), ∀ w', IsMapSolution L (J' q) (j q) w' → (∀ p, (p, w' p) ∈ D) →
      ∃ a, (q.1, a) ∈ O ∧ y (q.1, a) = q.2 ∧ w (q.1, a) = w'
  injOn : InjOn (fun x => (x.1, y x, w x)) (ball 0 r)

end BareCurves
