import Canon.AlgebraicTopology.InstantonFloer.Singular.BundleMap
import Canon.AlgebraicTopology.InstantonFloer.Singular.SurfaceData
import Canon.Published2.Rotation.UnitQuaternion

/-!
# Bundles marked by singular bundle data

Adding instantons and monopoles to singular bundle data `P` on a 4-manifold with a surface gives
other singular bundle data `P'`, identified with `P` away from a finite set.

## Main definitions

* `ComplementaryLemmas.IsMarking P P' x g`: the map `g` identifies `P'` with `P` off the finite set `x`.
* `InstantonFloer.MarkedBundle P`: the pairs `(P', g')` up to isomorphism.
-/

open Set MulOpposite Bundle Manifold
open scoped ContDiff Quaternion

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {F : Type} [TopologicalSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 4) x)] {o : TangentOrientation (𝓡 4) X 4}
  {i : C^∞⟮𝓡 2, F; 𝓡 4, X⟯}
  {t : quotientNormalBundle.Space (𝓡 4) i (quotientNormalBundle (𝓡 2) (𝓡 4) i).1 → X}
  {ht : InstantonFloer.IsNormalTube i t}

attribute [local instance] InstantonFloer.SurfaceBundleData.topE

namespace ComplementaryLemmas

open InstantonFloer

/-- The reduction to `O(2)` of singular bundle data `P` along the surface: the frames of `P_Δ` at
the points of `Σ_Δ` whose first axis is normal to the plane of `Q̃`. -/
def adaptedFrames (P : SurfaceBundleData o ht) : Set P.bundle.E :=
  {r | ∃ (x : F) (e : P.cover ⁻¹' {x})
    (hr : P.bundle.proj r = NonHausdorffDouble.ofSection (fun _ => e.1)
      (t (quotientNormalBundle.mk (𝓡 4) i _ x (0 : normalSpace (𝓡 2) (𝓡 4) i x).1))),
    ∀ w, P.embed e 0 (by simp) r hr w 0 = 0}

/-- The map `g` is an isomorphism of singular bundle data from `P'` to `P`, defined off the finite
set `x` of points. -/
def IsMarking (P P' : SurfaceBundleData o ht) (x : Set X) (g : P'.bundle.E → P.bundle.E) : Prop :=
  x.Finite ∧ IsBundleDataMap P'.bundle (adaptedFrames P') P.bundle (adaptedFrames P) xᶜ id g

/-- The map `h` is an isomorphism from `(P', g')` to `(P'', g'')`, where `g'` and `g''` are maps to
`P` over the set `U`: it is an isomorphism from `P'` to `P''`, and over `U` the maps `g'' ∘ h` and
`g'` differ by a gauge transformation of determinant `1`, that is one which lifts to a continuous
map `γ` to the unit quaternions `SU(2)`. -/
def IsMarkingIso {P P' P'' : SurfaceBundleData o ht} (U : Set X) (g' : P'.bundle.E → P.bundle.E)
    (g'' : P''.bundle.E → P.bundle.E) (h : P'.bundle.E → P''.bundle.E) : Prop :=
  IsBundleDataMap P'.bundle (adaptedFrames P') P''.bundle (adaptedFrames P'') univ id h ∧
    ∃ γ : P'.bundle.E → Metric.sphere (0 : ℍ[ℝ]) 1,
      ContinuousOn γ {q | (P'.bundle.proj q).proj ∈ U} ∧ ∀ q, (P'.bundle.proj q).proj ∈ U →
        g'' (h q) = op (Published2.Rotation.ofUnitQuaternion (γ q)) • g' q

end ComplementaryLemmas

namespace InstantonFloer

/-- A `P`-marked bundle, for singular bundle data `P` on a 4-manifold with a surface: singular
bundle data `P'` with an isomorphism to `P` away from finitely many points, up to isomorphism.

See more: standard textbooks
Convention: the finite set is one of points of `X`, so that over a point of the surface it leaves out both points of the double cover; reductions to `O(2)` are compared along the surface; the surface and its tubular neighbourhood are fixed; bundles are topological. -/
def MarkedBundle (P : SurfaceBundleData o ht) : Type 1 :=
  Quot fun b b' : {b : (P' : SurfaceBundleData o ht) × Set X × (P'.bundle.E → P.bundle.E) //
      ComplementaryLemmas.IsMarking P b.1 b.2.1 b.2.2} =>
    ∃ h, ComplementaryLemmas.IsMarkingIso (b.1.2.1 ∪ b'.1.2.1)ᶜ b.1.2.2 b'.1.2.2 h

end InstantonFloer
