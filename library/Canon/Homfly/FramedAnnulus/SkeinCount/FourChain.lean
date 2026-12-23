/-
Four-chains with boundary twice a Lagrangian, and how curves meet them.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Homfly.ClosedSkein
import Canon.Homfly.FramedAnnulus.SkeinCount.AlmostComplexOrientation
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Homfly.FramedAnnulus.SkeinCount.Thickening
import Canon.Manifold.Intersection
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.OrientedBoundary

/-!
# Four-chains for skein-valued counts of curves

Let `L` be an oriented Lagrangian in a symplectic manifold `X` of real dimension six with a tame
almost complex structure `J`, and let `v` be a vector field without zeros on `L`.  Curves with
boundary on `L` are linked with `L` by means of a four-chain `C` with `∂C = 2L` that leaves `L` in
the directions `Jv` and `-Jv`.

## Main definitions

* `SkeinCount.FourChain J i o v`: the chains, for `L` the image of `i`.
* `SkeinCount.FourChain.IsTransverse`: transversality of a surface with boundary on `L`.
* `SkeinCount.FourChain.linkingNumber`: the linking number `u · C` of a curve with `L`.
* `SkeinCount.IsBoundaryLink`: the boundary of a surface as a link in `L` framed by `v`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- The vector field `Jv` along the image of `i`. -/
def turnedField (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (i : M → X) (v : ∀ m : M, TangentSpace IM m) (m : M) : E :=
  J (i m) (mfderiv IM 𝓘(ℝ, E) i m (v m))

/-- The map `f` of a four-manifold with the orientation `w` is **a four-chain with boundary `2L`**
that leaves `L` in the directions `Jv` and `-Jv`.  Here `L` is the image of the embedding `i` of a
threefold with the orientation `o` and the smooth vector field `v` without zeros.  It is a
Lagrangian for a symplectic form that tames the almost complex structure `J`.  The boundary of the
four-manifold is parametrised by `e`, by two copies of the threefold.

The map is smooth and proper.  Both copies of the threefold have the orientation `o` and are mapped
by `i`.  The chain meets `L` nowhere else.  It leaves `L` along `Jv` on the first copy and along
`-Jv` on the second: some outward vector is mapped to `-Jv`, respectively to `Jv`.

See more: ekholm-shende-skeins-branes p.12
Convention: v has no zeros, as every oriented threefold has such a field; chains are maps of four-manifolds, locally finite ones proper maps; a ray is meant to first order at L; C meets L in its boundary only, as normal spheres of L push it off elsewhere; the symplectic form is any one taming J and zero on L. -/
structure IsFourChain [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (i : M → X) (o : Manifold.Orientation IM M) (v : ∀ m : M, TangentSpace IM m)
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] (w : Manifold.Orientation (𝓡∂ 4) W) (f : W → X) (e : M ⊕ M → W) :
    Prop where
  isAlmostComplexStructure : IsAlmostComplexStructure J
  exists_isLagrangianEmbedding : ∃ σ : SymplecticForm 𝓘(ℝ, E) X,
    σ.IsTamed J ∧ σ.IsLagrangianEmbedding IM i
  contMDiff_field : ContMDiff IM IM.tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle IM M)
  field_ne_zero : ∀ m, v m ≠ 0
  contMDiff : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ f
  isProperMap : IsProperMap f
  isBoundary : (o.sum o).IsBoundary e w
  apply_edge : ∀ m, f (e m) = i (Sum.elim id id m)
  mem_range : ∀ p, f p ∈ range i → p ∈ range e
  exists_ray : ∀ m, ∃ ν, Manifold.IsOutwardPointing (𝓡∂ 4) (e m) ν ∧
    (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (e m) ν) =
      Sum.elim (-turnedField J i v) (turnedField J i v) m

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A **four-chain** `C` with boundary `2L` which near `L` consists of the rays in the directions
`Jv` and `-Jv`: an oriented four-manifold with a map to `X` as in `SkeinCount.IsFourChain`.  Here
`L` is the image of the embedding `i` of the threefold `M`, which has the orientation `o` and the
smooth vector field `v` without zeros.  This image is a Lagrangian for a symplectic form that tames
the almost complex structure `J`.

See more: ekholm-shende-skeins-branes p.12
Convention: v has no zeros, as every oriented threefold has such a field; chains are maps of four-manifolds, locally finite ones proper maps; a ray is meant to first order at L; C meets L in its boundary only, as normal spheres of L push it off elsewhere; the symplectic form is any one taming J and zero on L. -/
structure FourChain (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (i : M → X) (o : Manifold.Orientation IM M) (v : ∀ m : M, TangentSpace IM m) where
  isAlmostComplexStructure : IsAlmostComplexStructure J
  exists_isLagrangianEmbedding : ∃ σ : SymplecticForm 𝓘(ℝ, E) X,
    σ.IsTamed J ∧ σ.IsLagrangianEmbedding IM i
  contMDiff_field : ContMDiff IM IM.tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle IM M)
  field_ne_zero : ∀ m, v m ≠ 0
  /-- The domain of the chain. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 4) carrier]
  [isManifold : IsManifold (𝓡∂ 4) ∞ carrier]
  /-- The orientation of the domain. -/
  orientation : Manifold.Orientation (𝓡∂ 4) carrier
  /-- The map. -/
  toFun : carrier → X
  contMDiff : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ toFun
  isProperMap : IsProperMap toFun
  /-- The two copies of `M` in the boundary. -/
  edge : M ⊕ M → carrier
  isBoundary : (o.sum o).IsBoundary edge orientation
  apply_edge : ∀ m, toFun (edge m) = i (Sum.elim id id m)
  mem_range : ∀ p, toFun p ∈ range i → p ∈ range edge
  exists_ray : ∀ m, ∃ ν, Manifold.IsOutwardPointing (𝓡∂ 4) (edge m) ν ∧
    (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) toFun (edge m) ν) =
      Sum.elim (-turnedField J i v) (turnedField J i v) m

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

namespace FourChain

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {o : Manifold.Orientation IM M} {v : ∀ m : M, TangentSpace IM m}
  (C : FourChain J i o v)

instance : TopologicalSpace C.carrier := C.topologicalSpace

instance : T2Space C.carrier := C.t2Space

instance : ChartedSpace (EuclideanHalfSpace 4) C.carrier := C.chartedSpace

instance : IsManifold (𝓡∂ 4) ∞ C.carrier := C.isManifold

/-- The map of a four-chain satisfies `SkeinCount.IsFourChain`. -/
theorem isFourChain : IsFourChain J i o v C.orientation C.toFun C.edge :=
  { C with }

/-- The smooth map `u` of a surface with boundary on `L` is **transverse** to `L` with the chain
`C`: the tangent of its boundary is nowhere a multiple of `v`, its interior misses `L`, and its
interior is transverse to `C`.

See more: ekholm-shende-skeins-branes p.20
Convention: the third condition of the source is empty, as C meets L in its boundary only; that u is symplectic near the boundary, as a holomorphic curve is, is no part of the predicate. -/
structure IsTransverse [IsManifold (𝓡∂ 2) ∞ S] (u : S → X) : Prop where
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u
  exists_linearIndependent : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ LinearIndependent ℝ
    ![(show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv IM 𝓘(ℝ, E) i m (v m))]
  notMem_range : ∀ p ∈ (𝓡∂ 2).interior S, u p ∉ range i
  surjective_sumDeriv : ∀ p ∈ (𝓡∂ 2).interior S, ∀ w, u p = C.toFun w →
    Function.Surjective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u C.toFun p w)

/-- The **linking number** `u ⋆ L` of the curve `u` with `L`: the number `u · C` of intersections of
`u` with the chain `C`, counted with signs.  The curve has its complex orientation and `X` the
orientation of its almost complex structure.

In the source this number is `u_{Jν} · C + ∂u ⋆ γ`, for a small shift `u_{Jν}` of the curve near its
boundary and for the curve `γ` in which `C` crosses `L`.  Here `C` does not cross `L`.  The boundary
points of `u`, which lie on `C`, count `0`, as the tangent vectors of `u` and `C` at them span five
dimensions.

See more: ekholm-shende-skeins-branes p.12
See more: ekholm-shende-skeins-branes p.20
Convention: γ is empty, as near L the chain C is just the rays ±Jv (p. 12), so ∂u ⋆ γ = 0. No shift along Jν is made: for a transverse u, holomorphic at the boundary, boundary points count 0, and the shifted curve meets C only near the interior points where u does. Other maps get the same sum by default. -/
def linkingNumber [BorderedRiemannSurface S]
    (hJ : IsAlmostComplexStructure J) (u : S → X) : ℤ :=
  Manifold.intersectionNumber (BorderedRiemannSurface.orientation S) C.orientation
    (almostComplexOrientation hJ) u C.toFun

end FourChain

/-- The framed link `D` in `R × ℝ` is **the boundary of the surface `u` framed by `v`**: its curves
run once along the boundary circles of `S`, with the surface on the left, and its framing is the
vector field `v`.  Here `L` is the image under `i` of the thickened surface `R × ℝ`, so that `D` has
a class in the skein of `L`.

See more: ekholm-shende-skeins-branes p.14
Convention: L is one component L_j, parametrised by a thickened surface such as a solid torus, and its links are framed there; D is the framed link ∂u_j itself, not its class in the skein. -/
def IsBoundaryLink [BorderedRiemannSurface S] {R : Set ℂ} (i : thickening R → X)
    (v : ∀ m : thickening R, TangentSpace (𝓡 3) m) (u : S → X) (D : Homfly.ClosedLink R) : Prop :=
  ∃ γ : Fin D.1.2.1 → ℝ → S,
    (∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) ∧ Function.Periodic (γ j) 1) ∧
    (∀ j t, γ j t ∈ (𝓡∂ 2).boundary S ∧ 0 < BorderedRiemannSurface.boundarySpeed (γ j) univ t) ∧
    (∀ p ∈ (𝓡∂ 2).boundary S, ∃! q : Fin D.1.2.1 × ℝ, q.2 ∈ Ico 0 1 ∧ γ q.1 q.2 = p) ∧
    ∀ j t, ∃ m : thickening R, i m = u (γ j t) ∧ (D.1.2.2.2 j).1 t = m ∧ (D.1.2.2.2 j).2 t = v m

end SkeinCount
