/-
Admissible branes on a given Lagrangian.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Mathlib.Data.Finsupp.Weight

/-!
# Admissible branes on a given Lagrangian

Curves with boundary on a Lagrangian `L` are linked with `L` by means of an admissible brane: a
vector field and a metric on `L`, a four-chain with boundary `2L` and a two-chain in `L`.  In a
skein-valued count the Lagrangian, its orientation and the vector field are given, as they determine
the skein in which curves are counted and the framings of their boundaries.

## Main definitions

* `SkeinCount.AdmissibleBrane J i o ξ`: the admissible branes, for `L` the image of `i`.
* `SkeinCount.AdmissibleBrane.IsTransverse`: transversality of a surface with boundary on `L`.
* `SkeinCount.AdmissibleBrane.linkingNumber`: the linking number of a curve with `L`.
-/

open SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- A smooth map of a compact Riemann surface with boundary as a nodal map, without nodes. -/
def nodalMap (u : S → X) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) : NodalMap E X where
  carrier := S
  orientation := BorderedRiemannSurface.orientation S
  orientation_eq _ := rfl
  toFun := u
  contMDiff_toFun := hu
  nodes := ∅
  isNodeSet := isNodeSet_empty u

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- An **admissible brane** on the Lagrangian `L`: a brane `(L, ξ, g, C)` with a two-chain `σ` whose
boundary is the curve `γ` in which the four-chain `C` comes back to `L`.  Here `L` is the image of
`i`, and its orientation `o` and the vector field `ξ` are given.  At `L` the four-chain looks like
the lines through `ξ` multiplied by `±J`.

* `form` is the symplectic form of `X`, which tames the almost complex structure `J`.
* `brane` consists of `L`, `ξ`, the metric `g` and the four-chain `C` with boundary `2L`.
* `film` is the two-chain `σ`.

See more: ekholm-shende-skeins-branes p.20
See more: ekholm-shende-skeins-branes p.19
See more: ekholm-shende-skeins-branes p.12
Convention: the symplectic form is chosen with the brane, among those that tame `J` and vanish on `L`. The brane is a family over a point. -/
structure AdmissibleBrane (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (i : M → X) (o : Manifold.Orientation IM M) (ξ : ∀ m : M, TangentSpace IM m) where
  /-- The symplectic form. -/
  form : SymplecticForm 𝓘(ℝ, E) X
  isTamed : form.IsTamed J
  /-- The brane. -/
  brane : BraneFamily (fun _ : Unit => form) IM M
  map_eq : brane.map () = i
  orientation_eq : brane.orientation = o
  vectorField_eq : brane.vectorField () = ξ
  isCompatible : brane.IsCompatible () J
  /-- The two-chain. -/
  film : brane.Film

namespace AdmissibleBrane

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {o : Manifold.Orientation IM M} {ξ : ∀ m : M, TangentSpace IM m}
  (B : AdmissibleBrane J i o ξ)

/-- The map `u` of a compact Riemann surface is **transverse** to the brane: it is smooth, its
boundary lies in `L`, is symplectic there, has its tangent everywhere linearly independent of `ξ`
and misses the curve `γ`, and its interior misses `L` and is transverse to the four-chain.

See more: ekholm-shende-skeins-branes p.20 -/
def IsTransverse (u : S → X) : Prop :=
  ∃ hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u, B.brane.IsTransverse () (nodalMap u hu)

open Classical in
/-- The **linking number** `u_{Jν} · C + ∂u · σ` of the curve `u` with `L`: the sum of its linking
numbers with the components of `L`.

See more: ekholm-shende-skeins-branes p.20
See more: ekholm-shende-skeins-branes p.22
Convention: the defaults for maps that are not transverse are those of `Film.linkingNumber`; maps that are not smooth have the number zero by default. -/
def linkingNumber (_ : IsAlmostComplexStructure J) (u : S → X) : ℤ :=
  if hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u then (B.film.linkingNumber () (nodalMap u hu)).degree else 0

end AdmissibleBrane

end SkeinCount
