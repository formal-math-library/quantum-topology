/-
Families of Lagrangian branes for skein-valued curve counts.
-/
import Canon.AlgebraicTopology.RelativeHomology
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Manifold.Intersection
import Canon.Manifold.OrientedBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Lagrangian branes

A brane for a skein-valued count is a Lagrangian threefold `L` in a symplectic sixfold with an
orientation, a metric `g`, a vector field `ξ` with transverse zeros and a four-chain `C` with
boundary `2L`, which leaves `L` along the rays dual to `±ξ` and is transverse to `L` elsewhere.  It
is radial if the chain does not come back to `L`.  Branes come here in smooth families over a normed
space `P`: a point for a single brane, the real line for deformations of all these data and of the
symplectic form.

## Main definitions

* `SymplecticForm.IsPositiveOrientation`: the orientation of a symplectic manifold by its form.
* `SkeinsOnBranes.BraneFamily`: smooth families of branes.
* `SkeinsOnBranes.BraneFamily.IsCompatible`: tame structures `J` with the chain at `s` along `±Jξ`.
* `SkeinsOnBranes.RadialBraneFamily`: those whose chains meet `L` in their boundary only.
* `SkeinsOnBranes.BraneFamily.absoluteClass`: the natural map from the second homology of `X`.
* `SkeinsOnBranes.BraneFamily.boundaryClass`: the boundary of a relative class, in `BoundaryGroup`.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- The orientation `o` is **the orientation of the symplectic form** `ω`: at every point it is
that of a basis `e₀, e₁, e₂, e₃, …` of the tangent space in which `ω` has the standard matrix,
`ω(e₂ₖ, e₂ₖ₊₁) = 1` and all other pairings of `eᵢ` with `eⱼ` for `i < j` zero.  All such bases
have one orientation, as a symplectic matrix has determinant one.  It is the orientation of the top
power `ω ∧ ⋯ ∧ ω`: `SymplecticForm.isPositiveOrientation_iff_topPower`.

See more: standard textbooks
Convention: the basis is ordered pair by pair, so this is the orientation of a tamed almost complex structure by `v₁, Jv₁, v₂, Jv₂, …`. -/
def IsPositiveOrientation [IsManifold I 1 X] (σ : SymplecticForm I X)
    (o : Manifold.Orientation I X) : Prop :=
  ∀ x : X, ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
    (∀ i j : Fin (Module.finrank ℝ E), (i : ℕ) < (j : ℕ) →
      σ.toFun x ![b i, b j] = if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0) ∧
      b.orientation = o.toFun x

end SymplecticForm

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The track `⋃ L_s × {s}` in `X × P` of a moving submanifold. -/
def track (i : P → M → X) : Set (X × P) :=
  {p | p.1 ∈ range (i p.2)}

/-- The sign of a copy of `L` in the boundary `L ⊔ L` of the chain. -/
def sheetSign (m : M ⊕ M) : ℝ :=
  Sum.elim (fun _ => 1) (fun _ => -1) m

/-- The chain `c`, with boundary parametrised by `j`, starts at the Lagrangian `i` along the rays
of the covectors `±α`, in the normal bundle `≅ T*L` of `L`: the form pairs the vectors tangent to
`L` with an inward vector as a positive multiple of `α` on the first copy of `L`, and as a negative
one on the second. -/
def StartsAlongCovectors (σ : SymplecticForm 𝓘(ℝ, E) X) {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] (i : M → X) (α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ)
    (c : W → X) (j : M ⊕ M → W) : Prop :=
  ∀ (m : M ⊕ M) (ν : TangentSpace (𝓡∂ 4) (j m)), Manifold.IsOutwardPointing (𝓡∂ 4) (j m) ν →
    ∃ r : ℝ, 0 < r ∧ ∀ w : TangentSpace IM (Sum.elim id id m),
      σ.toFun (i (Sum.elim id id m)) ![mfderiv IM 𝓘(ℝ, E) i (Sum.elim id id m) w,
        -mfderiv (𝓡∂ 4) 𝓘(ℝ, E) c (j m) ν] = sheetSign m * r * α (Sum.elim id id m) w

/-- The chain `c`, with boundary parametrised by `j`, starts along the rays `±Jv` at the
Lagrangian `i`: on the first copy of `L` an inward vector goes to a positive multiple of `Jv` up
to a vector tangent to `L`, on the second copy to a negative one. -/
def StartsAlongRays {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    (i : M → X) (v : ∀ m : M, TangentSpace IM m) (c : W → X) (j : M ⊕ M → W)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ (m : M ⊕ M) (ν : TangentSpace (𝓡∂ 4) (j m)), Manifold.IsOutwardPointing (𝓡∂ 4) (j m) ν →
    ∃ (r : ℝ) (w : TangentSpace IM (Sum.elim id id m)), 0 < r ∧
      -(show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) c (j m) ν) =
        (sheetSign m * r) • (show E from J (i (Sum.elim id id m))
          (mfderiv IM 𝓘(ℝ, E) i (Sum.elim id id m) (v (Sum.elim id id m)))) +
        (show E from mfderiv IM 𝓘(ℝ, E) i (Sum.elim id id m) w)

/-- A smooth **family of Lagrangian branes** `(L_s, ξ_s, g_s, C_s)`, `s ∈ P`, in a six-manifold `X`
with symplectic forms `σ s`.  Over a point these are the Lagrangian branes `(L, ξ, g, C)` with a
singular four-chain `C`: every family over a point presents such a brane
(`SkeinsOnBranes.BraneFamily.exists_presents`, with `SkeinsOnBranes.nonempty_cotangentTube`), and
every such brane is presented by one (`SkeinsOnBranes.SingularBrane.exists_presents`). The two
chains then differ only by the boundary of a chain that lies near the rays or in `L`, and of one
that is transverse to `L` (`SkeinsOnBranes.BraneFamily.Presents.exists_eq_add_boundary`).  By
Stokes' theorem the boundary of the chain `C_s` is `2 L_s`, if both are compact:
`SkeinsOnBranes.BraneFamily.integral_extDeriv_chain`.

Convention: a family over a normed space P, one brane if P is a point, a deformation of L and of the form if P = ℝ; C is a smooth proper chain of weighted oriented manifolds, Δ_±ξ at L to first order mod TL, up to positive factors; near its boundary it meets L only there and over the zeros of ξ. 

* `map s` is a closed Lagrangian embedding of the oriented manifold `M`, with image `L_s`;
* `metric s` is the Riemannian metric `g_s` on `M`;
* `vectorField s` is the vector field `ξ_s` on `M`, with transverse zeros;
* the chain `C_s` is the image under `chainMap s` of an oriented four-manifold `Chain` with a
  locally constant integer weight.  Its boundary is two copies of `M`, each of weight one and with
  the orientation of `M`, mapped by `map s`, so that `∂C_s = 2 L_s`.  There it starts along the rays
  of the covectors `±g_s(ξ_s, ·)` in the normal bundle `≅ T*L_s`, as `Δ_{±ξ}` does; elsewhere the
  moving chain is transverse to the moving Lagrangian.

At a zero of `ξ` the ray is a point, and `Δ_{±ξ}` has the fibre of the normal bundle.  For the field
`ξ(y) = y` on `ℝ³ ⊆ ℂ³`, say, it is the smooth chain of the points `e^{iθ} y` for `0 ≤ θ ≤ π`.

The symplectic forms move smoothly too, and the chains are proper over the parameter.

Transverse means for a single brane that the field `ξ` is transverse to the zero section of `TL` and
the chain to `L`.  For a family it means that the tracks are: those of the fields and of the zero
section in `P × TM`, and `⋃ {s} × C_s` and `⋃ {s} × L_s` in `P × X`.  So in a deformation zeros of the
field may be born or cancel in pairs, and a part of the chain may pass through the Lagrangian, to
which it is tangent at some moment.

See more: ekholm-shende-skeins-branes p.12
See more: ekholm-shende-skeins-branes p.19
See more: ekholm-shende-skeins-branes p.14 -/
structure BraneFamily (σ : P → SymplecticForm 𝓘(ℝ, E) X) (IM : ModelWithCorners ℝ F HM) (M : Type)
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] where
  contDiffAt_form : ∀ s x, ContDiffAt ℝ ∞
    (fun q : P × E => Manifold.localTwoForm 𝓘(ℝ, E) X (σ q.1).toFun x q.2)
    (s, extChartAt 𝓘(ℝ, E) x x)
  /-- The orientation of `X` by its forms. -/
  ambientOrientation : Manifold.Orientation 𝓘(ℝ, E) X
  isPositive_ambientOrientation : ∀ s, (σ s).IsPositiveOrientation ambientOrientation
  /-- The Lagrangians. -/
  map : P → M → X
  contMDiff_map : ContMDiff (𝓘(ℝ, P).prod IM) 𝓘(ℝ, E) ∞ fun p : P × M => map p.1 p.2
  isClosedEmbedding_map : Topology.IsClosedEmbedding fun p : P × M => (p.1, map p.1 p.2)
  isLagrangian : ∀ s, (σ s).IsLagrangianEmbedding IM (map s)
  /-- The orientation of the Lagrangians. -/
  orientation : Manifold.Orientation IM M
  /-- The metrics `g`. -/
  metric : P → Bundle.ContMDiffRiemannianMetric IM ∞ F fun m : M => TangentSpace IM m
  contMDiff_metric : ContMDiff (𝓘(ℝ, P).prod IM) (IM.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
    fun p : P × M => Bundle.TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun m : M => TangentSpace IM m →L[ℝ] TangentSpace IM m →L[ℝ] ℝ) p.2
      ((metric p.1).inner p.2)
  /-- The vector fields `ξ`. -/
  vectorField : P → ∀ m : M, TangentSpace IM m
  contMDiff_vectorField : ContMDiff (𝓘(ℝ, P).prod IM) IM.tangent ∞ fun p : P × M =>
    (⟨p.2, vectorField p.1 p.2⟩ : TangentBundle IM M)
  transverse_vectorField : ∀ s m, vectorField s m = 0 → Function.Surjective (Manifold.sumDeriv
    (𝓘(ℝ, P).prod IM) (𝓘(ℝ, P).prod IM) (𝓘(ℝ, P).prod IM.tangent)
    (fun q : P × M => (q.1, (⟨q.2, vectorField q.1 q.2⟩ : TangentBundle IM M)))
    (fun q : P × M => (q.1, (⟨q.2, 0⟩ : TangentBundle IM M))) (s, m) (s, m))
  /-- The domain of the four-chains. -/
  Chain : Type
  [chainTopology : TopologicalSpace Chain]
  [chainT2 : T2Space Chain]
  [chainCharts : ChartedSpace (EuclideanHalfSpace 4) Chain]
  [chainManifold : IsManifold (𝓡∂ 4) ∞ Chain]
  /-- The orientation of the domain of the chains. -/
  chainOrientation : Manifold.Orientation (𝓡∂ 4) Chain
  /-- The multiplicities of the chains. -/
  chainWeight : LocallyConstant Chain ℤ
  /-- The four-chains. -/
  chainMap : P → Chain → X
  contMDiff_chainMap :
    ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞ fun p : P × Chain => chainMap p.1 p.2
  isProperMap_chainMap : IsProperMap fun p : P × Chain => (p.1, chainMap p.1 p.2)
  /-- The two copies of `M` in the boundary of the chain. -/
  boundaryParam : M ⊕ M → Chain
  /-- The orientation of the two copies. -/
  boundaryOrientation : Manifold.Orientation IM (M ⊕ M)
  preserves_inl : orientation.Preserves boundaryOrientation Sum.inl
  preserves_inr : orientation.Preserves boundaryOrientation Sum.inr
  contMDiff_boundaryParam : ContMDiff IM (𝓡∂ 4) ∞ boundaryParam
  isBoundary : boundaryOrientation.IsBoundary boundaryParam chainOrientation
  chainWeight_boundaryParam : ∀ m, chainWeight (boundaryParam m) = 1
  chainMap_boundaryParam : ∀ s m, chainMap s (boundaryParam m) = map s (Sum.elim id id m)
  startsAlongCovectors : ∀ s, StartsAlongCovectors (σ s) (map s)
    (fun m => (metric s).inner m (vectorField s m)) (chainMap s) boundaryParam
  isTransverse : ∀ s, ∀ w ∉ range boundaryParam, ∀ m, chainMap s w = map s m →
    Function.Surjective (Manifold.sumDeriv (𝓘(ℝ, P).prod (𝓡∂ 4)) (𝓘(ℝ, P).prod IM)
      (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (fun q : P × Chain => (q.1, chainMap q.1 q.2))
      (fun q : P × M => (q.1, map q.1 q.2)) (s, w) (s, m))
  eventually_vectorField_eq_zero : ∀ s b, ∀ᶠ w in 𝓝 (boundaryParam b), w ∉ range boundaryParam →
    ∀ m, chainMap s w = map s m → vectorField s m = 0

namespace BraneFamily

variable {σ : P → SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily σ IM M)

instance : TopologicalSpace B.Chain := B.chainTopology

instance : T2Space B.Chain := B.chainT2

instance : ChartedSpace (EuclideanHalfSpace 4) B.Chain := B.chainCharts

instance : IsManifold (𝓡∂ 4) ∞ B.Chain := B.chainManifold

/-- The almost complex structure `J` is **compatible with the brane at `s`**: it is tamed by the
symplectic form `σ_s`, and at `L_s` the four-chain looks like the lines through `ξ_s` multiplied by
`±J`, that is, it starts along the rays `±Jξ_s`.  Equivalently, it is tamed and turns `ξ_s` into its
dual covector, up to a positive factor (`SkeinsOnBranes.BraneFamily.isCompatible_iff`).  The chain
starts along the rays of the covectors `±g_s(ξ_s, ·)` in the normal bundle `≅ T*L_s`.

See more: ekholm-shende-skeins-branes p.12
Convention: the chain looks like the rays to first order at `L`, modulo vectors tangent to `L` and up to positive factors; `J` is tamed by the form, as every structure compatible with it is. -/
structure IsCompatible (s : P)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop where
  isTamed : (σ s).IsTamed J
  startsAlongRays :
    StartsAlongRays (B.map s) (B.vectorField s) (B.chainMap s) B.boundaryParam J

/-- The points of the Lagrangian at `s` **to which the chain does not come back**: they lie on the
chain in its boundary alone. -/
def offReturnAt (s : P) : Set X :=
  {x | x ∈ range (B.map s) ∧ ∀ w, B.chainMap s w = x → w ∈ range B.boundaryParam}

/-- The relative classes of the family: `H₂(X × P, ⋃ L_s × {s}; ℤ)`, which is `H₂(X, L_s; ℤ)`
for every `s`, by the inclusion `x ↦ (x, s)` (`FurtherNotions.SkeinCountTests.bijective_relativeClass`).
The classes at two times correspond by every motion of `X` that follows the Lagrangians
(`FurtherNotions.SkeinCountTests.map_timeSlice_motion`).

See more: ekholm-shende-skeins-branes p.14
Convention: classes at different s are compared through the track of the family, which deformation retracts to each L_s. -/
def RelativeClass : Type :=
  relativeHomology ℤ (univ : Set (X × P)) (track B.map) (subset_univ _) 2
deriving AddCommGroup

/-- The **class of the pair given by a class of `X`**: the natural map `H₂(X; ℤ) → H₂(X, L_s; ℤ)`,
read among the relative classes of the family by `x ↦ (x, s)`
(`FurtherNotions.SkeinCountTests.absoluteClass_eq_map`). Its image consists of the relative classes with
boundary zero: `SkeinsOnBranes.BraneFamily.boundaryClass_eq_zero_iff`.

See more: standard textbooks
Convention: `H₂(X; ℤ)` is the homology of the pair `(X, ∅)`. -/
def absoluteClass (s : P) :
    relativeHomology ℤ (univ : Set X) ∅ (subset_univ ∅) 2 →+ B.RelativeClass :=
  (relativeHomology.map ℤ
    (⟨fun x => (x, s), continuous_id.prodMk continuous_const⟩ : C(X, X × P))
    (subset_univ ∅) (subset_univ (track B.map)) (mapsTo_univ _ _)
    (mapsTo_empty _ _) 2).hom.toAddMonoidHom

/-- The **first homology of the Lagrangians** of the family: `H₁(⋃ L_s × {s}; ℤ)`, which is
`H₁(L_s; ℤ)` for every `s`, by the inclusion `x ↦ (x, s)`
(`FurtherNotions.SkeinCountTests.bijective_boundaryGroup`).

See more: standard textbooks
Convention: taken in the track of the family, which deformation retracts to each L_s. -/
def BoundaryGroup : ModuleCat ℤ :=
  (singularChainComplexB ℤ (track B.map)).homology 1

/-- The **boundary of a relative class**, in `H₁` of the Lagrangians: the connecting homomorphism
of the pair.  At each `s` it is that of the pair `(X, L_s)`
(`FurtherNotions.SkeinCountTests.boundaryClass_map`).  It vanishes exactly on the classes which come
from `H₂(X)`: `SkeinsOnBranes.BraneFamily.boundaryClass_eq_zero_iff`.  The boundary of the class of
a curve with boundary on `L_s` is the sum of the classes of its boundary loops:
`SkeinsOnBranes.NodalMap.HasClass.boundaryClass_eq_sum_loops`.

See more: standard textbooks
Convention: the boundary is oriented as by the connecting homomorphism of singular chains. -/
def boundaryClass : B.RelativeClass →+ B.BoundaryGroup :=
  (relativeHomology.boundary ℤ (univ : Set (X × P)) (track B.map)
    (subset_univ _) 1).hom.toAddMonoidHom

end BraneFamily

/-- A family of **radial** branes: the four-chain `C_s`, which starts at `L_s` along the rays of
the brane, meets `L_s` nowhere but in its boundary.  Transversality and the linking numbers are
those that the general branes have with the empty chain `σ`:
`SkeinsOnBranes.RadialBraneFamily.isTransverse_iff`,
`SkeinsOnBranes.RadialBraneFamily.linkingNumber_film`.  The part `C_j` of the chain belongs to the
component `L_j` of `L`, and its boundary is `2 L_j`.

See more: ekholm-shende-skeins-branes p.12
See more: ekholm-shende-skeins-branes p.22
Convention: so the curve γ in which the rest of the chain meets L is empty, and needs no chain σ with boundary γ. -/
structure RadialBraneFamily (σ : P → SymplecticForm 𝓘(ℝ, E) X) (IM : ModelWithCorners ℝ F HM)
    (M : Type) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    extends BraneFamily σ IM M where
  chainMap_notMem : ∀ s w, w ∉ range boundaryParam → chainMap s w ∉ range (map s)
  /-- The component of `L` to which a part of the chain belongs. -/
  chainComponent : LocallyConstant Chain (ConnectedComponents M)
  chainComponent_boundaryParam : ∀ m, chainComponent (boundaryParam m) = (Sum.elim id id m : M)

/-- To no point of the Lagrangian does the chain of a radial brane come back. -/
theorem RadialBraneFamily.mem_offReturnAt {σ : P → SymplecticForm 𝓘(ℝ, E) X}
    (B : RadialBraneFamily σ IM M) {s : P} {x : X} (h : x ∈ range (B.map s)) :
    x ∈ B.offReturnAt s :=
  ⟨h, fun w hw => by_contra fun hw' => B.chainMap_notMem s w hw' (hw ▸ h)⟩

end SkeinsOnBranes
