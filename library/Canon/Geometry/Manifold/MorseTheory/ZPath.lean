import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Orientation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Z-paths and the parallel transport of Morse complexes

Let `f` be a fiberwise Morse function on a bundle `E → B` with fibre `F`, let `ξ` be a gradient-like
vector field for `f` along the fibres and `η` one for a Morse function `h` on the base. A *Z-path*
runs down in `E`: it follows in turn flow lines of `-ξ` inside fibres and lifts of flow lines of
`-η` to the critical loci of `f`. Over a flow line `α` of `-η` from `a` to `b`, the Z-paths between
critical points of equal index, counted with signs, give a map from the Morse complex of the fibre
over `a` to that of the fibre over `b`.

## Main definitions

* `Bundle.PathSegment.IsFlowLine`, `Bundle.PathSegment.IsBaseFlowLine`: flow lines of `-ξ` and `-η`.
* `Bundle.ZPath`: Z-paths.
* `Bundle.MorseComplexData`: the choices behind the Morse complex of a fibre, and the complex.
* `Bundle.IISignData`: the choices behind the signs of Z-paths over a path in the base.
* `Bundle.MorseComplexData.parallelTransport`: the map between the Morse complexes of two fibres.
* `Bundle.GraphCountingAssumption`: constant critical values, and parallel transport the identity.

The source is T. Watanabe, *Some exotic nontrivial elements of the rational homotopy groups of
`Diff(S⁴)`*, §3 and Appendix A, where the fibre is `ℝ⁴`; here it is any normed space.
-/

open Set Bundle Manifold CategoryTheory
open scoped Manifold Topology

noncomputable section

namespace Bundle

/-- A path `[lo, hi] → X`. It is given by a map on all of `ℝ`, whose values outside `[lo, hi]` play
no role. -/
structure PathSegment (X : Type*) where
  /-- The start of the interval. -/
  lo : ℝ
  /-- The end of the interval. -/
  hi : ℝ
  /-- The path. -/
  toFun : ℝ → X

end Bundle

namespace ComplementaryLemmas

open Bundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)

open scoped ContDiff in
/-- A path in a manifold is *regular* if it is smooth on `[lo, hi]`, end points included, and its
velocity vanishes nowhere on `[lo, hi]`. If `lo = hi`, nothing is asked of the velocity. A smooth
embedding of `[lo, hi]` is an injective regular path. -/
def PathSegment.IsRegular (σ : PathSegment B) : Prop :=
  ContMDiffOn 𝓘(ℝ) J ∞ σ.toFun (Icc σ.lo σ.hi) ∧
    (σ.lo < σ.hi → ∀ T ∈ Icc σ.lo σ.hi, mfderivWithin 𝓘(ℝ) J σ.toFun (Icc σ.lo σ.hi) T ≠ 0)

/-- The frame `∂/∂t, v₁, …, vₖ` of `ℝ × F`, for vectors `v₁, …, vₖ` of `F`. -/
def parameterFrame {F : Type*} [NormedAddCommGroup F] {k : ℕ} (v : Fin k → F) :
    Fin (k + 1) → ℝ × F :=
  Matrix.vecCons (1, 0) fun j ↦ (0, v j)

end ComplementaryLemmas

namespace Bundle

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

namespace PathSegment

variable {X : Type*} [TopologicalSpace X]

/-- The path is continuous and injective on `[lo, hi]`, where `lo ≤ hi`. -/
def IsEmbedding (σ : PathSegment X) : Prop :=
  σ.lo ≤ σ.hi ∧ ContinuousOn σ.toFun (Icc σ.lo σ.hi) ∧ InjOn σ.toFun (Icc σ.lo σ.hi)

/-- A vertical embedding: a continuous injective path inside one fibre. (The source also asks that
it be piecewise smooth; flow lines are smooth by `IsFlowLine`.) -/
def IsVertical (σ : PathSegment (TotalSpace F E)) : Prop :=
  σ.IsEmbedding ∧ ∃ b, ∀ T ∈ Icc σ.lo σ.hi, (σ.toFun T).proj = b

/-- A horizontal embedding: a continuous injective path inside one critical locus of `f`. (The
source also asks that it be piecewise smooth; on a Z-path this follows from its projection to
`B`.) -/
def IsHorizontal (f : TotalSpace F E → ℝ) (σ : PathSegment (TotalSpace F E)) : Prop :=
  σ.IsEmbedding ∧ ∃ p, IsCriticalLocus f p ∧ MapsTo σ.toFun (Icc σ.lo σ.hi) p

/-- A flow line of `-ξ`: a smooth embedding `σ` of `[lo, hi]` into one fibre whose velocity at each
inner point is a positive multiple of `-ξ`. So `ξ` vanishes at no inner point, and `σ` is part of a
single trajectory, possibly with the critical points to which it tends as end points. If `lo = hi`,
it is a point. The path is read in the preferred trivialisation at its fibre.

See more: watanabe-smale-conjecture-disproof p.20 -/
def IsFlowLine (ξ : TotalSpace F E → F) (σ : PathSegment (TotalSpace F E)) : Prop :=
  σ.IsVertical ∧ ComplementaryLemmas.PathSegment.IsRegular 𝓘(ℝ, F)
      ⟨σ.lo, σ.hi, fun t ↦ trivializationCoord (σ.toFun t)⟩ ∧
    ∀ T ∈ Ioo σ.lo σ.hi, ∃ C : ℝ, 0 < C ∧
      HasDerivAt (fun t ↦ trivializationCoord (σ.toFun t)) (-(C • ξ (σ.toFun T))) T

/-- A flow line of `-η` in the base: a smooth embedding `α` of `[lo, hi]`, where `lo < hi`, into `B`
whose velocity at each inner point is a positive multiple of `-η`. So `η` vanishes at no inner
point, and `α` is part of a single trajectory, possibly with the critical points to which it tends
as end points.

See more: watanabe-smale-conjecture-disproof p.20 -/
def IsBaseFlowLine (η : (b : B) → TangentSpace J b) (α : PathSegment B) : Prop :=
  α.lo < α.hi ∧ α.IsEmbedding ∧ ComplementaryLemmas.PathSegment.IsRegular J α ∧
    ∀ T ∈ Ioo α.lo α.hi, ∃ C : ℝ, 0 < C ∧
      HasMFDerivAt 𝓘(ℝ) J α.toFun T (ContinuousLinearMap.toSpanSingleton ℝ (-(C • η (α.toFun T))))

/-- The path goes down: a vertical one for `f`, a horizontal one for the function `h` on the base.
(The source prints the opposite inequality for horizontal paths, which no lift of a flow line of
`-η` satisfies.) -/
def IsDescending (f : TotalSpace F E → ℝ) (h : B → ℝ) (σ : PathSegment (TotalSpace F E)) :
    Bool → Prop
  | true => f (σ.toFun σ.hi) ≤ f (σ.toFun σ.lo)
  | false => h (σ.toFun σ.hi).proj ≤ h (σ.toFun σ.lo).proj

/-- The path `T ↦ σ (lo + hi - T)`. -/
def reverse {Y : Type*} (σ : PathSegment Y) : PathSegment Y :=
  ⟨σ.lo, σ.hi, fun T ↦ σ.toFun (σ.lo + σ.hi - T)⟩

/-- `τ` is `σ` after an orientation-preserving change of the parameter. -/
def Reparam {Y : Type*} (σ τ : PathSegment Y) : Prop :=
  ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc τ.lo τ.hi) ∧ φ '' Icc τ.lo τ.hi = Icc σ.lo σ.hi ∧
    ∀ T ∈ Icc τ.lo τ.hi, τ.toFun T = σ.toFun (φ T)

end PathSegment

/-- A Z-path from `x` to `y`: a sequence of `n ≥ 1` descending paths `σ₁, …, σₙ`, each starting
where the one before ends, in turn vertical and horizontal. The vertical ones are flow lines of
`-ξ`; the first and the last may be points. The horizontal ones run in critical loci of `f`, over
flow lines of `-η`. If `n = 1`, the path is no point.

See more: watanabe-smale-conjecture-disproof p.20 -/
structure ZPath (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (h : B → ℝ)
    (η : (b : B) → TangentSpace J b) (x y : TotalSpace F E) where
  /-- The number of segments. -/
  n : ℕ
  /-- The segments. -/
  seg : Fin n → PathSegment (TotalSpace F E)
  /-- Whether a segment is vertical or horizontal. -/
  vertical : Fin n → Bool
  pos : 0 < n
  descending : ∀ i, (seg i).IsDescending f h (vertical i)
  start : ∀ i : Fin n, i.1 = 0 → (seg i).toFun (seg i).lo = x
  finish : ∀ i : Fin n, i.1 + 1 = n → (seg i).toFun (seg i).hi = y
  chain : ∀ i j : Fin n, j.1 = i.1 + 1 → (seg i).toFun (seg i).hi = (seg j).toFun (seg j).lo
  alternate : ∀ i j : Fin n, j.1 = i.1 + 1 → vertical j = !vertical i
  flowLine : ∀ i, vertical i = true →
    (seg i).IsFlowLine ξ ∧ (i.1 ≠ 0 → i.1 + 1 ≠ n → (seg i).lo < (seg i).hi)
  horizontal : ∀ i, vertical i = false → (seg i).IsHorizontal f ∧ (seg i).lo < (seg i).hi ∧
    PathSegment.IsBaseFlowLine J η ⟨(seg i).lo, (seg i).hi, fun T ↦ ((seg i).toFun T).proj⟩
  single : ∀ i : Fin n, n = 1 → (seg i).lo < (seg i).hi

namespace ZPath

variable {J} {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {h : B → ℝ}
  {η : (b : B) → TangentSpace J b} {x y : TotalSpace F E}

/-- The inverse Z-path: the segments in the opposite order, each run backwards. -/
def inverse (γ : ZPath J f ξ h η x y) : Fin γ.n → PathSegment (TotalSpace F E) :=
  fun i ↦ (γ.seg i.rev).reverse

/-- Two Z-paths are equivalent if they differ by orientation-preserving changes of the parameters of
their segments. -/
def Equivalent (γ γ' : ZPath J f ξ h η x y) : Prop :=
  ∃ e : γ.n = γ'.n, ∀ i, (γ.seg i).Reparam (γ'.seg (Fin.cast e i))

end ZPath

/-- The chart `(t, w)` of the pullback `α* E` near the fibre over `t₀`, followed by the bundle map
to `E`: the point over `α t` with the coordinate `w` in the preferred trivialisation at `α t₀`. -/
def pullbackChart (α : ℝ → B) (t₀ : ℝ) (tw : ℝ × F) : TotalSpace F E :=
  (trivializationAt F E (α t₀)).toOpenPartialHomeomorph.symm (α tw.1, tw.2)

/-- `ω` is a coorientation of `S` at `z`: a nonzero `k`-form that vanishes as soon as one argument
is tangent to `S`. -/
def IsCoorientingFormAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} (S : Set V)
    (z : V) (ω : V [⋀^Fin k]→ₗ[ℝ] ℝ) : Prop :=
  ω ≠ 0 ∧ ∀ v : Fin k → V, (∃ j, v j ∈ Submodule.span ℝ (tangentConeAt ℝ S z)) → ω v = 0

/-- `ω` is a coorientation of `S`: one at each point, with signs that do not jump along `S`. -/
def IsCoorientationAlong {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} (S : Set V)
    (ω : V → V [⋀^Fin k]→ₗ[ℝ] ℝ) : Prop :=
  ∀ z ∈ S, IsCoorientingFormAt S z (ω z) ∧
    ∀ v, ω z v ≠ 0 → ∀ᶠ z' in 𝓝[S] z, 0 < ω z v * ω z' v

/-- The change of the chart of `α* E` near the fibre over `t₀` to the one near that over `t₁`. -/
def pullbackTransition (α : ℝ → B) (t₀ t₁ : ℝ) (tw : ℝ × F) : ℝ × F :=
  (tw.1, (trivializationAt F E (α t₀)).coordChange (trivializationAt F E (α t₁)) (α tw.1) tw.2)

/-- `ω` is a coorientation, in `α* E`, of the preimage of `S ⊆ E`. The form at `(t, w)` is read in
the chart near the fibre over `t`. -/
def IsCoorientationAlongPullback (α : PathSegment B) (S : Set (TotalSpace F E)) {k : ℕ}
    (ω : ℝ × F → (ℝ × F) [⋀^Fin k]→ₗ[ℝ] ℝ) : Prop :=
  ∀ z : ℝ × F, z.1 ∈ Icc α.lo α.hi → pullbackChart α.toFun z.1 z ∈ S →
    IsCoorientingFormAt (pullbackChart α.toFun z.1 ⁻¹' S ∩ Icc α.lo α.hi ×ˢ univ) z (ω z) ∧
    ∀ v, ω z v ≠ 0 → ∀ᶠ z' in 𝓝[pullbackChart α.toFun z.1 ⁻¹' S ∩ Icc α.lo α.hi ×ˢ univ] z,
      0 < ω z v * ω (pullbackTransition (E := E) α.toFun z.1 z'.1 z')
        (fderivWithin ℝ (pullbackTransition (E := E) α.toFun z.1 z'.1) (Icc α.lo α.hi ×ˢ univ) z' ∘
          v)

/-- Normal frames at a point `(t₀, w₀)` of `α* E` where the descending manifold of `p` and the
ascending manifold of `q` meet transversally along a trajectory: a positive frame `normalD` for the
coorientation `ωD` of the first, tangent to the second, and a positive frame `normalA` for the
coorientation `ωA` of the second, tangent to the first. -/
structure IICoorientation (ξ : TotalSpace F E → F) (α : PathSegment B) (t₀ : ℝ) (w₀ : F)
    (p q : Set (TotalSpace F E)) {k i : ℕ} (ωD : (ℝ × F) [⋀^Fin k]→ₗ[ℝ] ℝ)
    (ωA : (ℝ × F) [⋀^Fin i]→ₗ[ℝ] ℝ) where
  /-- The frame normal to the descending manifold. -/
  normalD : Fin k → ℝ × F
  /-- The frame normal to the ascending manifold. -/
  normalA : Fin i → ℝ × F
  mem : pullbackChart α.toFun t₀ (t₀, w₀) ∈ descendingManifold ξ p ∩ ascendingManifold ξ q
  complD : IsCompl (Submodule.span ℝ (range normalD)) (Submodule.span ℝ (tangentConeAt ℝ
    (pullbackChart α.toFun t₀ ⁻¹' descendingManifold ξ p ∩ Icc α.lo α.hi ×ˢ univ) (t₀, w₀)))
  complA : IsCompl (Submodule.span ℝ (range normalA)) (Submodule.span ℝ (tangentConeAt ℝ
    (pullbackChart α.toFun t₀ ⁻¹' ascendingManifold ξ q ∩ Icc α.lo α.hi ×ˢ univ) (t₀, w₀)))
  adaptedD : ∀ j, normalD j ∈ Submodule.span ℝ (tangentConeAt ℝ
    (pullbackChart α.toFun t₀ ⁻¹' ascendingManifold ξ q ∩ Icc α.lo α.hi ×ˢ univ) (t₀, w₀))
  adaptedA : ∀ j, normalA j ∈ Submodule.span ℝ (tangentConeAt ℝ
    (pullbackChart α.toFun t₀ ⁻¹' descendingManifold ξ p ∩ Icc α.lo α.hi ×ˢ univ) (t₀, w₀))
  posD : 0 < ωD normalD
  posA : 0 < ωA normalA
  finrank_eq : k + i + 1 = Module.finrank ℝ (ℝ × F)
  linearIndependent : LinearIndependent ℝ (Fin.append (Fin.append normalD normalA)
    fun _ : Fin 1 ↦ ((0 : ℝ), -ξ (pullbackChart α.toFun t₀ (t₀, w₀))))

/-- The sign of an `i/i`-intersection at one of its points: the sign of the frame that consists of
`-ξ`, the normal frame of the descending manifold and that of the ascending manifold, in the
oriented space `α* E`.

The source writes the coorientation of the level surface, here taken positive on `-ξ`, last. For a
fibre of even dimension, as `ℝ⁴` there, this is the same sign. In odd dimensions only the order
taken here, which is also that of the signs of the Morse complex, makes parallel transport a chain
map. -/
def IICoorientation.sign {ξ : TotalSpace F E → F} {α : PathSegment B} {t₀ : ℝ} {w₀ : F}
    {p q : Set (TotalSpace F E)} {k i : ℕ} {ωD : (ℝ × F) [⋀^Fin k]→ₗ[ℝ] ℝ}
    {ωA : (ℝ × F) [⋀^Fin i]→ₗ[ℝ] ℝ} (c : IICoorientation ξ α t₀ w₀ p q ωD ωA)
    (o : Orientation ℝ (ℝ × F) (Fin (Module.finrank ℝ (ℝ × F)))) : ℤ :=
  SignType.sign (o.someVector (Fin.append
    (fun _ : Fin 1 ↦ ((0 : ℝ), -ξ (pullbackChart α.toFun t₀ (t₀, w₀))))
    (Fin.append c.normalD c.normalA) ∘ Fin.cast ((Nat.add_comm 1 (k + i)).trans c.finrank_eq).symm))

/-- The point `(t₀, w₀)` of `α* E` lies on an `i/i`-intersection between the critical loci `p` and
`q`, both of index `i`: on a trajectory from `p` to `q`, and is not critical. -/
def IsIIPoint (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (α : PathSegment B) (t₀ : ℝ)
    (w₀ : F) (p q : Set (TotalSpace F E)) (i : ℕ) : Prop :=
  t₀ ∈ Icc α.lo α.hi ∧ IsCriticalLocus f p ∧ IsCriticalLocus f q ∧
    (∀ x ∈ p, morseIndex 𝓘(ℝ, F) (fiberRep f x.proj) (trivializationCoord x) = i) ∧
    (∀ x ∈ q, morseIndex 𝓘(ℝ, F) (fiberRep f x.proj) (trivializationCoord x) = i) ∧
    pullbackChart α.toFun t₀ (t₀, w₀) ∈ descendingManifold ξ p ∩ ascendingManifold ξ q ∧
    pullbackChart α.toFun t₀ (t₀, w₀) ∉ fiberwiseCriticalSet f

/-- The choices behind the signs of the Z-paths over `α`, and the signs `ε(σ)` of the flow lines of
`-ξ`: orientations of the fibres over `α` and the orientation of `α* E` that they give by the rule
that `∂/∂t` comes first; coorientations of the descending and the ascending manifolds of the
critical loci in `α* E`, normalised as in the Morse complex of a fibre; and normal frames at each
point of an `i/i`-intersection.

See more: watanabe-smale-conjecture-disproof p.20 -/
structure IISignData (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (α : PathSegment B) where
  /-- The orientation of the fibre over `α t`. -/
  fibreOrientation : ℝ → Orientation ℝ F (Fin (Module.finrank ℝ F))
  /-- The orientation of `α* E`, at the points over `t`. -/
  orientation : ℝ → Orientation ℝ (ℝ × F) (Fin (Module.finrank ℝ (ℝ × F)))
  isOrientation : ∀ z : ℝ × F, z.1 ∈ Icc α.lo α.hi → ∀ v, 0 < (orientation z.1).someVector v →
    ∀ᶠ z' in 𝓝[Icc α.lo α.hi ×ˢ univ] z, 0 < (orientation z'.1).someVector
      (fderivWithin ℝ (pullbackTransition (E := E) α.toFun z.1 z'.1) (Icc α.lo α.hi ×ˢ univ) z' ∘
        v)
  orientation_iff : ∀ t ∈ Icc α.lo α.hi,
    ∀ (e : Module.finrank ℝ F + 1 = Module.finrank ℝ (ℝ × F)) (v : Fin (Module.finrank ℝ F) → F),
      0 < (orientation t).someVector (ComplementaryLemmas.parameterFrame v ∘ Fin.cast e.symm) ↔
        0 < (fibreOrientation t).someVector v
  /-- The codimension of the descending manifold of a critical locus. -/
  codimD : Set (TotalSpace F E) → ℕ
  /-- The codimension of the ascending manifold of a critical locus. -/
  codimA : Set (TotalSpace F E) → ℕ
  codimD_eq : ∀ p i, IsCriticalLocus f p →
    (∀ x ∈ p, morseIndex 𝓘(ℝ, F) (fiberRep f x.proj) (trivializationCoord x) = i) →
      codimD p = Module.finrank ℝ F - i
  codimA_eq : ∀ q i, IsCriticalLocus f q →
    (∀ x ∈ q, morseIndex 𝓘(ℝ, F) (fiberRep f x.proj) (trivializationCoord x) = i) → codimA q = i
  /-- The coorientation of the descending manifold of a critical locus. -/
  coD : ∀ p, ℝ × F → (ℝ × F) [⋀^Fin (codimD p)]→ₗ[ℝ] ℝ
  /-- The coorientation of the ascending manifold of a critical locus. -/
  coA : ∀ q, ℝ × F → (ℝ × F) [⋀^Fin (codimA q)]→ₗ[ℝ] ℝ
  isCoorientationD : ∀ p, IsCriticalLocus f p →
    IsCoorientationAlongPullback α (descendingManifold ξ p) (coD p)
  isCoorientationA : ∀ q, IsCriticalLocus f q →
    IsCoorientationAlongPullback α (ascendingManifold ξ q) (coA q)
  normalised : ∀ t ∈ Icc α.lo α.hi, ∀ p, IsCriticalLocus f p → ∀ w, fiberPoint (α.toFun t) w ∈ p →
    ∀ (e : codimD p + codimA p = Module.finrank ℝ F) (u : Fin (codimD p) → F)
      (v : Fin (codimA p) → F),
      (∀ j, u j ∈ Submodule.span ℝ
        (tangentConeAt ℝ {w' | fiberPoint (α.toFun t) w' ∈ ascendingManifold ξ p} w)) →
      (∀ j, v j ∈ Submodule.span ℝ
        (tangentConeAt ℝ {w' | fiberPoint (α.toFun t) w' ∈ descendingManifold ξ p} w)) →
      0 < coD p (t, w) (fun j ↦ (0, u j)) → 0 < coA p (t, w) (fun j ↦ (0, v j)) →
      0 < (fibreOrientation t).someVector (Fin.append u v ∘ Fin.cast e.symm)
  /-- The normal frames at the points of `i/i`-intersections. -/
  coorientation : ∀ t₀ w₀ p q i, IsIIPoint f ξ α t₀ w₀ p q i →
    IICoorientation ξ α t₀ w₀ p q (coD p (t₀, w₀)) (coA q (t₀, w₀))
  /-- The sign of a flow line of `-ξ`: that of the `i/i`-intersection that it meets, or `1`. -/
  sign : PathSegment (TotalSpace F E) → ℤ
  sign_eq : ∀ σ : PathSegment (TotalSpace F E), σ.IsFlowLine ξ → ∀ T ∈ Icc σ.lo σ.hi,
    ∀ t₀ w₀ p q i (hz : IsIIPoint f ξ α t₀ w₀ p q i),
      σ.toFun T = pullbackChart α.toFun t₀ (t₀, w₀) →
        sign σ = (coorientation t₀ w₀ p q i hz).sign (orientation t₀)
  sign_eq_one : ∀ σ : PathSegment (TotalSpace F E), σ.IsFlowLine ξ →
    (∀ T ∈ Icc σ.lo σ.hi, ∀ t₀ w₀ p q i, IsIIPoint f ξ α t₀ w₀ p q i →
      σ.toFun T ≠ pullbackChart α.toFun t₀ (t₀, w₀)) → sign σ = 1

namespace ZPath

/-- The sign of a Z-path: the product of the signs of its vertical segments. -/
def sign {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {h : B → ℝ}
    {η : (b : B) → TangentSpace J b} {x y : TotalSpace F E} {α : PathSegment B}
    (γ : ZPath J f ξ h η x y) (d : IISignData f ξ α) : ℤ :=
  ∏ i, if γ.vertical i = true then d.sign (γ.seg i) else 1

/-- The number of Z-paths over `α` from `x` to `y`, up to equivalence and counted with signs.
Z-paths between critical points are written here with a first and a last segment that are vertical
(possibly points), so that none is counted twice. -/
def count (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (h : B → ℝ)
    (η : (b : B) → TangentSpace J b) (α : PathSegment B) (d : IISignData f ξ α)
    (x y : TotalSpace F E) : ℤ :=
  let Z := {γ : ZPath J f ξ h η x y // γ.vertical ⟨0, γ.pos⟩ = true ∧
    γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true ∧
    ∀ i, ∀ T ∈ Icc (γ.seg i).lo (γ.seg i).hi, ((γ.seg i).toFun T).proj ∈ α.toFun '' Icc α.lo α.hi}
  let cl : Z → Quot fun γ γ' : Z ↦ γ.1.Equivalent γ'.1 := Quot.mk _
  Nat.card (cl '' {γ | γ.1.sign J d = 1}) - Nat.card (cl '' {γ | γ.1.sign J d = -1})

end ZPath

/-- Normal frames at a point `b` of the fibre over `a` where the descending manifold of `p` and the
ascending manifold of `q` meet transversally along a trajectory: a positive frame `normalD` for the
coorientation `ωD` of the first, tangent to the second, and a positive frame `normalA` for the
coorientation `ωA` of the second, tangent to the first. Together they coorient the trajectory.

See more: watanabe-smale-conjecture-disproof p.19 -/
structure TrajectoryCoorientation (ξ : TotalSpace F E → F) (a : B) (b : TotalSpace F E)
    (p q : Set (TotalSpace F E)) {k i : ℕ} (ωD : F [⋀^Fin k]→ₗ[ℝ] ℝ) (ωA : F [⋀^Fin i]→ₗ[ℝ] ℝ)
    where
  /-- The frame normal to the descending manifold. -/
  normalD : Fin k → F
  /-- The frame normal to the ascending manifold. -/
  normalA : Fin i → F
  mem : b ∈ descendingManifold ξ p ∩ ascendingManifold ξ q
  complD : IsCompl (Submodule.span ℝ (range normalD))
    (Submodule.span ℝ
      (tangentConeAt ℝ {w | fiberPoint a w ∈ descendingManifold ξ p} (trivializationCoord b)))
  complA : IsCompl (Submodule.span ℝ (range normalA))
    (Submodule.span ℝ
      (tangentConeAt ℝ {w | fiberPoint a w ∈ ascendingManifold ξ q} (trivializationCoord b)))
  adaptedD : ∀ j, normalD j ∈ Submodule.span ℝ
    (tangentConeAt ℝ {w | fiberPoint a w ∈ ascendingManifold ξ q} (trivializationCoord b))
  adaptedA : ∀ j, normalA j ∈ Submodule.span ℝ
    (tangentConeAt ℝ {w | fiberPoint a w ∈ descendingManifold ξ p} (trivializationCoord b))
  posD : 0 < ωD normalD
  posA : 0 < ωA normalA
  finrank_eq : k + i + 1 = Module.finrank ℝ F
  linearIndependent : LinearIndependent ℝ (Fin.append (Fin.append normalD normalA)
    fun _ : Fin 1 ↦ -ξ b)

/-- The sign of a trajectory: the sign of the frame of `-ξ`, the normal frame of the descending
manifold and that of the ascending manifold in the oriented fibre. -/
def TrajectoryCoorientation.sign {ξ : TotalSpace F E → F} {a : B} {b : TotalSpace F E}
    {p q : Set (TotalSpace F E)} {k i : ℕ} {ωD : F [⋀^Fin k]→ₗ[ℝ] ℝ} {ωA : F [⋀^Fin i]→ₗ[ℝ] ℝ}
    (c : TrajectoryCoorientation ξ a b p q ωD ωA) (o : Orientation ℝ F (Fin (Module.finrank ℝ F))) :
    ℤ :=
  SignType.sign (o.someVector (Fin.append (fun _ : Fin 1 ↦ -ξ b)
    (Fin.append c.normalD c.normalA) ∘ Fin.cast ((Nat.add_comm 1 (k + i)).trans c.finrank_eq).symm))

/-- The choices behind the Morse complex of the fibre over `a`: the finite set of critical points, a
level just below each of them, an orientation of the fibre, coorientations of the descending and the
ascending manifolds, and normal frames where a trajectory between critical points whose indices
differ by one crosses the level below its start. The coorientations are normalised: at a critical
point `p`, a positive normal frame of the descending manifold that is tangent to the ascending one,
followed by a positive normal frame of the ascending manifold that is tangent to the descending one,
is positive. -/
structure MorseComplexData (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (a : B) where
  /-- The critical points in the fibre over `a`. -/
  crit : Finset (TotalSpace F E)
  mem_crit : ∀ x, x ∈ crit ↔ x.proj = a ∧ x ∈ fiberwiseCriticalSet f
  /-- A level just below a critical point. -/
  level : TotalSpace F E → ℝ
  level_lt : ∀ p ∈ crit, level p < f p ∧ ∀ q ∈ crit, f q < f p → f q < level p
  /-- The orientation of the fibre. -/
  orientation : Orientation ℝ F (Fin (Module.finrank ℝ F))
  /-- The codimension of the descending manifold of a critical point. -/
  codimD : TotalSpace F E → ℕ
  /-- The codimension of the ascending manifold of a critical point. -/
  codimA : TotalSpace F E → ℕ
  codim_add : ∀ p ∈ crit, codimD p + codimA p = Module.finrank ℝ F
  /-- The coorientation of the descending manifold of a critical point. -/
  coD : ∀ p, F → F [⋀^Fin (codimD p)]→ₗ[ℝ] ℝ
  /-- The coorientation of the ascending manifold of a critical point. -/
  coA : ∀ p, F → F [⋀^Fin (codimA p)]→ₗ[ℝ] ℝ
  isCoorientationD : ∀ p ∈ crit,
    IsCoorientationAlong {w | fiberPoint a w ∈ descendingManifold ξ {p}} (coD p)
  isCoorientationA : ∀ p ∈ crit,
    IsCoorientationAlong {w | fiberPoint a w ∈ ascendingManifold ξ {p}} (coA p)
  normalised : ∀ p (hp : p ∈ crit) (u : Fin (codimD p) → F) (v : Fin (codimA p) → F),
    (∀ j, u j ∈ Submodule.span ℝ
      (tangentConeAt ℝ {w | fiberPoint a w ∈ ascendingManifold ξ {p}} (trivializationCoord p))) →
    (∀ j, v j ∈ Submodule.span ℝ
      (tangentConeAt ℝ {w | fiberPoint a w ∈ descendingManifold ξ {p}} (trivializationCoord p))) →
    0 < coD p (trivializationCoord p) u → 0 < coA p (trivializationCoord p) v →
    0 < orientation.someVector (Fin.append u v ∘ Fin.cast (codim_add p hp).symm)
  /-- The normal frames on the trajectories between critical points of consecutive indices. -/
  coorientation : ∀ p ∈ crit, ∀ q ∈ crit,
    morseIndex 𝓘(ℝ, F) (fiberRep f a) (trivializationCoord p) =
      morseIndex 𝓘(ℝ, F) (fiberRep f a) (trivializationCoord q) + 1 →
    ∀ b ∈ descendingManifold ξ {p} ∩ ascendingManifold ξ {q} ∩ f ⁻¹' {level p},
      TrajectoryCoorientation ξ a b {p} {q} (coD p (trivializationCoord b))
        (coA q (trivializationCoord b))

namespace MorseComplexData

variable {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {a : B} (D : MorseComplexData f ξ a)

open scoped Classical in
/-- The sign of the trajectory from `p` to `q` through `b`, a point on the level below `p`, if the
index of `p` is one more than that of `q`. Otherwise it is `0`. -/
def sign (p q b : TotalSpace F E) : ℤ :=
  if h : p ∈ D.crit ∧ q ∈ D.crit ∧
      morseIndex 𝓘(ℝ, F) (fiberRep f a) (trivializationCoord p) =
        morseIndex 𝓘(ℝ, F) (fiberRep f a) (trivializationCoord q) + 1 ∧
      b ∈ descendingManifold ξ {p} ∩ ascendingManifold ξ {q} ∩ f ⁻¹' {D.level p} then
    (D.coorientation p h.1 q h.2.1 h.2.2.1 b h.2.2.2).sign D.orientation
  else 0

/-- The critical points of index `k`. -/
abbrev critOfIndex (k : ℕ) : Finset (TotalSpace F E) :=
  D.crit.filter fun x ↦ morseIndex 𝓘(ℝ, F) (fiberRep f a) (trivializationCoord x) = k

/-- The free group `Cₖ` on the critical points of index `k`. -/
abbrev Chains (k : ℕ) : Type _ :=
  D.critOfIndex k →₀ ℤ

/-- The generator of `Cₖ` given by a critical point of index `k`. -/
def gen {k : ℕ} (p : D.critOfIndex k) : D.Chains k :=
  Finsupp.single p 1

/-- The number of trajectories from `p` to `q`, counted with signs. -/
def incidence (p q : TotalSpace F E) : ℤ :=
  ∑ᶠ b ∈ descendingManifold ξ {p} ∩ ascendingManifold ξ {q} ∩ f ⁻¹' {D.level p}, D.sign p q b

/-- The boundary operator `Cₖ₊₁ → Cₖ` of the Morse complex of the fibre: it sends a critical point
`p` of index `k + 1` to the sum of the critical points `q` of index `k`, each times the number of
trajectories from `p` to `q`, counted with signs.

See more: watanabe-smale-conjecture-disproof p.19 -/
def boundary (k : ℕ) : D.Chains (k + 1) →ₗ[ℤ] D.Chains k :=
  Finsupp.linearCombination ℤ fun p ↦ Finsupp.equivFunOnFinite.symm fun q ↦ D.incidence p q

/-- The Morse complex of the fibre, given that its boundary operator squares to zero. -/
def complex (hd : ∀ k, D.boundary k ∘ₗ D.boundary (k + 1) = 0) : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of ℤ (D.Chains k)) (fun k ↦ ModuleCat.ofHom (D.boundary k))
    fun k ↦ ModuleCat.hom_ext (by
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, hd k, ModuleCat.hom_zero])

/-- A combinatorial propagator: a chain contraction of the Morse complex. -/
abbrev Propagator (hd : ∀ k, D.boundary k ∘ₗ D.boundary (k + 1) = 0) : Type _ :=
  Homotopy (𝟙 (D.complex hd)) 0

end MorseComplexData

end Bundle

namespace ComplementaryLemmas

open Bundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {α : PathSegment B}

/-- The choices `D` behind the Morse complex of the fibre over `a = α t` are the restrictions of
the choices `d` over `α`: the fibre has the same orientation, and at each critical point the
coorientations of `D` have the same signs on vertical frames as those of `d`. -/
def IsRestrictionAt {a : B} (D : MorseComplexData f ξ a) (d : IISignData f ξ α) (t : ℝ) : Prop :=
  t ∈ Icc α.lo α.hi ∧ α.toFun t = a ∧ D.orientation = d.fibreOrientation t ∧
    ∀ x ∈ D.crit, ∀ p, IsCriticalLocus f p → x ∈ p →
      (∃ e : d.codimD p = D.codimD x, ∀ u : Fin (D.codimD x) → F,
        SignType.sign (D.coD x (trivializationCoord x) u) =
          SignType.sign (d.coD p (t, trivializationCoord x) fun j ↦ (0, u (Fin.cast e j)))) ∧
      ∃ e : d.codimA p = D.codimA x, ∀ v : Fin (D.codimA x) → F,
        SignType.sign (D.coA x (trivializationCoord x) v) =
          SignType.sign (d.coA p (t, trivializationCoord x) fun j ↦ (0, v (Fin.cast e j)))

end ComplementaryLemmas

namespace Bundle

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- Parallel transport along a flow line `α` of `-η`: the map `Cₖ → C'ₖ` between the Morse complexes
of the fibres over the start and the end of `α` that counts the Z-paths over `α` with signs. The
choices `D` and `D'` behind the two complexes are the restrictions of the choices `d` behind these
signs; with other choices the map need not commute with the boundary operators.

See more: watanabe-smale-conjecture-disproof p.21
Convention: a Z-path between critical points is counted once, written with a first and a last segment that are vertical, possibly points; infinitely many Z-paths of one sign count as none. -/
def MorseComplexData.parallelTransport {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {a b : B}
    (D : MorseComplexData f ξ a) (D' : MorseComplexData f ξ b) (h : B → ℝ)
    (η : (b : B) → TangentSpace J b) (α : PathSegment B) (_hα : α.IsBaseFlowLine J η)
    (d : IISignData f ξ α) (_hD : ComplementaryLemmas.IsRestrictionAt D d α.lo)
    (_hD' : ComplementaryLemmas.IsRestrictionAt D' d α.hi) (k : ℕ) : D.Chains k →ₗ[ℤ] D'.Chains k :=
  Finsupp.linearCombination ℤ fun x ↦
    Finsupp.equivFunOnFinite.symm fun y ↦ ZPath.count J f ξ h η α d x y

open scoped Classical in
/-- The assumption of the graph counting formula on a fiberwise Morse function `f`, its vertical
gradient `ξ`, a Morse function `h` on the base and its gradient `η`, in addition to
`IsFiberwiseMorseSmale`. The critical values of `f` are constant along the critical loci. For each
flow line `α` of `-η` between critical points of `h` whose indices differ by one:

* `α` crosses the parameters of `i/i`-intersections transversally, and meets at most one trajectory
  of such an intersection at a time (and none at its ends, where `η = 0`);
* parallel transport along `α` is the identity, if one identifies critical points on the same
  critical locus: for all choices of signs, the number of Z-paths over `α` between two critical
  points of equal index over its ends is `1` if they lie on the same critical locus, and `0`
  otherwise.

See more: watanabe-smale-conjecture-disproof p.21
Convention: that there are signs over `α`, without which parallel transport is not defined, is part of the assumption; infinitely many Z-paths of one sign count as none. -/
structure GraphCountingAssumption (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (h : B → ℝ)
    (η : (b : B) → TangentSpace J b) : Prop where
  constValue : ∀ p, IsCriticalLocus f p → ∀ x ∈ p, ∀ y ∈ p, f x = f y
  transport : ∀ α : PathSegment B, α.IsBaseFlowLine J η →
    mfderiv J 𝓘(ℝ) h (α.toFun α.lo) = 0 → mfderiv J 𝓘(ℝ) h (α.toFun α.hi) = 0 →
    morseIndex J h (α.toFun α.lo) = morseIndex J h (α.toFun α.hi) + 1 →
    (∀ t ∈ Icc α.lo α.hi, ∀ z, z.proj = α.toFun t → z ∉ fiberwiseCriticalSet f →
      (∃ i S, IsIndexIntersection f ξ i 0 S ∧ z ∈ S) →
      (let φ := extChartAt J (α.toFun t)
        let L := {b | ∃ z', z'.proj = b ∧ z' ∉ fiberwiseCriticalSet f ∧
          ∃ i S, IsIndexIntersection f ξ i 0 S ∧ z' ∈ S}
        Submodule.span ℝ (tangentConeAt ℝ (φ '' (L ∩ φ.source)) (φ (α.toFun t))) ⊔
          Submodule.span ℝ {(η (α.toFun t) : EB)} = ⊤) ∧
      ∀ z', z'.proj = α.toFun t → z' ∉ fiberwiseCriticalSet f →
        (∃ i S, IsIndexIntersection f ξ i 0 S ∧ z' ∈ S) →
        ∃ γ, IsVerticalTrajectory ξ z.proj γ ∧ γ 0 = trivializationCoord z ∧
          ∃ T, fiberPoint z.proj (γ T) = z') ∧
    Nonempty (IISignData f ξ α) ∧
    ∀ (d : IISignData f ξ α) (x y), x ∈ fiberwiseCriticalSet f → y ∈ fiberwiseCriticalSet f →
      x.proj = α.toFun α.lo → y.proj = α.toFun α.hi →
      morseIndex 𝓘(ℝ, F) (fiberRep f x.proj) (trivializationCoord x) =
        morseIndex 𝓘(ℝ, F) (fiberRep f y.proj) (trivializationCoord y) →
      ZPath.count J f ξ h η α d x y =
        if ∃ p, IsCriticalLocus f p ∧ x ∈ p ∧ y ∈ p then 1 else 0

end Bundle
