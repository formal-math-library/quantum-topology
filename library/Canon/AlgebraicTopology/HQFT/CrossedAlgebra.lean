import Canon.AlgebraicTopology.HQFT.Basic
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.RingTheory.GradedAlgebra.CrossedGroupAlgebra
import Mathlib.Analysis.Complex.Circle

open scoped Manifold ContDiff TensorProduct
open Set Metric

universe u v w w'

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

namespace XSurface

/-- The X-disc `B+`: an X-disc whose boundary circle is outgoing, so that it carries the
orientation induced from the disc; the incoming base is empty.
See more: Turaev, HQFTs in dimension 2 and group algebras, §5.1, unnumbered.
Catalogue: qt-con-the-x-discs-b-and-b. -/
def IsDiscPlus (W : XSurface.{u} X x) : Prop :=
  W.IsDisc ∧ IsEmpty W.base₀.M

/-- The X-disc `B−`: an X-disc whose boundary circle is incoming; the outgoing base is empty.
In the code, `W` is a disc (`W.IsDisc`) whose base `W.base₁` has empty underlying manifold.
See more: Turaev, HQFTs in dimension 2 and group algebras, §5.1, unnumbered.
Catalogue: qt-con-the-x-discs-b-and-b. -/
def IsDiscMinus (W : XSurface.{u} X x) : Prop :=
  W.IsDisc ∧ IsEmpty W.base₁.M

/-- A splitting system of loops on an X-surface `W`: finitely many pairwise disjoint embedded
circles `loop i : S¹ → W` in the interior of `W`, each oriented by `S¹` and based at `loop i 1`,
such that every component of their complement is a disc with `k ≤ 2` holes (the closed unit disc
minus `k` disjoint open round discs) from which some boundary circles (those along which `W` is
cut) are removed. The empty family splits a disc, an annulus, a disc with two holes and `∅`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §5.2, Step 8, unnumbered.
Catalogue: qt-def-pants-decomposition-6. -/
structure SplittingSystem (W : XSurface.{u} X x) where
  /-- The number of loops. -/
  N : ℕ
  /-- The loops, with the orientation of `S¹` and base point `loop i 1`. -/
  loop : Fin N → Circle → W.W
  isEmbedding : ∀ i, Topology.IsEmbedding (loop i)
  range_subset_interior : ∀ i, range (loop i) ⊆ (𝓡∂ (1 + 1)).interior W.W
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (loop i)) (range (loop j))
  /-- Every component of the complement is a cut disc with at most two holes; `S` lists the
  removed boundary circles (`none` the outer one, `some i` the `i`-th hole). -/
  isPiece : ∀ w ∉ ⋃ i, range (loop i), ∃ (k : ℕ) (c : Fin k → EuclideanSpace ℝ (Fin 2))
    (r : Fin k → ℝ) (S : Set (Option (Fin k))), k ≤ 2 ∧
    (∀ i, 0 < r i ∧ closedBall (c i) (r i) ⊆ ball 0 1) ∧
    Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
    Nonempty (connectedComponentIn (⋃ i, range (loop i))ᶜ w ≃ₜ
      ↥((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ⋃ i, ball (c i) (r i)) \
        ⋃ j ∈ S, Option.elim j (sphere 0 1) fun i => sphere (c i) (r i)))

end XSurface

namespace XManifold

/-- An oriented based parametrisation of a circle X-manifold `M`: a smooth `1`-periodic surjection
`c : ℝ → M`, injective on `[0, 1)`, with `c 0` a base point and with positive derivative in the
oriented charts of `M`. It exhibits `M` as a pointed oriented circle (Turaev §4.5).
See more: Turaev, HQFTs in dimension 2 and group algebras, §5.2, Steps 1-9.
Catalogue: qt-con-construction-of-the-1-1-dimensional-hqft-with-target-k-pi-1. -/
structure CircleParam (M : XManifold.{u} X x 1) where
  /-- The parametrisation. -/
  toFun : ℝ → M.M
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ toFun
  periodic : Function.Periodic toFun 1
  injOn : InjOn toFun (Ico 0 1)
  surjective : Function.Surjective toFun
  basepoint_mem : toFun 0 ∈ M.basepoints
  orientation : ∀ t, 0 < ((M.orientation.sign (toFun t) : ℤ) : ℝ) *
    (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ, ℝ) (𝓡 1) toFun t) 1 0

/-- The loop `t ↦ c t`, `t ∈ [0, 1]`, in `M`, based at `c 0`; pushed to `X` it is the loop whose
class `α ∈ π` labels the module `Lα`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §5.2, Steps 1-9.
Catalogue: qt-con-construction-of-the-1-1-dimensional-hqft-with-target-k-pi-1. -/
def CircleParam.loop {M : XManifold.{u} X x 1} (c : M.CircleParam) :
    Path (c.toFun 0) (c.toFun 0) where
  toFun t := c.toFun t
  continuous_toFun := c.contMDiff.continuous.comp continuous_subtype_val
  source' := by simp
  target' := by simpa using c.periodic 0

end XManifold

end HQFT

open HQFT

namespace CrossedGroupAlgebraCat

variable {π : Type*} [Group π] {K : Type w} [CommRing K]

/-- The value of `τ(B−)`: the functional `a ↦ η(a, 1_L)`, the counit of the Frobenius pairing.
Its restriction to `L₁` is `τ(B−) ∈ Hom_K(L₁, K)`; it vanishes on `Lα`, `α ≠ 1`. (`τ(B+) = 1_L`.)
See more: Turaev, HQFTs in dimension 2 and group algebras, §5.1, unnumbered.
Catalogue: qt-con-the-x-discs-b-and-b. -/
def discMinusValue (L : CrossedGroupAlgebraCat.{w'} π K) : L.carrier →ₗ[K] K :=
  L.form.flip 1

/-- A (1+1)-dimensional HQFT with target a `K(π,1)` realising the crossed π-algebra `L`: an HQFT
`(A, τ)` over `K` with target `(X, x)`, `X` a `K(π,1)`, an identification `π = π₁(X, x)` with
Turaev's product (first `a`, i.e. `(FundamentalGroup X x)ᵐᵒᵖ`), and injections `A_M → L` onto
`Lα` for every circle X-manifold `M` with a parametrisation of class `α`, natural under
X-homeomorphisms, such that: `τ(B+)(1) = 1_L`; `τ(B−) = η(·, 1_L)`; for an X-annulus with a path
`σ` from the incoming to the outgoing base point (`C−+(α; β)`, `β` the class of `σ`),
`τ = ϕ_{β⁻¹}` (5.1.b); and for an X-disc with two holes with arcs `ρ, δ` from the outgoing base
point to the incoming ones, mapped to `x` (`D−−+(α, β; 1, 1)`), `τ(a ⊗ b) = a b` (4.7.a).
See more: Turaev, HQFTs in dimension 2 and group algebras, §5.2, Steps 1-9.
Catalogue: qt-con-construction-of-the-1-1-dimensional-hqft-with-target-k-pi-1. -/
structure Realization (L : CrossedGroupAlgebraCat.{w'} π K) (X : Type v) [TopologicalSpace X]
    (x : X) extends HQFT.{u} X x 1 K where
  isEilenbergMacLaneOne : IsEilenbergMacLaneOne π X
  /-- The identification `π₁(X, x) = π`, with Turaev's product. -/
  fundamentalGroupEquiv : (FundamentalGroup X x)ᵐᵒᵖ ≃* π
  /-- The injection `A_M → L` determined by a parametrisation of the circle `M`. -/
  stateMap : ∀ M : XManifold.{u} X x 1, M.CircleParam → (space M →ₗ[K] L.carrier)
  stateMap_injective : ∀ M c, Function.Injective (stateMap M c)
  range_stateMap : ∀ (M : XManifold.{u} X x 1) (c : M.CircleParam), LinearMap.range (stateMap M c) =
    L.grading (fundamentalGroupEquiv (.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((c.loop.map M.charMap.continuous).cast (M.charMap_basepoint _ c.basepoint_mem).symm
        (M.charMap_basepoint _ c.basepoint_mem).symm)))))
  stateMap_act : ∀ {M N : XManifold.{u} X x 1} (f : M.XHomeomorph N) (c : M.CircleParam)
    (c' : N.CircleParam), (∀ t, c'.toFun t = f.toDiffeomorph (c.toFun t)) →
    stateMap N c' ∘ₗ (act f).toLinearMap = stateMap M c
  τ_discPlus : ∀ W : XSurface.{u} X x, W.IsDiscPlus → ∀ (hE : IsEmpty W.xBase₀.M)
    (c : W.xBase₁.CircleParam), stateMap _ c (τ W ((unitIso W.xBase₀ hE).symm 1)) = 1
  τ_discMinus : ∀ W : XSurface.{u} X x, W.IsDiscMinus → ∀ (hE : IsEmpty W.xBase₁.M)
    (c : W.xBase₀.CircleParam) (v : space W.xBase₀),
    unitIso W.xBase₁ hE (τ W v) = L.discMinusValue (stateMap _ c v)
  τ_annulus : ∀ W : XSurface.{u} X x, W.IsAnnulus → ∀ (c₀ : W.xBase₀.CircleParam)
    (c₁ : W.xBase₁.CircleParam) (σ : Path (W.incl₀ (c₀.toFun 0)) (W.incl₁ (c₁.toFun 0))),
    (c₁.loop.map W.isClosedEmbedding₁.continuous).Homotopic
      ((σ.symm.trans (c₀.loop.map W.isClosedEmbedding₀.continuous)).trans σ) →
    ∀ v : space W.xBase₀, stateMap _ c₁ (τ W v) =
      L.action (fundamentalGroupEquiv (.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((σ.map W.charMap.continuous).cast (W.charMap_basepoint₀ _ c₀.basepoint_mem).symm
          (W.charMap_basepoint₁ _ c₁.basepoint_mem).symm)))))⁻¹ (stateMap _ c₀ v)
  τ_pants : ∀ W : XSurface.{u} X x, W.IsDiscWithHoles → ∀ {Y Z : XManifold.{u} X x 1}
    (D : Y.DisjointUnion Z W.xBase₀) (cY : Y.CircleParam) (cZ : Z.CircleParam)
    (cT : W.xBase₁.CircleParam) (ρ : Path (W.incl₁ (cT.toFun 0)) (W.incl₀ (D.i (cY.toFun 0))))
    (δ : Path (W.incl₁ (cT.toFun 0)) (W.incl₀ (D.j (cZ.toFun 0)))),
    (∀ t, W.charMap (ρ t) = x) → (∀ t, W.charMap (δ t) = x) →
    (cT.loop.map W.isClosedEmbedding₁.continuous).Homotopic
      ((ρ.trans ((cY.loop.map (W.isClosedEmbedding₀.continuous.comp
          D.isLocalDiffeomorph_i.contMDiff.continuous)).trans ρ.symm)).trans
        (δ.trans ((cZ.loop.map (W.isClosedEmbedding₀.continuous.comp
          D.isLocalDiffeomorph_j.contMDiff.continuous)).trans δ.symm))) →
    ∀ (a : space Y) (b : space Z),
      stateMap _ cT (τ W ((tensorIso D).symm (a ⊗ₜ b))) = stateMap Y cY a * stateMap Z cZ b

end CrossedGroupAlgebraCat

end
