import Canon.AlgebraicTopology.HQFT.CrossedAlgebra

open scoped Manifold ContDiff TensorProduct Classical
open Set FundamentalGroup

universe u v w w'

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The class in `π₁(X, x)` of the image under `g` of a path whose ends lie over `x`.
See more: Turaev, HQFTs in dimension 2 and group algebras,
§4.6 (Annuli and discs with holes), unnumbered.
Catalogue: qt-con-the-pointed-oriented-annulus-c-as-an-x-cobordism. -/
def pathClass {Y : Type*} [TopologicalSpace Y] (g : C(Y, X)) {p q : Y} (σ : Path p q)
    (hp : g p = x) (hq : g q = x) : Concat X x :=
  Concat.mk ((σ.map g.continuous).cast hp.symm hq.symm)

/-- `γ^ε` for a loop `γ` and a sign `ε = ±1`: `γ` for `ε = 1`, the reversed loop for `ε = -1`.
See more: Turaev, HQFTs in dimension 2 and group algebras,
§4.6 (Annuli and discs with holes), unnumbered.
Catalogue: qt-con-the-pointed-oriented-annulus-c-as-an-x-cobordism. -/
def loopPow {Y : Type*} [TopologicalSpace Y] {p : Y} (ε : ℤˣ) (γ : Path p p) : Path p p :=
  if ε = 1 then γ else γ.symm

namespace XSurface

/-- A pointed boundary circle `C_ε` of sign `ε` of `W` (so `εC_ε ⊆ ∂W`): a smooth `1`-periodic loop
`ℝ → W`, injective on `[0, 1)`, starting at a base point, in the incoming base for `ε = -1` and the
outgoing one for `ε = 1`, running along `ε` times the boundary orientation induced from `W`.
See more: Turaev, HQFTs in dimension 2 and group algebras,
§4.6 (Annuli and discs with holes), unnumbered.
Catalogue: qt-con-the-pointed-oriented-annulus-c-as-an-x-cobordism. -/
structure BoundaryLoop (W : XSurface.{u} X x) (ε : ℤˣ) where
  /-- The parametrisation. -/
  toFun : ℝ → W.W
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ (1 + 1)) ∞ toFun
  periodic : Function.Periodic toFun 1
  injOn : InjOn toFun (Ico 0 1)
  range_subset : range toFun ⊆ if ε = 1 then range W.incl₁ else range W.incl₀
  basepoint_mem : toFun 0 ∈ W.basepoints
  charMap_zero : W.charMap (toFun 0) = x
  orientation : ∀ t, 0 < (((ε * W.orientation.sign (toFun t) : ℤˣ) : ℤ) : ℝ) *
    boundaryOrientationDet ((show ℝ →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (1 + 1)) toFun t).comp (EuclideanSpace.proj (0 : Fin 1)))

/-- The loop `t ↦ c t`, `t ∈ [0, 1]`, of a boundary circle, based at `c 0`.
See more: Turaev, HQFTs in dimension 2 and group algebras,
§4.6 (Annuli and discs with holes), unnumbered.
Catalogue: qt-con-the-pointed-oriented-annulus-c-as-an-x-cobordism. -/
def BoundaryLoop.loop {W : XSurface.{u} X x} {ε : ℤˣ} (c : W.BoundaryLoop ε) :
    Path (c.toFun 0) (c.toFun 0) where
  toFun t := c.toFun t
  continuous_toFun := c.contMDiff.continuous.comp continuous_subtype_val
  source' := by simp
  target' := by simpa using c.periodic 0

/-- The class in `π` of the restriction of the characteristic map to a boundary circle.
See more: Turaev, HQFTs in dimension 2 and group algebras,
§4.6 (Annuli and discs with holes), unnumbered.
Catalogue: qt-con-the-pointed-oriented-annulus-c-as-an-x-cobordism. -/
def BoundaryLoop.loopClass {W : XSurface.{u} X x} {ε : ℤˣ} (c : W.BoundaryLoop ε) : Concat X x :=
  pathClass W.charMap c.loop c.charMap_zero c.charMap_zero

/-- `W` presented as the annulus `C_{ε,μ}(α;β)`: boundary circles `C⁰_ε`, `C¹_μ` covering `∂W` and
an arc `σ` (the segment `s × [0,1]`) from `c0` to `c1` with `C¹_μ ≃ σ⁻¹ (C⁰_ε)^{-εμ} σ` in `W`
(so `g|C¹_μ` represents `(β⁻¹α^{-ε}β)^μ`), `g|C⁰_ε` of class `α` and `g|σ` of class `β`.
See more: Turaev, HQFTs in dimension 2 and group algebras,
§4.6 (Annuli and discs with holes), unnumbered.
Catalogue: qt-con-the-pointed-oriented-annulus-c-as-an-x-cobordism. -/
structure AnnulusType (W : XSurface.{u} X x) (ε μ : ℤˣ) (α β : Concat X x) where
  isAnnulus : W.IsAnnulus
  c₀ : W.BoundaryLoop ε
  c₁ : W.BoundaryLoop μ
  range_union : range c₀.toFun ∪ range c₁.toFun = (𝓡∂ (1 + 1)).boundary W.W
  σ : Path (c₀.toFun 0) (c₁.toFun 0)
  homotopic : c₁.loop.Homotopic ((σ.symm.trans (loopPow (-(ε * μ)) c₀.loop)).trans σ)
  loopClass_c₀ : c₀.loopClass = α
  pathClass_σ : pathClass W.charMap σ c₀.charMap_zero c₁.charMap_zero = β

end XSurface

/-- The class `α ∈ π` of a parametrised circle X-manifold `(M, c)`: the class of `g ∘ c`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §4.5, unnumbered.
Catalogue: qt-con-the-k-modules-l-assigned-to-loops-and-the-cobordism-homomorp. -/
def XManifold.CircleParam.loopClass {M : XManifold.{u} X x 1} (c : M.CircleParam) : Concat X x :=
  pathClass M.charMap c.loop (M.charMap_basepoint _ c.basepoint_mem)
    (M.charMap_basepoint _ c.basepoint_mem)

variable (X x) in
/-- A loop in `(X, x)` as a 1-dimensional connected X-manifold: a circle X-manifold with an
oriented based parametrisation.
See more: Turaev, HQFTs in dimension 2 and group algebras, §4.5, unnumbered.
Catalogue: qt-con-the-k-modules-l-assigned-to-loops-and-the-cobordism-homomorp. -/
abbrev LoopIndex := Σ M : XManifold.{u} X x 1, M.CircleParam

/-- An X-surface of genus `0`: every component embeds in `S²` (a disc with holes or a sphere).
See more: Turaev, HQFTs in dimension 2 and group algebras, Remark 4.12.
Catalogue: qt-def-generalized-1-1-dimensional-hqft. -/
def XSurface.IsGenusZero (W : XSurface.{u} X x) : Prop :=
  ∀ w : W.W, ∃ f : connectedComponent w → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    Topology.IsEmbedding f

end HQFT

open HQFT

variable {K : Type w} [CommRing K]

/-- A generalized crossed π-algebra: a Frobenius π-algebra with an action `φ` satisfying the
crossed π-algebra axioms (3.2.1)-(3.2.3), but not necessarily the trace identity (3.2.4).
See more: Turaev, HQFTs in dimension 2 and group algebras, Remark 4.12.
Catalogue: qt-def-generalized-crossed-algebra. -/
structure IsGeneralizedCrossedGroupAlgebra {π L : Type*} [Group π] [Ring L] [Algebra K L]
    (𝒜 : π → Submodule K L) (η : LinearMap.BilinForm K L) (φ : π →* L ≃ₐ[K] L) : Prop
    extends IsGroupGradedFrobenius 𝒜 η where
  map_mem : ∀ (β : π) ⦃α : π⦄ ⦃a : L⦄, a ∈ 𝒜 α → φ β a ∈ 𝒜 (β * α * β⁻¹)
  form_map : ∀ (β : π) (a b : L), η (φ β a) (φ β b) = η a b
  map_eq_self : ∀ ⦃β : π⦄ ⦃a : L⦄, a ∈ 𝒜 β → φ β a = a
  map_mul_eq : ∀ ⦃α β : π⦄ ⦃a b : L⦄, a ∈ 𝒜 α → b ∈ 𝒜 β → φ β a * b = b * a

/-- `h_{α,β} ∈ L_{βαβ⁻¹α⁻¹}`, the unique element with `η(c, h_{α,β}) = Tr(c ϕβ : Lα → Lα)` for all
`c ∈ L_{αβα⁻¹β⁻¹}` (non-degeneracy of `η`); in the HQFT it is `τ` of the punctured X-torus.
See more: Turaev, HQFTs in dimension 2 and group algebras, §4.11 (The Verlinde formula), unnumbered.
Catalogue: qt-con-the-element-h-l-from-the-punctured-torus. -/
def CrossedGroupAlgebraCat.puncturedTorusElement {π : Type*} [Group π]
    (L : CrossedGroupAlgebraCat.{w'} π K) (α β : π) : L.grading (α * β * α⁻¹ * β⁻¹)⁻¹ :=
  haveI := L.isCrossed.isPerfPair (α * β * α⁻¹ * β⁻¹)
  haveI := L.isCrossed.finite α
  haveI := L.isCrossed.projective α
  (LinearMap.toPerfPair (L.form.compl₁₂ (L.grading _).subtype (L.grading _).subtype).flip).symm
    (LinearMap.projectiveTrace K (L.grading α) ∘ₗ LinearMap.mk₂ K
      (fun c a => ⟨c.1 * L.action β a.1, by
        have := L.isCrossed.mul_mem c.2 (L.isCrossed.map_mem β a.2)
        rwa [show α * β * α⁻¹ * β⁻¹ * (β * α * β⁻¹) = α by group] at this⟩)
      (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
      (fun _ _ _ => Subtype.ext (by simp [mul_add])) (fun _ _ _ => Subtype.ext (by simp)))

end
