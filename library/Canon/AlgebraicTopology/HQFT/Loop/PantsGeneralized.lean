import Canon.AlgebraicTopology.HQFT.Loop

open scoped Manifold ContDiff TensorProduct Classical
open Set FundamentalGroup

universe u v w w'

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

namespace XSurface

/-- `W` presented as the disc with two holes `D_{ε,μ,ν}(α,β;ρ,δ)`: three pairwise disjoint
boundary circles `Y_ε, Z_μ, T_ν` covering `∂W` (so `∂W` has exactly three components and `W` is
a disc with exactly two holes), proper embedded arcs `ty`, `tz` from `t` to `y`, `z` (injective,
meeting `∂W` only at their endpoints) and mutually disjoint except in the endpoint `t`, with
`T_ν ≃ (ty Y^{-ε} ty⁻¹ tz Z^{-μ} tz⁻¹)^ν` in `W`, and classes `α, β, ρ, δ` of `g` on `Y, Z, ty, tz`.
See more: Turaev, HQFTs in dimension 2 and group algebras,
§4.6 (Annuli and discs with holes), unnumbered.
Catalogue: qt-con-pair-of-pants-with-x-structure. -/
structure PantsType (W : XSurface.{u} X x) (ε μ ν : ℤˣ) (α β ρ δ : Concat X x) where
  isDiscWithHoles : W.IsDiscWithHoles
  y : W.BoundaryLoop ε
  z : W.BoundaryLoop μ
  t : W.BoundaryLoop ν
  nodup : [y.toFun 0, z.toFun 0, t.toFun 0].Nodup
  range_union : range y.toFun ∪ range z.toFun ∪ range t.toFun = (𝓡∂ (1 + 1)).boundary W.W
  disjoint_range_yz : Disjoint (range y.toFun) (range z.toFun)
  disjoint_range_yt : Disjoint (range y.toFun) (range t.toFun)
  disjoint_range_zt : Disjoint (range z.toFun) (range t.toFun)
  ty : Path (t.toFun 0) (y.toFun 0)
  tz : Path (t.toFun 0) (z.toFun 0)
  ty_injective : Function.Injective ty
  tz_injective : Function.Injective tz
  ty_boundary : ∀ s, ty s ∈ (𝓡∂ (1 + 1)).boundary W.W → s = 0 ∨ s = 1
  tz_boundary : ∀ s, tz s ∈ (𝓡∂ (1 + 1)).boundary W.W → s = 0 ∨ s = 1
  ty_tz : range ty ∩ range tz ⊆ {t.toFun 0}
  homotopic : t.loop.Homotopic (loopPow ν ((ty.trans ((loopPow (-ε) y.loop).trans ty.symm)).trans
    (tz.trans ((loopPow (-μ) z.loop).trans tz.symm))))
  loopClass_y : y.loopClass = α
  loopClass_z : z.loopClass = β
  pathClass_ty : pathClass W.charMap ty t.charMap_zero y.charMap_zero = ρ
  pathClass_tz : pathClass W.charMap tz t.charMap_zero z.charMap_zero = δ

end XSurface

/-- A disc with two holes `D−−+(α, β; 1, 1)` over the loop `q`: incoming base `Y ⊔ Z` along loops
`pY`, `pZ`, outgoing base identified with `q`, boundary circles matching the parametrisations. The
homomorphism of such a surface is the product of the algebra of the theory, which is stated in
`CrossedGroupAlgebraCat.Realization`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §4.7 (Algebra L), unnumbered.
Catalogue: qt-con-the-associative-unital-algebra-l-l-underlying-a-1-1-dimensio. -/
structure PantsOver (α β : Concat X x) (q : LoopIndex.{u} X x) where
  W : XSurface.{u} X x
  P : W.PantsType (-1) (-1) 1 α β 1 1
  pY : LoopIndex.{u} X x
  pZ : LoopIndex.{u} X x
  D : pY.1.DisjointUnion pZ.1 W.xBase₀
  e : q.1.XHomeomorph W.xBase₁
  y_eq : P.y.toFun = W.incl₀ ∘ D.i ∘ pY.2.toFun
  z_eq : P.z.toFun = W.incl₀ ∘ D.j ∘ pZ.2.toFun
  t_eq : P.t.toFun = W.incl₁ ∘ e.toDiffeomorph ∘ q.2.toFun

end HQFT

open HQFT

/-- A generalized (1+1)-dimensional HQFT with target the pointed space `(X, x)` over the commutative
ring `K`: the data and axioms of an HQFT (`HQFT X x 1 K`), except that `τ(W)` is defined, and the
axioms on `τ` imposed, only for X-surfaces of genus `0`.  As for HQFTs, the identifications
`A_{M ⊔ N} ≅ A_M ⊗ A_N` respect exchanging and regrouping the pieces of a disjoint union; `X` need
not be path connected, and manifolds and cobordisms are smooth.

See more: standard; turaev-hqft-dimension-2-group-algebras p.30; turaev-hqft-dimension-2-group-algebras p.4
Convention: the axioms (1.2.1)-(1.2.8) of `HQFT`, those on `τ` in genus `0`; in (1.2.7), for every target `X`, the cylinder carries any map that is `g` on both ends and `x` on the segments over base points; manifolds are smooth, `X` need not be path connected; the maps of (1.2.2) are symmetric and associative.
Catalogue: qt-def-generalized-1-1-dimensional-hqft. -/
structure GeneralizedHQFT (X : Type v) [TopologicalSpace X] (x : X) (K : Type w) [CommRing K] where
  /-- The module `A_M` of an X-manifold `M`. -/
  space : XManifold.{u} X x 1 → ModuleCat.{w} K
  /-- The isomorphism `f_# : A_M → A_N` of an X-homeomorphism `f : M → N`. -/
  act : ∀ {M N : XManifold.{u} X x 1}, M.XHomeomorph N → (space M ≃ₗ[K] space N)
  /-- The homomorphism `τ(W)` of an X-surface `W` of genus `0`. -/
  τ : ∀ W : XSurface.{u} X x, W.IsGenusZero → (space W.xBase₀ →ₗ[K] space W.xBase₁)
  projective : ∀ M, Module.Projective K (space M)
  finite : ∀ M, Module.Finite K (space M)
  act_comp : ∀ {M N L : XManifold.{u} X x 1} (f : M.XHomeomorph N) (g : N.XHomeomorph L)
    (h : M.XHomeomorph L), (∀ m, h.toDiffeomorph m = g.toDiffeomorph (f.toDiffeomorph m)) →
    act h = (act f).trans (act g)
  act_isotopic : ∀ {M N : XManifold.{u} X x 1} (f g : M.XHomeomorph N), f.Isotopic g → act f = act g
  /-- The identification `A_{M ⊔ N} ≅ A_M ⊗ A_N`. -/
  tensorIso : ∀ {M N L : XManifold.{u} X x 1}, M.DisjointUnion N L →
    (space L ≃ₗ[K] space M ⊗[K] space N)
  tensorIso_natural : ∀ {M N L M' N' L' : XManifold.{u} X x 1} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') (f : M.XHomeomorph M') (g : N.XHomeomorph N')
    (h : L.XHomeomorph L'), (∀ m, h.toDiffeomorph (D.i m) = D'.i (f.toDiffeomorph m)) →
    (∀ m, h.toDiffeomorph (D.j m) = D'.j (g.toDiffeomorph m)) →
    (tensorIso D').toLinearMap ∘ₗ (act h).toLinearMap =
      TensorProduct.map (act f).toLinearMap (act g).toLinearMap ∘ₗ (tensorIso D).toLinearMap
  /-- Symmetry: for `L = M ⊔ N = N ⊔ M`, the second identification is the first one followed
  by the flip `A_M ⊗ A_N ≅ A_N ⊗ A_M`. -/
  tensorIso_swap : ∀ {M N L : XManifold.{u} X x 1} (D : M.DisjointUnion N L)
    (D' : N.DisjointUnion M L), (∀ m, D'.i m = D.j m) → (∀ m, D'.j m = D.i m) →
    (tensorIso D').toLinearMap =
      (TensorProduct.comm K (space M) (space N)).toLinearMap ∘ₗ (tensorIso D).toLinearMap
  /-- Associativity: for `L = (M ⊔ N) ⊔ P = M ⊔ (N ⊔ P)`, the two identifications
  `A_L ≅ A_M ⊗ (A_N ⊗ A_P)` agree. -/
  tensorIso_assoc : ∀ {M N P MN NP L : XManifold.{u} X x 1} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion P L) (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L),
    (∀ m, D₂.i (D₁.i m) = E₂.i m) → (∀ m, D₂.i (D₁.j m) = E₂.j (E₁.i m)) →
    (∀ m, D₂.j m = E₂.j (E₁.j m)) →
    (TensorProduct.assoc K (space M) (space N) (space P)).toLinearMap ∘ₗ
        TensorProduct.map (tensorIso D₁).toLinearMap LinearMap.id ∘ₗ
          (tensorIso D₂).toLinearMap =
      TensorProduct.map LinearMap.id (tensorIso E₁).toLinearMap ∘ₗ (tensorIso E₂).toLinearMap
  /-- The identification `A_∅ = K`. -/
  unitIso : ∀ M : XManifold.{u} X x 1, IsEmpty M.M → (space M ≃ₗ[K] K)
  tensorIso_unit_right : ∀ {M N L : XManifold.{u} X x 1} (D : M.DisjointUnion N L)
    (hN : IsEmpty N.M) (e : M.XHomeomorph L), (∀ m, e.toDiffeomorph m = D.i m) →
    (TensorProduct.rid K (space M)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (unitIso N hN).toLinearMap ∘ₗ (tensorIso D).toLinearMap =
      (act e).symm.toLinearMap
  tensorIso_unit_left : ∀ {M N L : XManifold.{u} X x 1} (D : M.DisjointUnion N L)
    (hM : IsEmpty M.M) (e : N.XHomeomorph L), (∀ m, e.toDiffeomorph m = D.j m) →
    (TensorProduct.lid K (space N)).toLinearMap ∘ₗ
        TensorProduct.map (unitIso M hM).toLinearMap LinearMap.id ∘ₗ (tensorIso D).toLinearMap =
      (act e).symm.toLinearMap
  τ_natural : ∀ {W W' : XSurface.{u} X x} (F : W.XHomeomorph W') hW hW',
    τ W' hW' ∘ₗ (act F.base₀).toLinearMap = (act F.base₁).toLinearMap ∘ₗ τ W hW
  τ_disjointUnion : ∀ {W₁ W₂ W : XSurface.{u} X x} (D : W₁.DisjointUnion W₂ W) h₁ h₂ h,
    (tensorIso D.base₁).toLinearMap ∘ₗ τ W h =
      TensorProduct.map (τ W₁ h₁) (τ W₂ h₂) ∘ₗ (tensorIso D.base₀).toLinearMap
  τ_gluing : ∀ {W₀ W₁ W : XSurface.{u} X x} (f : W₀.xBase₁.XHomeomorph W₁.xBase₀)
    (G : XCobordism.Gluing W₀ W₁ W f) h₀ h₁ h, τ W h ∘ₗ (act G.base₀).toLinearMap =
      (act G.base₁).toLinearMap ∘ₗ τ W₁ h₁ ∘ₗ (act f).toLinearMap ∘ₗ τ W₀ h₀
  τ_cylinder : ∀ {M : XManifold.{u} X x 1} {W : XSurface.{u} X x} (C : M.Cylinder W) hW,
    τ W hW ∘ₗ (act C.base₀).toLinearMap = (act C.base₁).toLinearMap
  τ_homotopy : ∀ (W : XSurface.{u} X x) (hW : W.IsGenusZero) (g : C(W.W, X))
    (h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x),
    W.charMap.HomotopicRel g ((𝓡∂ (1 + 1)).boundary W.W) →
    ∀ (e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
      (e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁),
    (∀ m, e₀.toDiffeomorph m = m) → (∀ m, e₁.toDiffeomorph m = m) →
    τ (XCobordism.mk W.toCobordism g h₀ h₁) hW ∘ₗ (act e₀).toLinearMap =
      (act e₁).toLinearMap ∘ₗ τ W hW

end
