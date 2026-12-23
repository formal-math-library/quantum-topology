import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Lemmas.HQFT.TensorCoherence
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map

open scoped Manifold ContDiff TensorProduct
open Set CategoryTheory

universe u v v' w

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- `L` is the disjoint union of the X-manifolds `M` and `N`: injective orientation preserving
local diffeomorphisms `i : M → L`, `j : N → L` with complementary images, carrying the base points
onto those of `L` and intertwining the characteristic maps.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, Definition (axioms (1.2.1)-(1.2.8)).
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.3, unnumbered.
Catalogue: qt-def-homotopy-quantum-field-theory. -/
structure XManifold.DisjointUnion (M N L : XManifold.{u} X x n) where
  /-- The inclusion of `M`. -/
  i : M.M → L.M
  /-- The inclusion of `N`. -/
  j : N.M → L.M
  isLocalDiffeomorph_i : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i
  isLocalDiffeomorph_j : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ j
  injective_i : Function.Injective i
  injective_j : Function.Injective j
  isPreserving_i : M.orientation.IsPreserving L.orientation i
  isPreserving_j : N.orientation.IsPreserving L.orientation j
  isCompl_range : IsCompl (range i) (range j)
  basepoints : L.basepoints = i '' M.basepoints ∪ j '' N.basepoints
  charMap_i : ∀ m, L.charMap (i m) = M.charMap m
  charMap_j : ∀ m, L.charMap (j m) = N.charMap m

/-- `W` is the disjoint union of the X-cobordisms `W₁` and `W₂`: injective orientation preserving
local diffeomorphisms with complementary images, intertwining the characteristic maps and
restricting to disjoint union data for the incoming and for the outgoing bases.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, Definition (axioms (1.2.1)-(1.2.8)).
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.3, unnumbered.
Catalogue: qt-def-homotopy-quantum-field-theory. -/
structure XCobordism.DisjointUnion (W₁ W₂ W : XCobordism.{u} X x n) where
  /-- The inclusion of `W₁`. -/
  i : W₁.W → W.W
  /-- The inclusion of `W₂`. -/
  j : W₂.W → W.W
  isLocalDiffeomorph_i : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ i
  isLocalDiffeomorph_j : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j
  injective_i : Function.Injective i
  injective_j : Function.Injective j
  isPreserving_i : W₁.orientation.IsPreserving W.orientation i
  isPreserving_j : W₂.orientation.IsPreserving W.orientation j
  isCompl_range : IsCompl (range i) (range j)
  charMap_i : ∀ w, W.charMap (i w) = W₁.charMap w
  charMap_j : ∀ w, W.charMap (j w) = W₂.charMap w
  /-- The disjoint union data of the incoming bases. -/
  base₀ : XManifold.DisjointUnion W₁.xBase₀ W₂.xBase₀ W.xBase₀
  /-- The disjoint union data of the outgoing bases. -/
  base₁ : XManifold.DisjointUnion W₁.xBase₁ W₂.xBase₁ W.xBase₁
  incl₀_i : ∀ m, i (W₁.incl₀ m) = W.incl₀ (base₀.i m)
  incl₀_j : ∀ m, j (W₂.incl₀ m) = W.incl₀ (base₀.j m)
  incl₁_i : ∀ m, i (W₁.incl₁ m) = W.incl₁ (base₁.i m)
  incl₁_j : ∀ m, j (W₂.incl₁ m) = W.incl₁ (base₁.j m)

/-- `W` is a cylinder `(M × [0, 1], F)` over the X-manifold `(M, g)`: a diffeomorphism
`M × [0, 1] ≃ W` sending `M × 0`, `M × 1` onto the bases (via X-homeomorphisms `M ≅ ∂₀W`,
`M ≅ ∂₁W`, which force `F|M×0 = F|M×1 = g`), along which the characteristic map `F` of `W` is
constant equal to `x` on every base point segment `m × [0, 1]`. `F` is otherwise arbitrary.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, Definition (axioms (1.2.1)-(1.2.8)).
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.3, unnumbered.
Catalogue: qt-def-homotopy-quantum-field-theory. -/
structure XManifold.Cylinder (M : XManifold.{u} X x n) (W : XCobordism.{u} X x n) where
  /-- The product structure. -/
  toDiffeomorph : (M.M × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯ W.W
  /-- The identification of `M × 0` with the incoming base. -/
  base₀ : M.XHomeomorph W.xBase₀
  /-- The identification of `M × 1` with the outgoing base. -/
  base₁ : M.XHomeomorph W.xBase₁
  zero : ∀ m, toDiffeomorph (m, ⟨0, le_rfl, zero_le_one⟩) = W.incl₀ (base₀.toDiffeomorph m)
  one : ∀ m, toDiffeomorph (m, ⟨1, zero_le_one, le_rfl⟩) = W.incl₁ (base₁.toDiffeomorph m)
  charMap_basepoint : ∀ p ∈ M.basepoints, ∀ t, W.charMap (toDiffeomorph (p, t)) = x

/-- Two X-homeomorphisms are isotopic through X-homeomorphisms: a continuous map `M × [0, 1] → N`
that is the one at `0` and the other at `1` and every stage of which is an X-homeomorphism.

See more: turaev-hqft-dimension-2-group-algebras p.4
Convention: the family is continuous, as in the topological category of §1.1; its stages are X-homeomorphisms, here the smooth ones, that is orientation preserving diffeomorphisms over `X` that keep the base points. A smooth isotopy through them is one.
Catalogue: qt-def-homotopy-quantum-field-theory. -/
def XManifold.XHomeomorph.Isotopic {M N : XManifold.{u} X x n} (f g : M.XHomeomorph N) : Prop :=
  ∃ F : M.M × Icc (0 : ℝ) 1 → N.M, Continuous F ∧
    (∀ m, F (m, 0) = f.toDiffeomorph m) ∧ (∀ m, F (m, 1) = g.toDiffeomorph m) ∧
    ∀ t, ∃ h : M.XHomeomorph N, ∀ m, h.toDiffeomorph m = F (m, t)

variable (X x n) (K : Type w) [CommRing K]

/-- The assignments of a homotopy quantum field theory, with no axiom imposed: a module `A_M` for
every X-manifold `M`, a linear isomorphism `f_#` for every X-homeomorphism `f`, and a linear map
`τ(W) : A_{∂₀W} → A_{∂₁W}` for every X-cobordism `W`.  An `HQFT` is such data together with the
axioms (1.2.1)–(1.2.8) and the finiteness and projectivity of every `A_M`.

See more: turaev-hqft-dimension-2-group-algebras p.4
Convention: the three assignments that precede the axioms, over arbitrary `K`-modules, so that sums, duals and rescalings of data can be formed before finiteness is known; manifolds, cobordisms and homeomorphisms are the smooth ones (§1.1 allows the smooth category). -/
structure Data where
  /-- The module `A_M`. -/
  space : XManifold.{u} X x n → ModuleCat.{w} K
  /-- The isomorphism `f_# : A_M → A_N`. -/
  act : ∀ {M N : XManifold.{u} X x n}, M.XHomeomorph N → (space M ≃ₗ[K] space N)
  /-- The homomorphism `τ(W)`. -/
  τ : ∀ W : XCobordism.{u} X x n, space W.xBase₀ →ₗ[K] space W.xBase₁

end HQFT

open HQFT

/-- A homotopy quantum field theory of dimension `n + 1` with target the pointed space `(X, x)`
over the commutative ring `K`: finitely generated projective modules `A_M` with actions `f_#` and
operators `τ(W)`, and identifications `A_{M ⊔ N} ≅ A_M ⊗ A_N` and `A_∅ ≅ K`, subject to the axioms
(1.2.1)–(1.2.8).  These are in turn: functoriality and invariance under isotopy of `f_#`,
naturality of the identifications, the unit, naturality of `τ`, disjoint unions, gluing, cylinders
and invariance under homotopy relative to the boundary.  The identifications are those of a
symmetric monoidal theory: they respect exchanging and regrouping the pieces of a disjoint union.

See more: turaev-hqft-dimension-2-group-algebras p.3
See more: turaev-hqft-dimension-2-group-algebras p.4; turaev-hqft-dimension-2-group-algebras p.4
Convention: the smooth category, as §1.1 allows: smooth oriented manifolds, orientation preserving diffeomorphisms; `X` need not be path connected; (1.2.3) reads `A_{M ⊔ ∅} = A_M ⊗ K = A_M`, same on the left; the maps of (1.2.2) are symmetric and associative up to those of `⊗`, as usual for a TQFT. -/
structure HQFT (X : Type v) [TopologicalSpace X] (x : X) (n : ℕ) (K : Type w) [CommRing K] where
  /-- The module `A_M` of an X-manifold `M`. -/
  space : XManifold.{u} X x n → ModuleCat.{w} K
  /-- The isomorphism `f_# : A_M → A_N` of an X-homeomorphism `f : M → N`. -/
  act : ∀ {M N : XManifold.{u} X x n}, M.XHomeomorph N → (space M ≃ₗ[K] space N)
  /-- The homomorphism `τ(W)` of an X-cobordism `W`. -/
  τ : ∀ W : XCobordism.{u} X x n, space W.xBase₀ →ₗ[K] space W.xBase₁
  projective : ∀ M, Module.Projective K (space M)
  finite : ∀ M, Module.Finite K (space M)
  act_comp : ∀ {M N L : XManifold.{u} X x n} (f : M.XHomeomorph N) (g : N.XHomeomorph L)
    (h : M.XHomeomorph L), (∀ m, h.toDiffeomorph m = g.toDiffeomorph (f.toDiffeomorph m)) →
    act h = (act f).trans (act g)
  act_isotopic : ∀ {M N : XManifold.{u} X x n} (f g : M.XHomeomorph N), f.Isotopic g →
    act f = act g
  /-- The identification `A_{M ⊔ N} ≅ A_M ⊗ A_N`. -/
  tensorIso : ∀ {M N L : XManifold.{u} X x n}, M.DisjointUnion N L →
    (space L ≃ₗ[K] space M ⊗[K] space N)
  tensorIso_natural : ∀ {M N L M' N' L' : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') (f : M.XHomeomorph M') (g : N.XHomeomorph N')
    (h : L.XHomeomorph L'), (∀ m, h.toDiffeomorph (D.i m) = D'.i (f.toDiffeomorph m)) →
    (∀ m, h.toDiffeomorph (D.j m) = D'.j (g.toDiffeomorph m)) →
    (tensorIso D').toLinearMap ∘ₗ (act h).toLinearMap =
      TensorProduct.map (act f).toLinearMap (act g).toLinearMap ∘ₗ (tensorIso D).toLinearMap
  /-- Symmetry: for `L = M ⊔ N = N ⊔ M`, the second identification is the first one followed
  by the flip `A_M ⊗ A_N ≅ A_N ⊗ A_M`. -/
  tensorIso_swap : ∀ {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (D' : N.DisjointUnion M L), (∀ m, D'.i m = D.j m) → (∀ m, D'.j m = D.i m) →
    (tensorIso D').toLinearMap =
      (TensorProduct.comm K (space M) (space N)).toLinearMap ∘ₗ (tensorIso D).toLinearMap
  /-- Associativity: for `L = (M ⊔ N) ⊔ P = M ⊔ (N ⊔ P)`, the two identifications
  `A_L ≅ A_M ⊗ (A_N ⊗ A_P)` agree. -/
  tensorIso_assoc : ∀ {M N P MN NP L : XManifold.{u} X x n} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion P L) (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L),
    (∀ m, D₂.i (D₁.i m) = E₂.i m) → (∀ m, D₂.i (D₁.j m) = E₂.j (E₁.i m)) →
    (∀ m, D₂.j m = E₂.j (E₁.j m)) →
    (TensorProduct.assoc K (space M) (space N) (space P)).toLinearMap ∘ₗ
        TensorProduct.map (tensorIso D₁).toLinearMap LinearMap.id ∘ₗ
          (tensorIso D₂).toLinearMap =
      TensorProduct.map LinearMap.id (tensorIso E₁).toLinearMap ∘ₗ (tensorIso E₂).toLinearMap
  /-- The identification `A_∅ = K`. -/
  unitIso : ∀ M : XManifold.{u} X x n, IsEmpty M.M → (space M ≃ₗ[K] K)
  /-- Right unitality: for `L = M ⊔ N` with `N` empty, `A_L ≅ A_M ⊗ A_N ≅ A_M ⊗ K ≅ A_M` is
  `e_#⁻¹` for the X-homeomorphism `e : M → L` with underlying map the inclusion of `M`. -/
  tensorIso_unit_right : ∀ {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (hN : IsEmpty N.M) (e : M.XHomeomorph L), (∀ m, e.toDiffeomorph m = D.i m) →
    (TensorProduct.rid K (space M)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (unitIso N hN).toLinearMap ∘ₗ (tensorIso D).toLinearMap =
      (act e).symm.toLinearMap
  /-- Left unitality: for `L = M ⊔ N` with `M` empty, `A_L ≅ A_M ⊗ A_N ≅ K ⊗ A_N ≅ A_N` is
  `e_#⁻¹` for the X-homeomorphism `e : N → L` with underlying map the inclusion of `N`. -/
  tensorIso_unit_left : ∀ {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (hM : IsEmpty M.M) (e : N.XHomeomorph L), (∀ m, e.toDiffeomorph m = D.j m) →
    (TensorProduct.lid K (space N)).toLinearMap ∘ₗ
        TensorProduct.map (unitIso M hM).toLinearMap LinearMap.id ∘ₗ (tensorIso D).toLinearMap =
      (act e).symm.toLinearMap
  τ_natural : ∀ {W W' : XCobordism.{u} X x n} (F : W.XHomeomorph W'),
    τ W' ∘ₗ (act F.base₀).toLinearMap = (act F.base₁).toLinearMap ∘ₗ τ W
  τ_disjointUnion : ∀ {W₁ W₂ W : XCobordism.{u} X x n} (D : W₁.DisjointUnion W₂ W),
    (tensorIso D.base₁).toLinearMap ∘ₗ τ W =
      TensorProduct.map (τ W₁) (τ W₂) ∘ₗ (tensorIso D.base₀).toLinearMap
  τ_gluing : ∀ {W₀ W₁ W : XCobordism.{u} X x n} (f : W₀.xBase₁.XHomeomorph W₁.xBase₀)
    (G : XCobordism.Gluing W₀ W₁ W f), τ W ∘ₗ (act G.base₀).toLinearMap =
      (act G.base₁).toLinearMap ∘ₗ τ W₁ ∘ₗ (act f).toLinearMap ∘ₗ τ W₀
  τ_cylinder : ∀ {M : XManifold.{u} X x n} {W : XCobordism.{u} X x n} (C : M.Cylinder W),
    τ W ∘ₗ (act C.base₀).toLinearMap = (act C.base₁).toLinearMap
  τ_homotopy : ∀ (W : XCobordism.{u} X x n) (g : C(W.W, X))
    (h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x),
    W.charMap.HomotopicRel g ((𝓡∂ (n + 1)).boundary W.W) →
    ∀ (e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
      (e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁),
    (∀ m, e₀.toDiffeomorph m = m) → (∀ m, e₁.toDiffeomorph m = m) →
    τ (XCobordism.mk W.toCobordism g h₀ h₁) ∘ₗ (act e₀).toLinearMap =
      (act e₁).toLinearMap ∘ₗ τ W

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [CommRing K]

/-- The assignments of a theory, without their laws. -/
abbrev toData (H : HQFT.{u} X x n K) : Data.{u} X x n K where
  space := H.space
  act := H.act
  τ := H.τ

/-- A morphism `(A, τ) → (A', τ')` in `Q_{n+1}(X, x)`: homomorphisms `ρ_M : A_M → A'_M`
commuting with the actions of X-homeomorphisms and with `τ`, with `ρ_{M ⊔ N} = ρ_M ⊗ ρ_N` and
`ρ_∅ = id_K` under the structural identifications.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, unnumbered.
Catalogue: qt-def-category-of-d-1-dimensional-hqft-s-with-target-x. -/
@[ext]
structure Hom (H H' : HQFT.{u} X x n K) where
  /-- The component `ρ_M`. -/
  app : ∀ M, H.space M →ₗ[K] H'.space M
  app_act : ∀ {M N : XManifold.{u} X x n} (f : M.XHomeomorph N),
    app N ∘ₗ (H.act f).toLinearMap = (H'.act f).toLinearMap ∘ₗ app M
  app_tensor : ∀ {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L),
    (H'.tensorIso D).toLinearMap ∘ₗ app L =
      TensorProduct.map (app M) (app N) ∘ₗ (H.tensorIso D).toLinearMap
  app_unit : ∀ M (h : IsEmpty M.M), (H'.unitIso M h).toLinearMap ∘ₗ app M =
    (H.unitIso M h).toLinearMap
  app_τ : ∀ W, app W.xBase₁ ∘ₗ H.τ W = H'.τ W ∘ₗ app W.xBase₀

/-- The category `Q_{n+1}(X, x)` of `(n+1)`-dimensional HQFTs with target `(X, x)`.
`Q_{n+1}(X, x)` is taken here over smooth X-manifolds and diffeomorphisms, one of the categories
that §1.1 allows. `X` is not assumed path-connected; a user that needs path-connectedness carries
it as its own hypothesis. `tensorIso` and `unitIso` are data of
the objects, preserved by morphisms (`Hom.app_tensor`, `Hom.app_unit`).
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, unnumbered.
Catalogue: qt-def-category-of-d-1-dimensional-hqft-s-with-target-x. -/
instance : Category (HQFT.{u} X x n K) where
  Hom := Hom
  id H :=
    { app := fun _ => .id
      app_act := by simp only [LinearMap.id_comp, LinearMap.comp_id, implies_true]
      app_tensor := by
        simp only [LinearMap.comp_id, TensorProduct.map_id, LinearMap.id_comp, implies_true]
      app_unit := by simp only [LinearMap.comp_id, implies_true]
      app_τ := by simp only [LinearMap.id_comp, LinearMap.comp_id, implies_true] }
  comp ρ σ :=
    { app := fun M => Hom.app σ M ∘ₗ Hom.app ρ M
      app_act := fun f => by
        rw [LinearMap.comp_assoc, ρ.app_act, ← LinearMap.comp_assoc, σ.app_act,
          LinearMap.comp_assoc]
      app_tensor := fun D => by
        rw [← LinearMap.comp_assoc, σ.app_tensor, LinearMap.comp_assoc, ρ.app_tensor,
          ← LinearMap.comp_assoc, ← TensorProduct.map_comp]
      app_unit := fun M h => by rw [← LinearMap.comp_assoc, σ.app_unit, ρ.app_unit]
      app_τ := fun W => by
        rw [LinearMap.comp_assoc, ρ.app_τ, ← LinearMap.comp_assoc, σ.app_τ,
          LinearMap.comp_assoc] }
  id_comp _ := Hom.ext (funext fun _ => LinearMap.comp_id _)
  comp_id _ := Hom.ext (funext fun _ => LinearMap.id_comp _)
  assoc _ _ _ := Hom.ext (funext fun _ => LinearMap.comp_assoc _ _ _)

section Pullback

variable {X' : Type v'} [TopologicalSpace X'] {x' : X'} (φ : C(X', X)) (hφ : φ x' = x)

/-- The X-manifold `(M, φ ∘ g)` underlying an `X'`-manifold `(M, g)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.2, unnumbered.
Catalogue: qt-con-pullback-of-an-hqft-along-a-map-of-target-spaces. -/
def _root_.HQFT.XManifold.map (M : XManifold.{u} X' x' n) : XManifold.{u} X x n :=
  { M with
    charMap := φ.comp M.charMap
    charMap_basepoint := fun p hp => by
      rw [ContinuousMap.comp_apply, M.charMap_basepoint p hp, hφ] }

/-- An `X'`-homeomorphism as an X-homeomorphism of the composed X-manifolds.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.2, unnumbered.
Catalogue: qt-con-pullback-of-an-hqft-along-a-map-of-target-spaces. -/
def _root_.HQFT.XManifold.XHomeomorph.map {M N : XManifold.{u} X' x' n} (f : M.XHomeomorph N) :
    (M.map φ hφ).XHomeomorph (N.map φ hφ) :=
  { f with charMap_comp := fun m => congrArg φ (f.charMap_comp m) }

/-- The X-cobordism `(W, φ ∘ g)` underlying an `X'`-cobordism `(W, g)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.2, unnumbered.
Catalogue: qt-con-pullback-of-an-hqft-along-a-map-of-target-spaces. -/
def _root_.HQFT.XCobordism.map (W : XCobordism.{u} X' x' n) : XCobordism.{u} X x n :=
  { W with
    charMap := φ.comp W.charMap
    charMap_basepoint₀ := fun p hp => by
      rw [ContinuousMap.comp_apply, W.charMap_basepoint₀ p hp, hφ]
    charMap_basepoint₁ := fun p hp => by
      rw [ContinuousMap.comp_apply, W.charMap_basepoint₁ p hp, hφ] }

/-- An `X'`-homeomorphism of `X'`-cobordisms as an X-homeomorphism of the composed ones.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.2, unnumbered.
Catalogue: qt-con-pullback-of-an-hqft-along-a-map-of-target-spaces. -/
def _root_.HQFT.XCobordism.XHomeomorph.map {W W' : XCobordism.{u} X' x' n}
    (F : W.XHomeomorph W') : (W.map φ hφ).XHomeomorph (W'.map φ hφ) :=
  { F with
    base₀ := F.base₀.map φ hφ
    base₁ := F.base₁.map φ hφ
    charMap_comp := fun w => congrArg φ (F.charMap_comp w) }

/-- Gluing data of `X'`-cobordisms as gluing data of the composed X-cobordisms.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.2, unnumbered.
Catalogue: qt-con-pullback-of-an-hqft-along-a-map-of-target-spaces. -/
def _root_.HQFT.XCobordism.Gluing.map {W₀ W₁ W : XCobordism.{u} X' x' n}
    {f : W₀.xBase₁.XHomeomorph W₁.xBase₀} (G : XCobordism.Gluing W₀ W₁ W f) :
    XCobordism.Gluing (W₀.map φ hφ) (W₁.map φ hφ) (W.map φ hφ) (f.map φ hφ) :=
  { G with
    base₀ := G.base₀.map φ hφ
    base₁ := G.base₁.map φ hφ
    charMap₀ := fun w => congrArg φ (G.charMap₀ w)
    charMap₁ := fun w => congrArg φ (G.charMap₁ w) }

/-- Disjoint union data of `X'`-manifolds as disjoint union data of the composed X-manifolds.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.2, unnumbered.
Catalogue: qt-con-pullback-of-an-hqft-along-a-map-of-target-spaces. -/
def _root_.HQFT.XManifold.DisjointUnion.map {M N L : XManifold.{u} X' x' n}
    (D : M.DisjointUnion N L) : (M.map φ hφ).DisjointUnion (N.map φ hφ) (L.map φ hφ) :=
  { D with
    charMap_i := fun m => congrArg φ (D.charMap_i m)
    charMap_j := fun m => congrArg φ (D.charMap_j m) }

/-- Disjoint union data of `X'`-cobordisms as disjoint union data of the composed X-cobordisms.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.2, unnumbered.
Catalogue: qt-con-pullback-of-an-hqft-along-a-map-of-target-spaces. -/
def _root_.HQFT.XCobordism.DisjointUnion.map {W₁ W₂ W : XCobordism.{u} X' x' n}
    (D : W₁.DisjointUnion W₂ W) : (W₁.map φ hφ).DisjointUnion (W₂.map φ hφ) (W.map φ hφ) :=
  { D with
    charMap_i := fun w => congrArg φ (D.charMap_i w)
    charMap_j := fun w => congrArg φ (D.charMap_j w)
    base₀ := D.base₀.map φ hφ
    base₁ := D.base₁.map φ hφ }

/-- A cylinder over an `X'`-manifold as a cylinder over the composed X-manifold.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.2, unnumbered.
Catalogue: qt-con-pullback-of-an-hqft-along-a-map-of-target-spaces. -/
def _root_.HQFT.XManifold.Cylinder.map {M : XManifold.{u} X' x' n} {W : XCobordism.{u} X' x' n}
    (C : M.Cylinder W) : (M.map φ hφ).Cylinder (W.map φ hφ) :=
  { C with
    base₀ := C.base₀.map φ hφ
    base₁ := C.base₁.map φ hφ
    charMap_basepoint := fun p hp t => (congrArg φ (C.charMap_basepoint p hp t)).trans hφ }

/-- The pullback `f*(A, τ)` of an HQFT with target `(X, x)` along a pointed map
`φ : (X', x') → (X, x)`: compose all characteristic maps with `φ` and apply `(A, τ)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.2, unnumbered.
Catalogue: qt-con-pullback-of-an-hqft-along-a-map-of-target-spaces. -/
def pullback (H : HQFT.{u} X x n K) : HQFT.{u} X' x' n K where
  space M := H.space (M.map φ hφ)
  act f := H.act (f.map φ hφ)
  τ W := H.τ (W.map φ hφ)
  projective _ := H.projective _
  finite _ := H.finite _
  act_comp f g h hfg := H.act_comp (f.map φ hφ) (g.map φ hφ) (h.map φ hφ) hfg
  act_isotopic _ _ := fun ⟨F, hF, h₀, h₁, ht⟩ => H.act_isotopic _ _
    ⟨F, hF, h₀, h₁, fun t => (ht t).elim fun h hh => ⟨h.map φ hφ, hh⟩⟩
  tensorIso D := H.tensorIso (D.map φ hφ)
  tensorIso_natural D D' f g h hi hj :=
    H.tensorIso_natural (D.map φ hφ) (D'.map φ hφ) (f.map φ hφ) (g.map φ hφ) (h.map φ hφ) hi hj
  tensorIso_swap D D' hi hj := H.tensorIso_swap (D.map φ hφ) (D'.map φ hφ) hi hj
  tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ :=
    H.tensorIso_assoc (D₁.map φ hφ) (D₂.map φ hφ) (E₁.map φ hφ) (E₂.map φ hφ) h₁ h₂ h₃
  unitIso M hM := H.unitIso (M.map φ hφ) hM
  tensorIso_unit_right D hN e he := H.tensorIso_unit_right (D.map φ hφ) hN (e.map φ hφ) he
  tensorIso_unit_left D hM e he := H.tensorIso_unit_left (D.map φ hφ) hM (e.map φ hφ) he
  τ_natural F := H.τ_natural (F.map φ hφ)
  τ_disjointUnion D := H.τ_disjointUnion (D.map φ hφ)
  τ_gluing := fun {W₀ W₁ W} f G => H.τ_gluing (W₀ := W₀.map φ hφ) (W₁ := W₁.map φ hφ)
    (W := W.map φ hφ) (f.map φ hφ) (G.map φ hφ)
  τ_cylinder C := H.τ_cylinder (C.map φ hφ)
  τ_homotopy W g _ _ hg e₀ e₁ he₀ he₁ :=
    H.τ_homotopy (W.map φ hφ) (φ.comp g) _ _ (hg.comp_continuousMap φ) (e₀.map φ hφ)
      (e₁.map φ hφ) he₀ he₁

/-- The pullback functor `f* : Q_{n+1}(X, x) ⥤ Q_{n+1}(X', x')`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.2, unnumbered.
Catalogue: qt-con-pullback-of-an-hqft-along-a-map-of-target-spaces. -/
def pullbackFunctor : HQFT.{u} X x n K ⥤ HQFT.{u} X' x' n K where
  obj H := pullback φ hφ H
  map ρ :=
    { app := fun M => Hom.app ρ (M.map φ hφ)
      app_act := fun f => Hom.app_act ρ (f.map φ hφ)
      app_tensor := fun D => Hom.app_tensor ρ (D.map φ hφ)
      app_unit := fun M h => Hom.app_unit ρ (M.map φ hφ) h
      app_τ := fun W => Hom.app_τ ρ (W.map φ hφ) }
  map_id _ := rfl
  map_comp _ _ := rfl

end Pullback

variable (n K) in
/-- An `(n+1)`-dimensional TQFT for pointed closed oriented `n`-manifolds: an HQFT whose target is
a point, every reference to maps into the target being redundant.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, unnumbered.
Catalogue: qt-con-tqft. -/
abbrev TQFT := HQFT.{u} PUnit.{1} PUnit.unit n K

/-- The underlying TQFT of an HQFT: its restriction to the X-manifolds and X-cobordisms with
constant characteristic map `x`, i.e. the pullback along the inclusion of the base point.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, unnumbered.
Catalogue: qt-con-tqft. -/
def underlyingTQFT (H : HQFT.{u} X x n K) : TQFT.{u} n K :=
  pullback (ContinuousMap.const PUnit x) rfl H

namespace Data

/-- The direct sum `(A ⊕ A', τ ⊕ τ')` of HQFT data: `A_M ⊕ A'_M`, `f_# ⊕ f'_#`, `τ(W) ⊕ τ'(W)`.
This is Turaev's formula taken literally on every X-manifold; it is the direct sum HQFT only on
connected X-manifolds (on `∅` it gives `K ⊕ K`, not `K`).
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, unnumbered.
Catalogue: qt-con-direct-sum-of-tqfts. -/
def directSum (D D' : Data.{u} X x n K) : Data.{u} X x n K where
  space M := ModuleCat.of K (D.space M × D'.space M)
  act f := (D.act f).prodCongr (D'.act f)
  τ W := (D.τ W).prodMap (D'.τ W)

/-- The tensor product `(A ⊗ A', τ ⊗ τ')` of HQFT data: `A_M ⊗_K A'_M`, `f_# ⊗ f'_#`,
`τ(W) ⊗ τ'(W)`. Data only: no identifications and no axioms; the tensor product of two HQFTs is
`HQFT.tensorProd`, whose underlying data this is.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, unnumbered (auxiliary; the printed
notion is `HQFT.tensorProd`).
Catalogue: qt-con-tensor-product-of-tqfts. -/
def tensor (D D' : Data.{u} X x n K) : Data.{u} X x n K where
  space M := ModuleCat.of K (D.space M ⊗[K] D'.space M)
  act f := TensorProduct.congr (D.act f) (D'.act f)
  τ W := TensorProduct.map (D.τ W) (D'.τ W)

/-- The dual `(A*, τ*)` of HQFT data: `A*_M = Hom_K(A_M, K)`, X-homeomorphisms acting by the
transpose of the inverse, and `τ*(W)` the transpose of `τ(-W) : A_{∂₁W} → A_{∂₀W}`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, unnumbered.
Catalogue: qt-con-dual-tqft. -/
def dual (D : Data.{u} X x n K) : Data.{u} X x n K where
  space M := ModuleCat.of K (Module.Dual K (D.space M))
  act f := (D.act f).symm.dualMap
  τ W := (D.τ W.reverse).dualMap

/-- The `k^ρ`-rescaling of HQFT data, for `k ∈ Kˣ` and an integer invariant `ρ` of X-cobordisms:
the same modules and action, and `k^{ρ(W)} τ(W)` on an X-cobordism `W`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.4, unnumbered.
Catalogue: qt-con-k-rescaling-of-an-hqft. -/
def rescale (k : Kˣ) (ρ : XCobordism.{u} X x n → ℤ) (D : Data.{u} X x n K) :
    Data.{u} X x n K where
  space := D.space
  act := D.act
  τ W := ((k ^ ρ W : Kˣ) : K) • D.τ W

end Data

/-- The tensor product `(A ⊗ A', τ ⊗ τ')` of two HQFTs: the tensor product data `A_M ⊗_K A'_M`,
`f_# ⊗ f'_#`, `τ(W) ⊗ τ'(W)`, with `A_{M ⊔ N} ⊗ A'_{M ⊔ N} ≅ (A_M ⊗ A_N) ⊗ (A'_M ⊗ A'_N) ≅
(A_M ⊗ A'_M) ⊗ (A_N ⊗ A'_N)` and `A_∅ ⊗ A'_∅ ≅ K ⊗ K ≅ K`. The action `f_# ⊗ f'_#` and the two
identifications are ours; the source says only that the tensor product is defined as the direct
sum, with `⊗` for `⊕`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.2, unnumbered.
Catalogue: qt-con-tensor-product-of-tqfts. -/
def tensorProd (H H' : HQFT.{u} X x n K) : HQFT.{u} X x n K where
  space M := ModuleCat.of K (H.space M ⊗[K] H'.space M)
  act f := TensorProduct.congr (H.act f) (H'.act f)
  τ W := TensorProduct.map (H.τ W) (H'.τ W)
  projective M :=
    have := H.projective M; have := H'.projective M
    inferInstanceAs (Module.Projective K (H.space M ⊗[K] H'.space M))
  finite M := ⟨by
    obtain ⟨s, hs⟩ := (H.finite M).fg_top
    obtain ⟨t, ht⟩ := (H'.finite M).fg_top
    change (⊤ : Submodule K (H.space M ⊗[K] H'.space M)).FG
    rw [← TensorProduct.map₂_mk_top_top_eq_top, ← hs, ← ht, Submodule.map₂_span_span]
    exact Submodule.fg_span (s.finite_toSet.image2 _ t.finite_toSet)⟩
  act_comp f g h hfg := by
    change TensorProduct.congr (H.act h) (H'.act h) =
      (TensorProduct.congr (H.act f) (H'.act f)).trans (TensorProduct.congr (H.act g) (H'.act g))
    rw [H.act_comp f g h hfg, H'.act_comp f g h hfg, TensorProduct.congr_trans]
  act_isotopic f g hfg := by
    change TensorProduct.congr (H.act f) (H'.act f) = TensorProduct.congr (H.act g) (H'.act g)
    rw [H.act_isotopic f g hfg, H'.act_isotopic f g hfg]
  tensorIso D := (TensorProduct.congr (H.tensorIso D) (H'.tensorIso D)).trans
    (TensorProduct.tensorTensorTensorComm K _ _ _ _)
  tensorIso_natural D D' f g h hi hj := by
    change (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
        TensorProduct.map (H.tensorIso D').toLinearMap (H'.tensorIso D').toLinearMap ∘ₗ
          TensorProduct.map (H.act h).toLinearMap (H'.act h).toLinearMap =
      TensorProduct.map (TensorProduct.map (H.act f).toLinearMap (H'.act f).toLinearMap)
          (TensorProduct.map (H.act g).toLinearMap (H'.act g).toLinearMap) ∘ₗ
        (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
          TensorProduct.map (H.tensorIso D).toLinearMap (H'.tensorIso D).toLinearMap
    rw [← TensorProduct.map_comp, H.tensorIso_natural D D' f g h hi hj,
      H'.tensorIso_natural D D' f g h hi hj, TensorProduct.map_comp, ← LinearMap.comp_assoc,
      TensorProduct.tensorTensorTensorComm_comp_map, LinearMap.comp_assoc]
  tensorIso_swap D D' hi hj := by
    change (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
        TensorProduct.map (H.tensorIso D').toLinearMap (H'.tensorIso D').toLinearMap =
      (TensorProduct.comm K _ _).toLinearMap ∘ₗ
        (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
          TensorProduct.map (H.tensorIso D).toLinearMap (H'.tensorIso D).toLinearMap
    rw [H.tensorIso_swap D D' hi hj, H'.tensorIso_swap D D' hi hj, TensorProduct.map_comp,
      ← LinearMap.comp_assoc, TensorProduct.tensorTensorTensorComm_comp_map_comm, LinearMap.comp_assoc]
  tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ := by
    change (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ
        TensorProduct.map ((TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
          TensorProduct.map (H.tensorIso D₁).toLinearMap (H'.tensorIso D₁).toLinearMap)
          LinearMap.id ∘ₗ
        (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
          TensorProduct.map (H.tensorIso D₂).toLinearMap (H'.tensorIso D₂).toLinearMap =
      TensorProduct.map LinearMap.id
          ((TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
            TensorProduct.map (H.tensorIso E₁).toLinearMap (H'.tensorIso E₁).toLinearMap) ∘ₗ
        (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
          TensorProduct.map (H.tensorIso E₂).toLinearMap (H'.tensorIso E₂).toLinearMap
    rw [TensorProduct.tensorTensorTensorComm_assoc_left,
      TensorProduct.tensorTensorTensorComm_assoc_right, H.tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃,
      H'.tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃]
  unitIso M hM := (TensorProduct.congr (H.unitIso M hM) (H'.unitIso M hM)).trans
    (TensorProduct.lid K K)
  tensorIso_unit_right D hN e he := by
    change (TensorProduct.rid K (H.space _ ⊗[K] H'.space _)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          ((TensorProduct.congr (H.unitIso _ hN) (H'.unitIso _ hN)).trans
            (TensorProduct.lid K K)).toLinearMap ∘ₗ
        ((TensorProduct.congr (H.tensorIso D) (H'.tensorIso D)).trans
            (TensorProduct.tensorTensorTensorComm K _ _ _ _)).toLinearMap =
      (TensorProduct.congr (H.act e) (H'.act e)).symm.toLinearMap
    simp only [TensorProduct.congr_symm, LinearEquiv.coe_trans, TensorProduct.toLinearMap_congr]
    rw [← H.tensorIso_unit_right D hN e he, ← H'.tensorIso_unit_right D hN e he]
    refine TensorProduct.ext' fun a b => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul]
    generalize H.tensorIso D a = s
    generalize H'.tensorIso D b = t
    induction s using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | tmul m k =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul m' k' =>
        simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul, smul_eq_mul, TensorProduct.rid_tmul,
          TensorProduct.smul_tmul_smul]
  tensorIso_unit_left D hM e he := by
    change (TensorProduct.lid K (H.space _ ⊗[K] H'.space _)).toLinearMap ∘ₗ
        TensorProduct.map
          ((TensorProduct.congr (H.unitIso _ hM) (H'.unitIso _ hM)).trans
            (TensorProduct.lid K K)).toLinearMap LinearMap.id ∘ₗ
        ((TensorProduct.congr (H.tensorIso D) (H'.tensorIso D)).trans
            (TensorProduct.tensorTensorTensorComm K _ _ _ _)).toLinearMap =
      (TensorProduct.congr (H.act e) (H'.act e)).symm.toLinearMap
    simp only [TensorProduct.congr_symm, LinearEquiv.coe_trans, TensorProduct.toLinearMap_congr]
    rw [← H.tensorIso_unit_left D hM e he, ← H'.tensorIso_unit_left D hM e he]
    refine TensorProduct.ext' fun a b => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul]
    generalize H.tensorIso D a = s
    generalize H'.tensorIso D b = t
    induction s using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | tmul k m =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul k' m' =>
        simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul, smul_eq_mul, TensorProduct.smul_tmul_smul]
  τ_natural F := by
    change TensorProduct.map (H.τ _) (H'.τ _) ∘ₗ
        TensorProduct.map (H.act F.base₀).toLinearMap (H'.act F.base₀).toLinearMap =
      TensorProduct.map (H.act F.base₁).toLinearMap (H'.act F.base₁).toLinearMap ∘ₗ
        TensorProduct.map (H.τ _) (H'.τ _)
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, H.τ_natural F, H'.τ_natural F]
  τ_disjointUnion D := by
    change (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
        TensorProduct.map (H.tensorIso D.base₁).toLinearMap (H'.tensorIso D.base₁).toLinearMap ∘ₗ
          TensorProduct.map (H.τ _) (H'.τ _) =
      TensorProduct.map (TensorProduct.map (H.τ _) (H'.τ _))
          (TensorProduct.map (H.τ _) (H'.τ _)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
          TensorProduct.map (H.tensorIso D.base₀).toLinearMap (H'.tensorIso D.base₀).toLinearMap
    rw [← TensorProduct.map_comp, H.τ_disjointUnion D, H'.τ_disjointUnion D,
      TensorProduct.map_comp, ← LinearMap.comp_assoc,
      TensorProduct.tensorTensorTensorComm_comp_map, LinearMap.comp_assoc]
  τ_gluing f G := by
    change TensorProduct.map (H.τ _) (H'.τ _) ∘ₗ
        TensorProduct.map (H.act G.base₀).toLinearMap (H'.act G.base₀).toLinearMap =
      TensorProduct.map (H.act G.base₁).toLinearMap (H'.act G.base₁).toLinearMap ∘ₗ
        TensorProduct.map (H.τ _) (H'.τ _) ∘ₗ
          TensorProduct.map (H.act f).toLinearMap (H'.act f).toLinearMap ∘ₗ
            TensorProduct.map (H.τ _) (H'.τ _)
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, H.τ_gluing f G, H'.τ_gluing f G]
  τ_cylinder C := by
    change TensorProduct.map (H.τ _) (H'.τ _) ∘ₗ
        TensorProduct.map (H.act C.base₀).toLinearMap (H'.act C.base₀).toLinearMap =
      TensorProduct.map (H.act C.base₁).toLinearMap (H'.act C.base₁).toLinearMap
    rw [← TensorProduct.map_comp, H.τ_cylinder C, H'.τ_cylinder C]
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ := by
    change TensorProduct.map (H.τ _) (H'.τ _) ∘ₗ
        TensorProduct.map (H.act e₀).toLinearMap (H'.act e₀).toLinearMap =
      TensorProduct.map (H.act e₁).toLinearMap (H'.act e₁).toLinearMap ∘ₗ
        TensorProduct.map (H.τ W) (H'.τ W)
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, H.τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁,
      H'.τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁]

end HQFT

end
