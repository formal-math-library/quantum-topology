/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.UnionLaws
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.ExtendedKernel

/-!
# Values of fillings on extended X-surfaces

The orbifold construction of a surgery theory gives a space and an idempotent to every mark of an
extended X-surface and a linear map to every filling of a weighted X-cobordism.  Between the
idempotents this map depends only on the marks; these collared maps transport along isomorphisms
of marks and absorb cylinders.

## Main definitions

* `DefectTQFT.SurgeryHQFT.FillingSystem`: the spaces, idempotents and values with their laws.
* `DefectTQFT.SurgeryHQFT.FillingSystem.collared`: the collared map of a weighted X-cobordism.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology HQFT HQFT.StateSum

universe v w

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- Respecting Lagrangian subspaces depends only on the underlying map. -/
theorem RespectsLagrangian.congr {M N : ExtendedXSurface X x}
    {f g : M.toXManifold.XHomeomorph N.toXManifold} (h : RespectsLagrangian M N f)
    (hfg : ∀ a, g.toDiffeomorph a = f.toDiffeomorph a) : RespectsLagrangian M N g := by
  have e : (⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ : C(M.toXManifold.M, N.toXManifold.M)) =
      ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ := ContinuousMap.ext hfg
  rw [RespectsLagrangian, e]
  exact h

/-- Composites respect Lagrangian subspaces. -/
theorem RespectsLagrangian.trans {M N L : ExtendedXSurface X x}
    {f : M.toXManifold.XHomeomorph N.toXManifold} {g : N.toXManifold.XHomeomorph L.toXManifold}
    (hf : RespectsLagrangian M N f) (hg : RespectsLagrangian N L g)
    {h : M.toXManifold.XHomeomorph L.toXManifold}
    (hh : ∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a)) :
    RespectsLagrangian M L h := by
  have e : (⟨h.toDiffeomorph, h.toDiffeomorph.continuous⟩ : C(M.toXManifold.M, L.toXManifold.M)) =
      (⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ : C(_, _)).comp
        ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ := ContinuousMap.ext hh
  rw [RespectsLagrangian, e, singularCohomologyB.map_comp, Submodule.map_comp, hg]
  exact hf

/-- The weighted cylinder over an extended X-surface: the same Lagrangian subspace on both ends
and weight zero. -/
def weightedCylinder (M : ExtendedXSurface X x) : WeightedXCobordism X x :=
  ⟨M.toXManifold.cylinderCobordism, M.lagrangian, M.isLagrangian, M.lagrangian, M.isLagrangian, 0⟩

/-- A weighted X-cobordism with another map, sending the base points to the base point. -/
def withCharMap (W : WeightedXCobordism X x) (g : C(W.toXCobordism.W, X))
    (g₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (g₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x) :
    WeightedXCobordism X x :=
  ⟨HQFT.XCobordism.mk W.toXCobordism.toCobordism g g₀ g₁, W.lagrangian₀, W.isLagrangian₀,
    W.lagrangian₁, W.isLagrangian₁, W.weight⟩

variable (X x) (K : Type w) [Field K]

/-- Spaces and idempotents of marks of extended X-surfaces, linear maps of fillings of weighted
X-cobordisms, and their laws.  If the proposition `free` holds, Lagrangian subspaces and weights
do not matter. -/
structure FillingSystem where
  /-- If this holds, Lagrangian subspaces and weights do not matter. -/
  free : Prop
  /-- The space of a mark of an extended X-surface. -/
  Space : ∀ M : ExtendedXSurface X x, Mark x M.toXManifold → Type w
  /-- The addition of the space of a mark. -/
  group : ∀ (M : ExtendedXSurface X x) (m : Mark x M.toXManifold), AddCommGroup (Space M m)
  /-- The scalar action on the space of a mark. -/
  module : ∀ (M : ExtendedXSurface X x) (m : Mark x M.toXManifold), Module K (Space M m)
  finite : ∀ (M : ExtendedXSurface X x) (m : Mark x M.toXManifold),
    Module.Finite K (Space M m)
  /-- The idempotent of a mark. -/
  idem : ∀ (M : ExtendedXSurface X x) (m : Mark x M.toXManifold), Space M m →ₗ[K] Space M m
  /-- The transport along an isomorphism of marks. -/
  transport : ∀ {M N : ExtendedXSurface X x} {f : M.toXManifold.XHomeomorph N.toXManifold}
    {m : Mark x M.toXManifold} {m' : Mark x N.toXManifold}, Mark.Iso f m m' →
    (free ∨ RespectsLagrangian M N f) → (Space M m ≃ₗ[K] Space N m')
  transport_refl : ∀ {M : ExtendedXSurface X x} {m : Mark x M.toXManifold}
    (i : Mark.Iso (XManifold.XHomeomorph.refl M.toXManifold) m m)
    (h : free ∨ RespectsLagrangian M M (XManifold.XHomeomorph.refl M.toXManifold)),
    transport i h = LinearEquiv.refl K (Space M m)
  transport_trans : ∀ {M N L : ExtendedXSurface X x} {f : M.toXManifold.XHomeomorph N.toXManifold}
    {g : N.toXManifold.XHomeomorph L.toXManifold} {h : M.toXManifold.XHomeomorph L.toXManifold}
    {m : Mark x M.toXManifold} {m' : Mark x N.toXManifold} {m'' : Mark x L.toXManifold},
    (∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a)) →
    ∀ (i : Mark.Iso f m m') (j : Mark.Iso g m' m'') (l : Mark.Iso h m m'')
      (hf : free ∨ RespectsLagrangian M N f) (hg : free ∨ RespectsLagrangian N L g)
      (hh : free ∨ RespectsLagrangian M L h),
      transport l hh = (transport i hf).trans (transport j hg)
  transport_idem : ∀ {M N : ExtendedXSurface X x} {f : M.toXManifold.XHomeomorph N.toXManifold}
    {m : Mark x M.toXManifold} {m' : Mark x N.toXManifold} (i : Mark.Iso f m m')
    (h : free ∨ RespectsLagrangian M N f),
    (transport i h).toLinearMap ∘ₗ idem M m = idem N m' ∘ₗ (transport i h).toLinearMap
  /-- The linear map of a filling of a weighted X-cobordism. -/
  value : ∀ (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold}, Filling W.toXCobordism a b →
    Space W.base₀ a →ₗ[K] Space W.base₁ b
  nonempty_filling : ∀ (W : WeightedXCobordism X x) (a : Mark x W.base₀.toXManifold)
    (b : Mark x W.base₁.toXManifold), Nonempty (Filling W.toXCobordism a b)
  value_eq : ∀ (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (Z Z' : Filling W.toXCobordism a b),
    idem W.base₁ b ∘ₗ value W Z ∘ₗ idem W.base₀ a =
      idem W.base₁ b ∘ₗ value W Z' ∘ₗ idem W.base₀ a
  value_collar : ∀ (M : ExtendedXSurface X x) (m : Mark x M.toXManifold),
    ∃ Z : Filling M.toXManifold.cylinderCobordism m m,
      idem M m ∘ₗ (show Space M m →ₗ[K] Space M m from value (weightedCylinder M) Z) ∘ₗ idem M m =
        idem M m
  value_map : ∀ {W W' : WeightedXCobordism X x}
    (F : W.toXCobordism.XHomeomorph W'.toXCobordism)
    (h₀ : free ∨ RespectsLagrangian W.base₀ W'.base₀ F.base₀)
    (h₁ : free ∨ RespectsLagrangian W.base₁ W'.base₁ F.base₁),
    (free ∨ W.weight = W'.weight) →
    ∀ {a : Mark x W.base₀.toXManifold} {b : Mark x W.base₁.toXManifold}
      {a' : Mark x W'.base₀.toXManifold} {b' : Mark x W'.base₁.toXManifold}
      (i : Mark.Iso F.base₀ a a') (j : Mark.Iso F.base₁ b b') (Z : Filling W.toXCobordism a b),
    ∃ Z' : Filling W'.toXCobordism a' b',
      (idem W'.base₁ b' ∘ₗ value W' Z' ∘ₗ idem W'.base₀ a') ∘ₗ
          (transport (M := W.base₀) (N := W'.base₀) i h₀).toLinearMap =
        (transport (M := W.base₁) (N := W'.base₁) j h₁).toLinearMap ∘ₗ
          (idem W.base₁ b ∘ₗ value W Z ∘ₗ idem W.base₀ a)
  value_holonomy : ∀ (W : WeightedXCobordism X x) (g : C(W.toXCobordism.W, X))
    (g₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (g₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x),
    SameHolonomy ((𝓡∂ 3).boundary W.toXCobordism.W) g W.toXCobordism.charMap →
    ∀ (e₀ : W.base₀.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₀.toXManifold)
      (e₁ : W.base₁.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₁.toXManifold),
    (∀ m, e₀.toDiffeomorph m = m) → (∀ m, e₁.toDiffeomorph m = m) →
    ∀ (h₀ : free ∨ RespectsLagrangian W.base₀ (withCharMap W g g₀ g₁).base₀ e₀)
      (h₁ : free ∨ RespectsLagrangian W.base₁ (withCharMap W g g₀ g₁).base₁ e₁)
      {a : Mark x W.base₀.toXManifold} {b : Mark x W.base₁.toXManifold}
      {a' : Mark x (withCharMap W g g₀ g₁).base₀.toXManifold}
      {b' : Mark x (withCharMap W g g₀ g₁).base₁.toXManifold}
      (i : Mark.Iso e₀ a a') (j : Mark.Iso e₁ b b') (Z : Filling W.toXCobordism a b),
    ∃ Z' : Filling (withCharMap W g g₀ g₁).toXCobordism a' b',
      (idem _ b' ∘ₗ value (withCharMap W g g₀ g₁) Z' ∘ₗ idem _ a') ∘ₗ
          (transport i h₀).toLinearMap =
        (transport j h₁).toLinearMap ∘ₗ (idem W.base₁ b ∘ₗ value W Z ∘ₗ idem W.base₀ a)
  value_stack₀ : ∀ (W : WeightedXCobordism X x) {a a' : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (Z : Filling W.toXCobordism a b)
    (A : Filling W.toXCobordism.xBase₀.cylinderCobordism a' a),
    ∃ Z' : Filling W.toXCobordism a' b,
      idem W.base₁ b ∘ₗ value W Z' ∘ₗ idem W.base₀ a' =
        (idem W.base₁ b ∘ₗ value W Z ∘ₗ idem W.base₀ a) ∘ₗ
          (idem W.base₀ a ∘ₗ
            (show Space W.base₀ a' →ₗ[K] Space W.base₀ a from
              value (weightedCylinder W.base₀) A) ∘ₗ idem W.base₀ a')
  value_stack₁ : ∀ (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b b' : Mark x W.base₁.toXManifold} (Z : Filling W.toXCobordism a b)
    (B : Filling W.toXCobordism.xBase₁.cylinderCobordism b b'),
    ∃ Z' : Filling W.toXCobordism a b',
      idem W.base₁ b' ∘ₗ value W Z' ∘ₗ idem W.base₀ a =
        (idem W.base₁ b' ∘ₗ
            (show Space W.base₁ b →ₗ[K] Space W.base₁ b' from
              value (weightedCylinder W.base₁) B) ∘ₗ idem W.base₁ b) ∘ₗ
          (idem W.base₁ b ∘ₗ value W Z ∘ₗ idem W.base₀ a)
  value_glue : ∀ {W₀ W₁ W : WeightedXCobordism X x}
    {f : W₀.toXCobordism.xBase₁.XHomeomorph W₁.toXCobordism.xBase₀}
    (G : HQFT.XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f)
    (h₀ : free ∨ RespectsLagrangian W₀.base₀ W.base₀ G.base₀)
    (h₁ : free ∨ RespectsLagrangian W₁.base₁ W.base₁ G.base₁)
    (hf : free ∨ RespectsLagrangian W₀.base₁ W₁.base₀ f),
    (free ∨ ∃ hf : RespectsLagrangian W₀.base₁ W₁.base₀ f,
      WeightedXCobordism.IsGluing W₀ W₁ W ⟨f, hf⟩ G) →
    ∀ {a : Mark x W₀.base₀.toXManifold} {b : Mark x W₀.base₁.toXManifold}
      {c : Mark x W₁.base₀.toXManifold} {d : Mark x W₁.base₁.toXManifold}
      {a' : Mark x W.base₀.toXManifold} {d' : Mark x W.base₁.toXManifold}
      (i : Mark.Iso G.base₀ a a') (k : Mark.Iso f b c) (j : Mark.Iso G.base₁ d d')
      (Z₀ : Filling W₀.toXCobordism a b) (Z₁ : Filling W₁.toXCobordism c d),
    ∃ Z : Filling W.toXCobordism a' d',
      (idem W.base₁ d' ∘ₗ value W Z ∘ₗ idem W.base₀ a') ∘ₗ
          (transport (M := W₀.base₀) (N := W.base₀) i h₀).toLinearMap =
        (transport (M := W₁.base₁) (N := W.base₁) j h₁).toLinearMap ∘ₗ
          ((idem W₁.base₁ d ∘ₗ value W₁ Z₁ ∘ₗ idem W₁.base₀ c) ∘ₗ
            ((transport (M := W₀.base₁) (N := W₁.base₀) k hf).toLinearMap ∘ₗ
              (idem W₀.base₁ b ∘ₗ value W₀ Z₀ ∘ₗ idem W₀.base₀ a)))
  /-- The space of a union of marks is the tensor product of the spaces. -/
  unionEquiv : ∀ {M N L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold),
    (free ∨ IsDirectSum M N L D) → ∀ (a : Mark x M.toXManifold) (b : Mark x N.toXManifold),
    (Space L (a.union D b) ≃ₗ[K] Space M a ⊗[K] Space N b)
  transport_union : ∀ {M N L M' N' L' : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : free ∨ IsDirectSum M N L D)
    (D' : M'.toXManifold.DisjointUnion N'.toXManifold L'.toXManifold)
    (hD' : free ∨ IsDirectSum M' N' L' D') {f : M.toXManifold.XHomeomorph M'.toXManifold}
    {g : N.toXManifold.XHomeomorph N'.toXManifold} (h : L.toXManifold.XHomeomorph L'.toXManifold)
    (hi : ∀ p, h.toDiffeomorph (D.i p) = D'.i (f.toDiffeomorph p))
    (hj : ∀ p, h.toDiffeomorph (D.j p) = D'.j (g.toDiffeomorph p))
    {a : Mark x M.toXManifold} {b : Mark x N.toXManifold} {a' : Mark x M'.toXManifold}
    {b' : Mark x N'.toXManifold} (i : Mark.Iso f a a') (j : Mark.Iso g b b')
    (hf : free ∨ RespectsLagrangian M M' f) (hg : free ∨ RespectsLagrangian N N' g)
    (hh : free ∨ RespectsLagrangian L L' h),
    (unionEquiv D' hD' a' b').toLinearMap ∘ₗ
        (transport (Mark.Iso.union h hi hj i j) hh).toLinearMap =
      TensorProduct.map (transport i hf).toLinearMap (transport j hg).toLinearMap ∘ₗ
        (unionEquiv D hD a b).toLinearMap
  transport_unionSwap : ∀ {M N L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : free ∨ IsDirectSum M N L D)
    (D' : N.toXManifold.DisjointUnion M.toXManifold L.toXManifold)
    (hD' : free ∨ IsDirectSum N M L D') (hi : ∀ q, D'.i q = D.j q) (hj : ∀ p, D'.j p = D.i p)
    (a : Mark x M.toXManifold) (b : Mark x N.toXManifold)
    (hL : free ∨ RespectsLagrangian L L (XManifold.XHomeomorph.refl L.toXManifold))
    (y : Space L (a.union D b)),
    unionEquiv D' hD' b a (transport (Mark.unionSwap D D' a b hi hj) hL y) =
      TensorProduct.comm K (Space M a) (Space N b) (unionEquiv D hD a b y)
  transport_unionAssoc : ∀ {M N P MN NP L : ExtendedXSurface X x}
    (D₁ : M.toXManifold.DisjointUnion N.toXManifold MN.toXManifold)
    (hD₁ : free ∨ IsDirectSum M N MN D₁)
    (D₂ : MN.toXManifold.DisjointUnion P.toXManifold L.toXManifold)
    (hD₂ : free ∨ IsDirectSum MN P L D₂)
    (E₁ : N.toXManifold.DisjointUnion P.toXManifold NP.toXManifold)
    (hE₁ : free ∨ IsDirectSum N P NP E₁)
    (E₂ : M.toXManifold.DisjointUnion NP.toXManifold L.toXManifold)
    (hE₂ : free ∨ IsDirectSum M NP L E₂)
    (h₁ : ∀ a, D₂.i (D₁.i a) = E₂.i a) (h₂ : ∀ b, D₂.i (D₁.j b) = E₂.j (E₁.i b))
    (h₃ : ∀ c, D₂.j c = E₂.j (E₁.j c)) (a : Mark x M.toXManifold) (b : Mark x N.toXManifold)
    (c : Mark x P.toXManifold)
    (hL : free ∨ RespectsLagrangian L L (XManifold.XHomeomorph.refl L.toXManifold))
    (y : Space L ((a.union D₁ b).union D₂ c)),
    TensorProduct.map LinearMap.id (unionEquiv E₁ hE₁ b c).toLinearMap
        (unionEquiv E₂ hE₂ a (b.union E₁ c)
          (transport (Mark.unionAssoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b c) hL y)) =
      TensorProduct.assoc K (Space M a) (Space N b) (Space P c)
        (TensorProduct.map (unionEquiv D₁ hD₁ a b).toLinearMap LinearMap.id
          (unionEquiv D₂ hD₂ (a.union D₁ b) c y))
  value_union : ∀ {W₁ W₂ W : WeightedXCobordism X x}
    (D : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (h₀ : free ∨ IsDirectSum W₁.base₀ W₂.base₀ W.base₀ D.base₀)
    (h₁ : free ∨ IsDirectSum W₁.base₁ W₂.base₁ W.base₁ D.base₁),
    (free ∨ W.weight = W₁.weight + W₂.weight) →
    ∀ {a₁ : Mark x W₁.base₀.toXManifold} {b₁ : Mark x W₁.base₁.toXManifold}
      {a₂ : Mark x W₂.base₀.toXManifold} {b₂ : Mark x W₂.base₁.toXManifold}
      (Z₁ : Filling W₁.toXCobordism a₁ b₁) (Z₂ : Filling W₂.toXCobordism a₂ b₂),
    ∃ Z : Filling W.toXCobordism (Mark.union (L := W.base₀.toXManifold) D.base₀ a₁ a₂)
        (Mark.union (L := W.base₁.toXManifold) D.base₁ b₁ b₂),
      (unionEquiv (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁ h₁ b₁ b₂).toLinearMap ∘ₗ
          (idem W.base₁ (Mark.union (L := W.base₁.toXManifold) D.base₁ b₁ b₂) ∘ₗ value W Z ∘ₗ
            idem W.base₀ (Mark.union (L := W.base₀.toXManifold) D.base₀ a₁ a₂)) =
        TensorProduct.map (idem W₁.base₁ b₁ ∘ₗ value W₁ Z₁ ∘ₗ idem W₁.base₀ a₁)
            (idem W₂.base₁ b₂ ∘ₗ value W₂ Z₂ ∘ₗ idem W₂.base₀ a₂) ∘ₗ
          (unionEquiv (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀ h₀ a₁ a₂).toLinearMap
  /-- The space of a mark of an empty extended X-surface is the line. -/
  unit : ∀ {M : ExtendedXSurface X x}, IsEmpty M.toXManifold.M → ∀ m : Mark x M.toXManifold,
    Space M m ≃ₗ[K] K
  idem_empty : ∀ {M : ExtendedXSurface X x}, IsEmpty M.toXManifold.M →
    ∀ m : Mark x M.toXManifold, idem M m = LinearMap.id
  unit_transport : ∀ {M N : ExtendedXSurface X x} (hM : IsEmpty M.toXManifold.M)
    (hN : IsEmpty N.toXManifold.M) {f : M.toXManifold.XHomeomorph N.toXManifold}
    {m : Mark x M.toXManifold} {m' : Mark x N.toXManifold} (i : Mark.Iso f m m')
    (h : free ∨ RespectsLagrangian M N f) (y : Space M m),
    unit hN m' (transport i h y) = unit hM m y
  transport_unionEmpty : ∀ {M N L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : free ∨ IsDirectSum M N L D) [IsEmpty N.toXManifold.M]
    (e : M.toXManifold.XHomeomorph L.toXManifold) (he : ∀ a, e.toDiffeomorph a = D.i a)
    (h : free ∨ RespectsLagrangian M L e) (a : Mark x M.toXManifold)
    (b : Mark x N.toXManifold) (y : Space M a),
    unionEquiv D hD a b (transport (Mark.unionEmpty D e he a b) h y) =
      y ⊗ₜ (unit ‹IsEmpty N.toXManifold.M› b).symm 1

namespace FillingSystem

variable {X x K} (Z : FillingSystem.{v, w} X x K)

instance (M : ExtendedXSurface X x) (m : Mark x M.toXManifold) : AddCommGroup (Z.Space M m) :=
  Z.group M m

instance (M : ExtendedXSurface X x) (m : Mark x M.toXManifold) : Module K (Z.Space M m) :=
  Z.module M m

instance (M : ExtendedXSurface X x) (m : Mark x M.toXManifold) :
    Module.Finite K (Z.Space M m) :=
  Z.finite M m

/-- The identity is admissible. -/
theorem admissible_refl (M : ExtendedXSurface X x) :
    Z.free ∨ RespectsLagrangian M M (XManifold.XHomeomorph.refl M.toXManifold) :=
  Or.inr (respectsLagrangian_refl M)

/-- Composites are admissible. -/
theorem admissible_trans {M N L : ExtendedXSurface X x}
    {f : M.toXManifold.XHomeomorph N.toXManifold} {g : N.toXManifold.XHomeomorph L.toXManifold}
    (hf : Z.free ∨ RespectsLagrangian M N f) (hg : Z.free ∨ RespectsLagrangian N L g)
    {h : M.toXManifold.XHomeomorph L.toXManifold}
    (hh : ∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a)) :
    Z.free ∨ RespectsLagrangian M L h := by
  rcases hf with hf | hf
  · exact Or.inl hf
  · rcases hg with hg | hg
    · exact Or.inl hg
    · exact Or.inr (hf.trans hg hh)

/-- Transports compose. -/
theorem transport_transport {M N L : ExtendedXSurface X x}
    {f : M.toXManifold.XHomeomorph N.toXManifold} {g : N.toXManifold.XHomeomorph L.toXManifold}
    {h : M.toXManifold.XHomeomorph L.toXManifold} {m : Mark x M.toXManifold}
    {m' : Mark x N.toXManifold} {m'' : Mark x L.toXManifold}
    (hh' : ∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a))
    (i : Mark.Iso f m m') (j : Mark.Iso g m' m'') (l : Mark.Iso h m m'')
    (hf : Z.free ∨ RespectsLagrangian M N f) (hg : Z.free ∨ RespectsLagrangian N L g)
    (hh : Z.free ∨ RespectsLagrangian M L h) (y : Z.Space M m) :
    Z.transport j hg (Z.transport i hf y) = Z.transport l hh y := by
  rw [Z.transport_trans hh' i j l hf hg hh, LinearEquiv.trans_apply]

/-- The collared map of a weighted X-cobordism between marked bases. -/
def collared (W : WeightedXCobordism X x) (a : Mark x W.base₀.toXManifold)
    (b : Mark x W.base₁.toXManifold) : Z.Space W.base₀ a →ₗ[K] Z.Space W.base₁ b :=
  Z.idem W.base₁ b ∘ₗ Z.value W (Z.nonempty_filling W a b).some ∘ₗ Z.idem W.base₀ a

/-- The collared map of the cylinder between two marks of an extended X-surface. -/
def collar (M : ExtendedXSurface X x) (a b : Mark x M.toXManifold) :
    Z.Space M a →ₗ[K] Z.Space M b :=
  Z.collared (weightedCylinder M) a b

/-- The collared map is computed by every filling. -/
theorem collared_eq {W : WeightedXCobordism X x} {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (F : Filling W.toXCobordism a b) :
    Z.collared W a b = Z.idem W.base₁ b ∘ₗ Z.value W F ∘ₗ Z.idem W.base₀ a :=
  Z.value_eq W _ F

/-- The collared map of a cylinder between a mark and itself is the idempotent. -/
theorem collar_self (M : ExtendedXSurface X x) (m : Mark x M.toXManifold) :
    Z.collar M m m = Z.idem M m := by
  obtain ⟨F, hF⟩ := Z.value_collar M m
  exact (Z.collared_eq (W := weightedCylinder M) F).trans hF

/-- Collared maps follow X-homeomorphisms of cobordisms. -/
theorem collared_map {W W' : WeightedXCobordism X x}
    (F : W.toXCobordism.XHomeomorph W'.toXCobordism)
    (h₀ : Z.free ∨ RespectsLagrangian W.base₀ W'.base₀ F.base₀)
    (h₁ : Z.free ∨ RespectsLagrangian W.base₁ W'.base₁ F.base₁)
    (hw : Z.free ∨ W.weight = W'.weight) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} {a' : Mark x W'.base₀.toXManifold}
    {b' : Mark x W'.base₁.toXManifold} (i : Mark.Iso F.base₀ a a')
    (j : Mark.Iso F.base₁ b b') :
    Z.collared W' a' b' ∘ₗ (Z.transport (M := W.base₀) (N := W'.base₀) i h₀).toLinearMap =
      (Z.transport (M := W.base₁) (N := W'.base₁) j h₁).toLinearMap ∘ₗ Z.collared W a b := by
  obtain ⟨F₁⟩ := Z.nonempty_filling W a b
  obtain ⟨F₂, hF₂⟩ := Z.value_map F h₀ h₁ hw i j F₁
  rw [Z.collared_eq F₁, Z.collared_eq F₂]
  exact hF₂

/-- A cylinder at the incoming end is absorbed. -/
theorem collared_comp_collar (W : WeightedXCobordism X x)
    (a a' : Mark x W.base₀.toXManifold) (b : Mark x W.base₁.toXManifold) :
    Z.collared W a' b ∘ₗ Z.collar W.base₀ a a' = Z.collared W a b := by
  obtain ⟨F⟩ := Z.nonempty_filling W a' b
  obtain ⟨A⟩ := Z.nonempty_filling (weightedCylinder W.base₀) a a'
  obtain ⟨F', hF'⟩ := Z.value_stack₀ W F A
  rw [Z.collared_eq F, Z.collared_eq F', hF', collar,
    Z.collared_eq (W := weightedCylinder W.base₀) A]
  rfl

/-- A cylinder at the outgoing end is absorbed. -/
theorem collar_comp_collared (W : WeightedXCobordism X x) (a : Mark x W.base₀.toXManifold)
    (b b' : Mark x W.base₁.toXManifold) :
    Z.collar W.base₁ b b' ∘ₗ Z.collared W a b = Z.collared W a b' := by
  obtain ⟨F⟩ := Z.nonempty_filling W a b
  obtain ⟨B⟩ := Z.nonempty_filling (weightedCylinder W.base₁) b b'
  obtain ⟨F', hF'⟩ := Z.value_stack₁ W F B
  rw [Z.collared_eq F, Z.collared_eq F', hF', collar,
    Z.collared_eq (W := weightedCylinder W.base₁) B]
  rfl

/-- Cylinders compose. -/
theorem collar_comp_collar (M : ExtendedXSurface X x) (a b c : Mark x M.toXManifold) :
    Z.collar M b c ∘ₗ Z.collar M a b = Z.collar M a c :=
  Z.collared_comp_collar (weightedCylinder M) a b c

end FillingSystem

end DefectTQFT.SurgeryHQFT

end
