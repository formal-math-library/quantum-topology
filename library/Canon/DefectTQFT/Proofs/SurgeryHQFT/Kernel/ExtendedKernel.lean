/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.Lemmas.HQFT.StateSum.Homeomorphs

/-!
# Kernels of theories on extended X-surfaces

A construction of a homotopy quantum field theory with gluing anomaly on marked surfaces gives a
space for every mark of an extended X-surface and linear maps for X-homeomorphisms and for
weighted X-cobordisms between marked bases.  Its laws hold when Lagrangian subspaces and weights
are respected, or always if there is no anomaly.  The space of an extended X-surface is the range
of the idempotent of the identity at a chosen mark.

## Main definitions

* `DefectTQFT.SurgeryHQFT.ExtendedKernel`: spaces and linear maps of marks, with their laws.
* `DefectTQFT.SurgeryHQFT.ExtendedKernel.spaceMap`: an X-homeomorphism on the spaces.
* `DefectTQFT.SurgeryHQFT.ExtendedKernel.cobordismMap`: a weighted X-cobordism on the spaces.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology HQFT

universe v w s

noncomputable section

namespace DefectTQFT.SurgeryHQFT

section Conditions

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- An X-homeomorphism carries the Lagrangian subspace of the source onto that of the target. -/
def RespectsLagrangian (M N : ExtendedXSurface X x)
    (f : M.toXManifold.XHomeomorph N.toXManifold) : Prop :=
  N.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
    ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩) = M.lagrangian

/-- The Lagrangian subspace of a disjoint union is the direct sum of those of the pieces. -/
def IsDirectSum (M N L : ExtendedXSurface X x)
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold) : Prop :=
  L.lagrangian =
    M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩) ⊓
      N.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩)

/-- The identity respects the Lagrangian subspace. -/
theorem respectsLagrangian_refl (M : ExtendedXSurface X x) :
    RespectsLagrangian M M (XManifold.XHomeomorph.refl M.toXManifold) := by
  have h : (⟨(XManifold.XHomeomorph.refl M.toXManifold).toDiffeomorph,
      (XManifold.XHomeomorph.refl M.toXManifold).toDiffeomorph.continuous⟩ :
        C(M.toXManifold.M, M.toXManifold.M)) = ContinuousMap.id M.toXManifold.M := by
    ext a
    rfl
  rw [RespectsLagrangian, h, singularCohomologyB.map_id, Submodule.map_id]

/-- The inverse respects the Lagrangian subspaces. -/
theorem RespectsLagrangian.symm {M N : ExtendedXSurface X x}
    {f : M.toXManifold.XHomeomorph N.toXManifold} (h : RespectsLagrangian M N f) :
    RespectsLagrangian N M f.symm := by
  rw [RespectsLagrangian, ← h, ← Submodule.map_comp, ← singularCohomologyB.map_comp]
  have h' : (⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ : C(_, _)).comp
      ⟨f.symm.toDiffeomorph, f.symm.toDiffeomorph.continuous⟩ =
        ContinuousMap.id N.toXManifold.M := by
    ext a
    exact f.toDiffeomorph.apply_symm_apply a
  rw [h', singularCohomologyB.map_id, Submodule.map_id]

/-- The direct sum does not depend on the order of the pieces. -/
theorem IsDirectSum.symm {M N L : ExtendedXSurface X x}
    {D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold} (h : IsDirectSum M N L D) :
    IsDirectSum N M L D.symm :=
  Eq.trans h (inf_comm _ _)

end Conditions

variable (X : Type v) [TopologicalSpace X] (x : X) (K : Type w) [Field K]

/-- Spaces and linear maps of marks of extended X-surfaces, with the laws that make them a theory
with gluing anomaly and, if the proposition `free` holds, one without. -/
structure ExtendedKernel where
  /-- If this holds, the laws need no condition on Lagrangian subspaces and weights. -/
  free : Prop
  /-- The marks of an extended X-surface. -/
  Mark : ExtendedXSurface X x → Type s
  nonempty : ∀ M, Nonempty (Mark M)
  /-- The space of a mark. -/
  Space : ∀ {M : ExtendedXSurface X x}, Mark M → Type w
  /-- The addition of the space of a mark. -/
  group : ∀ {M : ExtendedXSurface X x} (m : Mark M), AddCommGroup (Space m)
  /-- The scalar action on the space of a mark. -/
  module : ∀ {M : ExtendedXSurface X x} (m : Mark M), Module K (Space m)
  finite : ∀ {M : ExtendedXSurface X x} (m : Mark M), Module.Finite K (Space m)
  /-- The map of an X-homeomorphism from one mark to another. -/
  act : ∀ {M N : ExtendedXSurface X x}, M.toXManifold.XHomeomorph N.toXManifold →
    ∀ (m : Mark M) (m' : Mark N), Space m →ₗ[K] Space m'
  act_comp : ∀ {M N L : ExtendedXSurface X x} (f : M.toXManifold.XHomeomorph N.toXManifold)
    (g : N.toXManifold.XHomeomorph L.toXManifold) (h : M.toXManifold.XHomeomorph L.toXManifold),
    (∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a)) →
    (free ∨ RespectsLagrangian M N f) → (free ∨ RespectsLagrangian N L g) →
    ∀ (m : Mark M) (m' : Mark N) (m'' : Mark L), act h m m'' = act g m' m'' ∘ₗ act f m m'
  act_isotopic : ∀ {M N : ExtendedXSurface X x} (f g : M.toXManifold.XHomeomorph N.toXManifold),
    f.Isotopic g → (free ∨ RespectsLagrangian M N f) → (free ∨ RespectsLagrangian M N g) →
    ∀ (m : Mark M) (m' : Mark N), act f m m' = act g m m'
  /-- The mark of a disjoint union made of marks of the pieces. -/
  union : ∀ {M N L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold),
    (free ∨ IsDirectSum M N L D) → Mark M → Mark N → Mark L
  /-- The space of a union of marks is the tensor product of the spaces. -/
  unionEquiv : ∀ {M N L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : free ∨ IsDirectSum M N L D) (a : Mark M) (b : Mark N),
    Space (union D hD a b) ≃ₗ[K] Space a ⊗[K] Space b
  act_union : ∀ {M N L M' N' L' : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : free ∨ IsDirectSum M N L D)
    (D' : M'.toXManifold.DisjointUnion N'.toXManifold L'.toXManifold)
    (hD' : free ∨ IsDirectSum M' N' L' D') (f : M.toXManifold.XHomeomorph M'.toXManifold)
    (g : N.toXManifold.XHomeomorph N'.toXManifold) (h : L.toXManifold.XHomeomorph L'.toXManifold),
    (∀ a, h.toDiffeomorph (D.i a) = D'.i (f.toDiffeomorph a)) →
    (∀ b, h.toDiffeomorph (D.j b) = D'.j (g.toDiffeomorph b)) →
    (free ∨ RespectsLagrangian M M' f) → (free ∨ RespectsLagrangian N N' g) →
    (free ∨ RespectsLagrangian L L' h) →
    ∀ (a : Mark M) (b : Mark N) (a' : Mark M') (b' : Mark N'),
      (unionEquiv D' hD' a' b').toLinearMap ∘ₗ act h (union D hD a b) (union D' hD' a' b') =
        TensorProduct.map (act f a a') (act g b b') ∘ₗ (unionEquiv D hD a b).toLinearMap
  act_swap : ∀ {M N L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : free ∨ IsDirectSum M N L D)
    (D' : N.toXManifold.DisjointUnion M.toXManifold L.toXManifold)
    (hD' : free ∨ IsDirectSum N M L D'),
    (∀ b, D'.i b = D.j b) → (∀ a, D'.j a = D.i a) →
    ∀ (a : Mark M) (b : Mark N) (y : Space (union D hD a b)),
      unionEquiv D' hD' b a (act (XManifold.XHomeomorph.refl L.toXManifold) _ _ y) =
        TensorProduct.comm K (Space a) (Space b)
          (unionEquiv D hD a b (act (XManifold.XHomeomorph.refl L.toXManifold) _ _ y))
  act_assoc : ∀ {M N P MN NP L : ExtendedXSurface X x}
    (D₁ : M.toXManifold.DisjointUnion N.toXManifold MN.toXManifold)
    (hD₁ : free ∨ IsDirectSum M N MN D₁)
    (D₂ : MN.toXManifold.DisjointUnion P.toXManifold L.toXManifold)
    (hD₂ : free ∨ IsDirectSum MN P L D₂)
    (E₁ : N.toXManifold.DisjointUnion P.toXManifold NP.toXManifold)
    (hE₁ : free ∨ IsDirectSum N P NP E₁)
    (E₂ : M.toXManifold.DisjointUnion NP.toXManifold L.toXManifold)
    (hE₂ : free ∨ IsDirectSum M NP L E₂),
    (∀ a, D₂.i (D₁.i a) = E₂.i a) → (∀ b, D₂.i (D₁.j b) = E₂.j (E₁.i b)) →
    (∀ c, D₂.j c = E₂.j (E₁.j c)) → ∀ (a : Mark M) (b : Mark N) (c : Mark P)
    (y : Space (union D₂ hD₂ (union D₁ hD₁ a b) c)),
      TensorProduct.map LinearMap.id (unionEquiv E₁ hE₁ b c).toLinearMap
          (unionEquiv E₂ hE₂ a (union E₁ hE₁ b c)
            (act (XManifold.XHomeomorph.refl L.toXManifold) _ _ y)) =
        TensorProduct.assoc K (Space a) (Space b) (Space c)
          (TensorProduct.map (unionEquiv D₁ hD₁ a b).toLinearMap LinearMap.id
            (unionEquiv D₂ hD₂ (union D₁ hD₁ a b) c
              (act (XManifold.XHomeomorph.refl L.toXManifold) _ _ y)))
  /-- The space of a mark of an empty extended X-surface is the line. -/
  unit : ∀ {M : ExtendedXSurface X x}, IsEmpty M.toXManifold.M → ∀ m : Mark M, Space m ≃ₗ[K] K
  act_empty : ∀ {M N : ExtendedXSurface X x} (hM : IsEmpty M.toXManifold.M)
    (hN : IsEmpty N.toXManifold.M) (f : M.toXManifold.XHomeomorph N.toXManifold)
    (m : Mark M) (m' : Mark N) (y : Space m), unit hN m' (act f m m' y) = unit hM m y
  act_union_empty : ∀ {M N L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : free ∨ IsDirectSum M N L D) (hN : IsEmpty N.toXManifold.M)
    (e : M.toXManifold.XHomeomorph L.toXManifold), (∀ a, e.toDiffeomorph a = D.i a) →
    (free ∨ RespectsLagrangian M L e) → ∀ (a : Mark M) (b : Mark N) (y : Space a),
      unionEquiv D hD a b (act e a (union D hD a b) y) =
        act (XManifold.XHomeomorph.refl M.toXManifold) a a y ⊗ₜ (unit hN b).symm 1
  /-- The map of a weighted X-cobordism between marked bases. -/
  mat : ∀ (W : WeightedXCobordism X x) (m₀ : Mark W.base₀) (m₁ : Mark W.base₁),
    Space m₀ →ₗ[K] Space m₁
  mat_natural : ∀ {W W' : WeightedXCobordism X x}
    (F : W.toXCobordism.XHomeomorph W'.toXCobordism),
    (free ∨ RespectsLagrangian W.base₀ W'.base₀ F.base₀) →
    (free ∨ RespectsLagrangian W.base₁ W'.base₁ F.base₁) → (free ∨ W.weight = W'.weight) →
    ∀ (a : Mark W.base₀) (b : Mark W.base₁) (a' : Mark W'.base₀) (b' : Mark W'.base₁),
      mat W' a' b' ∘ₗ act (M := W.base₀) (N := W'.base₀) F.base₀ a a' =
        act (M := W.base₁) (N := W'.base₁) F.base₁ b b' ∘ₗ mat W a b
  mat_union : ∀ {W₁ W₂ W : WeightedXCobordism X x}
    (D : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (h₀ : free ∨ IsDirectSum W₁.base₀ W₂.base₀ W.base₀ D.base₀)
    (h₁ : free ∨ IsDirectSum W₁.base₁ W₂.base₁ W.base₁ D.base₁),
    (free ∨ W.weight = W₁.weight + W₂.weight) →
    ∀ (a₁ : Mark W₁.base₀) (b₁ : Mark W₁.base₁) (a₂ : Mark W₂.base₀) (b₂ : Mark W₂.base₁),
    (unionEquiv (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁ h₁ b₁ b₂).toLinearMap ∘ₗ
        mat W (union (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀ h₀ a₁ a₂) (union (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁ h₁ b₁ b₂) =
      TensorProduct.map (mat W₁ a₁ b₁) (mat W₂ a₂ b₂) ∘ₗ
        (unionEquiv (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀ h₀ a₁ a₂).toLinearMap
  mat_gluing : ∀ {W₀ W₁ W : WeightedXCobordism X x}
    (f : W₀.toXCobordism.xBase₁.XHomeomorph W₁.toXCobordism.xBase₀)
    (G : HQFT.XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f),
    (free ∨ RespectsLagrangian W₀.base₀ W.base₀ G.base₀) →
    (free ∨ RespectsLagrangian W₁.base₁ W.base₁ G.base₁) →
    (free ∨ ∃ hf : RespectsLagrangian W₀.base₁ W₁.base₀ f,
      WeightedXCobordism.IsGluing W₀ W₁ W ⟨f, hf⟩ G) →
    ∀ (a : Mark W₀.base₀) (b : Mark W₀.base₁) (c : Mark W₁.base₀) (d : Mark W₁.base₁)
      (a' : Mark W.base₀) (d' : Mark W.base₁),
    mat W a' d' ∘ₗ act (M := W₀.base₀) (N := W.base₀) G.base₀ a a' =
      act (M := W₁.base₁) (N := W.base₁) G.base₁ d d' ∘ₗ
        (mat W₁ c d ∘ₗ (act (M := W₀.base₁) (N := W₁.base₀) f b c ∘ₗ mat W₀ a b))
  mat_cylinder : ∀ {M : ExtendedXSurface X x} {W : WeightedXCobordism X x}
    (C : M.toXManifold.Cylinder W.toXCobordism),
    (free ∨ RespectsLagrangian M W.base₀ C.base₀) →
    (free ∨ RespectsLagrangian M W.base₁ C.base₁) → (free ∨ W.weight = 0) →
    ∀ (m : Mark M) (a : Mark W.base₀) (b : Mark W.base₁),
      mat W a b ∘ₗ act (N := W.base₀) C.base₀ m a = act (N := W.base₁) C.base₁ m b
  mat_homotopy : ∀ (W : WeightedXCobordism X x) (g : C(W.toXCobordism.W, X))
    (h₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x),
    W.toXCobordism.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.toXCobordism.W) →
    ∀ (e₀ : W.base₀.toXManifold.XHomeomorph (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₀.toXManifold)
      (e₁ : W.base₁.toXManifold.XHomeomorph (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₁.toXManifold),
    (∀ m, e₀.toDiffeomorph m = m) → (∀ m, e₁.toDiffeomorph m = m) →
    ∀ (a : Mark W.base₀) (b : Mark W.base₁) (a' : Mark (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₀)
      (b' : Mark (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₁),
      mat (WeightedXCobordism.mk (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁)
          W.lagrangian₀ W.isLagrangian₀ W.lagrangian₁ W.isLagrangian₁ W.weight) a' b' ∘ₗ
        act e₀ a a' = act e₁ b b' ∘ₗ mat W a b

namespace ExtendedKernel

variable {X x K} (Z : ExtendedKernel.{v, w, s} X x K) {M N L : ExtendedXSurface X x}

instance (m : Z.Mark M) : AddCommGroup (Z.Space m) := Z.group m

instance (m : Z.Mark M) : Module K (Z.Space m) := Z.module m

instance (m : Z.Mark M) : Module.Finite K (Z.Space m) := Z.finite m

/-- The chosen mark of an extended X-surface. -/
def mark (M : ExtendedXSurface X x) : Z.Mark M :=
  Classical.choice (Z.nonempty M)

/-- The identity is admissible. -/
theorem admissible_refl (M : ExtendedXSurface X x) :
    Z.free ∨ RespectsLagrangian M M (XManifold.XHomeomorph.refl M.toXManifold) :=
  Or.inr (respectsLagrangian_refl M)

/-- Composites act by composites. -/
theorem act_act (f : M.toXManifold.XHomeomorph N.toXManifold)
    (g : N.toXManifold.XHomeomorph L.toXManifold) (h : M.toXManifold.XHomeomorph L.toXManifold)
    (hh : ∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a))
    (hf : Z.free ∨ RespectsLagrangian M N f) (hg : Z.free ∨ RespectsLagrangian N L g)
    (a : Z.Mark M) (b : Z.Mark N) (c : Z.Mark L) (y : Z.Space a) :
    Z.act g b c (Z.act f a b y) = Z.act h a c y :=
  (LinearMap.congr_fun (Z.act_comp f g h hh hf hg a b c) y).symm

/-- The identity before an X-homeomorphism changes only the mark of the source. -/
theorem act_act_refl (f : M.toXManifold.XHomeomorph N.toXManifold)
    (hf : Z.free ∨ RespectsLagrangian M N f) (a b : Z.Mark M) (c : Z.Mark N) (y : Z.Space a) :
    Z.act f b c (Z.act (XManifold.XHomeomorph.refl M.toXManifold) a b y) = Z.act f a c y :=
  Z.act_act _ f f (fun _ => rfl) (Z.admissible_refl M) hf a b c y

/-- The identity after an X-homeomorphism changes only the mark of the target. -/
theorem refl_act_act (f : M.toXManifold.XHomeomorph N.toXManifold)
    (hf : Z.free ∨ RespectsLagrangian M N f) (a : Z.Mark M) (b c : Z.Mark N) (y : Z.Space a) :
    Z.act (XManifold.XHomeomorph.refl N.toXManifold) b c (Z.act f a b y) = Z.act f a c y :=
  Z.act_act f _ f (fun _ => rfl) hf (Z.admissible_refl N) a b c y

/-- The idempotent of the chosen mark. -/
def idem (M : ExtendedXSurface X x) : Z.Space (Z.mark M) →ₗ[K] Z.Space (Z.mark M) :=
  Z.act (XManifold.XHomeomorph.refl M.toXManifold) _ _

/-- The space of an extended X-surface: the range of its idempotent. -/
def space (M : ExtendedXSurface X x) : Submodule K (Z.Space (Z.mark M)) :=
  LinearMap.range (Z.idem M)

/-- The projection onto the space. -/
def proj (M : ExtendedXSurface X x) : Z.Space (Z.mark M) →ₗ[K] Z.space M :=
  (Z.idem M).rangeRestrict

/-- The idempotent fixes the vectors of the space. -/
theorem idem_coe (y : Z.space M) : Z.idem M y = y := by
  obtain ⟨_, v, rfl⟩ := y
  exact Z.act_act_refl _ (Z.admissible_refl M) _ _ _ _

/-- The projection fixes the vectors of the space. -/
theorem proj_coe (y : Z.space M) : Z.proj M y = y :=
  Subtype.ext (Z.idem_coe y)

/-- An X-homeomorphism on the spaces. -/
def spaceMap (f : M.toXManifold.XHomeomorph N.toXManifold) : Z.space M →ₗ[K] Z.space N :=
  Z.proj N ∘ₗ Z.act f (Z.mark M) (Z.mark N) ∘ₗ (Z.space M).subtype

/-- An X-homeomorphism on the spaces is its map between the chosen marks. -/
theorem coe_spaceMap (f : M.toXManifold.XHomeomorph N.toXManifold)
    (hf : Z.free ∨ RespectsLagrangian M N f) (y : Z.space M) :
    (Z.spaceMap f y : Z.Space (Z.mark N)) = Z.act f (Z.mark M) (Z.mark N) y :=
  Z.refl_act_act f hf _ _ _ _

/-- The inverse is admissible. -/
theorem admissible_symm {f : M.toXManifold.XHomeomorph N.toXManifold}
    (hf : Z.free ∨ RespectsLagrangian M N f) : Z.free ∨ RespectsLagrangian N M f.symm :=
  hf.imp_right RespectsLagrangian.symm

/-- The isomorphism of the spaces given by an X-homeomorphism. -/
def spaceEquiv (f : M.toXManifold.XHomeomorph N.toXManifold)
    (hf : Z.free ∨ RespectsLagrangian M N f) : Z.space M ≃ₗ[K] Z.space N :=
  LinearEquiv.ofLinearMap (Z.spaceMap f) (Z.spaceMap f.symm)
    (LinearMap.ext fun y => Subtype.ext <| by
      rw [LinearMap.comp_apply, LinearMap.id_apply, Z.coe_spaceMap f hf,
        Z.coe_spaceMap f.symm (Z.admissible_symm hf),
        Z.act_act f.symm f (XManifold.XHomeomorph.refl N.toXManifold)
          (fun a => (f.toDiffeomorph.apply_symm_apply a).symm) (Z.admissible_symm hf) hf]
      exact Z.idem_coe y)
    (LinearMap.ext fun y => Subtype.ext <| by
      rw [LinearMap.comp_apply, LinearMap.id_apply, Z.coe_spaceMap f.symm (Z.admissible_symm hf),
        Z.coe_spaceMap f hf,
        Z.act_act f f.symm (XManifold.XHomeomorph.refl M.toXManifold)
          (fun a => (f.toDiffeomorph.symm_apply_apply a).symm) hf (Z.admissible_symm hf)]
      exact Z.idem_coe y)

/-- The coordinates of the image under an X-homeomorphism. -/
theorem coe_spaceEquiv (f : M.toXManifold.XHomeomorph N.toXManifold)
    (hf : Z.free ∨ RespectsLagrangian M N f) (y : Z.space M) :
    (Z.spaceEquiv f hf y : Z.Space (Z.mark N)) = Z.act f (Z.mark M) (Z.mark N) y :=
  Z.coe_spaceMap f hf y

/-- Composites act by composites on the spaces. -/
theorem spaceEquiv_trans (f : M.toXManifold.XHomeomorph N.toXManifold)
    (g : N.toXManifold.XHomeomorph L.toXManifold) (h : M.toXManifold.XHomeomorph L.toXManifold)
    (hh : ∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a))
    (hf : Z.free ∨ RespectsLagrangian M N f) (hg : Z.free ∨ RespectsLagrangian N L g)
    (hh' : Z.free ∨ RespectsLagrangian M L h) :
    Z.spaceEquiv h hh' = (Z.spaceEquiv f hf).trans (Z.spaceEquiv g hg) :=
  LinearEquiv.ext fun y => Subtype.ext <| by
    rw [LinearEquiv.trans_apply, coe_spaceEquiv, coe_spaceEquiv, coe_spaceEquiv,
      Z.act_act f g h hh hf hg]

/-- Isotopic X-homeomorphisms act alike. -/
theorem spaceEquiv_isotopic (f g : M.toXManifold.XHomeomorph N.toXManifold) (hfg : f.Isotopic g)
    (hf : Z.free ∨ RespectsLagrangian M N f) (hg : Z.free ∨ RespectsLagrangian M N g) :
    Z.spaceEquiv f hf = Z.spaceEquiv g hg :=
  LinearEquiv.ext fun y => Subtype.ext <| by
    rw [coe_spaceEquiv, coe_spaceEquiv, Z.act_isotopic f g hfg hf hg]

/-- The identity of a cobordism keeps a mark of each base up to the change of marks. -/
theorem refl_mat (W : WeightedXCobordism X x) (a a' : Z.Mark W.base₀) (b b' : Z.Mark W.base₁)
    (y : Z.Space a) :
    Z.mat W a' b' (Z.act (XManifold.XHomeomorph.refl W.base₀.toXManifold) a a' y) =
      Z.act (XManifold.XHomeomorph.refl W.base₁.toXManifold) b b' (Z.mat W a b y) :=
  LinearMap.congr_fun (Z.mat_natural (XCobordism.XHomeomorph.refl W.toXCobordism)
    (Z.admissible_refl W.base₀) (Z.admissible_refl W.base₁) (Or.inr rfl) a b a' b') y

/-- A weighted X-cobordism on the spaces. -/
def cobordismMap (W : WeightedXCobordism X x) : Z.space W.base₀ →ₗ[K] Z.space W.base₁ :=
  Z.proj W.base₁ ∘ₗ Z.mat W _ _ ∘ₗ (Z.space W.base₀).subtype

/-- A weighted X-cobordism on the spaces is its map between the chosen marks. -/
theorem coe_cobordismMap (W : WeightedXCobordism X x) (y : Z.space W.base₀) :
    (Z.cobordismMap W y : Z.Space (Z.mark W.base₁)) =
      Z.mat W (Z.mark W.base₀) (Z.mark W.base₁) y :=
  (Z.refl_mat W _ _ _ _ (y : Z.Space (Z.mark W.base₀))).symm.trans
    (congrArg (Z.mat W _ _) (Z.idem_coe y))

/-- Homeomorphic weighted X-cobordisms have one map. -/
theorem cobordismMap_natural {W W' : WeightedXCobordism X x}
    (F : W.toXCobordism.XHomeomorph W'.toXCobordism)
    (h₀ : Z.free ∨ RespectsLagrangian W.base₀ W'.base₀ F.base₀)
    (h₁ : Z.free ∨ RespectsLagrangian W.base₁ W'.base₁ F.base₁)
    (hw : Z.free ∨ W.weight = W'.weight) :
    Z.cobordismMap W' ∘ₗ (Z.spaceEquiv (M := W.base₀) (N := W'.base₀) F.base₀ h₀).toLinearMap =
      (Z.spaceEquiv (M := W.base₁) (N := W'.base₁) F.base₁ h₁).toLinearMap ∘ₗ Z.cobordismMap W :=
  LinearMap.ext fun y => Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [Z.coe_cobordismMap W', Z.coe_spaceEquiv, Z.coe_spaceEquiv, Z.coe_cobordismMap W]
    exact LinearMap.congr_fun (Z.mat_natural F h₀ h₁ hw _ _ _ _) _

/-- The map of a composite. -/
theorem cobordismMap_gluing {W₀ W₁ W : WeightedXCobordism X x}
    (f : W₀.toXCobordism.xBase₁.XHomeomorph W₁.toXCobordism.xBase₀)
    (G : HQFT.XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f)
    (h₀ : Z.free ∨ RespectsLagrangian W₀.base₀ W.base₀ G.base₀)
    (h₁ : Z.free ∨ RespectsLagrangian W₁.base₁ W.base₁ G.base₁)
    (hf : Z.free ∨ RespectsLagrangian W₀.base₁ W₁.base₀ f)
    (hg : Z.free ∨ ∃ hf : RespectsLagrangian W₀.base₁ W₁.base₀ f,
      WeightedXCobordism.IsGluing W₀ W₁ W ⟨f, hf⟩ G) :
    Z.cobordismMap W ∘ₗ (Z.spaceEquiv (M := W₀.base₀) (N := W.base₀) G.base₀ h₀).toLinearMap =
      (Z.spaceEquiv (M := W₁.base₁) (N := W.base₁) G.base₁ h₁).toLinearMap ∘ₗ Z.cobordismMap W₁ ∘ₗ
        (Z.spaceEquiv (M := W₀.base₁) (N := W₁.base₀) f hf).toLinearMap ∘ₗ Z.cobordismMap W₀ :=
  LinearMap.ext fun y => Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [Z.coe_cobordismMap W, Z.coe_spaceEquiv, Z.coe_spaceEquiv, Z.coe_cobordismMap W₁,
      Z.coe_spaceEquiv, Z.coe_cobordismMap W₀]
    exact LinearMap.congr_fun (Z.mat_gluing f G h₀ h₁ hg _ _ _ _ _ _) _

/-- The map of a cylinder. -/
theorem cobordismMap_cylinder {W : WeightedXCobordism X x}
    (C : M.toXManifold.Cylinder W.toXCobordism)
    (h₀ : Z.free ∨ RespectsLagrangian M W.base₀ C.base₀)
    (h₁ : Z.free ∨ RespectsLagrangian M W.base₁ C.base₁) (hw : Z.free ∨ W.weight = 0) :
    Z.cobordismMap W ∘ₗ (Z.spaceEquiv (N := W.base₀) C.base₀ h₀).toLinearMap =
      (Z.spaceEquiv (N := W.base₁) C.base₁ h₁).toLinearMap :=
  LinearMap.ext fun y => Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [Z.coe_cobordismMap W, Z.coe_spaceEquiv, Z.coe_spaceEquiv]
    exact LinearMap.congr_fun (Z.mat_cylinder C h₀ h₁ hw _ _ _) _

end ExtendedKernel

end DefectTQFT.SurgeryHQFT

end
