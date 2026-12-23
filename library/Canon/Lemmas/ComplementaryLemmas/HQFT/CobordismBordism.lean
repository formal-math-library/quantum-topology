/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.UnderlyingBordism

/-!
# The collared bordism under a cobordism, in every dimension

A cobordism between pointed closed oriented manifolds carries its ends as two embeddings onto the
boundary.  With collars of the ends it becomes a bordism between the closed oriented manifolds of
its bases, with the same total space and the same orientation.

## Main definitions

* `ComplementaryLemmas.closedManifold`: the closed oriented manifold under a pointed one.
* `ComplementaryLemmas.cobordismBordism`: the collared bordism under a cobordism.
-/

open Set Function HQFT Manifold Manifold.ProdOverHalfSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ}

/-- The closed oriented manifold under a pointed closed oriented manifold. -/
def closedManifold (M : PointedClosedManifold.{0} n) : BordismB.ClosedOrientedManifold n where
  carrier := M.M
  orientation := M.orientation.toOrientation

variable (W : HQFT.Cobordism.{0} n)

/-- The bases of a cobordism have disjoint collars. -/
theorem exists_collars : ∃ (c₀ : EuclideanHalfSpace 1 × W.base₀.M → W.W)
    (c₁ : EuclideanHalfSpace 1 × W.base₁.M → W.W),
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c₀ ∧ Injective c₀ ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c₁ ∧ Injective c₁ ∧
      Disjoint (range c₀) (range c₁) ∧ (∀ m, c₀ (halfLineMk 0, m) = W.incl₀ m) ∧
      ∀ m, c₁ (halfLineMk 0, m) = W.incl₁ m := by
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding W.contMDiff_sumElim_incl
    W.isClosedEmbedding_sumElim_incl.injective
    (fun y => W.range_sumElim_incl.subset ⟨y, rfl⟩) W.injective_mfderiv_sumElim_incl
  have hrefl := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
  refine ⟨c ∘ Prod.map id Sum.inl, c ∘ Prod.map id Sum.inr, fun p => ?_, hci.comp
    (injective_id.prodMap Sum.inl_injective), fun p => ?_, hci.comp
    (injective_id.prodMap Sum.inr_injective), ?_, fun m => hc0 (Sum.inl m),
    fun m => hc0 (Sum.inr m)⟩
  · exact (IsLocalDiffeomorphAt.prodMap (hrefl p.1) (isLocalDiffeomorphAt_inl p.2)).comp _ _ (hc _)
  · exact (IsLocalDiffeomorphAt.prodMap (hrefl p.1) (isLocalDiffeomorphAt_inr p.2)).comp _ _ (hc _)
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact Sum.inr_ne_inl (congrArg Prod.snd (hci hq))

/-- The collared bordism under a cobordism: the same manifold with a collar of each end. -/
def cobordismBordism : BordismB (closedManifold W.base₀) (closedManifold W.base₁) where
  carrier := W.W
  orientation := W.orientation.toOrientation
  inCollar := (exists_collars W).choose
  outCollar := (exists_collars W).choose_spec.choose
  isLocalDiffeomorph_inCollar := (exists_collars W).choose_spec.choose_spec.1
  injective_inCollar := (exists_collars W).choose_spec.choose_spec.2.1
  preserves_inCollar := by
    obtain ⟨h₀, -, -, -, -, hi₀, -⟩ := (exists_collars W).choose_spec.choose_spec
    exact DefectTQFT.SurgeryHQFT.preserves_collar W.orientation W.base₀.orientation h₀ hi₀
      (fun m => W.range_union.subset (Or.inl ⟨m, rfl⟩)) W.orientation₀
  isLocalDiffeomorph_outCollar := (exists_collars W).choose_spec.choose_spec.2.2.1
  injective_outCollar := (exists_collars W).choose_spec.choose_spec.2.2.2.1
  reverses_outCollar := by
    obtain ⟨-, -, h₁, -, -, -, hi₁⟩ := (exists_collars W).choose_spec.choose_spec
    have h := DefectTQFT.SurgeryHQFT.preserves_collar W.orientation.reverse W.base₁.orientation
      h₁ hi₁ (fun m => W.range_union.subset (Or.inr ⟨m, rfl⟩)) fun m => by
        have h := W.orientation₁ m
        simp only [ManifoldOrientation.reverse, neg_mul, Units.val_neg, Units.val_mul, Int.cast_neg,
          Int.cast_mul, neg_lt_zero] at h ⊢
        exact h
    rwa [ManifoldOrientation.toOrientation_reverse] at h
  disjoint_range := (exists_collars W).choose_spec.choose_spec.2.2.2.2.1
  boundary_eq := by
    obtain ⟨-, -, -, -, -, hi₀, hi₁⟩ := (exists_collars W).choose_spec.choose_spec
    have h : ∀ p : EuclideanHalfSpace 1, p.1 0 = 0 ↔ p = halfLineMk 0 := fun p =>
      ⟨fun hp => by rw [← halfLineMk_coord p, show halfLineCoord p = 0 from hp],
        fun hp => hp ▸ halfLineCoord_mk_of_nonneg le_rfl⟩
    have key : ∀ {N : Type} (c : EuclideanHalfSpace 1 × N → W.W) (i : N → W.W),
        (∀ m, c (halfLineMk 0, m) = i m) → c '' {p | p.1.1 0 = 0} = range i := by
      intro N c i hc
      ext w
      constructor
      · rintro ⟨⟨u, m⟩, hu, rfl⟩
        exact ⟨m, by rw [(h u).1 hu, hc]⟩
      · rintro ⟨m, rfl⟩
        exact ⟨(halfLineMk 0, m), (h _).2 rfl, hc m⟩
    exact W.range_union.symm.trans
      (congrArg₂ (· ∪ ·) (key _ _ hi₀).symm (key _ _ hi₁).symm)

/-- The incoming end of the collared bordism is the incoming base. -/
theorem cobordismBordism_inEnd :
    (cobordismBordism W).inEnd = ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩ :=
  ContinuousMap.ext fun m => (exists_collars W).choose_spec.choose_spec.2.2.2.2.2.1 m

/-- The outgoing end of the collared bordism is the outgoing base. -/
theorem cobordismBordism_outEnd :
    (cobordismBordism W).outEnd = ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩ :=
  ContinuousMap.ext fun m => (exists_collars W).choose_spec.choose_spec.2.2.2.2.2.2 m

end ComplementaryLemmas

end
