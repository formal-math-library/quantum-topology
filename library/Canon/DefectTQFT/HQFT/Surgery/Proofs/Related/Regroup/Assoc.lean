/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Maps
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.SeamMap
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Weights
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Assoc
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Family
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingData.Images
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingWitness

/-!
# Regrouping two gluings

An extended filling glued to two cobordisms one after the other is, after a homotopy of its map
relative to the graph and the boundary, the filling glued to the composite of the two.

## Main results

* `ShortProofs.SurgeryHQFT.exists_regroup`: regrouping.
-/

open Set Topology Function Manifold CategoryTheory TensorCat HQFT DefectTQFT
  FieldTheoryResults.SurgeryHQFT AlgebraicTopology
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

variable {A B W : XCobordism.{0} X x 2} {f : A.xBase₁.XHomeomorph B.xBase₀}

/-- The maps on the pieces of a gluing, composed with diffeomorphisms homotopic to the identity
relative to the boundaries, glue to a map homotopic to that of the composite relative to the
boundary. -/
theorem exists_adjustedMap (g : XCobordism.Gluing A B W f)
    (Φ₀ : A.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ A.W)
    (Φ₁ : B.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.W)
    (hΦ₀ : (ContinuousMap.id A.W).HomotopicRel ⟨Φ₀, Φ₀.continuous⟩
      ((𝓡∂ (2 + 1)).boundary A.W))
    (hΦ₁ : (ContinuousMap.id B.W).HomotopicRel ⟨Φ₁, Φ₁.continuous⟩
      ((𝓡∂ (2 + 1)).boundary B.W)) :
    ∃ u : C(W.W, X), (∀ a, u (g.j₀ a) = A.charMap (Φ₀ a)) ∧
      (∀ b, u (g.j₁ b) = B.charMap (Φ₁ b)) ∧
      u.HomotopicRel W.charMap ((𝓡∂ (2 + 1)).boundary W.W) := by
  obtain ⟨u, hu₀, hu₁⟩ := FieldTheoryResults.HQFTUnique.exists_continuousMap_of_cover
    g.isClosedEmbedding₀.continuous g.isClosedEmbedding₁.continuous
    g.isClosedEmbedding₀.injective g.isClosedEmbedding₁.injective g.range_union
    (A.charMap.comp ⟨Φ₀, Φ₀.continuous⟩) (B.charMap.comp ⟨Φ₁, Φ₁.continuous⟩) fun p q e => by
      obtain ⟨m, hm⟩ := g.range_inter.subset ⟨⟨p, rfl⟩, ⟨q, e.symm⟩⟩
      obtain rfl : A.incl₁ m = p := g.isClosedEmbedding₀.injective hm
      obtain rfl : B.incl₀ (f.toDiffeomorph m) = q :=
        g.isClosedEmbedding₁.injective ((g.glue m).symm.trans e)
      show A.charMap (Φ₀ (A.incl₁ m)) = B.charMap (Φ₁ (B.incl₀ (f.toDiffeomorph m)))
      rw [show Φ₀ (A.incl₁ m) = A.incl₁ m from
          (hΦ₀.fst_eq_snd (A.range_union ▸ Or.inr ⟨m, rfl⟩)).symm,
        show Φ₁ (B.incl₀ (f.toDiffeomorph m)) = B.incl₀ (f.toDiffeomorph m) from
          (hΦ₁.fst_eq_snd (B.range_union ▸ Or.inl ⟨_, rfl⟩)).symm,
        ← g.charMap₀, ← g.charMap₁, g.glue]
  refine ⟨u, hu₀, hu₁, homotopicRel_of_gluing g hu₀ g.charMap₀ hu₁ g.charMap₁ ?_ ?_⟩
  · obtain ⟨F⟩ := hΦ₀.symm
    exact ⟨F.compContinuousMap A.charMap⟩
  · obtain ⟨F⟩ := hΦ₁.symm
    exact ⟨F.compContinuousMap B.charMap⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The boxes of a graph all whose coupons are images lie in the image. -/
theorem boxSet_subset_range {P Q : Filling S φ} {j : P.bare.W → Q.bare.W}
    (F : P.GraphImage Q j) (hF : Surjective F.index) : boxSet Q.graph ⊆ range j := by
  rintro y (hy | hy) <;> simp only [mem_iUnion, mem_image] at hy <;>
    obtain ⟨i, p, hp, rfl⟩ := hy
  · obtain ⟨c, rfl⟩ := hF i
    exact ⟨_, (F.coupon_eq c p hp).symm⟩
  · obtain ⟨c', l⟩ := i
    obtain ⟨c, rfl⟩ := hF c'
    exact ⟨_, (F.arc_eq ⟨c, Fin.cast (F.size_eq c).symm l⟩ p hp).symm⟩

/-- An image of a graph in a filling is one in the filling with another map, if this map is the
old one on the image. -/
def graphImageWithMap {P : Filling S φ} {Q : ExtendedFilling S φ}
    {j : P.bare.W → Q.toFilling.bare.W} (F : P.GraphImage Q.toFilling j)
    {g : C(↥Q.toFilling.graph.supportᶜ, X)}
    (hg : ∀ z, z.1 ∈ boxSet Q.toFilling.graph ∪
      (𝓡∂ (2 + 1)).boundary Q.toFilling.bare.W → g z = Q.toFilling.map z)
    (hj : ∀ w h, g ⟨j w, h⟩ = Q.toFilling.map ⟨j w, h⟩) :
    P.GraphImage (withMap Q g hg).toFilling j where
  index := F.index
  index_injective := F.index_injective
  size_eq := F.size_eq
  perm_eq := F.perm_eq
  coupon_eq := F.coupon_eq
  arc_eq := F.arc_eq
  map_eq w h h' := (hj w h').trans (F.map_eq w h h')
  arcTrack_eq := F.arcTrack_eq
  couponTrack_eq := F.couponTrack_eq
  colour_eq := F.colour_eq
  hom_eq := F.hom_eq

/-- **The map of a regrouping**: a map on the complement of the graph that is the old one on the
filling and a given one, homotopic to the old one, on the cobordism. -/
theorem exists_regroupedMap {Q : Filling S φ} {N : Type} [TopologicalSpace N]
    {P : Type} [TopologicalSpace P] {j : P → Q.bare.W} {k : N → Q.bare.W}
    (hj : IsClosedEmbedding j) (hk : IsClosedEmbedding k)
    (hu : range j ∪ range k = univ) {s : Set N}
    (hs : ∀ p q, j p = k q → q ∈ s) (hbox : boxSet Q.graph ⊆ range j)
    (hbd : (𝓡∂ (2 + 1)).boundary Q.bare.W ⊆ range j ∪ k '' s)
    {u v : C(N, X)} (H : u.HomotopicRel v s)
    (hku : ∀ q h, Q.map ⟨k q, h⟩ = u q) :
    ∃ g : C(↥Q.graph.supportᶜ, X),
      (∀ p h, g ⟨j p, h⟩ = Q.map ⟨j p, h⟩) ∧ (∀ q h, g ⟨k q, h⟩ = v q) ∧
      Q.map.HomotopicRel g
        {z | z.1 ∈ boxSet Q.graph ∪ (𝓡∂ (2 + 1)).boundary Q.bare.W} := by
  obtain ⟨H⟩ := H
  let Ω : Set (I × Q.bare.W) := Prod.snd ⁻¹' Q.graph.supportᶜ
  let i₀ : I × P → I × Q.bare.W := fun p => (p.1, j p.2)
  let i₁ : I × N → I × Q.bare.W := fun p => (p.1, k p.2)
  obtain ⟨c, hc₀, hc₁⟩ := FieldTheoryResults.HQFTUnique.exists_continuousMap_on_of_cover
    (i := i₀) (j := i₁) (IsClosedEmbedding.id.prodMap hj) (IsClosedEmbedding.id.prodMap hk)
    (eq_univ_of_forall fun z => by
      rcases (hu.symm ▸ mem_univ z.2 : z.2 ∈ range j ∪ range k) with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact Or.inl ⟨(z.1, p), Prod.ext rfl hp⟩
      · exact Or.inr ⟨(z.1, p), Prod.ext rfl hp⟩) Ω
    (Q.map.comp ⟨fun p => ⟨j p.1.2, p.2⟩,
      (hj.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩)
    (H.toHomotopy.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (by
      rintro ⟨⟨t, p⟩, hp⟩ ⟨⟨t', q⟩, hq⟩ e
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      show Q.map ⟨j p, hp⟩ = H (t, q)
      rw [H.eq_fst t (hs p q e), ← hku q hq]
      exact congrArg Q.map (Subtype.ext e))
  let Γ : C(I × ↥Q.graph.supportᶜ, X) := c.comp ⟨fun z => ⟨(z.1, z.2.1), z.2.2⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hΓ₀ : ∀ t p h, Γ (t, ⟨j p, h⟩) = Q.map ⟨j p, h⟩ := fun t p h => hc₀ ⟨(t, p), h⟩
  have hΓ₁ : ∀ t q h, Γ (t, ⟨k q, h⟩) = H (t, q) := fun t q h => hc₁ ⟨(t, q), h⟩
  let g : C(↥Q.graph.supportᶜ, X) :=
    Γ.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  refine ⟨g, fun p h => hΓ₀ 1 p h, fun q h => (hΓ₁ 1 q h).trans (H.apply_one q),
    ⟨⟨⟨Γ, ?_, fun _ => rfl⟩, ?_⟩⟩⟩
  · rintro ⟨z, hz⟩
    show Γ (0, ⟨z, hz⟩) = _
    rcases (hu.symm ▸ mem_univ z : z ∈ range j ∪ range k) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact hΓ₀ 0 p hz
    · exact (hΓ₁ 0 q hz).trans ((H.apply_zero q).trans (hku q hz).symm)
  · rintro t ⟨z, hz⟩ hm
    show Γ (t, ⟨z, hz⟩) = Q.map ⟨z, hz⟩
    have : z ∈ range j ∪ k '' s := hm.elim (fun h => Or.inl (hbox h)) fun h => hbd h
    rcases this with ⟨p, rfl⟩ | ⟨q, hq, rfl⟩
    · exact hΓ₀ t p hz
    · exact (hΓ₁ t q hz).trans ((H.eq_fst t hq).trans (hku q hz).symm)

/-- **Regrouping**: a filling glued to two cobordisms one after the other is, with its map changed
by a homotopy relative to the boxes and the boundary, the filling glued to their composite. -/
theorem exists_regroup {P Q₀ Q₁ : ExtendedFilling S φ} {W₀ W₁ W : WeightedXCobordism X x}
    {h : P.surface.Iso W₀.base₀} {a₀ : W₀.base₁.Iso Q₀.surface}
    (h₀ : IsGlued P W₀ h Q₀ a₀) {b₁ : Q₀.surface.Iso W₁.base₀}
    {a₁ : W₁.base₁.Iso Q₁.surface} (h₁ : IsGlued Q₀ W₁ b₁ Q₁ a₁) {f : W₀.base₁.Iso W₁.base₀}
    (hb₁ : ∀ m, b₁.toXHomeomorph.toDiffeomorph m = f.toXHomeomorph.toDiffeomorph
      (a₀.toXHomeomorph.toDiffeomorph.symm m))
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (hg : WeightedXCobordism.IsGluing W₀ W₁ W f g)
    (e₀ : W₀.base₀.Iso W.base₀) (e₁ : W₁.base₁.Iso W.base₁)
    (he₀ : e₀.toXHomeomorph = g.base₀) (he₁ : e₁.toXHomeomorph = g.base₁) :
    ∃ (g' : C(↥Q₁.toFilling.graph.supportᶜ, X))
      (hg' : ∀ z, z.1 ∈ boxSet Q₁.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary Q₁.toFilling.bare.W → g' z = Q₁.toFilling.map z)
      (b : P.surface.Iso W.base₀) (a : W.base₁.Iso (withMap Q₁ g' hg').surface),
      Q₁.toFilling.map.HomotopicRel g'
        {z | z.1 ∈ boxSet Q₁.toFilling.graph ∪
          (𝓡∂ (2 + 1)).boundary Q₁.toFilling.bare.W} ∧
      (∀ m, b.toXHomeomorph.toDiffeomorph m = e₀.toXHomeomorph.toDiffeomorph
        (h.toXHomeomorph.toDiffeomorph m)) ∧
      (∀ m, a.toXHomeomorph.toDiffeomorph (e₁.toXHomeomorph.toDiffeomorph m) =
        a₁.toXHomeomorph.toDiffeomorph m) ∧
      IsGlued P W b (withMap Q₁ g' hg') a := by
  obtain ⟨g₀, F₀, ha₀, hbij₀, hm₀, hG₀⟩ := h₀
  obtain ⟨g₁, F₁, ha₁, hbij₁, hm₁, -, -, β₁, hβ₁, hw₁⟩ := h₁
  let aD : W₀.toXCobordism.xBase₁.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ Q₀.bare.toXCobordism.xBase₁.M :=
    g₀.base₁.toDiffeomorph
  have hfb : ∀ m, b₁.toXHomeomorph.toDiffeomorph (aD m) =
      f.toXHomeomorph.toDiffeomorph m := fun m => by
    refine (hb₁ _).trans (congrArg _ ((congrArg _ (ha₀ m).symm).trans
      (a₀.toXHomeomorph.toDiffeomorph.symm_apply_apply m)))
  -- the two embeddings and their collars
  let i₀ : W₀.toXCobordism.W → Q₁.toFilling.bare.W := g₁.j₀ ∘ g₀.j₁
  let i₁ : W₁.toXCobordism.W → Q₁.toFilling.bare.W := g₁.j₁
  have hmeet : ∀ p q, i₀ p = i₁ q ↔ ∃ m, p = W₀.toXCobordism.incl₁ m ∧
      q = W₁.toXCobordism.incl₀ (f.toXHomeomorph.toDiffeomorph m) := fun p q => by
    refine ⟨fun e => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := g₁.range_inter.subset ⟨⟨_, rfl⟩, ⟨q, e.symm⟩⟩
      obtain ⟨m, rfl⟩ := aD.surjective y
      refine ⟨m, g₀.isClosedEmbedding₁.injective ((g₁.isClosedEmbedding₀.injective hy).symm.trans
        (g₀.incl₁_comp m).symm), g₁.isClosedEmbedding₁.injective ?_⟩
      exact (e.symm.trans hy.symm).trans ((g₁.glue (aD m)).trans
        (congrArg (fun z => g₁.j₁ (W₁.toXCobordism.incl₀ z)) (hfb m)))
    · rintro ⟨m, rfl, rfl⟩
      exact (congrArg g₁.j₀ (g₀.incl₁_comp m)).trans ((g₁.glue (aD m)).trans
        (congrArg (fun z => g₁.j₁ (W₁.toXCobordism.incl₀ z)) (hfb m)))
  have hid : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (Prod.map id aD : EuclideanHalfSpace 1 × W₀.toXCobordism.xBase₁.M → _) :=
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr aD).isLocalDiffeomorph
  obtain ⟨c₀, c₁, ⟨hc₀, hci₀, hce₀⟩, ⟨hc₁, hci₁, hce₁⟩, hseam₁⟩ := exists_fitting_collars g₁
  obtain ⟨d₀, hd₀, hdi₀, hde₀, -, ε, hε, hdc⟩ := exists_collar_lift
    (A := W₀.forgetTarget.toXCobordism.toCobordism) (i := g₀.j₁)
    (c := c₀ ∘ Prod.map id aD) g₀.isClosedEmbedding₁.injective
    W₀.forgetTarget.toXCobordism.isClosedEmbedding₀.isClosed_range.isOpen_compl
    (fun w hw => (isLocalDiffeomorphAt_gluing₁ g₀ hw).1)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (hid p) (hc₀ _)) (hci₀.comp (injective_id.prodMap aD.injective))
    (ι := W₀.toXCobordism.incl₁)
    (fun y ⟨z, hz⟩ => disjoint_left.1 W₀.toXCobordism.disjoint_range ⟨z, rfl⟩ ⟨y, hz.symm⟩)
    (fun y => (hce₀ (aD y)).trans (g₀.incl₁_comp y).symm)
  have hseam : ∀ m, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × W₀.toXCobordism.xBase₁.M =>
        if p.1 ≤ 0 then i₀ (d₀ (halfLineMk (-p.1), p.2))
        else i₁ ((c₁ ∘ Prod.map id aD) (halfLineMk p.1, p.2))) (0, m) := fun m => by
    have hprod : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (Prod.map id aD : ℝ × W₀.toXCobordism.xBase₁.M → _) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr aD).isLocalDiffeomorph
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (hprod (0, m)) (hseam₁ (aD m))) ?_
    have hsmall : ∀ᶠ p : ℝ × W₀.toXCobordism.xBase₁.M in 𝓝 (0, m), |p.1| < ε :=
      (continuous_abs.comp continuous_fst).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using hε))
    filter_upwards [hsmall] with p hp
    show (if p.1 ≤ 0 then g₁.j₀ (c₀ (halfLineMk (-p.1), aD p.2))
      else g₁.j₁ (c₁ (halfLineMk p.1, aD p.2))) = _
    split_ifs with ht
    · refine (congrArg g₁.j₀ (hdc (halfLineMk (-p.1), p.2) ?_)).symm
      rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 ht)]
      exact (neg_le_abs _).trans_lt hp
    · rfl
  obtain ⟨Φ₀, Φ₁, k, hk, hkc, hkp, hkr, hk₀, hk₁, hΦ₀, hΦ₁⟩ := exists_seamMap g
    Q₁.toFilling.bare.toCobordism (i₀ := i₀) (i₁ := i₁) (g₁.contMDiff₀.comp g₀.contMDiff₁)
    (g₁.isClosedEmbedding₀.injective.comp g₀.isClosedEmbedding₁.injective)
    (g₁.isPreserving₀.comp g₀.isPreserving₁
      (fun z => (g₁.contMDiff₀ z).mdifferentiableAt (by simp))
      fun z => (g₀.contMDiff₁ z).mdifferentiableAt (by simp))
    g₁.contMDiff₁ g₁.isClosedEmbedding₁.injective g₁.isPreserving₁ hmeet hd₀ hdi₀
    (fun p => IsLocalDiffeomorphAt.comp _ _ (hid p) (hc₁ _)) (hci₁.comp (injective_id.prodMap aD.injective))
    hde₀ (fun m => (hce₁ (aD m)).trans (congrArg W₁.toXCobordism.incl₀ (hfb m))) hseam
  have hfix₀ : ∀ y, Φ₀ (W₀.toXCobordism.incl₀ y) = W₀.toXCobordism.incl₀ y := fun y =>
    (hΦ₀.fst_eq_snd (W₀.toXCobordism.range_union ▸ Or.inl ⟨y, rfl⟩)).symm
  have hfix₁ : ∀ y, Φ₁ (W₁.toXCobordism.incl₁ y) = W₁.toXCobordism.incl₁ y := fun y =>
    (hΦ₁.fst_eq_snd (W₁.toXCobordism.range_union ▸ Or.inr ⟨y, rfl⟩)).symm
  obtain ⟨K, hK⟩ := exists_graphImage_comp F₀ F₁ (J := g₁.j₀ ∘ g₀.j₀) fun _ => rfl
  have hKbij : Bijective K.index := hK ▸ hbij₁.comp hbij₀
  let b : P.surface.Iso W.base₀ := isoTrans h e₀
  have hjk : ∀ m, g₁.j₀ (g₀.j₀ (P.toFilling.bare.incl₁ m)) =
      k (W.toXCobordism.incl₀ (b.toXHomeomorph.toDiffeomorph m)) := fun m => by
    refine (congrArg g₁.j₀ (g₀.glue m)).trans ?_
    refine Eq.trans ?_ (congrArg k ((g.incl₀_comp _).trans (congrArg W.toXCobordism.incl₀
      (congrArg (fun e => e.toDiffeomorph (h.toXHomeomorph.toDiffeomorph m)) he₀.symm))))
    exact (congrArg i₀ (hfix₀ _).symm).trans (hk₀ _).symm
  have hinter : range (g₁.j₀ ∘ g₀.j₀) ∩ range k =
      range ((g₁.j₀ ∘ g₀.j₀) ∘ P.toFilling.bare.incl₁) := by
    refine Subset.antisymm ?_ fun z ⟨m, hm⟩ => hm ▸ ⟨⟨_, rfl⟩, _, (hjk m).symm⟩
    rintro _ ⟨⟨p, rfl⟩, hp⟩
    have hp' : g₀.j₀ p ∈ range g₀.j₁ := by
      rcases hkr.subset hp with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q, g₁.isClosedEmbedding₀.injective hq⟩
      · obtain ⟨y, hy⟩ := g₁.range_inter.subset ⟨⟨_, rfl⟩, ⟨q, hq⟩⟩
        obtain ⟨m, rfl⟩ := aD.surjective y
        exact ⟨_, (g₀.incl₁_comp m).trans (g₁.isClosedEmbedding₀.injective hy)⟩
    obtain ⟨m, hm⟩ := g₀.range_inter.subset ⟨⟨p, rfl⟩, hp'⟩
    exact ⟨m, congrArg g₁.j₀ hm⟩
  have hcov : range (g₁.j₀ ∘ g₀.j₀) ∪ range k = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases (Set.ext_iff.1 g₁.range_union z).2 trivial with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rcases (Set.ext_iff.1 g₀.range_union w).2 trivial with ⟨p, rfl⟩ | ⟨p, rfl⟩
      exacts [Or.inl ⟨p, rfl⟩, Or.inr (hkr.symm.subset (Or.inl ⟨p, rfl⟩))]
    · exact Or.inr (hkr.symm.subset (Or.inr ⟨w, rfl⟩))
  -- the map
  obtain ⟨u, hu₀, hu₁, hu⟩ := exists_adjustedMap g Φ₀ Φ₁ hΦ₀ hΦ₁
  have hku : ∀ q hq, Q₁.toFilling.map ⟨k q, hq⟩ = u q := fun q hq => by
    rcases (g.range_union.symm ▸ mem_univ q : q ∈ range g.j₀ ∪ range g.j₁) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have hm : i₀ (Φ₀ p) ∈ Q₁.toFilling.graph.supportᶜ := hk₀ p ▸ hq
      have hm' := notMem_support_of_graphImage F₁ hm
      refine (congrArg Q₁.toFilling.map (Subtype.ext (hk₀ p) :
        (⟨_, hq⟩ : ↥Q₁.toFilling.graph.supportᶜ) = ⟨_, hm⟩)).trans ?_
      exact (F₁.map_eq _ hm' hm).trans ((hm₀ _ hm').trans (hu₀ p).symm)
    · have hm : i₁ (Φ₁ p) ∈ Q₁.toFilling.graph.supportᶜ := hk₁ p ▸ hq
      refine (congrArg Q₁.toFilling.map (Subtype.ext (hk₁ p) :
        (⟨_, hq⟩ : ↥Q₁.toFilling.graph.supportᶜ) = ⟨_, hm⟩)).trans ?_
      exact (hm₁ _ hm).trans (hu₁ p).symm
  let a' : W.base₁.Iso Q₁.surface := isoTrans (isoSymm e₁) a₁
  have ha' : ∀ m, a'.toXHomeomorph.toDiffeomorph (e₁.toXHomeomorph.toDiffeomorph m) =
      a₁.toXHomeomorph.toDiffeomorph m := fun m =>
    congrArg a₁.toXHomeomorph.toDiffeomorph
      (e₁.toXHomeomorph.toDiffeomorph.symm_apply_apply m)
  have hout : ∀ m, k (W.toXCobordism.incl₁ m) =
      Q₁.toFilling.bare.incl₁ (a'.toXHomeomorph.toDiffeomorph m) := fun m => by
    obtain ⟨m, rfl⟩ := e₁.toXHomeomorph.toDiffeomorph.surjective m
    refine ((congrArg k ((congrArg (fun e => W.toXCobordism.incl₁ (e.toDiffeomorph m)) he₁).trans
      (g.incl₁_comp m).symm)).trans ((hk₁ _).trans ?_)).trans
      (congrArg Q₁.toFilling.bare.incl₁ ((ha' m).trans (ha₁ m)).symm)
    exact (congrArg g₁.j₁ (hfix₁ m)).trans (g₁.incl₁_comp m)
  have : IsEmpty Q₁.toFilling.bare.base₀.M := Q₁.toFilling.isEmpty₀
  obtain ⟨g', hgj, hgk, hH⟩ := exists_regroupedMap
    (g₁.isClosedEmbedding₀.comp g₀.isClosedEmbedding₀) hkc hcov
    (s := (𝓡∂ (2 + 1)).boundary W.toXCobordism.W) (fun p q e => by
      obtain ⟨m, hm⟩ := hinter.subset ⟨⟨p, rfl⟩, ⟨q, e.symm⟩⟩
      rw [hkc.injective (e.symm.trans (hm.symm.trans (hjk m)))]
      exact W.toXCobordism.range_union ▸ Or.inl ⟨_, rfl⟩)
    (boxSet_subset_range K hKbij.2) (by
      rw [← Q₁.toFilling.bare.range_union]
      rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact isEmptyElim y
      · obtain ⟨y, rfl⟩ := a'.toXHomeomorph.toDiffeomorph.surjective y
        exact Or.inr ⟨_, W.toXCobordism.range_union ▸ Or.inr ⟨y, rfl⟩, hout y⟩)
    hu hku
  have hg' : ∀ z, z.1 ∈ boxSet Q₁.toFilling.graph ∪
      (𝓡∂ (2 + 1)).boundary Q₁.toFilling.bare.W → g' z = Q₁.toFilling.map z :=
    fun z hz => (hH.fst_eq_snd hz).symm
  let a : W.base₁.Iso (withMap Q₁ g' hg').surface := isoTrans a' (withMapIso Q₁ g' hg')
  -- the gluing
  let G : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism
      (withMap Q₁ g' hg').bare.toXCobordism (P.attachIso W b).toXHomeomorph :=
    { j₀ := g₁.j₀ ∘ g₀.j₀
      j₁ := k
      isClosedEmbedding₀ := g₁.isClosedEmbedding₀.comp g₀.isClosedEmbedding₀
      isClosedEmbedding₁ := hkc
      contMDiff₀ := g₁.contMDiff₀.comp g₀.contMDiff₀
      contMDiff₁ := hk
      isPreserving₀ := g₁.isPreserving₀.comp g₀.isPreserving₀
        (fun z => (g₁.contMDiff₀ z).mdifferentiableAt (by simp))
        fun z => (g₀.contMDiff₀ z).mdifferentiableAt (by simp)
      isPreserving₁ := hkp
      glue := hjk
      range_inter := hinter
      range_union := hcov
      base₀ := g₀.base₀.trans g₁.base₀
      base₁ := ⟨a.toXHomeomorph.toDiffeomorph, a.toXHomeomorph.isPreserving,
        a.toXHomeomorph.image_basepoints, fun _ => Subsingleton.elim _ _⟩
      incl₀_comp := fun m => (congrArg g₁.j₀ (g₀.incl₀_comp m)).trans (g₁.incl₀_comp _)
      incl₁_comp := hout
      charMap₀ := fun _ => Subsingleton.elim _ _
      charMap₁ := fun _ => Subsingleton.elim _ _ }
  refine ⟨g', hg', b, a, hH, fun _ => rfl, ha', G,
    graphImageWithMap K hg' fun w hw => hgj w hw, fun _ => rfl, hKbij, fun q hq => hgk q hq,
    Submodule.map_bot _, a.map_lagrangian, ?_⟩
  obtain ⟨β, hβ, hw⟩ := weight_regroup hG₀ hg b₁ hfb b
    (fun m => congrArg (fun e => e.toDiffeomorph (h.toXHomeomorph.toDiffeomorph m)) he₀) hβ₁
  exact ⟨β, hβ, hw₁.trans hw.symm⟩

end ShortProofs.SurgeryHQFT

end
