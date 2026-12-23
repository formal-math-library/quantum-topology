/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Maps
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Assoc
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Family
import Canon.Lemmas.HQFT.Cover.Gluing

/-!
# Gluings and homotopies of maps

If the map of a filling and that of a cobordism glued to it change by homotopies relative to the
thickened graph and to the boundaries, the map of the glued filling does, and the changed pieces
glue to the changed filling.

## Main results

* `ShortProofs.SurgeryHQFT.exists_pastedMap`: the pasted homotopy.
* `ShortProofs.SurgeryHQFT.exists_isGlued_withMap`: the changed gluing.
-/

open Set Topology CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
  AlgebraicTopology
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The graph of a filling glued along a map lies where the first piece is. -/
theorem support_eq_image {P Q : Filling S φ} {j : P.bare.W → Q.bare.W} (F : P.GraphImage Q j)
    (hF : Function.Bijective F.index) : Q.graph.support = j '' P.graph.support := by
  refine Subset.antisymm ?_ ?_
  · rintro y (hy | hy) <;> simp only [mem_iUnion, mem_image] at hy
    · obtain ⟨c, ⟨s, t, z⟩, hp, rfl⟩ := hy
      obtain ⟨c, rfl⟩ := hF.2 c
      obtain ⟨hs, ht, rfl : z = 0⟩ := hp
      exact ⟨_, Or.inl (mem_iUnion.2 ⟨c, _, ⟨hs, ht, rfl⟩, rfl⟩),
        (F.coupon_eq c _ ⟨hs, ht, by norm_num⟩).symm⟩
    · obtain ⟨⟨c, i⟩, ⟨s, t, z⟩, hp, rfl⟩ := hy
      obtain ⟨c, rfl⟩ := hF.2 c
      obtain ⟨i, rfl⟩ : ∃ i' : Fin (P.graph.size c), Fin.cast (F.size_eq c) i' = i :=
        ⟨Fin.cast (F.size_eq c).symm i, by simp⟩
      obtain ⟨hs : s = 1 / 2, ht, rfl : z = 0⟩ := hp
      exact ⟨_, Or.inr (mem_iUnion.2 ⟨⟨c, i⟩, (s, t, (0 : ℝ)), ⟨hs, ht, rfl⟩, rfl⟩),
        (F.arc_eq ⟨c, i⟩ _ ⟨hs ▸ ⟨by norm_num, by norm_num⟩, ht, by norm_num⟩).symm⟩
  · rintro _ ⟨y, hy | hy, rfl⟩ <;> simp only [mem_iUnion, mem_image] at hy <;>
      obtain ⟨i, ⟨s, t, z⟩, hp, rfl⟩ := hy
    · obtain ⟨hs, ht, rfl : z = 0⟩ := hp
      exact Or.inl (mem_iUnion.2 ⟨F.index i, _, ⟨hs, ht, rfl⟩,
        F.coupon_eq i _ ⟨hs, ht, by norm_num⟩⟩)
    · obtain ⟨hs : s = 1 / 2, ht, rfl : z = 0⟩ := hp
      exact Or.inr (mem_iUnion.2 ⟨⟨F.index i.1, Fin.cast (F.size_eq i.1) i.2⟩, (s, t, (0 : ℝ)),
        ⟨hs, ht, rfl⟩, F.arc_eq i _ ⟨hs ▸ ⟨by norm_num, by norm_num⟩, ht, by norm_num⟩⟩)

/-- The boxes of the glued filling are images of those of the first piece. -/
theorem boxSet_subset_image {P Q : Filling S φ} {j : P.bare.W → Q.bare.W}
    (F : P.GraphImage Q j) (hF : Function.Bijective F.index) :
    boxSet Q.graph ⊆ j '' boxSet P.graph := by
  rintro y (hy | hy) <;> simp only [mem_iUnion, mem_image] at hy
  · obtain ⟨c, p, hp, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := hF.2 c
    exact ⟨_, coupon_mem_boxSet c hp, (F.coupon_eq c p hp).symm⟩
  · obtain ⟨⟨c, i⟩, p, hp, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := hF.2 c
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (P.graph.size c), Fin.cast (F.size_eq c) i' = i :=
      ⟨Fin.cast (F.size_eq c).symm i, by simp⟩
    exact ⟨_, arc_mem_boxSet ⟨c, i⟩ hp, (F.arc_eq ⟨c, i⟩ p hp).symm⟩

variable (P : ExtendedFilling S φ) (gP : C(↥P.toFilling.graph.supportᶜ, X))
  (hP : ∀ z, z.1 ∈ boxSet P.toFilling.graph ∪
    (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W → gP z = P.toFilling.map z)

omit hP in
/-- **Homotopies of the maps of the two pieces paste to one of the map of the glued filling.** -/
theorem exists_pastedMap {W : WeightedXCobordism X x} {f : P.surface.Iso W.base₀}
    {Q : ExtendedFilling S φ}
    (g : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
      (P.attachIso W f).toXHomeomorph)
    (F : P.toFilling.GraphImage Q.toFilling g.j₀) (hF : Function.Bijective F.index)
    (hmap : ∀ w h, Q.toFilling.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w)
    (HP : P.toFilling.map.HomotopicRel gP
      {z | z.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W})
    (gW : C(W.toXCobordism.W, X))
    (HW : W.toXCobordism.charMap.HomotopicRel gW ((𝓡∂ (2 + 1)).boundary W.toXCobordism.W)) :
    ∃ (gQ : C(↥Q.toFilling.graph.supportᶜ, X))
      (_ : ∀ z, z.1 ∈ boxSet Q.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary Q.toFilling.bare.W → gQ z = Q.toFilling.map z),
      Q.toFilling.map.HomotopicRel gQ
        {z | z.1 ∈ boxSet Q.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary Q.toFilling.bare.W} ∧
      (∀ w (h : w ∈ P.toFilling.graph.supportᶜ) h', gQ ⟨g.j₀ w, h'⟩ = gP ⟨w, h⟩) ∧
      ∀ w h, gQ ⟨g.j₁ w, h⟩ = gW w := by
  obtain ⟨FP⟩ := HP
  obtain ⟨FW⟩ := HW
  have hsupp := support_eq_image F hF
  have hseam : ∀ p w, g.j₀ p = g.j₁ w → ∃ m, P.toFilling.bare.incl₁ m = p ∧
      W.toXCobordism.incl₀ (f.toXHomeomorph.toDiffeomorph m) = w := fun p w e => by
    obtain ⟨m, hm⟩ := g.range_inter.subset ⟨⟨p, rfl⟩, ⟨w, e.symm⟩⟩
    obtain rfl : P.toFilling.bare.incl₁ m = p := g.isClosedEmbedding₀.injective hm
    exact ⟨m, rfl, g.isClosedEmbedding₁.injective ((g.glue m).symm.trans e)⟩
  have hb₁ : ∀ m, P.toFilling.bare.incl₁ m ∈ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W :=
    fun m => P.toFilling.bare.range_union ▸ Or.inr ⟨m, rfl⟩
  have hw₀ : ∀ m, W.toXCobordism.incl₀ m ∈ (𝓡∂ (2 + 1)).boundary W.toXCobordism.W :=
    fun m => W.toXCobordism.range_union ▸ Or.inl ⟨m, rfl⟩
  have hw₁ : ∀ m, W.toXCobordism.incl₁ m ∈ (𝓡∂ (2 + 1)).boundary W.toXCobordism.W :=
    fun m => W.toXCobordism.range_union ▸ Or.inr ⟨m, rfl⟩
  have hpre : g.j₀ ⁻¹' Q.toFilling.graph.supportᶜ = P.toFilling.graph.supportᶜ :=
    congrArg compl ((congrArg (g.j₀ ⁻¹' ·) hsupp).trans
      (g.isClosedEmbedding₀.injective.preimage_image _))
  have hj₁ : ∀ w, g.j₁ w ∈ Q.toFilling.graph.supportᶜ := fun w hw => by
    rw [hsupp] at hw
    obtain ⟨p, hp, e⟩ := hw
    obtain ⟨m, rfl, -⟩ := hseam p w e
    exact disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := P.toFilling.bare.W))
      (P.toFilling.graph.support_subset_interior hp) (hb₁ m)
  let i₀ : ↥P.toFilling.graph.supportᶜ → ↥Q.toFilling.graph.supportᶜ :=
    Q.toFilling.graph.supportᶜ.restrictPreimage g.j₀ ∘ Homeomorph.setCongr hpre.symm
  let i₁ : W.toXCobordism.W → ↥Q.toFilling.graph.supportᶜ := fun w => ⟨g.j₁ w, hj₁ w⟩
  have hi₀ : IsClosedEmbedding i₀ :=
    (g.isClosedEmbedding₀.restrictPreimage _).comp (Homeomorph.setCongr hpre.symm).isClosedEmbedding
  have hi₁ : IsClosedEmbedding i₁ :=
    (g.isClosedEmbedding₁.continuous.subtype_mk hj₁).isClosedEmbedding fun p q e =>
      g.isClosedEmbedding₁.injective (congrArg Subtype.val e)
  have hcov : range (Prod.map id i₀ : I × _ → I × _) ∪ range (Prod.map id i₁) = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases (g.range_union.symm ▸ mem_univ z.2.1 : z.2.1 ∈ range g.j₀ ∪ range g.j₁) with
      ⟨p, hp⟩ | ⟨w, hw⟩
    · have hp' : p ∈ P.toFilling.graph.supportᶜ := by
        rw [← hpre]; exact (congrArg (· ∈ _) hp).mpr z.2.2
      exact Or.inl ⟨(z.1, ⟨p, hp'⟩), Prod.ext rfl (Subtype.ext hp)⟩
    · exact Or.inr ⟨(z.1, w), Prod.ext rfl (Subtype.ext hw)⟩
  obtain ⟨K, hK₀, hK₁⟩ := HQFT.Model.exists_continuousMap_sumElim
    ((IsClosedEmbedding.id (X := I)).prodMap hi₀) ((IsClosedEmbedding.id (X := I)).prodMap hi₁)
    hcov FP.toHomotopy.toContinuousMap FW.toHomotopy.toContinuousMap (by
      rintro ⟨t, p⟩ ⟨t', w⟩ e
      obtain rfl : t = t' := (Prod.ext_iff.1 e).1
      have e₂ : g.j₀ p.1 = g.j₁ w := congrArg Subtype.val (Prod.ext_iff.1 e).2
      obtain ⟨m, hm, rfl⟩ := hseam p.1 w e₂
      show FP (t, p) = FW (t, _)
      refine ((FP.eq_fst t (Or.inr (hm ▸ hb₁ m))).trans ?_).trans (FW.eq_fst t (hw₀ _)).symm
      refine Eq.trans ?_ (f.toXHomeomorph.charMap_comp m).symm
      exact congrArg P.toFilling.map (Subtype.ext hm.symm))
  let gQ : C(↥Q.toFilling.graph.supportᶜ, X) :=
    K.comp ⟨fun z => ((1 : I), z), continuous_const.prodMk continuous_id⟩
  -- the pasted homotopy starts at the map of the glued filling and is fixed on boxes and boundary
  have hzero : ∀ z, K (0, z) = Q.toFilling.map z := fun z => by
    rcases (hcov.symm ▸ mem_univ ((0 : I), z) : ((0 : I), z) ∈ _ ∪ _) with
      ⟨⟨t, p⟩, hp⟩ | ⟨⟨t, w⟩, hw⟩
    · obtain rfl : t = 0 := (Prod.ext_iff.1 hp).1
      obtain rfl : i₀ p = z := (Prod.ext_iff.1 hp).2
      exact ((hK₀ ((0 : I), p)).trans (FP.apply_zero p)).trans
        (F.map_eq p.1 p.2 (i₀ p).2).symm
    · obtain rfl : t = 0 := (Prod.ext_iff.1 hw).1
      obtain rfl : i₁ w = z := (Prod.ext_iff.1 hw).2
      exact ((hK₁ ((0 : I), w)).trans (FW.apply_zero w)).trans (hmap w (i₁ w).2).symm
  have hrel : ∀ t z, z.1 ∈ boxSet Q.toFilling.graph ∪
      (𝓡∂ (2 + 1)).boundary Q.toFilling.bare.W → K (t, z) = Q.toFilling.map z := by
    rintro t ⟨y, hy⟩ (hz | hz)
    · obtain ⟨p, hp, hpy⟩ := boxSet_subset_image F hF hz
      have hp' : p ∈ P.toFilling.graph.supportᶜ := by
        rw [← hpre]; exact (congrArg (· ∈ _) hpy).mpr hy
      rw [← show i₀ ⟨p, hp'⟩ = ⟨y, hy⟩ from Subtype.ext hpy]
      exact ((hK₀ (t, ⟨p, hp'⟩)).trans (FP.eq_fst t (Or.inl hp))).trans
        (F.map_eq p hp' (i₀ ⟨p, hp'⟩).2).symm
    · rw [← Q.toFilling.bare.range_union] at hz
      rcases hz with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact (Q.toFilling.isEmpty₀.false m).elim
      obtain ⟨m, rfl⟩ := g.base₁.toDiffeomorph.surjective m
      have hmy := (g.incl₁_comp m).trans hm
      rw [← show i₁ (W.toXCobordism.incl₁ m) = ⟨y, hy⟩ from Subtype.ext hmy]
      exact ((hK₁ (t, _)).trans (FW.eq_fst t (hw₁ m))).trans (hmap _ (i₁ _).2).symm
  exact ⟨gQ, fun z hz => hrel 1 z hz,
    ⟨{ toFun := K, continuous_toFun := K.continuous, map_zero_left := hzero,
       map_one_left := fun _ => rfl, prop' := hrel }⟩,
    fun w h _ => (hK₀ ((1 : I), ⟨w, h⟩)).trans (FP.apply_one ⟨w, h⟩),
    fun w _ => (hK₁ ((1 : I), w)).trans (FW.apply_one w)⟩

/-- **Changed pieces glue to the changed filling.** -/
theorem exists_isGlued_withMap {W : WeightedXCobordism X x} {f : P.surface.Iso W.base₀}
    {Q : ExtendedFilling S φ} {a : W.base₁.Iso Q.surface} (hg : IsGlued P W f Q a)
    (HP : P.toFilling.map.HomotopicRel gP
      {z | z.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W})
    (gW : C(W.toXCobordism.W, X))
    (h₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, gW (W.toXCobordism.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, gW (W.toXCobordism.incl₁ p) = x)
    (HW : W.toXCobordism.charMap.HomotopicRel gW ((𝓡∂ (2 + 1)).boundary W.toXCobordism.W))
    (e₀ : W.base₀.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism gW h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₀)
    (e₁ : W.base₁.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism gW h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₁)
    (he₀ : ∀ m, e₀.toXHomeomorph.toDiffeomorph m = m)
    (he₁ : ∀ m, e₁.toXHomeomorph.toDiffeomorph m = m) :
    ∃ (gQ : C(↥Q.toFilling.graph.supportᶜ, X))
      (hQ : ∀ z, z.1 ∈ boxSet Q.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary Q.toFilling.bare.W → gQ z = Q.toFilling.map z),
      Q.toFilling.map.HomotopicRel gQ
        {z | z.1 ∈ boxSet Q.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary Q.toFilling.bare.W} ∧
      IsGlued (withMap P gP hP) _
        (isoTrans (isoSymm (withMapIso P gP hP)) (isoTrans f e₀)) (withMap Q gQ hQ)
        (isoTrans (isoSymm e₁) (isoTrans a (withMapIso Q gQ hQ))) := by
  obtain ⟨g, F, he, hF, hmap, hgl⟩ := hg
  obtain ⟨gQ, hQ, HQ, hQ₀, hQ₁⟩ := exists_pastedMap P gP g F hF hmap HP gW HW
  refine ⟨gQ, hQ, HQ, ?_⟩
  let F' : (withMap P gP hP).toFilling.GraphImage (withMap Q gQ hQ).toFilling
      g.j₀ :=
    { index := F.index
      index_injective := F.index_injective
      size_eq := F.size_eq
      perm_eq := F.perm_eq
      coupon_eq := F.coupon_eq
      arc_eq := F.arc_eq
      map_eq := hQ₀
      arcTrack_eq := F.arcTrack_eq
      couponTrack_eq := F.couponTrack_eq
      colour_eq := F.colour_eq
      hom_eq := F.hom_eq }
  refine ⟨{
      j₀ := g.j₀
      j₁ := g.j₁
      isClosedEmbedding₀ := g.isClosedEmbedding₀
      isClosedEmbedding₁ := g.isClosedEmbedding₁
      contMDiff₀ := g.contMDiff₀
      contMDiff₁ := g.contMDiff₁
      isPreserving₀ := g.isPreserving₀
      isPreserving₁ := g.isPreserving₁
      glue := fun m => (g.glue m).trans (congrArg (fun y => g.j₁ (W.toXCobordism.incl₀ y))
        (he₀ (f.toXHomeomorph.toDiffeomorph m)).symm)
      range_inter := g.range_inter
      range_union := g.range_union
      base₀ := g.base₀
      base₁ := g.base₁
      incl₀_comp := g.incl₀_comp
      incl₁_comp := g.incl₁_comp
      charMap₀ := g.charMap₀
      charMap₁ := g.charMap₁ }, F', fun m => ?_, hF,
    hQ₁, ?_⟩
  · refine Eq.trans ?_ (he m)
    show a.toXHomeomorph.toDiffeomorph (e₁.toXHomeomorph.toDiffeomorph.symm m) = _
    exact congrArg _ ((congrArg e₁.toXHomeomorph.toDiffeomorph.symm (he₁ m).symm).trans
      (e₁.toXHomeomorph.toDiffeomorph.symm_apply_apply m))
  · obtain ⟨hl₀, hl₁, β, hβ, hw⟩ := hgl
    refine ⟨hl₀, hl₁, β, hβ, hw.trans ?_⟩
    have hc : (⟨(P.attachIso W f).toXHomeomorph.toDiffeomorph,
        (P.attachIso W f).toXHomeomorph.toDiffeomorph.continuous⟩ :
          C(P.toFilling.bare.xBase₁.M, W.toXCobordism.xBase₀.M)) =
        ⟨fun m => e₀.toXHomeomorph.toDiffeomorph (f.toXHomeomorph.toDiffeomorph m),
          e₀.toXHomeomorph.toDiffeomorph.continuous.comp
            f.toXHomeomorph.toDiffeomorph.continuous⟩ :=
      ContinuousMap.ext fun m => (he₀ _).symm
    exact congrArg (fun c => P.weight + W.weight - β.maslovIndexB P.bare.pushLagrangian
      P.bare.lagrangian₁ (W.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1 c))) hc

end ShortProofs.SurgeryHQFT

end
