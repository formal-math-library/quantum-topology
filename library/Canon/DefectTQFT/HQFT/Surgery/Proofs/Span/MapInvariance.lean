/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Coherence
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.MapHomotopy
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Pairing

/-!
# Intertwiners and homotopies of maps

If the scalars of closed fillings do not change under homotopies of the map relative to the
thickened graph, no intertwiner changes under such homotopies relative also to the boundary, and
homotopic maps of a cobordism then give one intertwiner.

## Main results

* `ShortProofs.SurgeryHQFT.exists_withMap_union`: the changed union.
* `ShortProofs.SurgeryHQFT.KeepsFillings.conjIso_withMap`: invariance from closed scalars.
* `ShortProofs.SurgeryHQFT.exists_glue_homotopy`: homotopic maps of a cobordism.
-/

open Set Topology CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.HQFTUnique (capUnion)
open scoped TensorProduct Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The boxes of a union are images of those of the two pieces. -/
theorem boxSet_subset_union {P T U : Filling S φ} {i : P.bare.W → U.bare.W}
    {j : T.bare.W → U.bare.W} (F : P.GraphImage U i) (F' : T.GraphImage U j)
    (hc : IsCompl (range F.index) (range F'.index)) :
    boxSet U.graph ⊆ i '' boxSet P.graph ∪ j '' boxSet T.graph := by
  rintro y (hy | hy) <;> simp only [mem_iUnion, mem_image] at hy
  · obtain ⟨c, p, hp, rfl⟩ := hy
    rcases ((Set.ext_iff.1 hc.sup_eq_top c).2 trivial : c ∈ range F.index ∪ range F'.index) with
      ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl ⟨_, coupon_mem_boxSet c hp, (F.coupon_eq c p hp).symm⟩
    · exact Or.inr ⟨_, coupon_mem_boxSet c hp, (F'.coupon_eq c p hp).symm⟩
  · obtain ⟨⟨c, l⟩, p, hp, rfl⟩ := hy
    rcases ((Set.ext_iff.1 hc.sup_eq_top c).2 trivial : c ∈ range F.index ∪ range F'.index) with
      ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl ⟨_, arc_mem_boxSet ⟨c, Fin.cast (F.size_eq c).symm l⟩ hp,
        (F.arc_eq ⟨c, Fin.cast (F.size_eq c).symm l⟩ p hp).symm⟩
    · exact Or.inr ⟨_, arc_mem_boxSet ⟨c, Fin.cast (F'.size_eq c).symm l⟩ hp,
        (F'.arc_eq ⟨c, Fin.cast (F'.size_eq c).symm l⟩ p hp).symm⟩

/-- **A changed piece makes a changed union.** -/
theorem exists_withMap_union {P T U : ExtendedFilling S φ}
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare T.toFilling.bare U.toFilling.bare)
    (D₁ : P.surface.DisjointUnion T.surface U.surface)
    (F : P.toFilling.GraphImage U.toFilling D₀.i) (F' : T.toFilling.GraphImage U.toFilling D₀.j)
    (hi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index))
    (g : C(↥P.toFilling.graph.supportᶜ, X))
    (h : ∀ z, z.1 ∈ boxSet P.toFilling.graph ∪
      (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W → g z = P.toFilling.map z)
    (HP : P.toFilling.map.HomotopicRel g
      {z | z.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W}) :
    ∃ (gU : C(↥U.toFilling.graph.supportᶜ, X))
      (hU : ∀ z, z.1 ∈ boxSet U.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary U.toFilling.bare.W → gU z = U.toFilling.map z),
      U.toFilling.map.HomotopicRel gU
        {z | z.1 ∈ boxSet U.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary U.toFilling.bare.W} ∧
      ∃ (D₁' : (withMap P g h).surface.DisjointUnion T.surface (withMap U gU hU).surface)
        (F₁ : (withMap P g h).toFilling.GraphImage (withMap U gU hU).toFilling D₀.i)
        (F₂ : T.toFilling.GraphImage (withMap U gU hU).toFilling D₀.j),
        D₁'.toDisjointUnion.i = D₁.toDisjointUnion.i ∧
        D₁'.toDisjointUnion.j = D₁.toDisjointUnion.j ∧
        F₁.index = F.index ∧ F₂.index = F'.index := by
  obtain ⟨FP⟩ := HP
  have hcpl : range D₀.i ∪ range D₀.j = univ := D₀.isCompl_range.sup_eq_top
  have hei : IsClosedEmbedding D₀.i :=
    D₀.isLocalDiffeomorph_i.contMDiff.continuous.isClosedEmbedding D₀.injective_i
  have hej : IsClosedEmbedding D₀.j :=
    D₀.isLocalDiffeomorph_j.contMDiff.continuous.isClosedEmbedding D₀.injective_j
  let A := D₀.i ⁻¹' U.toFilling.graph.supportᶜ
  let B := D₀.j ⁻¹' U.toFilling.graph.supportᶜ
  let ι₀ : A → ↥U.toFilling.graph.supportᶜ := U.toFilling.graph.supportᶜ.restrictPreimage D₀.i
  let ι₁ : B → ↥U.toFilling.graph.supportᶜ := U.toFilling.graph.supportᶜ.restrictPreimage D₀.j
  let a : C(A, ↥P.toFilling.graph.supportᶜ) :=
    ⟨fun p => ⟨p.1, notMem_support_of_graphImage F p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let b : C(B, ↥T.toFilling.graph.supportᶜ) :=
    ⟨fun p => ⟨p.1, notMem_support_of_graphImage F' p.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hcov : range (Prod.map id ι₀ : I × _ → I × _) ∪ range (Prod.map id ι₁) = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases (hcpl.symm ▸ mem_univ z.2.1 : z.2.1 ∈ range D₀.i ∪ range D₀.j) with
      ⟨p, hp⟩ | ⟨p, hp⟩
    · exact Or.inl ⟨(z.1, ⟨p, (congrArg (· ∈ _) hp).mpr z.2.2⟩), Prod.ext rfl (Subtype.ext hp)⟩
    · exact Or.inr ⟨(z.1, ⟨p, (congrArg (· ∈ _) hp).mpr z.2.2⟩), Prod.ext rfl (Subtype.ext hp)⟩
  obtain ⟨K, hK₀, hK₁⟩ := HQFT.Model.exists_continuousMap_sumElim
    ((IsClosedEmbedding.id (X := I)).prodMap (hei.restrictPreimage _))
    ((IsClosedEmbedding.id (X := I)).prodMap (hej.restrictPreimage _))
    hcov (FP.toHomotopy.toContinuousMap.comp ((ContinuousMap.id I).prodMap a))
    (T.toFilling.map.comp (b.comp ⟨Prod.snd, continuous_snd⟩)) (by
      rintro ⟨t, p⟩ ⟨t', q⟩ e
      exact (disjoint_left.1 D₀.isCompl_range.disjoint ⟨p.1, rfl⟩
        ⟨q.1, (congrArg Subtype.val (Prod.ext_iff.1 e).2).symm⟩).elim)
  let gU : C(↥U.toFilling.graph.supportᶜ, X) :=
    K.comp ⟨fun z => ((1 : I), z), continuous_const.prodMk continuous_id⟩
  have hzero : ∀ z, K (0, z) = U.toFilling.map z := fun z => by
    rcases (hcov.symm ▸ mem_univ ((0 : I), z) : ((0 : I), z) ∈ _ ∪ _) with
      ⟨⟨t, p⟩, hp⟩ | ⟨⟨t, q⟩, hq⟩
    · obtain rfl : t = 0 := (Prod.ext_iff.1 hp).1
      obtain rfl : ι₀ p = z := (Prod.ext_iff.1 hp).2
      exact ((hK₀ ((0 : I), p)).trans (FP.apply_zero (a p))).trans
        (F.map_eq p.1 (a p).2 (ι₀ p).2).symm
    · obtain rfl : t = 0 := (Prod.ext_iff.1 hq).1
      obtain rfl : ι₁ q = z := (Prod.ext_iff.1 hq).2
      exact (hK₁ ((0 : I), q)).trans (F'.map_eq q.1 (b q).2 (ι₁ q).2).symm
  have hside₀ : ∀ t p (hy : D₀.i p ∈ U.toFilling.graph.supportᶜ),
      p ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W →
      K (t, ⟨D₀.i p, hy⟩) = U.toFilling.map ⟨D₀.i p, hy⟩ := fun t p hy hp =>
    ((hK₀ (t, ⟨p, hy⟩)).trans (FP.eq_fst t hp)).trans
      (F.map_eq p (notMem_support_of_graphImage F hy) hy).symm
  have hside₁ : ∀ t q (hy : D₀.j q ∈ U.toFilling.graph.supportᶜ),
      K (t, ⟨D₀.j q, hy⟩) = U.toFilling.map ⟨D₀.j q, hy⟩ := fun t q hy =>
    (hK₁ (t, ⟨q, hy⟩)).trans (F'.map_eq q (notMem_support_of_graphImage F' hy) hy).symm
  have hrel : ∀ t z, z.1 ∈ boxSet U.toFilling.graph ∪
      (𝓡∂ (2 + 1)).boundary U.toFilling.bare.W → K (t, z) = U.toFilling.map z := by
    rintro t ⟨y, hy⟩ (hz | hz)
    · rcases boxSet_subset_union F F' hc hz with ⟨p, hp, rfl⟩ | ⟨q, -, rfl⟩
      exacts [hside₀ t p hy (Or.inl hp), hside₁ t q hy]
    · rw [← U.toFilling.bare.range_union] at hz
      rcases hz with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact (U.toFilling.isEmpty₀.false m).elim
      rcases ((Set.ext_iff.1 D₀.base₁.isCompl_range.sup_eq_top m).2 trivial :
        m ∈ range D₀.base₁.i ∪ range D₀.base₁.j) with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · obtain rfl := (D₀.incl₁_i m).trans hm
        exact hside₀ t _ hy (Or.inr (P.toFilling.bare.range_union ▸ Or.inr ⟨m, rfl⟩))
      · obtain rfl := (D₀.incl₁_j m).trans hm
        exact hside₁ t _ hy
  refine ⟨gU, fun z hz => hrel 1 z hz,
    ⟨{ toFun := K, continuous_toFun := K.continuous, map_zero_left := hzero,
       map_one_left := fun _ => rfl, prop' := hrel }⟩,
    ⟨{ D₁.toDisjointUnion with charMap_i := fun m => ?_, charMap_j := fun m => ?_ },
      D₁.lagrangian_eq⟩,
    { index := F.index
      index_injective := F.index_injective
      size_eq := F.size_eq
      perm_eq := F.perm_eq
      coupon_eq := F.coupon_eq
      arc_eq := F.arc_eq
      map_eq := fun w hw hw' => (hK₀ ((1 : I), ⟨w, hw'⟩)).trans (FP.apply_one ⟨w, hw⟩)
      arcTrack_eq := F.arcTrack_eq
      couponTrack_eq := F.couponTrack_eq
      colour_eq := F.colour_eq
      hom_eq := F.hom_eq },
    { index := F'.index
      index_injective := F'.index_injective
      size_eq := F'.size_eq
      perm_eq := F'.perm_eq
      coupon_eq := F'.coupon_eq
      arc_eq := F'.arc_eq
      map_eq := fun w _ hw' => hK₁ ((1 : I), ⟨w, hw'⟩)
      arcTrack_eq := F'.arcTrack_eq
      couponTrack_eq := F'.couponTrack_eq
      colour_eq := F'.colour_eq
      hom_eq := F'.hom_eq }, rfl, rfl, rfl, rfl⟩
  · show gU ⟨U.toFilling.bare.incl₁ (D₁.toDisjointUnion.i m), _⟩ = g ⟨P.toFilling.bare.incl₁ m, _⟩
    have e : U.toFilling.bare.incl₁ (D₁.toDisjointUnion.i m) = D₀.i (P.toFilling.bare.incl₁ m) :=
      (congrArg _ (hi m)).trans (D₀.incl₁_i m).symm
    have hy : D₀.i (P.toFilling.bare.incl₁ m) ∈ U.toFilling.graph.supportᶜ :=
      e ▸ U.toFilling.incl₁_mem _
    exact (congrArg gU (Subtype.ext e)).trans
      ((hK₀ ((1 : I), ⟨_, hy⟩)).trans (FP.apply_one (a ⟨_, hy⟩)))
  · show gU ⟨U.toFilling.bare.incl₁ (D₁.toDisjointUnion.j m), _⟩ =
      T.toFilling.map ⟨T.toFilling.bare.incl₁ m, _⟩
    have e : U.toFilling.bare.incl₁ (D₁.toDisjointUnion.j m) = D₀.j (T.toFilling.bare.incl₁ m) :=
      (congrArg _ (hj m)).trans (D₀.incl₁_j m).symm
    have hy : D₀.j (T.toFilling.bare.incl₁ m) ∈ U.toFilling.graph.supportᶜ :=
      e ▸ U.toFilling.incl₁_mem _
    exact (congrArg gU (Subtype.ext e)).trans (hK₁ ((1 : I), ⟨_, hy⟩))

variable {V H : ExtendedHQFT X x k}
  {Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface}

/-- **The intertwiner does not see homotopies of the map**, if the scalars of closed fillings do
not. -/
theorem KeepsFillings.conjIso_withMap (hK : KeepsFillings Φ)
    (hinv : ∀ (Z : ExtendedFilling S φ) (g : C(↥Z.toFilling.graph.supportᶜ, X))
      (h : ∀ z, z.1 ∈ boxSet Z.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W → g z = Z.toFilling.map z),
      Z.toFilling.map.HomotopicRel g
        {z | z.1 ∈ boxSet Z.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W} →
      ∀ hZ : IsEmpty Z.surface.toXManifold.M,
        closedScalar Φ (withMap Z g h) hZ = closedScalar Φ Z hZ)
    (P : ExtendedFilling S φ) (g : C(↥P.toFilling.graph.supportᶜ, X))
    (h : ∀ z, z.1 ∈ boxSet P.toFilling.graph ∪
      (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W → g z = P.toFilling.map z)
    (HP : P.toFilling.map.HomotopicRel g
      {z | z.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W}) :
    conjIso V H (withMapIso P g h) (Φ P) = Φ (withMap P g h) := by
  let Q : Bool → ExtendedFilling S φ := fun i => bif i then withMap P g h else P
  let e : ∀ i, (Q i).surface.Iso (withMap P g h).surface := fun i =>
    Bool.rec (motive := fun i => (Q i).surface.Iso (withMap P g h).surface)
      (withMapIso P g h) (isoRefl _) i
  have hsum : ∑ i, (bif i then (-1 : k) else 1) • conjIso V H (e i) (Φ (Q i)) = 0 := by
    refine hK.sum_carried_eq_zero Q e _ fun n T e' => ?_
    let D := unionData (withMap P g h).surface (revSurface (withMap P g h).surface)
      (capUnion (withMap P g h).surface.toXManifold)
    obtain ⟨U, D₀, D₁, F, F', hi, hj, hc, hw⟩ := exists_extendedFilling_sum P T
    obtain ⟨gU, hU, HU, D₁', F₁, F₂, hDi, hDj, hFi, hFj⟩ :=
      exists_withMap_union D₀ D₁ F F' hi hj hc g h HP
    obtain ⟨u, hui, huj⟩ := exists_iso_of_unions D₁ D (withMapIso P g h) e'
    obtain ⟨Z, a, hg⟩ := exists_isGlued U (capW (withMap P g h).surface n) u
    obtain ⟨gZ, hgZ, HZ, hg'⟩ := exists_isGlued_withMap U gU hU hg HU
      (capW (withMap P g h).surface n).toXCobordism.charMap
      (capW (withMap P g h).surface n).toXCobordism.charMap_basepoint₀
      (capW (withMap P g h).surface n).toXCobordism.charMap_basepoint₁
      (ContinuousMap.HomotopicRel.refl _) (isoRefl _) (isoRefl _) (fun _ => rfl) (fun _ => rfl)
    have h₀ : IsPaired Φ P (withMapIso P g h) T e' n Z := ⟨U, u, a, hg,
      (unionHom_eq_conjIso D (withMapIso P g h) e' u hui huj
        (hK.union P T U D₀ D₁ F F' hi hj hc hw)).symm⟩
    have h₁ : IsPaired Φ (withMap P g h) (isoRefl _) T e' n (withMap Z gZ hgZ) :=
      ⟨withMap U gU hU, _, _, hg',
        (unionHom_eq_conjIso D (isoRefl (withMap P g h).surface) e' _
          (fun m => (congrArg u.toXHomeomorph.toDiffeomorph (congrFun hDi m)).trans (hui m))
          (fun m => (congrArg u.toXHomeomorph.toDiffeomorph (congrFun hDj m)).trans (huj m))
          (hK.union (withMap P g h) T (withMap U gU hU) D₀ D₁' F₁ F₂ (fun m => (congrFun hDi m).trans (hi m))
            (fun m => (congrFun hDj m).trans (hj m)) (hFi.symm ▸ hFj.symm ▸ hc) hw)).symm⟩
    refine ⟨fun i => bif i then withMap Z gZ hgZ else Z,
      fun i => Bool.rec (motive := fun i => IsPaired Φ (Q i) (e i) T e' n
        (bif i then withMap Z gZ hgZ else Z)) h₀ h₁ i, ?_⟩
    simp only [Fintype.sum_bool, cond_true, cond_false, one_mul, neg_one_mul]
    exact neg_add_eq_zero.2 (hinv Z gZ hgZ HZ h₀.isEmpty)
  simp only [Fintype.sum_bool, cond_true, cond_false, one_smul, neg_one_smul] at hsum
  exact ((neg_add_eq_zero.1 hsum).symm.trans (conjIso_refl (isoRefl _) (fun _ => rfl) _)).trans rfl

/-- **Homotopic maps of a cobordism give one intertwiner**, if intertwiners do not see homotopies
of the map. -/
theorem exists_glue_homotopy
    (hwith : ∀ (P : ExtendedFilling S φ) (g : C(↥P.toFilling.graph.supportᶜ, X))
      (h : ∀ z, z.1 ∈ boxSet P.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W → g z = P.toFilling.map z),
      P.toFilling.map.HomotopicRel g
        {z | z.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W} →
      conjIso V H (withMapIso P g h) (Φ P) = Φ (withMap P g h))
    (W : WeightedXCobordism X x) (g : C(W.toXCobordism.W, X))
    (h₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x)
    (HW : W.toXCobordism.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.toXCobordism.W))
    (e₀ : W.base₀.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₀)
    (e₁ : W.base₁.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₁)
    (he₀ : ∀ m, e₀.toXHomeomorph.toDiffeomorph m = m)
    (he₁ : ∀ m, e₁.toXHomeomorph.toDiffeomorph m = m)
    (P : ExtendedFilling S φ) (f : P.surface.Iso W.base₀) :
    ∃ (Q : ExtendedFilling S φ) (a : W.base₁.Iso Q.surface)
      (f' : P.surface.Iso (WeightedXCobordism.mk
        (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
        W.lagrangian₁ W.isLagrangian₁ W.weight).base₀)
      (Q' : ExtendedFilling S φ) (a' : (WeightedXCobordism.mk
        (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
        W.lagrangian₁ W.isLagrangian₁ W.weight).base₁.Iso Q'.surface),
      (∀ m, f'.toXHomeomorph.toDiffeomorph m =
        e₀.toXHomeomorph.toDiffeomorph (f.toXHomeomorph.toDiffeomorph m)) ∧
      IsGlued P W f Q a ∧ IsGlued P _ f' Q' a' ∧
      conjIso V H (isoSymm a') (Φ Q') = conjIso V H e₁ (conjIso V H (isoSymm a) (Φ Q)) := by
  obtain ⟨Q, a, hg⟩ := exists_isGlued P W f
  obtain ⟨gQ, hQ, HQ, hg'⟩ := exists_isGlued_withMap P P.toFilling.map (fun _ _ => rfl) hg
    (ContinuousMap.HomotopicRel.refl _) g h₀ h₁ HW e₀ e₁ he₀ he₁
  refine ⟨Q, a, isoTrans (isoSymm (withMapIso P P.toFilling.map fun _ _ => rfl)) (isoTrans f e₀),
    withMap Q gQ hQ, _, fun _ => rfl, hg, hg', ?_⟩
  rw [← hwith Q gQ hQ HQ, ← conjIso_isoTrans, ← conjIso_isoTrans]
  exact congrArg (fun t : _ ≃ₗ[k] _ => t (Φ Q)) (conjIso_congr fun _ => rfl)

end ShortProofs.SurgeryHQFT

end
