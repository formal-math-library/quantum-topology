import Canon.Bridge.Proofs.Hyperbolic.Filling.Collars
import Canon.Bridge.Proofs.Hyperbolic.Filling.Sides
import Canon.Lemmas.Manifold3.DehnFillingManifold

/-!
# The sides of the tori in a filling

Let the quotient of a truncation be the complement of collared tori in a compact manifold `N`,
each torus at the cusp of a thin part of its collar, and let `Y` be a filling of `N` along some of
the tori. Then each solid torus and the end of its cusp make up a side in the interior of `Y`, and
the interior is that of the filling of the truncation.

## Main results

* `Canon.IsCuspEnds.exists_filling_homeomorph_of_collars`
-/

noncomputable section

open Set Topology Function
open scoped unitInterval MatrixGroups

namespace Canon

variable {ι M : Type} [Finite ι] [TopologicalSpace M] [CompactSpace M]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  {η : ι → ℝ} {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
  {N Y κ : Type*} [TopologicalSpace N] [CompactSpace N] [TopologicalSpace Y]
  [T2Space Y] [Finite κ]
  {f : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N}
  {col : ι → Torus × Ico (0 : ℝ) 1 → N} {tor : ι → Torus → N}

/-- A filling of a compact manifold with the quotient for interior, along tori that are at their
cusps and curves homotopic in the ends to curves with the coefficients, has the interior of the
filling of the truncation with these coefficients. -/
theorem IsCuspEnds.exists_filling_homeomorph_of_collars (hE : IsCuspEnds g h a b j e η E)
    (H : IsHoroballTruncationBy Γ g h a b j e) [Nonempty M] (hf : IsOpenEmbedding f)
    (hcol : ∀ i, IsOpenEmbedding (col i))
    (hdisj : Pairwise fun i i' => Disjoint (range (col i)) (range (col i')))
    (hcol0 : ∀ i z, col i (z, ⟨0, left_mem_Ico.2 one_pos⟩) = tor i z)
    (hrange : range f = (⋃ i, range fun z => col i (z, ⟨0, left_mem_Ico.2 one_pos⟩))ᶜ)
    (hbd : TopManifold.boundary 3 N = ⋃ i, range (tor i))
    (cusp : ι ≃ ι) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hsub : ∀ i (x : Torus × Ico (0 : ℝ) 1), 0 < (x.2 : ℝ) → (x.2 : ℝ) < δ →
      col i x ∈ f '' (E (cusp i) '' {y | h (cusp i) < y.2}))
    (hdeep : ∀ i (y : Torus × ℝ), h (cusp i) ≤ y.2 → f (E (cusp i) y) ∈ range (col i))
    {ν : κ → ι} (hσ : ∀ x, cusp (ν x) = ν x) {jY : N → Y}
    {gY : κ → Metric.closedBall (0 : ℂ) 1 × Circle → Y} {curve : κ → Circle → N}
    (hg : Manifold3.IsDehnFillingGluing jY gY (fun x => range (tor (ν x))) curve)
    (hYb : TopManifold.boundary 3 Y =
      jY '' (TopManifold.boundary 3 N \ ⋃ x, range (tor (ν x))))
    (hYb' : IsClosed (TopManifold.boundary 3 Y))
    (htubes : ∀ x, ∃ τ : Circle × ℂ → Y, IsOpenEmbedding τ ∧
      (∀ w, τ w ∈ (TopManifold.boundary 3 Y)ᶜ) ∧
      range (gY x) ∪ jY '' range (col (ν x)) ⊆ range τ)
    {p q : κ → ℤ} (d : ι → PrimitiveSurgeryCoefficient)
    (hd : ∀ x, ∃ hc, d (ν x) = some ⟨(p x, q x), hc⟩) (hd' : ∀ i ∉ range ν, d i = none)
    {tc : κ → C(Circle, Torus)} (htc : ∀ x w, tor (ν x) (tc x w) = curve x w) {t₀ : Ico (0 : ℝ) 1}
    (ht₀ : 0 < (t₀ : ℝ) ∧ (t₀ : ℝ) < δ)
    (hclass : ∀ x, ∃ c : C(Circle, Torus), c.Homotopic (torusCurve (p x) (q x)) ∧
      ∃ t : C(Circle, ℝ), ∀ w, h (ν x) < t w ∧
        f (E (ν x) (c w, t w)) = col (ν x) (tc x w, t₀)) :
    ∃ (N' : Type) (_ : TopologicalSpace N'),
      IsDehnFillingWithPrimitiveCoefficients e d N' ∧
      Nonempty (↥(TopManifold.boundary 3 Y)ᶜ ≃ₜ manifoldInterior 3 N') := by
  classical
  have htor : Pairwise fun i i' => Disjoint (range (tor i)) (range (tor i')) := fun i i' hii' =>
    (hdisj hii').mono
      (show range (tor i) ⊆ range (col i) from range_subset_iff.2 fun z => ⟨_, hcol0 i z⟩)
      (show range (tor i') ⊆ range (col i') from range_subset_iff.2 fun z => ⟨_, hcol0 i' z⟩)
  have hν : Injective ν := fun x x' hxx' => by
    by_contra hne
    obtain ⟨n, hn⟩ := hg.nonempty_torus x
    exact Set.disjoint_left.1 (hg.disjoint_torus hne) hn (hxx' ▸ hn)
  -- the pieces of the interior of the filling
  have hjf : ∀ y, jY (f y) ∈ (TopManifold.boundary 3 Y)ᶜ := fun y hy => by
    rw [hYb] at hy
    obtain ⟨n, hn, hny⟩ := hy
    have := hg.1.injective hny ▸ hn.1
    rw [hbd] at this
    have hm : f y ∈ range f := mem_range_self y
    rw [hrange] at hm
    simp only [hcol0] at hm
    exact hm this
  let fZ : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 →
      ↥(TopManifold.boundary 3 Y)ᶜ := fun y => ⟨jY (f y), hjf y⟩
  have hfT : ∀ y, f y ∉ ⋃ x, range (tor (ν x)) := fun y hy => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    have hm : f y ∈ range f := mem_range_self y
    rw [hrange] at hm
    simp only [hcol0] at hm
    exact hm (mem_iUnion.2 ⟨_, hx⟩)
  have hfZ : IsOpenEmbedding fZ := by
    refine IsOpenEmbedding.of_comp _
      hYb'.isOpen_compl.isOpenEmbedding_subtypeVal ?_
    obtain ⟨hemb, -⟩ := hg.isOpenEmbedding_compl
    refine hemb.comp (IsOpenEmbedding.of_comp (fun y => (⟨f y, hfT y⟩ :
      ((⋃ x, range (tor (ν x)))ᶜ : Set N))) (IsOpen.isOpenEmbedding_subtypeVal ?_) hf)
    exact (isClosed_iUnion_of_finite fun x => hg.isClosed_torus x).isOpen_compl
  let C : filledCusps d → Set ↥(TopManifold.boundary 3 Y)ᶜ := fun i =>
    Subtype.val ⁻¹' ⋃ x ∈ ν ⁻¹' {(i : ι)}, range (gY x)
  have hfill : ∀ i : filledCusps d, ∃ x, ν x = i := fun i => by
    by_contra hn
    exact Option.not_isSome_iff_eq_none.2 (hd' i hn) i.2
  have hCx : ∀ (i : filledCusps d) x, ν x = i →
      C i = Subtype.val ⁻¹' range (gY x) := fun i x hx => by
    simp only [C, show ν ⁻¹' {(i : ι)} = {x} from
      eq_singleton_iff_unique_mem.2 ⟨hx, fun x' hx' => hν (Eq.trans hx' hx.symm)⟩,
      biUnion_singleton]
  have hgZ : ∀ x, range (gY x) ⊆ (TopManifold.boundary 3 Y)ᶜ := fun x y hy hb => by
    rw [hYb] at hb
    obtain ⟨n, hn, rfl⟩ := hb
    exact hn.2 (mem_iUnion.2 ⟨x, (hg.preimage_range x).subset hy⟩)
  have hK : ∀ i, IsCompact (jY '' (f '' (E (cusp i) '' {y | h (cusp i) ≤ y.2}) ∪
      range (tor i))) := fun i => by
    have hc := hE.isClosed_end_union_torus hf hcol hdisj hrange hδ.1 hsub i
    simp only [hcol0] at hc
    exact hc.isCompact.image hg.1.continuous
  have hside : ∀ (i : filledCusps d) x, ν x = i →
      Subtype.val '' cuspSide h E fZ i (C i) =
        range (gY x) ∪ jY '' (f '' (E (cusp (ν x)) '' {y | h (cusp (ν x)) ≤ y.2}) ∪
          range (tor (ν x))) := fun i x hx => by
    rw [hσ x, hx, cuspSide, hCx i x hx, image_union, Subtype.image_preimage_coe,
      inter_eq_right.2 (hgZ x), image_union, ← image_comp Subtype.val fZ,
      show Subtype.val ∘ fZ = jY ∘ f from rfl, image_comp jY f]
    refine Subset.antisymm
      (union_subset_union_right _ subset_union_left) (union_subset subset_union_left ?_)
    refine union_subset subset_union_right (subset_union_of_subset_left ?_ _)
    rintro _ ⟨n, hn, rfl⟩
    exact (hg.preimage_range x).superset (hx.symm ▸ hn)
  have hcov : range fZ ∪ ⋃ i, C i = univ := by
    refine eq_univ_of_forall fun ⟨y, hy⟩ => ?_
    have hC : ∀ x, y ∈ range (gY x) → (⟨y, hy⟩ : ↥(TopManifold.boundary 3 Y)ᶜ) ∈ ⋃ i, C i :=
      fun x hx => by
        obtain ⟨hc, hdx⟩ := hd x
        refine mem_iUnion.2 ⟨⟨ν x, show (d (ν x)).isSome by simp [hdx]⟩, ?_⟩
        rw [hCx _ x rfl]
        exact hx
    rcases (hg.2.2.2.1.symm ▸ mem_univ y : y ∈ range jY ∪ ⋃ x, range (gY x)) with ⟨n, rfl⟩ | hy'
    · by_cases hn : n ∈ range f
      · obtain ⟨z, rfl⟩ := hn
        exact Or.inl ⟨z, rfl⟩
      · rw [hrange, notMem_compl_iff] at hn
        simp only [hcol0] at hn
        by_cases hnT : n ∈ ⋃ x, range (tor (ν x))
        · obtain ⟨x, hx⟩ := mem_iUnion.1 hnT
          exact Or.inr (hC x ((hg.preimage_range x).superset hx))
        · exact absurd (hYb ▸ mem_image_of_mem jY (show n ∈ TopManifold.boundary 3 N \ _ from
            ⟨hbd ▸ hn, hnT⟩)) hy
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hy'
      exact Or.inr (hC x hx)
  have hCf : ∀ i, Disjoint (C i) (range fZ) := fun i => by
    refine Set.disjoint_left.2 fun y hy ⟨z, hz⟩ => ?_
    obtain ⟨x, hx⟩ := hfill i
    rw [hCx i x hx] at hy
    subst hz
    exact hfT z (mem_iUnion.2 ⟨x, (hg.preimage_range x).subset hy⟩)
  have hCC : Pairwise fun i i' => Disjoint (C i) (C i') := fun i i' hii' => by
    obtain ⟨x, hx⟩ := hfill i
    obtain ⟨x', hx'⟩ := hfill i'
    rw [hCx i x hx, hCx i' x' hx']
    exact (hg.2.2.1 x x' fun hxx' => hii' (Subtype.ext (by rw [← hx, ← hx', hxx']))).preimage _
  have hV : ∀ i : filledCusps d, IsCompact (cuspSide h E fZ i (C i)) := fun i => by
    obtain ⟨x, hx⟩ := hfill i
    rw [Subtype.isCompact_iff, hside i x hx]
    exact (isCompact_range (hg.2.1 x).continuous).union (hK _)
  have hunf : ∀ i ∉ filledCusps d, IsClosed (fZ '' (E i '' {y | h i ≤ y.2})) := fun i hi => by
    have hk : cusp.symm i ∉ range ν := by
      rintro ⟨x, hx⟩
      refine hi ?_
      obtain ⟨hc, hdx⟩ := hd x
      obtain rfl : ν x = i := by rw [← hσ x, hx, cusp.apply_symm_apply]
      simp [hdx]
    convert (hK (cusp.symm i)).isClosed.preimage
      (continuous_subtype_val (p := (· ∈ (TopManifold.boundary 3 Y)ᶜ))) using 1
    rw [cusp.apply_symm_apply, image_union, preimage_union]
    rw [preimage_eq_empty (s := jY '' range (tor (cusp.symm i)))]
    · rw [union_empty, ← image_comp jY f, show jY ∘ f = Subtype.val ∘ fZ from rfl,
        image_comp Subtype.val fZ, Subtype.val_injective.preimage_image]
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨n, hn, rfl⟩ ⟨y, hy⟩
      refine y.2 (hy ▸ hYb ▸ mem_image_of_mem jY (show n ∈ TopManifold.boundary 3 N \ _ from
        ⟨hbd ▸ mem_iUnion.2 ⟨_, hn⟩, fun hnT => ?_⟩))
      obtain ⟨x, hx⟩ := mem_iUnion.1 hnT
      exact Set.disjoint_left.1 (htor fun he => hk ⟨x, he.symm⟩) hn hx
  have hconn : ∀ i : filledCusps d, IsPreconnected (cuspSide h E fZ i (C i)) := fun i => by
    obtain ⟨x, hx⟩ := hfill i
    rw [← IsInducing.subtypeVal.isPreconnected_image, hside i x hx]
    have := Manifold3.connectedSpace_closedBall_prod_circle
    have hend : IsPreconnected (f '' (E (cusp (ν x)) '' (univ ×ˢ Ici (h (cusp (ν x)))))) :=
      ((isPreconnected_univ.prod isPreconnected_Ici).image _
        ((hE.continuousOn_end _).mono fun y hy => (hE.eta_lt _).trans_le hy.2)).image _
          hf.continuous.continuousOn
    rw [show (univ : Set Torus) ×ˢ Ici (h (cusp (ν x))) = {y : Torus × ℝ | h (cusp (ν x)) ≤ y.2} by
      ext y; simp] at hend
    refine (isPreconnected_range (hg.2.1 x).continuous).union' ⟨jY (tor (ν x) (1, 1)),
      (hg.preimage_range x).superset (mem_range_self _),
      mem_image_of_mem _ (Or.inr (mem_range_self _))⟩
      ((hend.subset_closure subset_union_left (union_subset subset_closure ?_)).image _
        hg.1.continuous.continuousOn)
    rintro _ ⟨z, rfl⟩
    rw [← hcol0]
    exact subset_closure_of_collar_mem hcol hδ.1 (fun w h0 hw => image_mono (image_mono
      (f := E (cusp (ν x))) (s := {y | h (cusp (ν x)) < y.2}) (t := {y | h (cusp (ν x)) ≤ y.2})
      fun y hy => le_of_lt (show h (cusp (ν x)) < y.2 from hy)) (hsub _ w h0 hw)) z
  have htube : ∀ i : filledCusps d, ∃ ρ : Circle × ℂ → ↥(TopManifold.boundary 3 Y)ᶜ,
      IsOpenEmbedding ρ ∧ cuspSide h E fZ i (C i) ⊆ range ρ := fun i => by
    obtain ⟨x, hx⟩ := hfill i
    obtain ⟨τ, hτ, hτb, hτsub⟩ := htubes x
    refine ⟨codRestrict τ _ hτb, IsOpenEmbedding.of_comp _
      hYb'.isOpen_compl.isOpenEmbedding_subtypeVal hτ, fun y hy => ?_⟩
    suffices hmemτ : (y : Y) ∈ range τ by
      obtain ⟨w, hw⟩ := hmemτ
      exact ⟨w, Subtype.ext hw⟩
    rcases hy with hy | ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rw [hCx i x hx] at hy
      exact hτsub (Or.inl hy)
    · refine hτsub (Or.inr (mem_image_of_mem jY ?_))
      have := hdeep (ν x) z (by rw [hσ x, hx]; exact hz)
      rw [hσ x, hx] at this
      rwa [hx]
  have hnull : ∀ (i : filledCusps d) pq, d i = some pq →
      ∃ γ : C(Circle, cuspSide h E fZ i (C i)),
        (∀ z, (γ z : ↥(TopManifold.boundary 3 Y)ᶜ) =
          fZ (j (e i (torusCurve pq.1.1 pq.1.2 z)))) ∧ γ.Nullhomotopic := by
    rintro ⟨i, hi⟩ pq hpq
    obtain ⟨x, hx⟩ := hfill ⟨i, hi⟩
    obtain rfl : ν x = i := hx
    obtain ⟨hc, hdx⟩ := hd x
    obtain rfl : pq = ⟨(p x, q x), hc⟩ := Option.some.inj (hpq.symm.trans hdx)
    have hcusp := hσ x
    obtain ⟨c, hhom, t, ht⟩ := hclass x
    set V := cuspSide h E fZ (ν x) (C ⟨ν x, hi⟩) with hVdef
    have hmemE : ∀ y : Torus × ℝ, h (ν x) ≤ y.2 → fZ (E (ν x) y) ∈ V := fun y hy =>
      Or.inr ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hmemC : ∀ w, ∃ hw : gY x w ∈ (TopManifold.boundary 3 Y)ᶜ,
        (⟨gY x w, hw⟩ : ↥(TopManifold.boundary 3 Y)ᶜ) ∈ V := fun w =>
      ⟨hgZ x (mem_range_self w), Or.inl (by rw [hCx _ x rfl]; exact mem_range_self w)⟩
    choose hwZ hwV using hmemC
    have hΦ : ∀ z, fZ (j (e (ν x) z)) ∈ V := fun z => by
      rw [hE.apply_torus]
      exact hmemE _ le_rfl
    let Φ : C(Torus, V) := ⟨fun z => ⟨fZ (j (e (ν x) z)), hΦ z⟩,
      (hfZ.continuous.comp (H.isEmbedding.continuous.comp
        (H.isEmbedding_torus.comp IsEmbedding.sigmaMk).continuous)).subtype_mk hΦ⟩
    refine ⟨Φ.comp (torusCurve (p x) (q x)), fun z => rfl,
      ⟨⟨gY x (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1), hwZ _⟩, hwV _⟩, ?_⟩
    -- up in the end, along the collar to the torus, and over the meridian disc
    have hseg : ∀ (w : Circle) (s : I), ∃ hw : jY (col (ν x) (tc x w, ⟨(1 - (s : ℝ)) * t₀,
        mul_nonneg (sub_nonneg.2 s.2.2) t₀.2.1,
        (mul_le_of_le_one_left t₀.2.1 (by linarith [s.2.1])).trans_lt t₀.2.2⟩)) ∈
          (TopManifold.boundary 3 Y)ᶜ, (⟨_, hw⟩ : ↥(TopManifold.boundary 3 Y)ᶜ) ∈ V := by
      intro w s
      by_cases hs : s = 1
      · subst hs
        have he : ∀ r : Ico (0 : ℝ) 1, (r : ℝ) = 0 →
            gY x (Manifold3.solidTorusMeridian w) = jY (col (ν x) (tc x w, r)) := fun r hr => by
          obtain rfl : r = ⟨0, left_mem_Ico.2 one_pos⟩ := Subtype.ext hr
          exact (hg.2.2.2.2.2.2 x w).trans
            (congrArg jY ((hcol0 _ _).trans (htc x w)).symm)
        have he1 := he ⟨(1 - ((1 : I) : ℝ)) * t₀, by simp⟩ (by simp)
        exact ⟨he1 ▸ hwZ _, Eq.mp (congrArg (· ∈ V) (Subtype.ext he1)) (hwV _)⟩
      · have hpos : 0 < (1 - (s : ℝ)) * t₀ := mul_pos
          (sub_pos.2 (s.2.2.lt_of_ne fun he => hs (Subtype.ext he))) ht₀.1
        obtain ⟨_, ⟨y, hy, rfl⟩, hye⟩ := hsub (ν x)
          (tc x w, ⟨(1 - (s : ℝ)) * t₀, hpos.le,
            (mul_le_of_le_one_left t₀.2.1 (by linarith [s.2.1])).trans_lt t₀.2.2⟩) hpos
          ((mul_le_of_le_one_left t₀.2.1 (by linarith [s.2.1])).trans_lt ht₀.2)
        rw [hcusp] at hye hy
        exact ⟨hye ▸ hjf _, Or.inr ⟨_, ⟨y, le_of_lt (show h (ν x) < y.2 from hy), rfl⟩,
          Subtype.ext (congrArg jY hye)⟩⟩
    choose hsZ hsV using hseg
    refine ((ContinuousMap.Homotopic.refl Φ).comp hhom.symm).trans ?_
    have hht : ∀ z : I × Circle, h (ν x) ≤ (1 - (z.1 : ℝ)) * h (ν x) + (z.1 : ℝ) * t z.2 :=
      fun z => by
        have := mul_nonneg z.1.2.1 (sub_nonneg.2 (ht z.2).1.le)
        linarith
    let up : C(I × Circle, V) :=
      ⟨fun z => ⟨fZ (E (ν x) (c z.2, (1 - (z.1 : ℝ)) * h (ν x) + (z.1 : ℝ) * t z.2)),
          hmemE _ (hht z)⟩,
        (hfZ.continuous.comp ((hE.continuousOn_end _).comp_continuous (by fun_prop)
          fun z => (hE.eta_lt _).trans_le (hht z))).subtype_mk _⟩
    have hjc : Continuous fun z : I × Circle => jY (col (ν x) (tc x z.2, ⟨(1 - (z.1 : ℝ)) * t₀,
        mul_nonneg (sub_nonneg.2 z.1.2.2) t₀.2.1,
        (mul_le_of_le_one_left t₀.2.1 (by linarith [z.1.2.1])).trans_lt t₀.2.2⟩)) :=
      hg.1.continuous.comp ((hcol _).continuous.comp (by fun_prop))
    let down : C(I × Circle, V) := ⟨fun z => ⟨⟨_, hsZ z.2 z.1⟩, hsV z.2 z.1⟩,
      (hjc.subtype_mk fun z => hsZ z.2 z.1).subtype_mk _⟩
    have hup : (Φ.comp c).Homotopic (down.comp ⟨fun w => (0, w), by fun_prop⟩) := ⟨{
      toContinuousMap := up
      map_zero_left := fun w => Subtype.ext (by simp [up, Φ, hE.apply_torus])
      map_one_left := fun w => by
        refine Subtype.ext (Subtype.ext ?_)
        show jY (f (E (ν x) (c w, (1 - ((1 : I) : ℝ)) * h (ν x) + ((1 : I) : ℝ) * t w))) = _
        simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, (ht w).2]
        simp [down] }⟩
    refine hup.trans ?_
    let mer : C(Circle, V) := ⟨fun w => ⟨⟨_, hwZ (Manifold3.solidTorusMeridian w)⟩, hwV _⟩,
      (((hg.2.1 x).continuous.comp ((continuous_subtype_val.subtype_mk _).prodMk
        continuous_const)).subtype_mk fun w => hwZ (Manifold3.solidTorusMeridian w)).subtype_mk _⟩
    have hball : ∀ z : I × Circle,
        (1 - (z.1 : ℝ)) • (z.2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun z => by
      rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 z.1.2.2)]
      linarith [z.1.2.1]
    let disc : C(I × Circle, Metric.closedBall (0 : ℂ) 1 × Circle) :=
      ⟨fun z => (⟨_, hball z⟩, 1), by fun_prop⟩
    let across : C(I × Circle, V) := ⟨fun z => ⟨⟨_, hwZ (disc z)⟩, hwV _⟩,
      (((hg.2.1 x).continuous.comp disc.continuous).subtype_mk fun z => hwZ (disc z)).subtype_mk _⟩
    have hacross : mer.Homotopic (ContinuousMap.const Circle
        ⟨⟨gY x (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1), hwZ _⟩, hwV _⟩) := ⟨{
      toContinuousMap := across
      map_zero_left := fun w => Subtype.ext (Subtype.ext
        (congrArg (gY x) (Prod.ext (Subtype.ext (by simp [disc, Manifold3.solidTorusMeridian]))
          rfl)))
      map_one_left := fun w => Subtype.ext (Subtype.ext (by simp [across, disc])) }⟩
    refine ContinuousMap.Homotopic.trans ⟨{
      toContinuousMap := down
      map_zero_left := fun w => rfl
      map_one_left := fun w => Subtype.ext (Subtype.ext (by
        show _ = gY x (Manifold3.solidTorusMeridian w)
        simp only [down, Icc.coe_one, sub_self, zero_mul]
        rw [hcol0, htc]
        exact (hg.2.2.2.2.2.2 x w).symm)) }⟩ hacross

  exact hE.exists_filling_homeomorph_of_sides hfZ H.isEmbedding hcov hCf hCC hV hunf hconn htube
    hnull H

end Canon

end
