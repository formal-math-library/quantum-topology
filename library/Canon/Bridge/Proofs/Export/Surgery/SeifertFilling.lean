/-
A manifold filled from the product of a punctured surface and the circle.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Presentation

/-!
# Seifert fillings

A closed oriented 3-manifold cut into the product of the circle with a standard surface less open
discs, positive near every point, and solid tori along given slopes.  Only the continuity of the
product is used, so this applies to every Seifert fibration with orientable base, whatever its
Euler number.

## Main definitions

* `Export.SeifertFillingData`: the product and the solid tori.

## Main results

* `Export.SeifertFillingData.exists_homeomorph_filling`: fillings of block tubes along the same
  slopes are the same manifold.
* `Export.SeifertFillingData.isTopologicallyOrientationPreserving_of_exteriorChart`: when such
  a homeomorphism preserves orientations.
-/

noncomputable section

open Set Metric Topology Sum Filter Canon
open scoped Manifold ContDiff

namespace Export

/-- An oriented three-manifold as the product of a surface less open discs with the circle,
filled by solid tori; `p i` and `q i` are the turns of the `i`-th meridian round its disc and
along the circle. The value of `trivialisation` over the centres of the discs is not used. -/
structure SeifertFillingData (M : ClosedOrientedManifold 3) where
  /-- The genus of the base. -/
  genus : ℕ
  /-- The number of solid tori. -/
  count : ℕ
  /-- The turns of a meridian round its disc. -/
  p : Fin count → ℕ
  /-- The turns of a meridian along the circle. -/
  q : Fin count → ℤ
  /-- The charts of the base about the discs. -/
  chart : Fin count → ℂ → (StandardCollar.surface genus).carrier
  /-- The product of the punctured base with the circle. -/
  trivialisation : (StandardCollar.surface genus).carrier × Circle → M.carrier
  /-- The solid tori. -/
  tube : Fin count → SolidTorus → M.carrier
  p_pos : ∀ i, 0 < p i
  isCoprime : ∀ i, IsCoprime (p i : ℤ) (q i)
  isPositiveDiscChart : ∀ i, IsPositiveDiscChart (StandardCollar.surface genus) (chart i)
  disjoint_chart : Pairwise fun i j => Disjoint (range (chart i)) (range (chart j))
  continuousOn : ContinuousOn trivialisation ((range fun i => chart i 0)ᶜ ×ˢ univ)
  injOn : InjOn trivialisation ((range fun i => chart i 0)ᶜ ×ˢ univ)
  rim_mem : ∀ i, ∀ w : Circle, chart i w ∈ (⋃ j, chart j '' ball 0 1)ᶜ
  isDehnFillingBy : IsDehnFillingBy
    (fun i (t : Torus) => (⟨trivialisation (chart i t.2, t.1),
        mem_image_of_mem trivialisation (mk_mem_prod (rim_mem i t.2) (mem_univ t.1))⟩ :
      trivialisation '' ((⋃ j, chart j '' ball 0 1)ᶜ ×ˢ univ)))
    (fun i => Slope.ofCoprime (p i) (q i) (isCoprime i)) Subtype.val tube
  isTopologicallyOrientationPreservingAt : ∀ c, IsPositiveDiscChart _ c →
    (∀ i, chart i 0 ∉ range c) → ∀ v, IsTopologicallyOrientationPreservingAt
      (standardOrientation 3) M.orientation
      (fun w => trivialisation (c (solidTorusCoord w).2, (solidTorusCoord w).1)) v

namespace SeifertFillingData

section Filling

variable {M : ClosedOrientedManifold 3} (D : SeifertFillingData M)

/-- The filling with the product parametrised from any set over the punctured base. -/
theorem isDehnFillingBy_image {B : Type*} {Kb : Set B}
    {E : B → (StandardCollar.surface D.genus).carrier} {b : Fin D.count → Circle → B}
    (himage : E '' Kb = (⋃ i, D.chart i '' ball 0 1)ᶜ) (hb : ∀ i w, b i w ∈ Kb)
    (hbE : ∀ i w, E (b i w) = D.chart i w) :
    IsDehnFillingBy
      (fun i (t : Torus) => (⟨D.trivialisation (E (b i t.2), t.1),
          mem_image_of_mem (fun x : B × Circle => D.trivialisation (E x.1, x.2))
            (show (b i t.2, t.1) ∈ Kb ×ˢ univ from ⟨hb i t.2, mem_univ _⟩)⟩ :
        (fun x : B × Circle => D.trivialisation (E x.1, x.2)) '' (Kb ×ˢ univ)))
      (fun i => Slope.ofCoprime (D.p i) (D.q i) (D.isCoprime i)) Subtype.val D.tube := by
  have key : ∀ (X : Set M.carrier) (_ : X = D.trivialisation ''
      ((⋃ j, D.chart j '' ball 0 1)ᶜ ×ˢ univ)) (hX : ∀ i (t : Torus),
        D.trivialisation (E (b i t.2), t.1) ∈ X),
      IsDehnFillingBy (fun i (t : Torus) => (⟨_, hX i t⟩ : X))
        (fun i => Slope.ofCoprime (D.p i) (D.q i) (D.isCoprime i)) Subtype.val D.tube := by
    rintro _ rfl hX
    simp only [hbE]
    exact D.isDehnFillingBy
  refine key _ ?_ _
  rw [← himage, ← image_id (univ : Set Circle), ← prodMap_image_prod, image_image, image_id]
  rfl

/-- The squeezed charts with one more positive disc, all disjoint; they agree with the charts on
the closed unit discs. -/
theorem exists_spareDisc :
    ∃ c : Fin (D.count + 1) → ℂ → (StandardCollar.surface D.genus).carrier,
      (∀ i, IsPositiveDiscChart _ (c i)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (∀ i : Fin D.count, ∀ x ∈ closedBall (0 : ℂ) 1, c i.castSucc x = D.chart i x) ∧
      ∀ i : Fin D.count, D.chart i 0 ∉ range (c (Fin.last D.count)) := by
  set K := ⋃ i, D.chart i '' closedBall (0 : ℂ) 2 with hK
  have hcl : IsClosed K := (isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image (D.isPositiveDiscChart i).contMDiff.continuous).isClosed
  obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
    rcases Nat.eq_zero_or_pos D.count with h0 | h0
    · have : Nonempty (StandardCollar.surface D.genus).carrier :=
        inferInstanceAs (Nonempty (HandlebodyProfile.Surface D.genus))
      refine ⟨Classical.arbitrary _, fun hm => ?_⟩
      obtain ⟨i, -⟩ := mem_iUnion.1 hm
      exact (Fin.cast h0 i).elim0
    · refine ⟨D.chart ⟨0, h0⟩ 3, fun hm => ?_⟩
      obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 hm
      rcases eq_or_ne i ⟨0, h0⟩ with rfl | hi
      · obtain rfl := (D.isPositiveDiscChart _).injective e
        norm_num at hy
      · exact disjoint_left.1 (D.disjoint_chart hi) ⟨y, e⟩ ⟨3, rfl⟩
  obtain ⟨s, hs, -, hsO⟩ := exists_isPositiveDiscChart _ x (hcl.isOpen_compl.mem_nhds hx)
  have hsub : ∀ i : Fin D.count, range (D.chart i ∘ discSqueeze 2) ⊆ K := fun i => by
    rintro _ ⟨y, rfl⟩
    exact mem_iUnion.2 ⟨i, _, mem_closedBall_zero_iff.2 (norm_discSqueeze_lt two_pos y).le, rfl⟩
  refine ⟨Fin.snoc (fun i => D.chart i ∘ discSqueeze 2) s, fun i => ?_, fun i j hij => ?_,
    fun i y hy => ?_, fun i hi => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using hs
    | cast i => simpa using (D.isPositiveDiscChart i).comp_discSqueeze two_pos
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa using disjoint_left.2 fun _ h h' => hsO h (hsub j h')
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using disjoint_left.2 fun _ h h' => hsO h' (hsub i h)
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact (D.disjoint_chart fun h => hij (congrArg Fin.castSucc h)).mono
          (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  · simp only [Fin.snoc_castSucc, Function.comp_apply]
    rw [discSqueeze_eq_self two_pos (by simpa using mem_closedBall_zero_iff.1 hy)]
  · simp only [Fin.snoc_last] at hi
    exact hsO hi (mem_iUnion.2 ⟨i, 0, mem_closedBall_self zero_le_two, rfl⟩)

end Filling

section BaseProduct

open scoped Manifold

variable {M : ClosedOrientedManifold 3} [T2Space M.carrier] (D : SeifertFillingData M)
  {ι : Type*} [Finite ι] {y : Fin D.count ⊕ Fin D.genus → ℂ} {ρ R : ℝ}
  {T : ι → SolidTorus → SphereThree} {o : ι} {block : {x // x ≠ o} → Fin D.count ⊕ Fin D.genus}
  {N : Type*} [TopologicalSpace N] [T2Space N] {j : tubeExterior T → N}
  {h : ι → SolidTorus → N} {d : ℂ → Torus}
  {e : OnePoint ℂ → (StandardCollar.surface D.genus).carrier}
  {f : Fin D.genus → Torus → (StandardCollar.surface D.genus).carrier}

/-- The filling is the decomposed manifold, by a map which over the sphere less the discs of the
blocks is the product. -/
theorem exists_homeomorph_filling (H : IsBlockTubes y ρ R T o block)
    (hf : IsDehnFillingBy H.family.boundaryTorus
      (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) j h)
    (hglue : ∀ t, j (H.family.boundaryTorus o (t.2, t.1)) = h o (SolidTorus.boundaryMap t))
    (hO : IsCompact (d '' ball (0 : ℂ) 1)ᶜ)
    (base : IsBaseGluing y ρ d D.chart e f)
    {A : Fin D.count → Torus ≃ₜ Torus}
    (hA : ∀ i, (Slope.ofCoprime (D.p i) (D.q i) (D.isCoprime i)).IsRepresentedBy
      (A i '' SolidTorus.meridian))
    {Fc : Fin D.count → SolidTorus → N}
    (hFc : ∀ i, IsBlockFilling y ρ block j h (inl i) (SolidTorus.boundaryMap ∘ (A i).symm) (Fc i))
    {φd : Torus → Circle × ((d '' ball 0 1)ᶜ : Set Torus)}
    (hφd : ∀ t, (φd t).1 = t.1 ∧ ((φd t).2 : Torus) = d t.2)
    {Fh : Fin D.genus → Circle × ((d '' ball 0 1)ᶜ : Set Torus) → N}
    (hFh : ∀ k, IsBlockFilling y ρ block j h (inr k) φd (Fh k)) :
    ∃ Φ : N ≃ₜ M.carrier, ∀ u ∈ blocksComplement y ρ, ∀ z,
      Φ (surgeredMap R H.pos j (h o) (u, z)) = D.trivialisation (e u, z) := by
  let κ := Fin D.count ⊕ Fin D.genus
  let P : κ → Type :=
    Sum.elim (fun _ => SolidTorus) fun _ => Circle × ((d '' ball 0 1)ᶜ : Set Torus)
  let tP : ∀ b, TopologicalSpace (P b)
    | inl _ => (inferInstance : TopologicalSpace SolidTorus)
    | inr _ => (inferInstance : TopologicalSpace (Circle × ((d '' ball 0 1)ᶜ : Set Torus)))
  let φ : ∀ b, Torus → P b
    | inl i => SolidTorus.boundaryMap ∘ (A i).symm
    | inr _ => φd
  let F : ∀ b, P b → N
    | inl i => Fc i
    | inr k => Fh k
  have hF : ∀ b, IsBlockFilling y ρ block j h b (φ b) (F b) := fun b => by
    rcases b with i | k
    exacts [hFc i, hFh k]
  set Kb : Set (OnePoint ℂ ⊕ Fin D.genus × Torus) :=
    inl '' blocksComplement y ρ ∪ inr '' (univ ×ˢ (d '' ball 0 1)ᶜ) with hKb
  have hOc : IsClosed (d '' ball 0 1)ᶜ := hO.isClosed
  have hK : IsCompact Kb := ((isCompact_blocksComplement y ρ).image continuous_inl).union
    ((isCompact_univ.prod hO).image continuous_inr)
  let E : OnePoint ℂ ⊕ Fin D.genus × Torus → (StandardCollar.surface D.genus).carrier :=
    Sum.elim e fun x => f x.1 x.2
  have hsub := blocksComplement_subset_inr y ρ
  have hrimP : ∀ b z, ((y b + ρ * (z : Circle) : ℂ) : OnePoint ℂ) ∈ blocksComplement y ρ :=
    mem_blocksComplement_of_rim H.radius_pos H.disjoint
  have hinlP : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1,
      ((y (inl i) + ρ * x : ℂ) : OnePoint ℂ) ∈ blocksComplement (y ∘ inr) ρ := by
    intro i x hx hm
    obtain ⟨k, v, hv, ev⟩ := mem_iUnion.1 hm
    obtain rfl := OnePoint.coe_injective ev
    exact disjoint_left.1 (H.disjoint (inl_ne_inr (a := i) (b := k)))
      (H.add_mem (mem_closedBall_zero_iff.1 hx)) (ball_subset_closedBall hv)
  have hchart : ∀ i (w : Circle), D.chart i w = e ↑(y (inl i) + ρ * w) := fun i w =>
    (base.apply_disc i _ (mem_closedBall_zero_iff.2 (Circle.norm_coe w).le)).symm
  have himage : E '' Kb = (⋃ i, D.chart i '' ball 0 1)ᶜ := by
    apply subset_antisymm
    · rintro _ ⟨b, hb, rfl⟩ hm
      obtain ⟨i, x, hx, ex⟩ := mem_iUnion.1 hm
      rw [← base.apply_disc i x (ball_subset_closedBall hx)] at ex
      have hq := hinlP i x (ball_subset_closedBall hx)
      have hxb : y (inl i) + ρ * x ∈ ball (y (inl i)) ρ := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos H.radius_pos]
        exact mul_lt_of_lt_one_right H.radius_pos (mem_ball_zero_iff.1 hx)
      rcases hb with ⟨p, hp, rfl⟩ | ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩
      · exact hp (mem_iUnion.2 ⟨inl i, _, hxb, base.injOn hq (hsub hp) ex⟩)
      · obtain ⟨z, hz, rfl⟩ := base.meet k _ hq t ht ex
        obtain ⟨z, rfl⟩ : ∃ v : Circle, (v : ℂ) = z := ⟨⟨z, hz⟩, rfl⟩
        rw [show E (inr (k, d z)) = f k (d z) from rfl, base.rim k z] at ex
        have := OnePoint.coe_injective (base.injOn hq (hsub (hrimP (inr k) z)) ex)
        exact disjoint_left.1 (H.disjoint (inl_ne_inr (a := i) (b := k)))
          (ball_subset_closedBall hxb) (this ▸ H.add_mem (Circle.norm_coe z).le)
    · intro s hs
      rcases (base.cover ▸ mem_univ s : s ∈ _ ∪ ⋃ k, _) with ⟨p, hp, rfl⟩ | hs'
      · by_cases hp' : p ∈ blocksComplement y ρ
        · exact ⟨inl p, .inl ⟨p, hp', rfl⟩, rfl⟩
        · obtain ⟨i | k, v, hv, rfl⟩ := mem_iUnion.1 (not_not.1 hp')
          · refine absurd (show e v ∈ ⋃ i, D.chart i '' ball 0 1 from
              mem_iUnion.2 ⟨i, (v - y (inl i)) / ρ, ?_, ?_⟩) hs
            · rw [mem_ball_zero_iff, norm_div, Complex.norm_real,
                Real.norm_of_nonneg H.radius_pos.le, div_lt_one H.radius_pos]
              exact mem_ball_iff_norm.1 hv
            · rw [← base.apply_disc i]
              · congr 2
                rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 H.radius_pos.ne'),
                  add_sub_cancel]
              · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
                  Real.norm_of_nonneg H.radius_pos.le, div_le_one H.radius_pos]
                exact (mem_ball_iff_norm.1 hv).le
          · exact absurd (show (v : OnePoint ℂ) ∈ ⋃ k, (↑) '' ball (y (inr k)) ρ from
              mem_iUnion.2 ⟨k, v, hv, rfl⟩) hp
      · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hs'
        exact ⟨inr (k, t), .inr ⟨_, ⟨mem_univ _, ht⟩, rfl⟩, rfl⟩
  have hEc : ContinuousOn E Kb := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ ((isClosed_blocksComplement y ρ).preimage
      continuous_id |> IsClosedEmbedding.inl.isClosedMap _)
      (IsClosedEmbedding.inr.isClosedMap _ (isClosed_univ.prod hOc))
    · exact IsOpenEmbedding.inl.isInducing.continuousOn_image_iff.2 (base.continuousOn.mono hsub)
    · refine IsOpenEmbedding.inr.isInducing.continuousOn_image_iff.2 ?_
      exact continuousOn_prod_of_discrete_left.2 fun k =>
        (base.continuousOn_torus k).mono fun t ht => (ht : _ ∈ univ ×ˢ (d '' ball 0 1)ᶜ).2
  have hG := D.isDehnFillingBy_image
    (b := fun i w => inl ((y (inl i) + ρ * (w : ℂ) : ℂ) : OnePoint ℂ)) himage
    (fun i w => .inl ⟨_, hrimP _ w, rfl⟩) fun i w => (hchart i w).symm
  let fN : (OnePoint ℂ ⊕ Fin D.genus × Torus) × Circle → N := fun x =>
    x.1.elim (fun u => surgeredMap R H.pos j (h o) (u, x.2)) fun kt =>
      open Classical in
      if ht : kt.2 ∈ (d '' ball 0 1)ᶜ then Fh kt.1 (x.2, ⟨kt.2, ht⟩) else h o (SolidTorus.core x.2)
  let gM : (OnePoint ℂ ⊕ Fin D.genus × Torus) × Circle → M.carrier := fun x =>
    D.trivialisation (E x.1, x.2)
  have hFN : ∀ (k : Fin D.genus) t (ht : t ∈ (d '' ball 0 1)ᶜ) z, fN (inr (k, t), z) = Fh k (z, ⟨t, ht⟩) :=
    fun k t ht z => dif_pos ht
  have hφd' : ∀ t, φd t = (t.1, ⟨d t.2, (hφd t).2 ▸ (φd t).2.2⟩) := fun t =>
    Prod.ext (hφd t).1 (Subtype.ext (hφd t).2)
  have hfNc : ContinuousOn fN (Kb ×ˢ univ) := by
    rw [hKb, union_prod]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((IsClosedEmbedding.inl.isClosedMap _ (isClosed_blocksComplement y ρ)).prod isClosed_univ)
      ((IsClosedEmbedding.inr.isClosedMap _ (isClosed_univ.prod hOc)).prod isClosed_univ)
    · rw [← image_id (univ : Set Circle), ← prodMap_image_prod]
      exact (IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id).isInducing.continuousOn_image_iff.2
        (H.continuousOn_surgeredMap hf hglue)
    · rw [← image_id (univ : Set Circle), ← prodMap_image_prod]
      refine (IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id).isInducing.continuousOn_image_iff.2 ?_
      rw [continuousOn_iff_continuous_domRestrict]
      refine (Continuous.congr
        (f := fun x : ((univ ×ˢ (d '' ball 0 1)ᶜ) ×ˢ univ : Set ((Fin D.genus × Torus) × Circle)) =>
          Fh x.1.1.1 (x.1.2, ⟨x.1.1.2, x.2.1.2⟩)) ?_ fun x => (hFN _ _ x.2.1.2 _).symm)
      exact (continuous_prod_of_discrete_left (f := fun q : Fin D.genus × Circle ×
        ((d '' ball 0 1)ᶜ : Set Torus) => Fh q.1 q.2) |>.2 fun k => (hFh k).isClosedEmbedding.continuous).comp
        ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)))
  have hdisj := H.disjoint_range hf hF
  have hmeetF := fun {x b p} hx => H.exists_of_surgeredMap_eq hf hF (x := x) (b := b) (p := p) hx
  have hEmem : ∀ b ∈ Kb, E b ∈ (range fun i => D.chart i 0)ᶜ := fun b hb => by
    rintro ⟨i, hi⟩
    exact (himage ▸ mem_image_of_mem E hb : E b ∈ (⋃ i, D.chart i '' ball 0 1)ᶜ)
      (mem_iUnion.2 ⟨i, 0, mem_ball_self one_pos, hi⟩)
  -- on the product the two maps have the same fibres
  have hfib : ∀ x ∈ Kb ×ˢ univ, ∀ x' ∈ Kb ×ˢ univ, fN x = fN x' ↔ gM x = gM x' := by
    have hseam : ∀ u k t (ht : t ∈ (d '' ball 0 1)ᶜ) z z', u ∈ blocksComplement y ρ →
        (fN (inl u, z) = fN (inr (k, t), z') ↔ e u = f k t ∧ z = z') := by
      intro u k t ht z z' hu
      rw [hFN k t ht]
      constructor
      · intro eq
        obtain ⟨s, hs, hp⟩ := hmeetF (x := (u, z)) (b := inr k) hu eq
        have hp' : ((z', ⟨t, ht⟩) : Circle × ((d '' ball 0 1)ᶜ : Set Torus)) = φd s := hp
        have h1 : z' = s.1 := (congrArg Prod.fst hp').trans (hφd s).1
        have h2 : t = d s.2 := (congrArg (fun q => (q.2 : Torus)) hp').trans (hφd s).2
        simp only [Prod.mk.injEq] at hs
        exact ⟨by rw [hs.1, h2, base.rim], hs.2.trans h1.symm⟩
      · rintro ⟨eq, rfl⟩
        obtain ⟨w, hw, rfl⟩ := base.meet k u (hsub hu) t ht eq
        obtain ⟨w, rfl⟩ : ∃ v : Circle, (v : ℂ) = w := ⟨⟨w, hw⟩, rfl⟩
        rw [base.rim] at eq
        obtain rfl := base.injOn (hsub hu) (hsub (hrimP _ w)) eq
        exact (H.surgeredMap_eq_filling hF (inr k) (z, w)).trans
          (congrArg (Fh k) (hφd' (z, w)))
    have hEiff : ∀ x ∈ Kb ×ˢ univ, ∀ x' ∈ Kb ×ˢ univ,
        gM x = gM x' ↔ E x.1 = E x'.1 ∧ x.2 = x'.2 := fun x hx x' hx' =>
      ⟨fun eq => Prod.ext_iff.1 (D.injOn ⟨hEmem _ hx.1, mem_univ _⟩ ⟨hEmem _ hx'.1, mem_univ _⟩ eq),
        fun ⟨h1, h2⟩ => congrArg D.trivialisation (Prod.ext h1 h2)⟩
    intro x hx x' hx'
    rw [hEiff x hx x' hx']
    obtain ⟨⟨b, z⟩, ⟨hb, -⟩⟩ := x, hx
    obtain ⟨⟨b', z'⟩, ⟨hb', -⟩⟩ := x', hx'
    rcases hb with ⟨u, hu, rfl⟩ | ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩ <;>
      rcases hb' with ⟨u', hu', rfl⟩ | ⟨⟨k', t'⟩, ⟨-, ht'⟩, rfl⟩
    · refine ⟨fun eq => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · have h := Prod.ext_iff.1 (H.injOn_surgeredMap hf (show (u, z) ∈ _ from ⟨hu, mem_univ _⟩)
          (show (u', z') ∈ _ from ⟨hu', mem_univ _⟩) eq)
        exact ⟨congrArg e h.1, h.2⟩
      · obtain rfl := base.injOn (hsub hu) (hsub hu') h1
        obtain rfl : z = z' := h2
        rfl
    · exact hseam u k' t' ht' z z' hu
    · rw [eq_comm, hseam u' k t ht z' z hu', @eq_comm _ z', @eq_comm _ (e u')]
      rfl
    · show fN _ = fN _ ↔ f k t = f k' t' ∧ z = z'
      rw [hFN k t ht, hFN k' t' ht']
      rcases eq_or_ne k k' with rfl | hk
      · rw [(hFh k).isClosedEmbedding.injective.eq_iff, Prod.mk.injEq, Subtype.mk.injEq,
          (base.injOn_torus k).eq_iff ht ht', and_comm]
      · exact iff_of_false
          (fun eq => disjoint_left.1 (hdisj (fun hc => hk (inr_injective hc)))
            (mem_range_self (f := F (inr k)) _) ⟨_, eq.symm⟩)
          fun ⟨eq, _⟩ => disjoint_left.1 (base.disjoint hk) ⟨t, ht, rfl⟩ ⟨t', ht', eq.symm⟩
  -- the filling of the image of the product
  have hrim : ∀ i (t : Torus), fN (inl ((y (inl i) + ρ * (t.2 : ℂ) : ℂ) : OnePoint ℂ), t.1) =
      Fc i (SolidTorus.boundaryMap ((A i).symm t)) := fun i t =>
    H.surgeredMap_eq_filling hF (inl i) t
  have hcl : IsClosed (fN '' (Kb ×ˢ univ)) :=
    ((hK.prod isCompact_univ).image_of_continuousOn hfNc).isClosed
  have hfill : IsDehnFillingBy
      (fun i (t : Torus) => (⟨fN (inl ((y (inl i) + ρ * (t.2 : ℂ) : ℂ) : OnePoint ℂ), t.1),
        mem_image_of_mem fN ⟨.inl ⟨_, hrimP _ _, rfl⟩, mem_univ _⟩⟩ : fN '' (Kb ×ˢ univ)))
      (fun i => Slope.ofCoprime (D.p i) (D.q i) (D.isCoprime i)) Subtype.val Fc := by
    have hbdry : ∀ i, Fc i '' SolidTorus.boundary = range fun t : Torus =>
        fN (inl ((y (inl i) + ρ * (t.2 : ℂ) : ℂ) : OnePoint ℂ), t.1) := fun i => by
      rw [SolidTorus.boundary, ← range_comp, ← (A i).symm.surjective.range_comp]
      exact congrArg range (funext fun t => (hrim i t).symm)
    refine
      { isEmbedding := fun i => ?_
        isClosedEmbedding := hcl.isClosedEmbedding_subtypeVal
        isClosedEmbedding_solidTorus := fun i => (hFc i).isClosedEmbedding
        disjoint := fun i i' hne => hdisj (fun hc => hne (inl_injective hc))
        union_eq_univ := ?_
        inter_eq := fun i => ?_
        image_torus := fun i => by rw [← range_comp]; exact (hbdry i).symm
        meridian_slope := fun i => ?_ }
    · refine IsEmbedding.codRestrict (IsClosedEmbedding.isEmbedding ?_) _ _
      simp only [hrim i]
      exact (hFc i).isClosedEmbedding.comp ((SolidTorus.continuous_boundaryMap.isClosedEmbedding
        SolidTorus.boundaryMap_injective).comp (A i).symm.isClosedEmbedding)
    · refine eq_univ_of_forall fun x => ?_
      rw [Subtype.range_coe]
      rcases (H.union_eq_univ hf hglue hF ▸ mem_univ x : x ∈ _ ∪ ⋃ b, range (F b)) with
        ⟨⟨u, z⟩, ⟨hu, -⟩, rfl⟩ | hx
      · exact .inl ⟨(inl u, z), ⟨.inl ⟨u, hu, rfl⟩, mem_univ _⟩, rfl⟩
      · obtain ⟨i | k, hx⟩ := mem_iUnion.1 hx
        · exact .inr (mem_iUnion.2 ⟨i, hx⟩)
        · obtain ⟨⟨z, t, ht⟩, rfl⟩ := hx
          exact .inl ⟨(inr (k, t), z), ⟨.inr ⟨_, ⟨mem_univ _, ht⟩, rfl⟩, mem_univ _⟩, hFN k t ht z⟩
    · rw [Subtype.range_coe]
      refine subset_antisymm ?_ (subset_inter ?_ (image_subset_range _ _))
      · rintro _ ⟨⟨⟨b, z⟩, ⟨hb, -⟩, rfl⟩, p, hp⟩
        rcases hb with ⟨u, hu, rfl⟩ | ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩
        · obtain ⟨s, -, rfl⟩ := hmeetF (b := inl i) hu hp.symm
          exact ⟨_, ⟨(A i).symm s, rfl⟩, hp⟩
        · exact absurd ⟨_, hp⟩ (disjoint_left.1 (hdisj (inr_ne_inl (a := i) (b := k)))
            ⟨_, (hFN k t ht z).symm⟩)
      · rw [hbdry i]
        rintro _ ⟨t, rfl⟩
        exact mem_image_of_mem fN ⟨.inl ⟨_, hrimP _ _, rfl⟩, mem_univ _⟩
    · convert hA i using 1
      ext t
      simp only [mem_preimage, Function.comp_apply]
      rw [hrim i]
      refine (Function.Injective.mem_set_image (f := Fc i ∘ SolidTorus.boundaryMap)
        ((hFc i).isClosedEmbedding.injective.comp SolidTorus.boundaryMap_injective)
        (a := (A i).symm t)).trans ?_
      exact ⟨fun hm => ⟨_, hm, (A i).apply_symm_apply t⟩, fun ⟨q, hq, hqe⟩ => by simpa [← hqe]⟩
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_fillings_of_fibres (hK.prod isCompact_univ) hfNc
    (D.continuousOn.comp
      ((hEc.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk continuous_snd.continuousOn)
      fun x hx => ⟨hEmem _ hx.1, mem_univ _⟩) hfib
    (e := fun i t => (inl ((y (inl i) + ρ * (t.2 : ℂ) : ℂ) : OnePoint ℂ), t.1))
    (fun i t => ⟨.inl ⟨_, hrimP _ _, rfl⟩, mem_univ _⟩) hfill hG
  exact ⟨Φ, fun u hu z => hΦ (inl u, z) ⟨.inl ⟨u, hu, rfl⟩, mem_univ _⟩⟩

end BaseProduct

section Orientation

variable {M N : ClosedOrientedManifold 3} (D : SeifertFillingData M) {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → N.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}

/-- A homeomorphism which near a point of the exterior carries the chart of the exterior of the
circle to the product over a positive disc preserves orientations. -/
theorem isTopologicallyOrientationPreserving_of_exteriorChart
    (g : L.IsSurgeryGluing N.orientation τ ψ σ) (Φ : N.carrier ≃ₜ M.carrier)
    {c : ℂ → (StandardCollar.surface D.genus).carrier} (hc : IsPositiveDiscChart _ c)
    (hc0 : ∀ i, D.chart i 0 ∉ range c) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ chartCoordDomain)
    (hoff : exteriorChart (solidTorusCoord v) ∉ L.image)
    (hΦ : ∀ᶠ w in 𝓝 v, Φ (ψ (toSphereThree (exteriorChart (solidTorusCoord w)))) =
      D.trivialisation (c (solidTorusCoord w).2, (solidTorusCoord w).1)) :
    IsTopologicallyOrientationPreserving N.orientation M.orientation Φ := by
  have := g.connectedSpace
  set x := exteriorChart (solidTorusCoord v)
  have hoff' : toSphereThree x ∉ L.sphereImage := fun ⟨y, hy, e⟩ =>
    hoff (toSphereThree_injective e ▸ hy)
  set a := (ψ ∘ toSphereThree) ∘ (exteriorChart ∘ solidTorusCoord) with ha
  set b := (fun p : Circle × ℂ => D.trivialisation (c p.2, p.1)) ∘ solidTorusCoord with hb
  have hda : MDifferentiableAt (𝓡 3) (𝓡 3) a v :=
    (((g.exterior_localDiffeomorph _ hoff').mdifferentiableAt (by simp)).comp x
      ((contMDiff_toSphereThree x).mdifferentiableAt (by simp))).comp v
      ((isLocalDiffeomorphAt_exteriorChart_coord hv).mdifferentiableAt (by simp))
  have hoa : PreservesOrientationAt (standardOrientation 3) N.orientation a v :=
    (preservesOrientationAt_of_isPositiveFrame_single (g.exterior_oriented x hoff)).comp
      (f := exteriorChart ∘ solidTorusCoord) (preservesOrientationAt_exteriorChart_coord hv)
      (((g.exterior_localDiffeomorph _ hoff').mdifferentiableAt (by simp)).comp x
        ((contMDiff_toSphereThree x).mdifferentiableAt (by simp)))
      ((isLocalDiffeomorphAt_exteriorChart_coord hv).mdifferentiableAt (by simp))
  have hcK : ∀ w, c w ∈ (range fun i => D.chart i 0)ᶜ := fun w ⟨i, hi⟩ => hc0 i ⟨w, hi.symm⟩
  have hbinj : Function.Injective fun p : Circle × ℂ => D.trivialisation (c p.2, p.1) :=
    fun p q e => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (D.injOn ⟨hcK _, mem_univ _⟩ ⟨hcK _, mem_univ _⟩ e)
      exact Prod.ext h2 (hc.injective h1)
  -- a neighbourhood on which both maps are continuous and injective
  obtain ⟨U, hU, hvU, hac, hai, hbi, hab⟩ : ∃ U, IsOpen U ∧ v ∈ U ∧ ContinuousOn a U ∧
      InjOn a U ∧ InjOn b U ∧ ∀ w ∈ U, Φ (a w) = b w := by
    have hKo : IsOpen (toSphereThree ⁻¹' L.sphereImageᶜ) :=
      L.isClosed_sphereImage.isOpen_compl.preimage continuous_toSphereThree
    have hcd : ContinuousOn (exteriorChart ∘ solidTorusCoord) chartCoordDomain := fun w hw =>
      (isLocalDiffeomorphAt_exteriorChart_coord hw).contMDiffAt.continuousAt.continuousWithinAt
    obtain ⟨V, hVab, hV, hvV⟩ := _root_.eventually_nhds_iff.1 hΦ
    set W := Metric.ball v 1 ∩ V ∩
      (chartCoordDomain ∩ (exteriorChart ∘ solidTorusCoord) ⁻¹' (toSphereThree ⁻¹' L.sphereImageᶜ))
    have hWinj : InjOn solidTorusCoord W := fun w hw w' hw' e => by
      have e' := congrArg Prod.fst e
      have e'' := congrArg Prod.snd e
      simp only [solidTorusCoord, Complex.ext_iff] at e' e''
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e'
      have hw0 := (PiLp.norm_apply_le (w - v) (0 : Fin 3)).trans_lt (mem_ball_iff_norm.1 hw.1.1)
      have hw0' := (PiLp.norm_apply_le (w' - v) (0 : Fin 3)).trans_lt (mem_ball_iff_norm.1 hw'.1.1)
      simp only [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hw0 hw0'
      obtain rfl : k = 0 := by
        by_contra hk0
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have hb : |(k : ℝ)| * (2 * Real.pi) < 2 := by
          rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_lt]
          constructor <;> linarith
        nlinarith [Real.two_le_pi]
      ext i
      fin_cases i
      exacts [by simpa using hk, e''.1, e''.2]
    refine ⟨W, (isOpen_ball.inter hV).inter (hcd.isOpen_inter_preimage isOpen_chartCoordDomain hKo),
      ⟨⟨mem_ball_self one_pos, hvV⟩, hv, hoff'⟩, fun w hw => ?_,
      fun w hw w' hw' e => hWinj hw hw' (injOn_exteriorChart hw.2.1 hw'.2.1
        (toSphereThree_injective (g.exterior_injective hw.2.2 hw'.2.2 e))),
      fun w hw w' hw' e => hWinj hw hw' (hbinj e),
      fun w hw => hVab w hw.1.2⟩
    exact (((g.exterior_localDiffeomorph _ hw.2.2).contMDiffAt.continuousAt.comp
      continuous_toSphereThree.continuousAt).comp
      (hcd.continuousAt (isOpen_chartCoordDomain.mem_nhds hw.2.1))).continuousWithinAt
  have hA : IsTopologicallyOrientationPreservingAt (standardOrientation 3) N.orientation a v :=
    isTopologicallyOrientationPreservingAt_of_preservesOrientation hU hvU hac hai hda hoa
  have hB : IsTopologicallyOrientationPreservingAt (standardOrientation 3) M.orientation (Φ ∘ a) v :=
    (D.isTopologicallyOrientationPreservingAt c hc hc0 v).congr
      ((hU.eventually_mem hvU).mono fun w hw => (hab w hw).symm)
  exact isTopologicallyOrientationPreserving_of_at Φ.continuous Φ.injective
    ((isTopologicallyOrientationPreservingAt_comp_iff hU hvU hac hai isOpen_univ (mem_univ _)
      Φ.continuous.continuousOn Φ.injective.injOn hA).1 hB)

end Orientation

end SeifertFillingData

end Export

end
