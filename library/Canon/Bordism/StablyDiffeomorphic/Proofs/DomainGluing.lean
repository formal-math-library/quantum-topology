/-
Domains which meet along a bicollared seam compose to the domain of their union.
-/
import Canon.Lemmas.Bordism.GluckCriterion.DomainSum
import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold

/-!
# Gluing domains along a bicollar

Two domains of an oriented manifold which meet exactly in the image of a bicollared seam, the
outgoing end of the first and the incoming end of the second, compose in the bordism category to
a domain whose image is their union.  By uniqueness of collars the two pieces may be taken with
collars which are the two halves of the bicollar, and then their gluing is a domain.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.exists_straightened`: a domain with the collar of a given
  band.
* `BordismB.HandleCalculus.RoundAlgebra.exists_isDomain_comp`: the gluing of two domains.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

variable {m : ℕ} {M N P L : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [T2Space X]
  {o : Manifold.Orientation I X}

omit [T2Space X] in
/-- The half of a band which a domain covers gives a collar of the domain. -/
theorem exists_bandCollar {W : BordismB M N} {ι : W.carrier → X} (h : IsDomain o W ι)
    {β : ℝ × L.carrier → X}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β) (hβi : Injective β)
    (hr : ∀ p, β p ∈ range ι ↔ 0 ≤ p.1) :
    ∃ c : EuclideanHalfSpace 1 × L.carrier → W.carrier,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
      ∀ q, ι (c q) = β (Manifold.halfLineCoord q.1, q.2) := by
  let κ : EuclideanHalfSpace 1 × L.carrier → ℝ × L.carrier :=
    fun q => (Manifold.halfLineCoord q.1, q.2)
  choose c hc using fun q : EuclideanHalfSpace 1 × L.carrier =>
    ((hr (κ q)).2 (Manifold.halfLineCoord_nonneg q.1) : β (κ q) ∈ range ι)
  have hκs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ κ :=
    (Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
  have hκi : Injective κ := fun a b e =>
    Prod.ext (Manifold.halfLine_ext (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2
  have hcs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c := fun q => by
    refine h.2.2.1 _ c q ?_
    rw [show ι ∘ c = β ∘ κ from funext hc]
    exact (hβ _).contMDiffAt.comp q (hκs q)
  have hci : Injective c := fun a b e => hκi (hβi ((hc a).symm.trans
    ((congrArg ι e).trans (hc b))))
  refine ⟨c, fun q => ?_, hci, hc⟩
  have : Nonempty L.carrier := ⟨q.2⟩
  have : Nonempty (ℝ × L.carrier) := ⟨(0, q.2)⟩
  let u : W.carrier → ℝ × L.carrier := fun w => invFun β (ι w)
  let r : W.carrier → EuclideanHalfSpace 1 × L.carrier := fun w =>
    (Manifold.halfLineMk (u w).1, (u w).2)
  have hu : ∀ w ∈ ι ⁻¹' range β, β (u w) = ι w := fun w hw => invFun_eq hw
  have hu0 : ∀ w ∈ ι ⁻¹' range β, 0 ≤ (u w).1 := fun w hw =>
    (hr (u w)).1 ((hu w hw).symm ▸ mem_range_self w)
  have hκr : ∀ w ∈ ι ⁻¹' range β, κ (r w) = u w := fun w hw =>
    Prod.ext (Manifold.halfLineCoord_mk_of_nonneg (hu0 w hw)) rfl
  have hrc : ∀ p, r (c p) = p := fun p => by
    have h1 : u (c p) = κ p := hβi ((hu (c p) ⟨κ p, (hc p).symm⟩).trans (hc p))
    refine Prod.ext ?_ (show (u (c p)).2 = p.2 from congrArg Prod.snd h1)
    show Manifold.halfLineMk (u (c p)).1 = p.1
    rw [h1]
    exact Manifold.halfLineMk_coord p.1
  have hcr : ∀ w ∈ ι ⁻¹' range β, c (r w) = w := fun w hw =>
    h.1 ((hc (r w)).trans ((congrArg β (hκr w hw)).trans (hu w hw)))
  have hVo : IsOpen (ι ⁻¹' range β) := (hβ.isOpen_range).preimage h.2.1.continuous
  have hus : ∀ w ∈ ι ⁻¹' range β,
      ContMDiffAt (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ u w := fun w hw => by
    obtain ⟨p, hp⟩ := hw
    have hl : ContMDiffAt (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        ((hβ p).localInverse ∘ ι) w := by
      refine ContMDiffAt.comp w ?_ (h.2.1 w)
      rw [← hp]
      exact (hβ p).localInverse_contMDiffAt
    refine hl.congr_of_eventuallyEq ?_
    have hn : ∀ᶠ v in 𝓝 w, ι v ∈ (hβ p).localInverse.source :=
      h.2.1.continuous.continuousAt.eventually
        ((hβ p).localInverse.open_source.mem_nhds (hp ▸ (hβ p).localInverse_mem_source))
    filter_upwards [hn] with v hv
    refine hβi ?_
    show β (invFun β (ι v)) = β ((hβ p).localInverse (ι v))
    rw [(hβ p).localInverse_right_inv hv]
    exact invFun_eq ⟨_, (hβ p).localInverse_right_inv hv⟩
  have hrs : ∀ w ∈ ι ⁻¹' range β,
      ContMDiffAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ r w := fun w hw => by
    refine ContMDiffAt.prodMk ?_ ((hus w hw).snd)
    refine Manifold.contMDiffAt_iff_halfLineCoord_comp.2 ((hus w hw).fst.congr_of_eventuallyEq ?_)
    filter_upwards [hVo.mem_nhds hw] with v hv
    exact Manifold.halfLineCoord_mk_of_nonneg (hu0 v hv)
  exact ⟨{
      toFun := c
      invFun := r
      source := univ
      target := ι ⁻¹' range β
      map_source' := fun p _ => ⟨κ p, (hc p).symm⟩
      map_target' := fun w _ => mem_univ _
      left_inv' := fun p _ => hrc p
      right_inv' := hcr
      open_source := isOpen_univ
      open_target := hVo
      contMDiffOn_toFun := hcs.contMDiffOn
      contMDiffOn_invFun := fun w hw => (hrs w hw).contMDiffWithinAt },
    mem_univ _, fun _ _ => rfl⟩

omit [T2Space X] in
/-- A point whose image lies in a band away from its middle is an interior point of the domain. -/
theorem eq_zero_of_mem_boundary {W : BordismB M N} {ι : W.carrier → X} (h : IsDomain o W ι)
    [BoundarylessManifold I X] {β : ℝ × L.carrier → X}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β)
    (hr : ∀ p, β p ∈ range ι ↔ 0 ≤ p.1) {w : W.carrier} {p : ℝ × L.carrier}
    (hw : w ∈ (𝓡∂ (m + 1)).boundary W.carrier) (hp : β p = ι w) : p.1 = 0 := by
  by_contra hne
  have h0 : 0 < p.1 := ((hr p).1 (hp ▸ mem_range_self w)).lt_of_ne' hne
  have hn : range ι ∈ 𝓝 (ι w) := by
    rw [← hp]
    exact mem_of_superset ((hβ.isOpenMap _ (isOpen_lt continuous_const continuous_fst)).mem_nhds
      ⟨p, h0, rfl⟩) (image_subset_iff.2 fun q (hq : 0 < q.1) => (hr q).2 hq.le)
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).1
    (((h.isLocalDiffeomorphAt hn).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint) hw

omit [T2Space X] in
/-- **A domain may be given the collar of a band.**  If a domain covers the non-negative half of
a band and the collar `c` of one of its ends starts on the middle of the band, then a change of
the map of the domain carries `c` near that end to the band, keeping image and boundary. -/
theorem exists_straightened {W : BordismB M N} {ι : W.carrier → X} (h : IsDomain o W ι)
    [BoundarylessManifold I X]
    {c : EuclideanHalfSpace 1 × L.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    {β : ℝ × L.carrier → X} (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β)
    (hβi : Injective β) {oP : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 m))
      (EuclideanHalfSpace 1 × L.carrier)}
    (hor : oP.Preserves o fun q => β (Manifold.halfLineCoord q.1, q.2))
    (hr : ∀ p, β p ∈ range ι ↔ 0 ≤ p.1)
    (h0 : ∀ y, ι (c (Manifold.halfLineMk 0, y)) = β (0, y)) :
    ∃ ι' : W.carrier → X, IsDomain o W ι' ∧ range ι' = range ι ∧
      (∀ w ∈ (𝓡∂ (m + 1)).boundary W.carrier, ι' w = ι w) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × L.carrier, Manifold.halfLineCoord q.1 < ε →
        ι' (c q) = β (Manifold.halfLineCoord q.1, q.2) := by
  obtain ⟨c', hc'd, hc'i, hc'⟩ := exists_bandCollar h hβ hβi hr
  have hagree : ∀ y, c (Manifold.halfLineMk 0, y) = c' (Manifold.halfLineMk 0, y) := fun y =>
    h.1 (by rw [h0, hc', Manifold.halfLineCoord_mk_of_nonneg le_rfl])
  have hc'o : oP.Preserves W.orientation c' := fun q => by
    refine Manifold.Orientation.PreservesAt.of_comp_left (h.2.2.2 _) ?_
      (h.2.1.mdifferentiableAt (by simp)) ((hc'd q).contMDiffAt.mdifferentiableAt (by simp))
    rw [show ι ∘ c' = fun q => β (Manifold.halfLineCoord q.1, q.2) from funext hc']
    exact hor q
  obtain ⟨Φ, ε, hε, hΦ, hΦfix, hΦo⟩ :=
    Manifold.exists_diffeomorph_comp_collar_eq hc hci hc'd hc'i hagree
  have hbd : ∀ w ∈ (𝓡∂ (m + 1)).boundary W.carrier, Φ w = w := fun w hw => by
    by_cases hwc : w ∈ range c'
    · obtain ⟨q, rfl⟩ := hwc
      have hq : q = (Manifold.halfLineMk 0, q.2) := Prod.ext (Manifold.halfLine_ext
        ((eq_zero_of_mem_boundary h hβ hr hw (hc' q).symm).trans
          (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)) rfl
      rw [hq]
      conv_lhs => rw [← hagree]
      exact hΦ _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)
    · exact hΦfix w hwc
  refine ⟨ι ∘ Φ, ⟨h.1.comp Φ.injective, h.2.1.comp Φ.contMDiff,
      fun {E' _ _ H' _} J {S _ _} f s hf => ?_,
      fun w => Manifold.Orientation.PreservesAt.comp (h.2.2.2 _) (hΦo _ _ hc'o w)
        (h.2.1.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))⟩,
    Φ.surjective.range_comp ι, fun w hw => congrArg ι (hbd w hw), ε, hε, fun q hq => ?_⟩
  · have := (Φ.symm.contMDiff _).comp s (h.2.2.1 J (Φ ∘ f) s hf)
    rwa [← Function.comp_assoc, show (Φ.symm ∘ Φ : W.carrier → W.carrier) = id from
      funext Φ.symm_apply_apply] at this
  · exact (congrArg ι (hΦ q hq)).trans (hc' q)

/-- **Two domains which meet along a bicollared seam compose to the domain of their union.** -/
theorem exists_isDomain_comp [BoundarylessManifold I X] {W₁ : BordismB M N} {W₂ : BordismB N P}
    {ι₁ : W₁.carrier → X} {ι₂ : W₂.carrier → X} (h₁ : IsDomain o W₁ ι₁) (h₂ : IsDomain o W₂ ι₂)
    {β : ℝ × N.carrier → X} (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β)
    (hβi : Injective β)
    (hβo : ∀ p, (Manifold.lineOrientation.prod N.orientation).PreservesAt o β p)
    (hr₁ : ∀ p, β p ∈ range ι₁ ↔ p.1 ≤ 0) (hr₂ : ∀ p, β p ∈ range ι₂ ↔ 0 ≤ p.1)
    (he₁ : ∀ y, ι₁ (W₁.outEnd y) = β (0, y)) (he₂ : ∀ y, ι₂ (W₂.inEnd y) = β (0, y))
    (hmeet : range ι₁ ∩ range ι₂ ⊆ range fun y : N.carrier => β (0, y)) :
    ∃ (W : BordismB M P) (ι : W.carrier → X),
      (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk W ∧ IsDomain o W ι ∧
      range ι = range ι₁ ∪ range ι₂ ∧ (∀ x, ι (W.inEnd x) = ι₁ (W₁.inEnd x)) ∧
      ∀ y, ι (W.outEnd y) = ι₂ (W₂.outEnd y) := by
  have hneg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map Neg.neg id : ℝ × N.carrier → ℝ × N.carrier) :=
    ((Diffeomorph.mk (_root_.Equiv.neg ℝ) contDiff_neg.contMDiff contDiff_neg.contMDiff).prodCongr
      (Diffeomorph.refl (𝓡 m) N.carrier ∞)).isLocalDiffeomorph
  obtain ⟨κ₁, hκ₁, hκ₁r, hκ₁b, ε₁, hε₁, hc₁⟩ := exists_straightened h₁
    W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar (β := β ∘ Prod.map Neg.neg id)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (hneg p) (hβ _))
    (hβi.comp (neg_injective.prodMap injective_id))
    (oP := -(halfLine.prod N.orientation))
    (fun q => by
      have h := Manifold.Orientation.preservesAt_neg_neg_iff.2
        (Manifold.Orientation.PreservesAt.halfCollar_neg (p := q)
          (hβo (-Manifold.halfLineCoord q.1, q.2))
          ((hβ _).contMDiffAt.mdifferentiableAt (by simp)))
      rw [Manifold.Orientation.neg_neg] at h
      exact h)
    (fun p => (hr₁ _).trans neg_nonpos)
    (fun y => (he₁ y).trans (congrArg β (Prod.ext neg_zero.symm rfl)))
  obtain ⟨κ₂, hκ₂, hκ₂r, hκ₂b, ε₂, hε₂, hc₂⟩ := exists_straightened h₂
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar hβ hβi
    (oP := halfLine.prod N.orientation)
    (fun q => Manifold.Orientation.PreservesAt.halfCollar (p := q) (hβo _)
      ((hβ _).contMDiffAt.mdifferentiableAt (by simp))) hr₂ he₂
  have ez : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have e₁ : ∀ y, κ₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) = β (0, y) := fun y => by
    rw [hc₁ _ (ez.trans_lt hε₁), comp_apply, Prod.map, ez, neg_zero]
    rfl
  have e₂ : ∀ y, κ₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) = β (0, y) := fun y => by
    rw [hc₂ _ (ez.trans_lt hε₂), ez]
  have hf : ∀ y, κ₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      κ₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) := fun y => (e₁ y).trans (e₂ y).symm
  have hband : ∀ y : N.carrier,
      bicollar W₁ W₂ κ₁ κ₂ =ᶠ[𝓝 ((0 : ℝ), y)] β := fun y => by
    have hn : {p : ℝ × N.carrier | -ε₁ < p.1 ∧ p.1 < ε₂} ∈ 𝓝 ((0 : ℝ), y) :=
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨neg_lt_zero.2 hε₁, hε₂⟩
    filter_upwards [hn] with p hp
    rcases le_or_gt p.1 0 with hle | hgt
    · have e : Manifold.halfLineCoord (Manifold.halfLineMk (-p.1)) = -p.1 :=
        Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 hle)
      refine (if_pos hle).trans ((hc₁ _ ?_).trans ?_)
      · show Manifold.halfLineCoord (Manifold.halfLineMk (-p.1)) < ε₁
        rw [e]
        linarith [hp.1]
      · simp only [comp_apply, Prod.map, e, neg_neg, id]
    · have e : Manifold.halfLineCoord (Manifold.halfLineMk p.1) = p.1 :=
        Manifold.halfLineCoord_mk_of_nonneg hgt.le
      refine (if_neg (not_le.2 hgt)).trans ((hc₂ _ ?_).trans ?_)
      · show Manifold.halfLineCoord (Manifold.halfLineMk p.1) < ε₂
        rw [e]
        exact hp.2
      · simp only [e]
  have hb : ∀ y : N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞
      (bicollar W₁ W₂ κ₁ κ₂) (0, y) := fun y =>
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hβ _) (hband y).symm
  have hmeet' : ∀ w₁ w₂, κ₁ w₁ = κ₂ w₂ → ∃ y : N.carrier,
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧
        w₂ = W₂.inCollar (Manifold.halfLineMk 0, y) := fun w₁ w₂ e => by
    obtain ⟨y, hy⟩ := hmeet ⟨hκ₁r ▸ mem_range_self w₁, hκ₂r ▸ e ▸ mem_range_self w₂⟩
    exact ⟨y, hκ₁.1 (hy.symm.trans (e₁ y).symm), hκ₂.1 (e.symm.trans (hy.symm.trans (e₂ y).symm))⟩
  obtain ⟨W, j₁, j₂, hG⟩ := exists_isGluing W₁ W₂
  have hs : ContMDiff (𝓡∂ (m + 1)) I ∞ (hG.desc κ₁ κ₂) :=
    hG.contMDiff_desc hf hκ₁.2.1 hκ₂.2.1 fun y => (hb y).contMDiffAt
  have hinj : Injective (hG.desc κ₁ κ₂) := hG.injective_desc hf hκ₁.1 hκ₂.1 hmeet'
  have hemb : IsInducing (hG.desc κ₁ κ₂) := (hs.continuous.isClosedEmbedding hinj).isInducing
  refine ⟨W, hG.desc κ₁ κ₂, Hom.mk_comp_mk_eq_of_isGluing hG, ⟨hinj, hs, ?_,
      hG.preserves_desc hf (fun x => (hs x).mdifferentiableAt (by simp)) hκ₁.2.2.2 hκ₂.2.2.2 hb⟩,
    by rw [hG.range_desc hf, hκ₁r, hκ₂r], fun x => ?_, fun y => ?_⟩
  · intro E' _ _ H' _ J S _ _ f s hfs
    have hc : ContinuousAt f s := hemb.continuousAt_iff.2 hfs.continuousAt
    have hseam : ∀ y, f s = j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) →
        ContMDiffAt J (𝓡∂ (m + 1)) ∞ f s := fun y hy => by
      have hd := hG.isLocalDiffeomorphAt_desc_seam hf y (hb y)
      rw [← hy] at hd
      refine (hd.localInverse_contMDiffAt.comp s hfs).congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually hd.localInverse_eventuallyEq_left] with z hz
      exact hz.symm
    rcases hG.exists_eq (f s) with ⟨w, hw⟩ | ⟨w, hw⟩
    · by_cases hws : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W₁ w).mp hws
        exact hseam y hw.symm
      · have hj := hG.isLocalDiffeomorphAt_left w hws
        refine Manifold.contMDiffAt_of_localInverse_comp hj hc hw.symm (hκ₁.2.2.1 J _ s ?_)
        refine hfs.congr_of_eventuallyEq ?_
        filter_upwards [hc (hj.localInverse.open_source.mem_nhds
          (hw ▸ hj.localInverse_mem_source))] with z hz
        show κ₁ (hj.localInverse (f z)) = hG.desc κ₁ κ₂ (f z)
        rw [← hG.desc_left κ₁ κ₂, hj.localInverse_right_inv hz]
    · by_cases hws : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff W₂ w).mp hws
        exact hseam y (hw.symm.trans ((hG.eq_iff _ _).mpr ⟨y, rfl, rfl⟩).symm)
      · have hj := hG.isLocalDiffeomorphAt_right w hws
        refine Manifold.contMDiffAt_of_localInverse_comp hj hc hw.symm (hκ₂.2.2.1 J _ s ?_)
        refine hfs.congr_of_eventuallyEq ?_
        filter_upwards [hc (hj.localInverse.open_source.mem_nhds
          (hw ▸ hj.localInverse_mem_source))] with z hz
        show κ₂ (hj.localInverse (f z)) = hG.desc κ₁ κ₂ (f z)
        rw [← hG.desc_right hf, hj.localInverse_right_inv hz]
  · obtain ⟨ε, hε, hj⟩ := hG.exists_inCollar
    show hG.desc κ₁ κ₂ (W.inCollar (Manifold.halfLineMk 0, x)) = _
    rw [← hj _ (ez.trans_lt hε), hG.desc_left]
    exact hκ₁b _ (inEnd_mem_boundary W₁ x)
  · obtain ⟨ε, hε, hj⟩ := hG.exists_outCollar
    show hG.desc κ₁ κ₂ (W.outCollar (Manifold.halfLineMk 0, y)) = _
    rw [← hj _ (ez.trans_lt hε), hG.desc_right hf]
    exact hκ₂b _ (outEnd_mem_boundary W₂ y)

end HandleCalculus.RoundAlgebra

end BordismB
