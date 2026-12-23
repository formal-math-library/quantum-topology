/-
Handle addition for a surface of two halves.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CappedHalf
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StageTree
import Canon.Lemmas.GroupTheory.TreeAction.TubedAmalgam

/-!
# Handle addition for a surface of two halves

If the two halves of the surface are injective and the surface tubed across the annulus between
their circles compresses in the first piece, then with the sector of the first piece filled each
capped half is injective in the stage.

## Main results

* `CyclicSurgery.Split.CircleHalves.map_toCapped_boundary`: the disc kills the circle.
* `CyclicSurgery.Split.CircleHalves.injective_map_capped_stage`
-/

open Set Function Metric Topology Real MulAction FundamentalGroup
open TreeAction
open scoped NNReal unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split.CircleHalves

open TubedPosition.SolidParam

variable {M W : Type} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace W] [T2Space W]
  {S : Split M} {Fa Fb : Set M} {a b : ℕ} (h : S.CircleHalves Fa Fb a b)
  {P : TubedPosition W} (E : P.SolidParam) (hnum : P.num = S.num) {j : M → W} (hj : IsEmbedding j)
  (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
  (hsurf : P.surface = j '' S.surface)

include hnum hj hpos hsurf in
/-- The disc kills the circle. -/
theorem map_toCapped_boundary :
    FundamentalGroup.map (toCapped (a := a) E hj (Fa := Fa)) h.base h.boundary = 1 := by
  let D : C(ℂ, capped (Fa := Fa) (a := a) E (j := j)) :=
    ⟨fun z => ⟨_, h.hat_mem_capped E hnum hj hpos hsurf z⟩,
      (E.isOpenEmbedding_hat.continuous.comp (by fun_prop)).subtype_mk _⟩
  refine (((representsLoop_circleClass h.leftCircle).map
    (toCapped (a := a) E hj (Fa := Fa))).eq_one_iff_nullhomotopic).2 ?_
  rw [show (toCapped (a := a) E hj (Fa := Fa)).comp h.leftCircle =
    D.comp ⟨fun u : Circle => (u : ℂ), by fun_prop⟩ from
      ContinuousMap.ext fun u => Subtype.ext (hat_angle E hnum hpos u).symm]
  exact ((contractible_iff_id_nullhomotopic ℂ).1 inferInstance).comp_right D |>.comp_left _

omit [CompactSpace M] in
/-- The loops along the circle `1` in the first piece are killed by the circle of the first
half. -/
theorem circleKernel_one_le :
    S.circleKernel (⟨S.circle a 1, S.tubedAt_subset_pieceOne 0 (h.incl h.base).2⟩ : S.pieceOne)
        {1} ≤
      Subgroup.normalClosure {FundamentalGroup.map
        (⟨Set.inclusion (S.tubedAt_subset_pieceOne 0), continuous_inclusion _⟩ :
          C(S.tubedAt 1, S.pieceOne)) (h.incl h.base)
        (FundamentalGroup.map h.incl h.base h.boundary)} := by
  set f₀ : C(S.tubedAt 1, S.pieceOne) :=
    ⟨Set.inclusion (S.tubedAt_subset_pieceOne 0), continuous_inclusion _⟩
  set r₀ := FundamentalGroup.map f₀ (h.incl h.base)
    (FundamentalGroup.map h.incl h.base h.boundary) with hr₀
  show S.circleKernel (f₀ (h.incl h.base)) {1} ≤ Subgroup.normalClosure {r₀}
  refine le_of_le_of_eq (S.circleKernel_le_ker (QuotientGroup.mk' _) fun l hl f hf => ?_)
    (QuotientGroup.ker_mk' _)
  obtain rfl : l = 1 := hl
  have hmem : QuotientGroup.mk' (Subgroup.normalClosure {r₀}) r₀ = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  rcases h.ends with ⟨ha1, -⟩ | ⟨-, hb1⟩
  · obtain rfl : f = (f₀.comp h.incl).comp h.leftCircle :=
      ContinuousMap.ext fun u =>
        Subtype.ext ((hf u).trans (congrArg (fun k => S.circle k u) ha1.symm))
    refine Canon.killsLoopsThrough_of_curve _ _ (Path.refl _) ?_
    refine Eq.trans (congrArg (QuotientGroup.mk' _) ?_) hmem
    exact Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.transRefl _).symm.trans
      ((Path.Homotopy.reflTrans _).symm.hcomp (Path.Homotopy.refl _)) |>.symm⟩
  · obtain rfl : f = (f₀.comp h.symm.incl).comp h.symm.leftCircle :=
      ContinuousMap.ext fun u =>
        Subtype.ext ((hf u).trans (congrArg (fun k => S.circle k u) hb1.symm))
    refine Canon.killsLoopsThrough_of_curve _ _
      ((S.tubeSegment h.symm.height h.height).map f₀.continuous).symm ?_
    refine Eq.trans (congrArg (QuotientGroup.mk' _) ?_) hmem
    rw [hr₀, h.map_circleClass_eq]
    refine Path.Homotopic.Quotient.eq.2 ?_
    have key : ∀ {x y : S.tubedAt 1} (p : Path y x) (l : Path y y),
        (((p.map f₀.continuous).symm.trans (l.map f₀.continuous)).trans
          (p.map f₀.continuous).symm.symm).Homotopic
            ((p.symm.trans (l.trans p)).map f₀.continuous) := fun p l => by
      rw [Path.map_trans, Path.map_trans, Path.symm_symm, Path.map_symm]
      exact ⟨Path.Homotopy.transAssoc _ _ _⟩
    exact key (S.tubeSegment h.symm.height h.height)
      ((circleLoop h.symm.leftCircle).map h.symm.incl.continuous)

omit [CompactSpace M] in
include h hnum hj hpos in
/-- The sector of the first piece kills only the circle of the first half. -/
theorem ker_map_fullStage_le (hone : P.pieceOne = j '' S.pieceOne) (h₁ : IsPathConnected S.pieceOne)
    (k : C(S.pieceOne, E.stage (negAngles P.num))) (hk : ∀ z, (k z : W) = j z) :
    (FundamentalGroup.map k
        ⟨S.circle a 1, S.tubedAt_subset_pieceOne 0 (h.incl h.base).2⟩).ker ≤
      Subgroup.normalClosure {FundamentalGroup.map
        (⟨Set.inclusion (S.tubedAt_subset_pieceOne 0), continuous_inclusion _⟩ :
          C(S.tubedAt 1, S.pieceOne)) (h.incl h.base)
        (FundamentalGroup.map h.incl h.base h.boundary)} := by
  have := isPathConnected_iff_pathConnectedSpace.1 h₁
  have hnegs : negAngles P.num = arc P.num (2 * 0 + 1) := by
    rw [← strandArcs_range P.num_pos, hnum, h.num_eq, Finset.range_one, strandArcs_singleton]
  obtain ⟨-, hk₁⟩ := S.ker_map_stage E
    (strandArcs_range P.num_pos ▸ isArcs_strandArcs P.num_pos _) hj hone hpos (L := {1})
    (by rintro _ rfl; exact odd_one)
    (by
      rintro _ rfl
      rw [hnegs]
      exact ⟨1, ⟨by norm_num, by norm_num⟩, by rw [hnum]; norm_num⟩)
    (fun θ hθ => by
      rw [hnegs] at hθ
      obtain ⟨t, ht, rfl⟩ := hθ
      exact ⟨1, rfl, t, by simpa using ht, by rw [hnum]⟩)
    (k := k) hk ⟨S.circle a 1, S.tubedAt_subset_pieceOne 0 (h.incl h.base).2⟩
  rw [hk₁]
  exact h.circleKernel_one_le

variable [CompactSpace W] [SecondCountableTopology W]
  (hW : Canon.manifoldInterior 3 W = univ) (hor : Canon.IsOrientableManifold 3 W)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
  (hone : P.pieceOne = j '' S.pieceOne) (h₁ : IsPathConnected S.pieceOne)
  (ha : Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Fa, M)) h.base))
  (hb : Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Fb, M))
    h.symm.base))

include hnum hpos hsurf hW hor hflat hone h₁ ha hb in
/-- **Handle addition for a surface of two halves.** -/
theorem injective_map_capped_stage (hne : h.boundary ≠ 1)
    (hcomp : ¬ Injective (FundamentalGroup.map
      (⟨Set.inclusion (S.tubedAt_subset_pieceOne 0), continuous_inclusion _⟩ :
        C(S.tubedAt 1, S.pieceOne)) (h.incl h.base)))
    (i : C(capped (Fa := Fa) (a := a) E (j := j), E.stage (negAngles P.num)))
    (hi : ∀ y, (i y : W) = y) :
    Injective (FundamentalGroup.map i (toCapped (a := a) E hj h.base)) := by
  have : T2Space M := hj.t2Space
  have := isPathConnected_iff_pathConnectedSpace.1 h₁
  have hn : P.num = 1 := hnum.trans h.num_eq
  have hnegs : negAngles P.num = arc P.num (2 * 0 + 1) := by
    rw [← strandArcs_range P.num_pos, hn, Finset.range_one, strandArcs_singleton]
  have hneg : IsArcs P.num (negAngles P.num) :=
    strandArcs_range P.num_pos ▸ isArcs_strandArcs P.num_pos _
  have hPone : IsPathConnected P.pieceOne := hone ▸ h₁.image hj.continuous
  -- the two stages
  let k₀ : C(S.pieceOne, E.stage ∅) :=
    ⟨fun z => ⟨j z, E.pieceOne_subset_stage (hone ▸ mem_image_of_mem j z.2)⟩,
      (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ι : C(E.stage ∅, E.stage (negAngles P.num)) :=
    ⟨Set.inclusion (E.stage_mono (empty_subset _)), continuous_inclusion _⟩
  let x₀ : S.pieceOne := ⟨S.circle a 1, S.tubedAt_subset_pieceOne 0 (h.incl h.base).2⟩
  obtain ⟨hk₀s, -⟩ := S.ker_map_stage E (IsArcs.empty P.num) hj hone hpos (L := (∅ : Set ℕ))
    (fun l hl => hl.elim) (fun l hl => hl.elim) (fun θ hθ => hθ.elim) (k := k₀) (fun _ => rfl) x₀
  have hk₀i : ∀ x, Injective (FundamentalGroup.map k₀ x) := fun x => by
    obtain ⟨-, hk'⟩ := S.ker_map_stage E (IsArcs.empty P.num) hj hone hpos (L := (∅ : Set ℕ))
      (fun l hl => hl.elim) (fun l hl => hl.elim) (fun θ hθ => hθ.elim) (k := k₀) (fun _ => rfl) x
    rw [← MonoidHom.ker_eq_bot_iff, hk', eq_bot_iff]
    exact (S.circleKernel_le_ker (MonoidHom.id _) fun l hl => hl.elim).trans_eq
      (MonoidHom.ker_eq_bot_iff _ |>.2 injective_id)
  -- the tubed surface as the surface of the stage with nothing filled
  set U : Set W := j '' S.tubedAt 1
  have hU : E.stageSurface ∅ = U := by
    have h1 := E.stageSurface_diff_balls ∅
    rw [show caps P (∅ : Set Circle) = ∅ from eq_empty_of_forall_notMem fun θ h => h.1, prod_empty,
      image_empty, Set.sdiff_empty, Set.sdiff_empty, hnegs, E.band_arc S hnum hpos, hsurf,
      ← image_union] at h1
    exact h1
  have hTc : IsCompact (S.tubedAt 1) :=
    (S.isClosed_pieceOne.inter S.isClosed_pieceTwo).isCompact.union
      ((isCompact_univ.prod isCompact_Icc).image S.continuous_tubeMap)
  let e : C(S.tubedAt 1, U) :=
    ⟨fun y => ⟨j y, mem_image_of_mem j y.2⟩,
      (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have he : IsHomeomorph e := by
    refine isHomeomorph_iff_isEmbedding_surjective.2
      ⟨.of_comp e.continuous continuous_subtype_val (hj.comp .subtypeVal), fun z => ?_⟩
    obtain ⟨y, hy, hyz⟩ := z.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩
  have hes : ∀ y, Surjective (FundamentalGroup.map e y) := fun y =>
    (FundamentalGroup.map_homeomorph_bijective he.homeomorph y).2
  let iU : C(U, E.stage ∅) :=
    ⟨Set.inclusion (hU ▸ E.stageSurface_subset_stage (IsArcs.empty P.num)), continuous_inclusion _⟩
  let k : C(S.tubedAt 1, E.stage ∅) := iU.comp e
  have hkk : ∀ c, FundamentalGroup.map k (h.incl h.base) c = FundamentalGroup.map k₀ x₀
      (FundamentalGroup.map (⟨Set.inclusion (S.tubedAt_subset_pieceOne 0), continuous_inclusion _⟩ :
        C(S.tubedAt 1, S.pieceOne)) (h.incl h.base) c) :=
    fun c => FundamentalGroup.map_comp_apply k₀
      ⟨Set.inclusion (S.tubedAt_subset_pieceOne 0), continuous_inclusion _⟩ (h.incl h.base) c
  have hnot : ¬ Injective (FundamentalGroup.map iU (e (h.incl h.base))) := fun hinj =>
    hcomp fun c c' hc => (FundamentalGroup.map_homeomorph_bijective he.homeomorph _).1 <|
      hinj <| (FundamentalGroup.map_comp_apply iU e _ c).symm.trans <| (hkk c).trans <|
        (congrArg _ hc).trans <| (hkk c').symm.trans (FundamentalGroup.map_comp_apply iU e _ c')
  -- the amalgam
  have hinjOne : ∀ {F : Set M} (hF : F ⊆ S.tubedAt 1) (x : F),
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M)) x) →
      Injective (FundamentalGroup.map
        (⟨fun y => k ⟨y, hF y.2⟩, by fun_prop⟩ : C(F, E.stage ∅)) x) := by
    intro F hF x hx g g' hg
    let f₁ : C(F, S.pieceOne) :=
      ⟨fun y => ⟨y, S.tubedAt_subset_pieceOne 0 (hF y.2)⟩, by fun_prop⟩
    refine hx ?_
    have := congrArg (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S.pieceOne, M)) (f₁ x))
      (hk₀i _ ((FundamentalGroup.map_comp_apply k₀ f₁ x g).symm.trans
        (hg.trans (FundamentalGroup.map_comp_apply k₀ f₁ x g'))))
    exact (FundamentalGroup.map_comp_apply _ f₁ x g).trans
      (this.trans (FundamentalGroup.map_comp_apply _ f₁ x g').symm)
  let β₁ : FundamentalGroup Fa h.base →* FundamentalGroup (E.stage ∅) (k (h.incl h.base)) :=
    (FundamentalGroup.map k (h.incl h.base)).comp (FundamentalGroup.map h.incl h.base)
  let β₂ : FundamentalGroup Fb h.symm.base →* FundamentalGroup (E.stage ∅) (k (h.incl h.base)) :=
    (FundamentalGroup.map k (h.incl h.base)).comp h.carried
  have hβ₁ : Injective β₁ := fun g g' hg => hinjOne h.subset_tubedAt h.base ha
    ((FundamentalGroup.map_comp_apply k h.incl h.base g).trans
      (hg.trans (FundamentalGroup.map_comp_apply k h.incl h.base g').symm))
  have hβ₂ : Injective β₂ := fun g g' hg =>
    hinjOne h.symm.subset_tubedAt h.symm.base hb <|
      (FundamentalGroup.map_comp_apply k h.symm.incl _ g).trans <|
        ((fundamentalGroupMulEquivOfPath ((S.tubeSegment h.symm.height h.height).map
          k.continuous)).injective <|
          (map_fundamentalGroupMulEquivOfPath k _ _).symm.trans <|
            hg.trans (map_fundamentalGroupMulEquivOfPath k _ _)).trans
          (FundamentalGroup.map_comp_apply k h.symm.incl _ g').symm
  set r := β₁ h.boundary with hrdef
  have hr : r ≠ 1 := fun e => hne (hβ₁ (e.trans (map_one β₁).symm))
  have hr₂ : β₂ h.symm.boundary = r :=
    congrArg (FundamentalGroup.map k (h.incl h.base)) h.map_circleClass_eq.symm
  have hrange : (FundamentalGroup.map iU (e (h.incl h.base))).range = β₁.range ⊔ β₂.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_comp, ← Subgroup.map_sup, h.range_sup_eq_top,
      ← MonoidHom.range_eq_map]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      obtain ⟨c', rfl⟩ := hes _ c
      exact ⟨c', FundamentalGroup.map_comp_apply iU e _ c'⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨_, (FundamentalGroup.map_comp_apply iU e _ c).symm⟩
  -- the map to the filled stage
  let q : FundamentalGroup (E.stage ∅) (k (h.incl h.base)) →*
      FundamentalGroup (E.stage (negAngles P.num)) (i (toCapped (a := a) E hj h.base)) :=
    FundamentalGroup.mapOfEq ι (Subtype.ext (hi (toCapped (a := a) E hj h.base)).symm)
  have hq : ∀ c, q (β₁ c) = FundamentalGroup.map i _
      (FundamentalGroup.map (toCapped (a := a) E hj (Fa := Fa)) h.base c) := fun c => by
    induction c using Path.Homotopic.Quotient.ind with | mk p => ?_
    show FundamentalGroup.mapOfEq ι _ (FundamentalGroup.fromPath
      (qmk ((p.map h.incl.continuous).map k.continuous))) = _
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg qmk (Path.ext (funext fun t =>
      Subtype.ext (hi (toCapped (a := a) E hj (p t))).symm))
  have hqr : q r = 1 := by
    rw [hrdef, hq, h.map_toCapped_boundary E hnum hj hpos hsurf, map_one]
  have hker : q.ker ≤ Subgroup.normalClosure {r} := by
    intro g hg
    obtain ⟨c, rfl⟩ := hk₀s g
    have hc : c ∈ (FundamentalGroup.map (ι.comp k₀) x₀).ker := by
      rw [MonoidHom.mem_ker, FundamentalGroup.map_comp_apply]
      exact (mapOfEq_eq_one_iff _).1 (MonoidHom.mem_ker.1 hg)
    refine (QuotientGroup.eq_one_iff _).1 (MonoidHom.mem_ker.1 (?_ :
      c ∈ ((QuotientGroup.mk' (Subgroup.normalClosure {r})).comp
        (FundamentalGroup.map k₀ x₀)).ker))
    refine Subgroup.normalClosure_le_normal ?_ 
      (h.ker_map_fullStage_le E hnum hj hpos hone h₁ (ι.comp k₀) (fun _ => rfl) hc)
    rintro _ rfl
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (hkk _).symm)
  by_contra hnot'
  obtain ⟨V, act, Γ, Wt, u, v, hΓ, hWc, hGW, hadj, hu, hv, hone', hWin, hfg, hloc, hmove⟩ :=
    E.exists_component_stageTree (IsArcs.empty P.num) hW hor hflat hPone (U := U) hU.ge
      ((h.isPathConnected_tubedAt).image hj.continuous) (hTc.image hj.continuous).isClosed
      (by rw [hU, Set.sdiff_self]; exact isClosed_empty) (e (h.incl h.base)) iU (fun _ => rfl) hnot
  let act' : MulAction (FundamentalGroup (E.stage ∅) (k (h.incl h.base))) V := act
  rw [hrange] at hGW hWin hfg hloc hmove
  have hcapU : capped (Fa := Fa) (a := a) E (j := j) ⊆ E.stageSurface (negAngles P.num) :=
    h.capped_union E hnum hsurf ▸ subset_union_left
  obtain ⟨V', act₁, Γ', hΓ', hmove'⟩ :=
    E.exists_moving_tree_of_not_injective hneg hW hor hflat hPone hcapU
      (h.isPathConnected_capped E hnum hpos hj.continuous) (h.isClosed_capped E hj.continuous)
      (by
        rw [← h.capped_union E hnum hsurf, union_sdiff_left,
          (h.disjoint_capped E hnum hj hpos hsurf).sdiff_eq_right]
        exact h.symm.isClosed_capped E hj.continuous)
      _ i hi hnot'
  obtain ⟨w, hw, -⟩ := TreeAction.exists_smul_eq_of_amalgam q hker hqr hr hβ₁ hβ₂ h.boundary
    h.symm.boundary rfl (.inl hr₂) ∅ ∅
    (fun Y _ T hT hel => h.exists_forall_smul_eq E hnum hj hpos hsurf hW hflat hT
      (hel _ (mem_insert _ _)))
    (fun Y _ T hT hel => h.symm.exists_forall_smul_eq E hnum hj hpos hsurf hW hflat hT
      (hel _ (mem_insert _ _)))
    hΓ hWc hGW hadj hu hv hone' hWin hfg hloc (fun z hz => hmove z hz)
    (fun c hc => hc.elim) (fun c hc => hc.elim) hΓ' (fun c hc => hc.elim) (fun c hc => hc.elim)
  obtain ⟨g, ⟨c, rfl⟩, hg⟩ := hmove' w
  obtain ⟨c', rfl⟩ := h.surjective_map_capped E hnum hj hpos hsurf hW hflat c
  exact hg ((congrArg (· • w) (hq c').symm).trans (hw c'))

end CyclicSurgery.Split.CircleHalves

end
