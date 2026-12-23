/-
The first motion of the squash of a picture of two layers.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StraightLines

/-!
# The picture with straightened crossings exists

For small widths and still smaller turnings the straightening carries a picture of two layers to
one with straight times about its crossings, whose legs have there the shape of a crossing, and
keeps the value of the diagram.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_straightened`: the straightened picture.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology Metric RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- Neighbours along a layer are one at a gap and one at a slot. -/
theorem isLeft_across {g : ℕ} {x x' : RegionIndex g} {l l' : Fin 3}
    (h : regionAcross x l = some (x', l')) (hl : l ≠ poleIdx (regionAbove x)) :
    x'.isLeft = !x.isLeft := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;>
    simp only [regionAcross, if_neg (show ¬ l = poleIdx b from hl)] at h <;>
    split_ifs at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj h <;> rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {D : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ}
  {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}

namespace LegPicture

namespace IsStraightenable

variable {P : LegPicture D.figure T sl R N coupon} {m : ℝ} {Q : Set (ℝ × ℝ)}
  {G S M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ : ℝ → ℝ}
  (hP : IsStraightenable P m G Q)
  (H : IsStraightening g P.K P.room P.p P.q P.time Q G S M γ)
include hP H

/-- **A side falls where it is off all crossings.** -/
theorem side_falls (x : RegionIndex g) (c out : Bool) {t : ℝ} (ht : t ∈ Icc 0 P.tip)
    (hU : P.room ≤ |crossingAcross x G (P.twist x) (outLeg x out) t|)
    (hfar : ∀ x' : RegionIndex g,
      4 * P.room < |(M (P.leg x c (outLeg x out) t)).2.1 - rayPlace (.inl x')|) :
    deriv (fun s => sheetTime c (M (P.leg x c (outLeg x out) s)).2.2) t < 0 := by
  set j := outLeg x out
  have h1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  obtain ⟨-, -, hr, -⟩ := hP.path_range H x j ht
  have hc : ContDiffAt ℝ ∞ (crossingPath x G (P.twist x) j) t := (hP.shape x).contDiffAt j t h1
  have hplace : (crossingPath x G (P.twist x) j t).2.1 = (M (P.leg x c j t)).2.1 := by
    rw [show (M (P.leg x c j t)).2.1 = _ from (hP.moved_place H x c j ht).2.self_of_nhds]
    simp [crossingAcross]
  have hS : S =ᶠ[𝓝 (crossingPath x G (P.twist x) j t)] id :=
    H.stagger_rest _ (.inl fun x' => hplace ▸ hfar x')
  have he : (fun s => sheetTime c (M (P.leg x c j s)).2.2) =ᶠ[𝓝 t]
      fun s => straightLevel P.time γ c (crossingPath x G (P.twist x) j s).2.2 := by
    filter_upwards [hP.moved_near H x c j ht, hc.continuousAt.eventually hS] with s hs hs'
    rw [hs, hs']
    rfl
  rcases (hP.shape x).side out t h1 with h | ⟨-, -, hV⟩
  · exact absurd h hU.not_gt
  obtain ⟨hL, hL'⟩ := straightLevel_deriv H c hr
  have hd := (hL.differentiableAt (by simp)).hasDerivAt.comp t
    ((hc.differentiableAt (by simp)).snd.snd.hasDerivAt)
  rw [(hd.congr_of_eventuallyEq he).deriv]
  exact mul_neg_of_neg_of_pos hL' hV

/-- Beyond its tip an inner side still runs across in its band. -/
theorem side_across (x : RegionIndex g) (c out : Bool) (hin : ¬ IsRim x out) {t : ℝ}
    (ht : t ∈ Icc P.tip 1) :
    0 < outward out * (deriv (fun s => M (P.leg x c (outLeg x out) s)) t).2.1 ∧
      sheetTime c (M (P.leg x c (outLeg x out) t)).2.2 ∈ Icc P.p P.q := by
  obtain ⟨h₁, h₂⟩ := P.side_across x c (out == x.isLeft) t ht (Option.isSome_iff_ne_none.2 hin)
  rw [side_beq] at h₁
  refine ⟨?_, H.band_mem_Icc h₂⟩
  obtain ⟨-, -, -, he⟩ := hP.free_tail H x c (outLeg x out) ht
  have hd := P.leg_differentiableAt_of_tip x c (outLeg x out) ht
  have hπ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := P.leg x c (outLeg x out) t)
  have hπ' := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := M (P.leg x c (outLeg x out) t))
  have e₁ : HasDerivAt (fun s => (M (P.leg x c (outLeg x out) s)).2.1)
      (deriv (M ∘ P.leg x c (outLeg x out)) t).2.1 t := by
    exact hπ'.comp_hasDerivAt t ((H.smooth.differentiable (by simp) _).comp t hd).hasDerivAt
  have e₂ : HasDerivAt (fun s => (P.leg x c (outLeg x out) s).2.1)
      (deriv (P.leg x c (outLeg x out)) t).2.1 t := by
    exact hπ.comp_hasDerivAt t hd.hasDerivAt
  have e := e₁.unique (e₂.congr_of_eventuallyEq he)
  change 0 < outward out * (deriv (M ∘ P.leg x c (outLeg x out)) t).2.1
  rw [show (deriv (M ∘ P.leg x c (outLeg x out)) t).2.1 =
    (deriv (P.leg x c (outLeg x out)) t).2.1 from e]
  exact h₁

/-- A rim still falls. -/
theorem side_rims (x : RegionIndex g) (c out : Bool) (hrim : IsRim x out) {t : ℝ}
    (ht : t ∈ Icc P.tip 1) :
    deriv (fun s => sheetTime c (M (P.leg x c (outLeg x out) s)).2.2) t < 0 ∧
      ∀ s : RegionStrand g, |rayPlace s - 1 / 2| + P.gap + straightScale (g + 2) / 15 <
        outward out * ((M (P.leg x c (outLeg x out) t)).2.1 - 1 / 2) := by
  obtain ⟨h₁, h₂⟩ := P.side_rim x c (out == x.isLeft) t ht hrim
  rw [side_beq] at h₂
  rw [(hP.free_tail H x c _ ht).2.1,
    (hP.tail_time H x c _ ht (.inr ⟨out, hrim, rfl⟩)).deriv]
  exact ⟨mul_neg_of_pos_of_neg (H.gamma_pos _) h₁, h₂⟩

/-- The legs at the strand stay by it. -/
theorem strand_places (x : RegionIndex g) (c : Bool) (j : Fin 4)
    (hj : j = oldLeg x ∨ j = freshLeg x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(M (P.leg x c j t)).2.1 - rayPlace (.inl x)| < P.room := by
  rcases le_total t P.tip with h | h
  · rw [show (M (P.leg x c j t)).2.1 = _ from (hP.moved_place H x c j ⟨ht.1, h⟩).2.self_of_nhds,
      add_sub_cancel_left]
    exact ((hP.shape x).vertical j hj t ht).1
  · rw [(hP.free_tail H x c j ⟨h, ht.2⟩).2.1]
    exact P.leg_place x c j hj t ht

/-- The legs keep the depth of their layer. -/
theorem leg_depths (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    layerSide (layerOf x) * (1 / 2 - (M (P.leg x c j t)).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) := by
  rcases le_total t P.tip with h | h
  · exact (hP.moved_place H x c j ⟨ht.1, h⟩).1
  · rw [(hP.free_tail H x c j ⟨h, ht.2⟩).1]
    exact P.leg_depth x c j t ht

/-- **A leg starts at its coupon.** -/
theorem leg_start (x : RegionIndex g) (c : Bool) (j : Fin 4) :
    ∃ a ∈ Ioo (0 : ℝ) 1, M (P.leg x c j 0) =
      straightBox x c (P.lam x) P.p P.q (a, if (legCorner x c j).1 then 1 else 0) := by
  have hport : DualModel.port j ∈ Ioo (0 : ℝ) 1 := by
    fin_cases j <;> norm_num [DualModel.port, DualModel.side]
  refine ⟨_, hport, ?_⟩
  have ha : (DualModel.port j, (if (legCorner x c j).1 then 1 else 0 : ℝ)) ∈ unitSquare := by
    refine ⟨Ioo_subset_Icc_self hport, ?_⟩
    split_ifs <;> simp
  rw [← hP.box_eq H x c ha,
    (P.leg_eq x c j 0
      ⟨le_rfl, (show (0 : ℝ) ≤ 19 / 20 by norm_num).trans P.tip_mem.1⟩).self_of_nhds]
  have e : ∀ u l : Bool, RibbonGraphB.level u =
      if l then (if l == u then (1 : ℝ) else 0) else 1 - if l == u then (1 : ℝ) else 0 := by
    intro u l
    cases u <;> cases l <;> simp [RibbonGraphB.level]
  simp only [DualModel.leg_zero, legCorner, e _ (layerPositive x c)]
  rfl

/-- **The straightened picture of the moved figure.** -/
theorem exists_straightened (hm : 0 < m) (hmw : m ≤ P.room) :
    ∃ S' : StraightenedPicture (D.figure.map M) T sl R N coupon,
      S'.room = P.room ∧ S'.m = m ∧ S'.lam = P.lam := by
  obtain ⟨ψ, hψs, hψd, hψ, -⟩ := H.exists_gammaInverse
  have hscr := hP.screen
  have hwindow : ∀ x c j, (Icc (0 : ℝ) 1 ∩
      {t | (M (P.leg x c j t)).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)}) =
      Icc 0 1 ∩ {t | (P.leg x c j t).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)} := fun x c j =>
    Set.ext fun t => and_congr_right fun _ => window_iff H
  have htop := fun x c => hP.old_end H x c
  refine ⟨
    { lev := P.lev, p := P.p, q := P.q, η := P.η, fin := P.fin
      lev_pos := P.lev_pos, lev_lt := P.lev_lt, p_lt := P.p_lt, q_lt_fin := P.q_lt_fin
      fin_lt := P.fin_lt, η_pos := P.η_pos
      K := P.K, gap := P.gap, gap_sep := P.gap_sep, room := P.room, room_pos := P.room_pos
      room_lt := P.room_lt, m := m, m_pos := hm
      m_le := hmw.trans (hP.width.trans (by norm_num))
      slope := hP.slope, lam := P.lam, lam_pos := P.size_pos, twist := P.twist, G := G
      shape := hP.shape, tip := P.tip, tip_mem := P.tip_mem
      level := straightLevel P.time γ
      level_smooth := fun c _ hW => (straightLevel_deriv H c hW).1
      level_deriv := fun c _ hW => (straightLevel_deriv H c hW).2
      level_eq := fun c _ hW => straightLevel_eq H c hW
      leg := fun x c j t => M (P.leg x c j t)
      leg_differentiable := fun x c j t ht =>
        (H.smooth.differentiable (by simp) _).comp t (P.leg_differentiableAt hscr x c j ht)
      leg_smooth := fun x c j t ht => hP.contDiffAt_moved H x c j ht
      leg_shows := fun x c j => by
        rw [hwindow]
        exact hP.shows_moved H x c j
      leg_depth := fun x c j t ht => hP.leg_depths H x c j ht
      leg_across := fun x c j t ht => (hP.moved_place H x c j ht).2
      leg_level := fun x c j t ht hU => hP.level_moved H x c j ht hU
      leg_start := fun x c j => hP.leg_start H x c j
      middle_band := fun x c j hj t ht => H.band_mem (P.middle_band x c j t ht hj)
      side_fall := fun x c out t ht hU hfar => hP.side_falls H x c out ht hU hfar
      strand_tip := fun x => hP.strand_tip_level H x
      strand_place := fun x c j hj t ht => hP.strand_places H x c j hj ht
      fresh_rises := fun x c t ht => by
        rw [(hP.tail_time H x c _ ht (.inl (.inr rfl))).deriv]
        exact mul_pos (H.gamma_pos _) (P.fresh_rises x c t ht)
      old_falls := fun x c t ht => by
        rw [(hP.tail_time H x c _ ht (.inl (.inl rfl))).deriv]
        exact mul_neg_of_pos_of_neg (H.gamma_pos _) (P.old_falls x c t ht)
      side_own := fun x c out t ht => by
        have h := P.side_own x c (out == x.isLeft) t ht
        rw [side_beq] at h
        rw [(hP.free_tail H x c _ ht).2.1]
        exact h
      side_other := fun x c out x' hx hne t ht => by
        rw [(hP.free_tail H x c _ ht).2.1]
        exact P.side_other x c (out == x.isLeft) x' hx hne t ht
      side_across := fun x c out h t ht => hP.side_across H x c out h ht
      side_rim := fun x c out h t ht => hP.side_rims H x c out h ht
      side_join := fun x c out x' l h => by
        have e : ((!out) == x'.isLeft) = (out == x.isLeft) := by
          rw [isLeft_across h (by
            obtain ⟨n₁, n₂, -⟩ := idx_ne (regionAbove x)
            cases hb : regionAbove x <;> cases out == x.isLeft <;> simp [leftIdx, rightIdx,
              poleIdx])]
          cases out <;> cases x.isLeft <;> rfl
        change M _ = M (P.leg x' c (sideLeg x' ((!out) == x'.isLeft)) 1)
        rw [e]
        exact congrArg M (P.side_join x c (out == x.isLeft) x' l h)
      rim_meet := fun x out h => by
        obtain ⟨h₁, h₂⟩ := P.side_meet x (out == x.isLeft) h
        refine ⟨congrArg M h₁, ?_⟩
        change (M (P.leg x true (sideLeg x (out == x.isLeft)) 1)).2.2 = _
        rw [H.fixed, h₂]
        rw [h₂, sub_self, abs_zero]
        exact fun h => lt_irrefl (0 : ℝ) ((P.lev_pos.trans P.lev_lt).trans h.1)
      box := fun x c a => straightBox x c (P.lam x) P.p P.q a.1
      box_mem := fun x c => by
        obtain ⟨w, hw, e, e'⟩ := P.coupon_mem x c
        refine ⟨⟨w, hw, Prod.ext (funext fun a => ?_) e⟩, rfl⟩
        exact (congrArg M (e' a)).trans (hP.box_eq H x c a.2)
      coupons := by
        rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
        rcases P.coupons _ ⟨d, rfl⟩ with h | ⟨x, c, e, hr⟩
        · refine .inl fun a => ?_
          change |(M (D.plaque d a.1)).2.2 - 1 / 2| < P.lev
          rw [H.fixed fun h' => ?_]
          · exact h a
          · have h₁ : |(D.plaque d a.1).2.2 - 1 / 2| < P.lev := h a
            linarith [h'.1, P.lev_lt]
        · exact .inr ⟨x, c, Prod.ext (funext fun a =>
            (congrArg M (P.plaque_eq x c hr a.2)).trans (hP.box_eq H x c a.2)) e⟩
      stem := fun x c z => M (P.stem x c (ψ z))
      stem_shows := fun x c => by
        rw [htop]
        exact hP.stems_shows H hψs hψd hψ x c
      stem_top := fun x c => by
        rw [htop, hψ, P.stem_top]
      lev_lt_top := fun x c => by
        rw [htop]
        refine lt_of_le_of_ne ?_ fun e => (P.lev_lt_top x c).ne ?_
        · exact ((stem_times H x c).le ⟨_, ⟨(P.lev_lt_top x c).le, le_rfl⟩, rfl⟩).1
        · have hlev : |(γ (P.leg x c (oldLeg x) 1).2.2) - 1 / 2| = P.lev := by
            rw [← abs_sheetTime c, ← e, abs_of_pos P.lev_pos]
          have : γ (P.leg x c (oldLeg x) 1).2.2 = (P.leg x c (oldLeg x) 1).2.2 :=
            H.gamma_strictMono.injective (H.gamma_fixed fun h => by
              linarith [h.1, P.lev_lt, hlev])
          rwa [this] at e
      stem_place := fun x c z hz => by
        rw [htop] at hz
        obtain ⟨w, hw, rfl⟩ := (stem_times H x c).ge hz
        simp only [hψ, (hP.stem_moved H x c hw).2]
        exact ⟨P.stem_place x c w hw, P.stem_depth x c w hw⟩
      slot := P.slot
      slot_shows := fun k => hP.slot_shows H k
      slot_eq := P.slot_eq
      endLine := P.endLine
      end_shows := fun s h => end_shows H s h
      end_place := P.end_place
      end_join := fun x c => by
        obtain ⟨t, ht, e₁, e₂⟩ := P.end_join x c
        refine ⟨t, ht, ?_⟩
        rw [show M (P.leg x c (freshLeg x) t) = P.leg x c (freshLeg x) t from
          (end_rest H (h := c) e₁.ge).self_of_nhds]
        exact ⟨e₁, e₂⟩
      slot_join := P.slot_join
      covered := fun z hz hl hI => by
        have := hP.covered H hψ z hz hl hI
        simp only [htop]
        exact this
      core_rim := fun x c out h t ht hcore => by
        have e := rest_of_middle H hcore
        rw [e] at hcore ⊢
        exact P.core_rim x c (out == x.isLeft) h t ht hcore
      core := fun y hy ht => core H y hy ht }, rfl, rfl, rfl⟩

end IsStraightenable

end LegPicture

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The first motion of the squash**: for small widths, small turnings give straightened
crossings with coupons as small as wished, and the value of the diagram is kept. -/
theorem eventually_exists_straightened (g : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ m : ℝ, 0 < m ∧ m ≤ w ∧ ∀ e : ℝ, 0 < e → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ (hθ : TensorCat.IsRibbon θ) {A : Boundary C} (hA : A.IsCentred) (E : Diagram A A)
        {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
        {coupon : RegionIndex g → Bool → Arrow C}
        (P : LegPicture E.figure T sl R N coupon), P.K = K → P.room = w → P.r = r →
      ∃ E' : Diagram A A, E'.presentedVal hθ hA hA = E.presentedVal hθ hA hA ∧
        ∃ S : StraightenedPicture E'.figure T sl R N coupon,
          S.room = w ∧ S.m = m ∧ ∀ x, S.lam x ≤ e := by
  have hlim : ∀ a b : ℝ, 0 < b → ∀ᶠ u in 𝓝[>] (0 : ℝ), a * u < b := fun a b hb =>
    ((continuous_const.mul continuous_id).continuousAt.eventually
      (eventually_lt_nhds (by simpa using hb))).filter_mono nhdsWithin_le_nhds
  have hgaps : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ (x : RegionIndex g) (s : RegionStrand g), s ≠ .inl x →
      5 * w < |rayPlace s - rayPlace (.inl x)| :=
    eventually_all.2 fun x => eventually_all.2 fun s => by
      by_cases hs : s = .inl x
      · exact .of_forall fun w h => absurd hs h
      · exact (hlim 5 _ (abs_pos.2 (sub_ne_zero.2 fun e => hs (rayPlace_injective e)))).mono
          fun w h _ => h
  filter_upwards [eventually_exists_straightening g hK, hgaps, hlim 1 (1 / 50) (by norm_num),
    eventually_all.2 fun x : RegionIndex g =>
      hlim (|staggerSlope x K| * 2) (1 / 50) (by norm_num),
    hlim 4 _ (div_pos (straightScale_pos (g + 2)) (by norm_num : (0 : ℝ) < 15)),
    self_mem_nhdsWithin] with w ⟨m, hm, hmw, G, hshape, hmotion⟩ hgap hw50 hslope hreach
      (hw : 0 < w)
  refine ⟨m, hm, hmw, fun e he => ?_⟩
  obtain ⟨δ, hδe, hδx, hδd, hδ : (0 : ℝ) < δ⟩ := ((hlim 1 e he).and
    ((eventually_all.2 fun x : RegionIndex g => hlim |raySlope x| w hw).and
      ((hlim |straightScale (g + 2) * (Model.slitDir.im / 20)| w hw).and
        self_mem_nhdsWithin))).exists
  filter_upwards [hshape, eventually_screenLegs g hK hδ] with r hsh hscr
  intro hθ A hA E T sl R N coupon P hPK hPw hPr
  subst hPK hPw hPr
  have hscr' := fun x => hscr x (P.isTwist x)
  obtain ⟨Q, hQc, hQ, hne, hplaces, hstems, hslots, hcentre⟩ :=
    P.exists_places (fun x j t ht => (hscr' x).2.1 j t ht) (by linarith [hw50])
  have hP : P.IsStraightenable m G Q :=
    { width := by linarith [hw50]
      slope := fun x => by linarith [hslope x]
      apart := hgap
      reach := hreach
      shape := fun x => hsh x (P.lam x) (P.twist x) (P.isTwist x)
      screen := fun x => (hscr' x).2.1
      ends := fun x => (hscr' x).2.2.1
      small := fun x => (hscr' x).2.2.2
      places := hplaces
      stems := hstems
      slots := hslots
      fits := fun x =>
        ⟨(mul_le_mul_of_nonneg_left (hscr' x).1 (abs_nonneg _)).trans (hδx x).le,
          (mul_le_mul_of_nonneg_left (hscr' x).1 (abs_nonneg _)).trans hδd.le⟩
      centre := hcentre }
  obtain ⟨M, Kc, γ, S, hM, hKc, hK', h0, hid, hinj, hdet, H⟩ :=
    hmotion (P.lev_pos.trans P.lev_lt) P.p_lt P.q_lt P.time_smooth P.time_deriv P.time_band
      hQc hQ hne
  obtain ⟨E', hval, hfig⟩ := hP.exists_moved hθ hA hM hKc hK' h0 hid hinj hdet H
  refine ⟨E', hval, ?_⟩
  rw [hfig]
  obtain ⟨S', h₁, h₂, h₃⟩ := hP.exists_straightened H hm hmw
  exact ⟨S', h₁, h₂, fun x => h₃ ▸ (hscr' x).1.trans (by linarith)⟩

end FurtherProofs.Orbifold

end
