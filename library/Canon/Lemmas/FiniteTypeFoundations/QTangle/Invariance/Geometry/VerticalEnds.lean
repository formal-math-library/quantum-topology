import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Framing
import Canon.Lemmas.Tangle.BandMoveWord
import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.JunctionPull
import Canon.Lemmas.Tangle.LevelStraighten
import Canon.Lemmas.Tangle.MorseBridge
import Canon.Lemmas.Tangle.MorseWordStandard
import Canon.Lemmas.Tangle.ProductWords

/-!
# Vertical ends for blackboard tangles, keeping the marked words

A tangle with blackboard framing whose diagram has nothing below a height `lo` and above a height
`hi` is pulled onto vertical lines at its end points. The pull keeps the heights and the order of
the points of every level and moves nothing between the two heights, so it keeps every word with
marks between them; it keeps the numbers of the components and the blackboard framing.

## Main results

* `FiniteTypeFoundations.isWordIn_of_move`: a move of regular levels keeps the marked words.
* `FiniteTypeFoundations.exists_verticalEnds`: vertical ends.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set Filter TangleB
open Autonomous.WordCat (Slab)
open scoped Topology ContDiff

variable {a c : ℕ}

/-- A move that keeps the heights and the order of the points of every level, and moves only
points outside the interval from `lo` to `hi`, where all levels are regular, keeps the words with
marks in that interval. -/
theorem isWordIn_of_move {S S' : TangleB a c} {lo hi : ℝ}
    {Ψ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hw : S'.width = S.width)
    (hjet : ∀ κ t, (S'.comp κ t, deriv (S'.comp κ) t) = Ψ (S.comp κ t, deriv (S.comp κ) t))
    (hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2)
    (hfix : ∀ j, j.1.2.2 ∈ Icc lo hi → Ψ j = j)
    (hord : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, j.1.2.2 ∉ Icc lo hi → j'.1.2.2 = j.1.2.2 →
      j.1.1 < j'.1.1 → (Ψ j).1.1 < (Ψ j').1.1)
    (hreg : ∀ z ∉ Icc lo hi, ∃ l, S.IsLevelWord 0 S.width z l) {a' b' : ℝ}
    {M : List (Mark a c)} (hM : ∀ m ∈ M, m.height S ∈ Icc lo hi)
    {w : List (Slab RibbonCat.sig)} (h : S.IsWordIn 0 S.width a' b' M w) :
    S'.IsWordIn 0 S'.width a' b' M w := by
  have hout : ∀ z ∉ Icc lo hi, ∀ l, S.IsLevelWord 0 S.width z l →
      S'.IsLevelWord 0 S'.width z l := fun z hz l hl => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isClosed_Icc.isOpen_compl z hz
    refine IsLevelWord.of_band (ζ := z) (δ := δ) hjet hvert (fun j hj j' hj' hd => ?_) ?_ hl
    · exact hord j hj j' hj' (hball (by rwa [Metric.mem_ball, Real.dist_eq]))
    · rwa [sub_self, abs_zero]
  have hsame : ∀ z ∈ Icc lo hi, ∀ j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      j ∈ S'.jets ∧ j.1.2.2 = z ↔ j ∈ S.jets ∧ j.1.2.2 = z := fun z hz j => by
    constructor
    · rintro ⟨hj, hjz⟩
      obtain ⟨i, hi', rfl⟩ := (mem_jets_iff_of_forall_comp_eq hjet).1 hj
      have hiz := (hvert i).1.symm.trans hjz
      rw [hfix i (hiz ▸ hz)]
      exact ⟨hi', hiz⟩
    · rintro ⟨hj, hjz⟩
      exact ⟨(mem_jets_iff_of_forall_comp_eq hjet).2 ⟨j, hj, hfix j (hjz ▸ hz)⟩, hjz⟩
  have hmap : ∀ z ∈ Icc lo hi, S.IsLevelMap S' id id z z := fun z hz =>
    { strictMono := strictMono_id
      mem_jets_iff := fun j => by
        rw [hsame z hz]
        exact ⟨fun e => ⟨j, e.1, e.2, rfl⟩, by rintro ⟨i, h1, h2, rfl⟩; exact ⟨h1, h2⟩⟩
      fst_eq := fun j _ hjz => by subst hjz; rfl
      vert := fun j _ _ => ⟨1, one_pos, (one_mul _).symm⟩
      slope := fun _ => ⟨1, 0, one_pos, fun j _ _ _ => by rw [one_mul, add_zero]; rfl⟩ }
  have hkeep : ∀ κ t, (S.comp κ t).2.2 ∈ Icc lo hi →
      S'.comp κ t = S.comp κ t ∧ deriv (S'.comp κ) t = deriv (S.comp κ) t := fun κ t ht => by
    have e := hjet κ t
    rw [hfix _ ht] at e
    exact Prod.mk.inj e
  have hheight : ∀ m : Mark a c, m.height S' = m.height S := Mark.height_eq_of_bandMove hjet hvert
  have hlevel : ∀ z l, S.IsLevelWord 0 S.width z l → S'.IsLevelWord 0 S'.width z l :=
    fun z l hl => by
      by_cases hz : z ∈ Icc lo hi
      · rw [hw]; exact (hmap z hz).isLevelWord hl
      · exact hout z hz l hl
  have hturn : ∀ x z top s, z ∈ Icc lo hi → S.IsTurn (x, z) top s → S'.IsTurn (x, z) top s := by
    rintro x z top s hz ⟨κ, t, ht, hq, hv, h2, hx, hs, huniq⟩
    have hzt : (S.comp κ t).2.2 = z := congrArg Prod.snd hq
    obtain ⟨e₁, e₂⟩ := hkeep κ t (hzt ▸ hz)
    have hfun : (fun τ => (S'.comp κ τ).2.2) = fun τ => (S.comp κ τ).2.2 := funext fun τ =>
      (congrArg (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.2.2) (hjet κ τ)).trans (hvert _).1
    refine ⟨κ, t, ht, e₁ ▸ hq, e₂ ▸ hv, hfun ▸ h2, e₂ ▸ hx, e₂ ▸ hs, fun j hj hp => ?_⟩
    rw [e₁]
    exact huniq j ((hsame z hz j).1 ⟨hj, congrArg Prod.snd hp⟩).1 hp
  obtain ⟨zs, ws, hpw, hmem, hitems, rfl, hlev⟩ := h
  refine ⟨zs, ws, hpw, hmem, hitems.imp fun z ws hit => ?_, rfl, fun z hz hn => ?_⟩
  · rcases hit with ⟨hno, s, hs, rfl⟩ | ⟨m, hm, hmark, huniq⟩
    · have hz : z ∈ Icc lo hi := by_contra fun hz => by
        obtain ⟨l, hl⟩ := hreg z hz
        exact hl.not_isLayerAt s hs
      refine Or.inl ⟨fun m hm => by rw [hheight]; exact hno m hm, s, ?_, rfl⟩
      rw [hw]
      exact (hmap z hz).isLayerAt (fun x top s' ht => hturn x z top s' hz ht) hs
    · obtain ⟨-, hd, hh, hx0, hx1, hv, halone, L, R, hL, hR, rfl⟩ := hmark
      have hz : z ∈ Icc lo hi := hh ▸ hM m hm
      obtain ⟨e₁, e₂⟩ := hkeep m.comp m.param (hM m hm)
      refine Or.inr ⟨m, hm, ⟨S'.isClearLevel_zero_width z, hd, (hheight m).trans hh, e₁ ▸ hx0,
        ?_, e₂ ▸ hv, fun j hj hp => ?_, L, R, ?_, ?_, by rw [e₂]⟩,
        fun m' hm' e => huniq m' hm' ((hheight m').symm.trans e)⟩
      · rw [e₁, hw]; exact hx1
      · rw [e₁] at hp ⊢
        exact halone j ((hsame z hz j).1 ⟨hj, (congrArg Prod.snd hp).trans hh⟩).1 hp
      · rw [e₁]; exact (hmap z hz).isStrandWord hL
      · rw [e₁, hw]; exact (hmap z hz).isStrandWord hR
  · obtain ⟨⟨l, hl⟩, hno⟩ := hlev z hz hn
    exact ⟨⟨l, hlevel z l hl⟩, fun m hm => by rw [hheight]; exact hno m hm⟩

/-- A window that reads nothing consists of regular levels. -/
theorem exists_isLevelWord_of_word_nil {T : TangleB a c} {x₀ x₁ a' b' : ℝ}
    (h : T.IsWordIn x₀ x₁ a' b' [] []) {z : ℝ} (hz : z ∈ Icc a' b') :
    ∃ l, T.IsLevelWord x₀ x₁ z l := by
  obtain ⟨zs, ws, -, -, hit, hnil, hreg⟩ := h
  refine (hreg z hz fun hzs => ?_).1
  obtain ⟨ws', hws, hi⟩ := exists_of_forall₂_of_mem hit hzs
  obtain ⟨s, -, rfl⟩ := isItemAt_nil_iff.1 hi
  exact List.not_mem_nil (hnil ▸ List.mem_flatten.2 ⟨_, hws, List.mem_singleton_self s⟩)

/-- **Vertical ends.** A tangle with blackboard framing whose diagram has nothing below `lo` and
above `hi` has the same shifts, up to isotopy, as one with vertical ends, with the same words
with marks between these heights. -/
theorem exists_verticalEnds {T : FramedTangleB a c} (hb : T.IsBlackboard) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : hi < T.height)
    (hbot : T.toTangleB.IsWordIn 0 T.width 0 lo [] [])
    (htop : T.toTangleB.IsWordIn 0 T.width hi T.height [] []) :
    ∃ T' : FramedTangleB a c, T'.IsBlackboard ∧ T'.toTangleB.HasVerticalEnds ∧
      (∀ n G H, IsShifted T n G → IsShifted T' n H → G.FreeEndIsotopic H) ∧
      ∀ M W, (∀ m ∈ M, m.height T.toTangleB ∈ Icc lo hi) →
        T.toTangleB.IsWordIn 0 T.width 0 T.height M W →
        T'.toTangleB.IsWordIn 0 T'.width 0 T'.height M W := by
  classical
  set S := T.toTangleB
  have hreg : ∀ z ∉ Icc lo hi, ∃ l, S.IsLevelWord 0 S.width z l := fun z hz => by
    by_cases hI : z ∈ Icc 0 T.height
    · rcases not_and_or.1 hz with h | h <;> push Not at h
      · exact exists_isLevelWord_of_word_nil hbot ⟨hI.1, h.le⟩
      · exact exists_isLevelWord_of_word_nil htop ⟨h.le, hI.2⟩
    · exact S.exists_isLevelWord_of_alone fun j hj hjz =>
        absurd (hjz ▸ S.height_mem_Icc_of_mem_jets hj) hI
  have hends : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0 := fun i => by
    have key : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 ∉ Icc lo hi →
        (deriv (T.arc i) t).2.2 ≠ 0 := fun t ht hz => by
      obtain ⟨l, -, hl⟩ := hreg _ hz
      have hj : (T.arc i t, deriv (T.arc i) t) ∈ S.jets := Or.inl ⟨i, t, ht, rfl⟩
      exact (hl.ne_zero_and_alone
        ⟨hj, rfl, (S.fst_mem_Ioo_of_mem_jets hj).1, (S.fst_mem_Ioo_of_mem_jets hj).2⟩).1
    have hend : ∀ p ∈ endLines T.width T.height, p.2.2 ∉ Icc lo hi := fun p hp hm => by
      rcases hp.2.2.2 with h | h <;> linarith [hm.1, hm.2]
    exact ⟨key 0 (by simp) (hend _ (S.arc_zero_mem i)),
      key 1 (by simp) (hend _ (S.arc_one_mem i))⟩
  obtain ⟨ρ, hρ, hR⟩ := S.exists_pull_radius hends
  obtain ⟨σ, hσ, hsep⟩ := exists_pos_forall_le_dist_of_injective S.endPoint_injective
  set D := min ρ (σ / 6)
  have hD : 0 < D := lt_min hρ (by positivity)
  -- points near the faces are near end points
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ p ∈ S.carrier, p.2.2 < δ ∨ T.height - δ < p.2.2 →
      ∃ e, dist p (S.endPoint e) < D := by
    let K := S.carrier ∩ {p | ∀ e, D ≤ dist p (S.endPoint e)}
    have hK : IsCompact K := S.isCompact_carrier.inter_right (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun e => isClosed_le continuous_const
        (continuous_id.dist continuous_const))
    have hne : ∀ p ∈ K, p.2.2 ≠ 0 ∧ p.2.2 ≠ T.height := fun p hp => by
      rcases S.mem_openBox_or_eq_endPoint hp.1 with ⟨-, -, -, -, h0, h1⟩ | ⟨e, rfl⟩
      · exact ⟨h0.ne', h1.ne⟩
      · have := hp.2 e
        rw [dist_self] at this
        linarith
    have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2) K :=
      (continuous_snd.comp continuous_snd).continuousOn
    obtain ⟨δ₀, hδ₀, h₀⟩ := exists_pos_forall_le_abs_sub hK hc fun p hp => (hne p hp).1
    obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_forall_le_abs_sub hK hc fun p hp => (hne p hp).2
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun p hp hz => by_contra fun hcon => ?_⟩
    push Not at hcon
    have hpI := S.snd_snd_mem_Icc_of_mem_carrier hp
    have hp0 := h₀ p ⟨hp, hcon⟩
    have hp1 := h₁ p ⟨hp, hcon⟩
    rw [sub_zero, abs_of_nonneg hpI.1] at hp0
    rw [abs_of_nonpos (by linarith [hpI.2] : p.2.2 - T.height ≤ 0)] at hp1
    rcases hz with hz | hz <;> linarith [min_le_left δ₀ δ₁, min_le_right δ₀ δ₁]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (D / 3) (min (δ / 3) (min (lo / 3) ((T.height - hi) / 3))) :=
    ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by linarith)))
  have hr' : 3 * r ≤ D ∧ 3 * r ≤ δ ∧ 3 * r ≤ lo ∧ 3 * r ≤ T.height - hi := by
    rw [hr]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (D / 3) (min (δ / 3) (min (lo / 3) ((T.height - hi) / 3))),
        min_le_right (D / 3) (min (δ / 3) (min (lo / 3) ((T.height - hi) / 3))),
        min_le_left (δ / 3) (min (lo / 3) ((T.height - hi) / 3)),
        min_le_right (δ / 3) (min (lo / 3) ((T.height - hi) / 3)),
        min_le_left (lo / 3) ((T.height - hi) / 3), min_le_right (lo / 3) ((T.height - hi) / 3)]
  have hDρ : D ≤ ρ := min_le_left _ _
  have hDσ : D ≤ σ / 6 := min_le_right _ _
  obtain ⟨H, hH⟩ := exists_isPull S.endPoint hr0 fun e e' hne => by
    linarith [hsep e e' hne, hr'.1]
  have hE : ∀ e, (S.endPoint e).1 ∈ Ioo 0 S.width ∧ (S.endPoint e).2.1 ∈ Ioo (-1 : ℝ) 1 :=
    fun e => by
      obtain ⟨b1, b2, b3, -⟩ := S.endPoint_mem_endLines e
      exact ⟨⟨b1, b2⟩, by rw [b3]; norm_num⟩
  have hend : ∀ i, (∃ e, S.arc i 0 = S.endPoint e) ∧ ∃ e, S.arc i 1 = S.endPoint e := fun i =>
    ⟨⟨(i, false), (S.endPoint_false i).symm⟩, ⟨(i, true), (S.endPoint_true i).symm⟩⟩
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, S.IsCarriedBy (H u) := fun u hu =>
    hH.isCarriedBy S hE hend
      (fun e q hq q' hq' hd hd' => (hR e).1 q hq q' hq' (by linarith [hr'.1]) (by linarith [hr'.1]))
      (fun e q hq hd => (hR e).2 q hq (by linarith [hr'.1])) hu
  -- away from the end points the pull is the identity
  have hfar : ∀ u p, (∀ e, 3 * r ≤ dist p (S.endPoint e)) →
      H u p = p ∧ ∀ v, fderiv ℝ (H u) p v = v := fun u p hp => by
    refine ⟨hH.off u p fun e => by linarith [hp e], fun v => ?_⟩
    have hev : H u =ᶠ[𝓝 p] fun q => q := by
      filter_upwards [Metric.ball_mem_nhds p hr0] with q hq
      refine hH.off u q fun e => ?_
      have h2 : dist p q < r := by rwa [Metric.mem_ball, dist_comm] at hq
      linarith [hp e, dist_triangle p q (S.endPoint e)]
    rw [hev.fderiv_eq, fderiv_fun_id]
    rfl
  have hface : ∀ p e, dist p (S.endPoint e) < 3 * r → p.2.2 < lo ∧ p.2.2 < δ ∨
      hi < p.2.2 ∧ T.height - δ < p.2.2 := fun p e hd => by
    have hz := abs_lt.1 (dist_lt_iff.1 hd).2.2
    rcases (S.endPoint_mem_endLines e).2.2.2 with h | h <;> rw [h] at hz
    · exact Or.inl ⟨by linarith [hz.2, hr'.2.2.1], by linarith [hz.2, hr'.2.1]⟩
    · refine Or.inr ⟨?_, ?_⟩ <;>
        linarith [hz.1, hr'.2.2.2, hr'.2.1, show S.height = T.height from rfl]
  have hcar : ∀ u ∈ Icc (0 : ℝ) 1, T.IsCarriedBy (H u) Prod.snd := fun u hu =>
    ⟨hc u hu, contDiff_snd, fun p ν v hν hv k e => by
      by_cases hp : ∃ e, dist p (S.endPoint e) < 3 * r
      · obtain ⟨e₀, hd⟩ := hp
        have hz := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
        have hy := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e
        have hν' : ν = (0, -1, 0) := by
          rcases hν with ⟨i, t, ht, e'⟩ | ⟨j, t, e'⟩
          · exact (Prod.mk.inj e').2.trans (hb.1 i t ht)
          · exact (Prod.mk.inj e').2.trans (hb.2 j t)
        simp only [hν', Prod.smul_snd, smul_eq_mul, hH.fderiv_snd_snd] at hz
        rcases mul_eq_zero.1 hz.symm with h0 | h0
        · simp [hν', h0] at hy
        · exact (hR e₀).2 (p, v) hv (by linarith [hr'.1]) h0
      · push Not at hp
        rw [(hfar u p hp).2] at e
        exact T.ne_smul_of_mem_framing hν hv k e,
      fun _ => rfl, fun _ => rfl⟩
  have hs : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let F : ℝ → FramedTangleB a c := fun s => (hcar _ (hs s)).image
  have hF : FramedTangleB.IsSmoothFamily F :=
    ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl)
      (fun i => hH.contDiff.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((T.arc_contDiff i).comp contDiff_snd)))
      (fun j => hH.contDiff.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((T.circle_contDiff j).comp contDiff_snd))),
      fun i => (T.arcFrame_contDiff i).comp contDiff_snd,
      fun j => (T.circleFrame_contDiff j).comp contDiff_snd⟩
  have h0 : IsNumberedReparam T (F 0) := by
    refine ⟨fun _ t => t, fun _ t => t, TangleB.IsReparamVia.of_forall rfl rfl
      (fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t _ => ?_⟩)
      (fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun t => ?_⟩), fun _ _ _ => rfl, fun _ _ => rfl⟩
    · show H (Real.smoothTransition 0) _ = _
      rw [Real.smoothTransition.zero, hH.zero]
      rfl
    · show H (Real.smoothTransition 0) _ = _
      rw [Real.smoothTransition.zero, hH.zero]
      rfl
  let Ψ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun j =>
    (H (Real.smoothTransition 1) j.1, fderiv ℝ (H (Real.smoothTransition 1)) j.1 j.2)
  have hjet : ∀ κ t, ((F 1).toTangleB.comp κ t, deriv ((F 1).toTangleB.comp κ) t) =
      Ψ (S.comp κ t, deriv (S.comp κ) t) := by
    rintro (i | j) t
    · exact Prod.ext rfl ((hc _ (hs 1)).deriv_image_arc i t)
    · exact Prod.ext rfl ((hc _ (hs 1)).deriv_image_circle j t)
  have hfix : ∀ j, j.1.2.2 ∈ Icc lo hi → Ψ j = j := fun j hj => by
    have hp : ∀ e, 3 * r ≤ dist j.1 (S.endPoint e) := fun e => not_lt.1 fun hd => by
      rcases hface _ e hd with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith [hj.1, hj.2]
    exact Prod.ext (hfar _ _ hp).1 ((hfar _ _ hp).2 _)
  -- the points of a level near a face stay in the order of their end points
  have hord : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, j.1.2.2 ∉ Icc lo hi → j'.1.2.2 = j.1.2.2 →
      j.1.1 < j'.1.1 → (Ψ j).1.1 < (Ψ j').1.1 := by
    intro j hj j' hj' _ hzz hlt
    have hC : ∀ k ∈ S.jets, k.1 ∈ S.carrier := fun k hk => by
      rw [S.carrier_eq_image_jets]; exact ⟨k, hk, rfl⟩
    by_cases hmove : (∃ e, dist j.1 (S.endPoint e) < 3 * r) ∨ ∃ e, dist j'.1 (S.endPoint e) < 3 * r
    swap
    · push Not at hmove
      show (H _ j.1).1 < (H _ j'.1).1
      rwa [(hfar _ _ hmove.1).1, (hfar _ _ hmove.2).1]
    have hzδ : j.1.2.2 < δ ∨ T.height - δ < j.1.2.2 := by
      rcases hmove with ⟨e, hd⟩ | ⟨e, hd⟩ <;> rcases hface _ e hd with ⟨-, h⟩ | ⟨-, h⟩ <;>
        first | exact Or.inl (hzz ▸ h) | exact Or.inr (hzz ▸ h)
    obtain ⟨e, he⟩ := hnear _ (hC j hj) hzδ
    obtain ⟨e', he'⟩ := hnear _ (hC j' hj') (hzz ▸ hzδ)
    have himg : ∀ (p : ℝ × ℝ × ℝ) e, dist p (S.endPoint e) < D →
        |(H (Real.smoothTransition 1) p).1 - (S.endPoint e).1| < D := fun p e hd => by
      by_cases hp : ∃ e₁, dist p (S.endPoint e₁) < 3 * r
      · obtain ⟨e₁, hd₁⟩ := hp
        obtain rfl : e = e₁ := by_contra fun hne => by
          linarith [hsep e e₁ hne, dist_triangle (S.endPoint e) p (S.endPoint e₁),
            dist_comm p (S.endPoint e), hr'.1]
        linarith [(dist_lt_iff.1 (hH.dist_apply_lt (hs 1) hd₁)).1, hr'.1]
      · push Not at hp
        rw [(hfar _ _ hp).1]
        exact (dist_lt_iff.1 hd).1
    have hne : e ≠ e' := by
      rintro rfl
      exact hlt.ne (congrArg Prod.fst ((hR e).1 _ (hC j hj) _ (hC j' hj')
        (by linarith) (by linarith) hzz.symm))
    have hx := abs_lt.1 (dist_lt_iff.1 he).1
    have hx' := abs_lt.1 (dist_lt_iff.1 he').1
    have hy := abs_lt.1 (himg _ _ he)
    have hy' := abs_lt.1 (himg _ _ he')
    have hcomp : 6 * D ≤ |(S.endPoint e).1 - (S.endPoint e').1| := by
      have hs' := hsep e e' hne
      obtain ⟨-, -, b3, b4⟩ := S.endPoint_mem_endLines e
      obtain ⟨-, -, b3', b4'⟩ := S.endPoint_mem_endLines e'
      rw [Prod.dist_eq, Prod.dist_eq, b3, b3', dist_self, Real.dist_eq, Real.dist_eq,
        max_eq_right (abs_nonneg ((S.endPoint e).2.2 - (S.endPoint e').2.2))] at hs'
      have hz := abs_lt.1 (dist_lt_iff.1 he).2.2
      have hz' := abs_lt.1 (dist_lt_iff.1 he').2.2
      rcases le_total |(S.endPoint e).2.2 - (S.endPoint e').2.2|
        |(S.endPoint e).1 - (S.endPoint e').1| with h | h
      · rw [max_eq_left h] at hs'
        linarith
      · rw [max_eq_right h] at hs'
        exfalso
        rcases le_total 0 ((S.endPoint e).2.2 - (S.endPoint e').2.2) with h0 | h0
        · rw [abs_of_nonneg h0] at hs'; linarith
        · rw [abs_of_nonpos h0] at hs'; linarith
    rcases le_total 0 ((S.endPoint e).1 - (S.endPoint e').1) with h | h
    · rw [abs_of_nonneg h] at hcomp; linarith
    · rw [abs_of_nonpos h] at hcomp
      show (H _ j.1).1 < (H _ j'.1).1
      linarith
  have hvert : ∀ j, (Ψ j).1.2.2 = j.1.2.2 ∧ (Ψ j).2.2.2 = j.2.2.2 := fun j =>
    ⟨hH.snd_snd _ _, hH.fderiv_snd_snd _ _ _⟩
  have hv : (F 1).toTangleB.HasVerticalEnds := by
    have h1 : (hc 1 ⟨zero_le_one, le_rfl⟩).image.HasVerticalEnds :=
      hH.hasVerticalEnds_image hend _
    intro i
    obtain ⟨ε, hε, h⟩ := h1 i
    have e : (F 1).arc i = (hc 1 ⟨zero_le_one, le_rfl⟩).image.arc i := funext fun t => by
      show H (Real.smoothTransition 1) _ = H 1 _
      rw [Real.smoothTransition.one]
    exact ⟨ε, hε, fun t ht => by rw [e]; exact h t ht⟩
  refine ⟨F 1, ⟨fun i t ht => hb.1 i t ht, fun j t => hb.2 j t⟩, hv, ?_, ?_⟩
  · intro n G H' hG hH'
    obtain ⟨G₀, hG₀⟩ := IsShifted.exists (F 0) n
    exact (IsShifted.freeEndIsotopic_of_isNumberedReparam h0 hG hG₀).trans
      (IsShifted.freeEndIsotopic_of_family hF hG₀ hH')
  · intro M W hM hW
    exact isWordIn_of_move (S := S) (S' := (F 1).toTangleB) rfl hjet hvert hfix hord hreg hM hW

end FiniteTypeFoundations
