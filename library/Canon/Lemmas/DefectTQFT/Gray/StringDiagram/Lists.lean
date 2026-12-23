/-
Every string diagram is drawn by moving lists.
-/
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Segments
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Sweep

/-!
# The moving lists of a string diagram

* `StringDiagram.IsStringDiagram.exists_isSweep`: the lists of the vertical segments of a string
  diagram satisfy the conditions of `StringDiagram.IsSweep`.
-/

open CategoryTheory Set Filter Topology
open scoped unitInterval ContDiff

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- A segment that crosses lines is given by their list. -/
theorem Crosses.exists_list {ψ : I → StratumLabel G} {s : I} :
    ∀ {w : List (D.D2 × ℤˣ)} {c : D.D3} {r : I}, Crosses ψ c w r s →
      ∃ B : List (ℝ × StratumLabel G), (B.Pairwise fun p q => p.1 < q.1) ∧
        B.map Prod.snd = w.map .line ∧ (∀ q ∈ B, (r : ℝ) < q.1 ∧ q.1 < s) ∧
        ∀ x ∈ Ioo r s, ψ x = paint c B x
  | [], _, _, h => ⟨[], .nil, rfl, by simp, h⟩
  | z :: w, c, r, ⟨t, ht, h1, h2, h⟩ => by
    obtain ⟨B, hs, hB, hr, hp⟩ := exists_list h
    refine ⟨(↑t, .line z) :: B, List.pairwise_cons.2 ⟨fun p hp => (hr p hp).1, hs⟩,
      congrArg _ hB, fun q hq => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      exacts [ht, ⟨lt_trans (Subtype.coe_lt_coe.2 ht.1) (hr q hq).1, (hr q hq).2⟩]
    · rcases lt_trichotomy x t with hxt | rfl | hxt
      · rw [h1 x ⟨hx.1, hxt⟩]
        exact (if_pos (Subtype.coe_lt_coe.2 hxt)).symm
      · simp [h2, paint]
      · have : (t : ℝ) < x := hxt
        rw [hp x ⟨hxt, hx.2⟩]
        simp only [paint, if_neg this.not_gt, if_neg this.ne']

namespace IsStringDiagram

variable {f g : SurfaceWord D a b} {φ : (Fin 2 → I) → StratumLabel G} (h : IsStringDiagram f g φ)
include h

/-- Where a segment stays in one region, the segments near it do as well. -/
theorem eventually_strip {y r s : I} {c : D.D3} (hc : ∀ x ∈ Icc r s, φ ![x, y] = .region c) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ Icc r s, φ ![x, z] = .region c :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
    (tendsto_point x y).eventually (h.eventually_region (hc x hx))

/-- On one side of a vertical segment the nearby segments have the lines that its strata prescribe
on this side. -/
theorem eventually_near {y : I} {F : Filter I} (hF : F ≤ 𝓝 y)
    {w : StratumLabel G → List (D.D2 × ℤˣ)}
    (hw : ∀ k, Joins (G := G) k.start ((w k).map .line) k.finish)
    (hrel : ∀ x, ∀ᶠ r in 𝓝[<] x, ∀ᶠ s in 𝓝[>] x, ∀ᶠ z in F,
      Crosses (fun t => φ ![t, z]) (φ ![x, y]).start (w (φ ![x, y])) r s) {ε : ℝ} (hε : 0 < ε) :
    ∀ (l : List (ℝ × StratumLabel G)) (c : D.D3) (r : I), (l.Pairwise fun p q => p.1 < q.1) →
      Joins c (l.map Prod.snd) b → (∀ p ∈ l, (r : ℝ) < p.1 ∧ p.1 < 1) →
      (∀ x, r ≤ x → φ ![x, y] = paint c l x) →
      ∀ᶠ z in F, ∃ m : List (ℝ × StratumLabel G), Near ε w l m ∧
        (m.Pairwise fun p q => p.1 < q.1) ∧ (∀ q ∈ m, (r : ℝ) < q.1 ∧ q.1 < 1) ∧
        ∀ x, r ≤ x → φ ![x, z] = paint c m x
  | [], c, r, _, _, _, h0 => by
    filter_upwards [hF (h.eventually_strip (r := r) (s := 1) fun x hx => h0 x hx.1)] with z hz
    exact ⟨[], .nil, .nil, by simp, fun x hx => hz x ⟨hx, x.2.2⟩⟩
  | p :: l, c, r, hs, hj, hr, h0 => by
    rw [List.pairwise_cons] at hs
    have hp := hr p List.mem_cons_self
    obtain ⟨x, hx⟩ : ∃ x : I, (x : ℝ) = p.1 := ⟨⟨p.1, r.2.1.trans hp.1.le, hp.2.le⟩, rfl⟩
    have hrx : r < x := Subtype.coe_lt_coe.1 (hx ▸ hp.1)
    have hpx : φ ![x, y] = p.2 := by
      rw [h0 x hrx.le, hx]
      simp [paint]
    obtain ⟨η, hη, hl⟩ := exists_gap hs.1
    have hnear : ∀ᶠ t : I in 𝓝 x, |(t : ℝ) - x| < min ε η :=
      (continuous_subtype_val.tendsto x).eventually (eventually_abs_sub_lt _ (lt_min hε hη))
    have := nhdsLT_neBot_of_exists_lt ⟨r, hrx⟩
    have := nhdsGT_neBot_of_exists_gt (a := x) ⟨1, Subtype.coe_lt_coe.1 (hx ▸ hp.2)⟩
    have e1 : ∀ᶠ t in 𝓝[<] x, t ∈ Ioo r x := Ioo_mem_nhdsLT hrx
    have e2 : ∀ᶠ t in 𝓝[>] x, t ∈ Ioi x := self_mem_nhdsWithin
    obtain ⟨r', hr', hrr', hr'ε⟩ :=
      ((hrel x).and (e1.and (hnear.filter_mono nhdsWithin_le_nhds))).exists
    obtain ⟨s', hs', hxs', hs'ε⟩ := (hr'.and (e2.and (hnear.filter_mono nhdsWithin_le_nhds))).exists
    rw [abs_lt] at hr'ε hs'ε
    have hxs : p.1 < s' := hx ▸ Subtype.coe_lt_coe.2 hxs'
    have hrx' : (r' : ℝ) < p.1 := hx ▸ Subtype.coe_lt_coe.2 hrr'.2
    have hls : ∀ q ∈ l, (s' : ℝ) < q.1 := fun q hq => by
      linarith [hl q hq, min_le_right ε η]
    have ih := eventually_near hF hw hrel hε l p.2.finish s' hs.2 hj.2
      (fun q hq => ⟨hls q hq, (hr q (List.mem_cons_of_mem p hq)).2⟩) fun t ht => by
        have hpt : p.1 < t := hxs.trans_le ht
        rw [h0 t (hrx.le.trans (hxs'.le.trans ht))]
        simp only [paint, if_neg hpt.not_gt, if_neg hpt.ne']
    have hstrip := h.eventually_strip (y := y) (r := r) (s := r') (c := c) fun t ht => by
      rw [h0 t ht.1]
      exact if_pos ((Subtype.coe_le_coe.2 ht.2).trans_lt hrx')
    filter_upwards [hs', ih, hF hstrip] with z h1 ⟨m, hm, hms, hmr, hmp⟩ h2
    rw [hpx] at h1
    obtain ⟨B, hBs, hB, hBr, hBp⟩ := h1.exists_list
    refine ⟨B ++ m, .cons hB (fun q hq => ?_) hm, ?_, fun q hq => ?_, fun t ht => ?_⟩
    · have := hBr q hq
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left ε η]
    · exact List.pairwise_append.2 ⟨hBs, hms, fun q hq q' hq' =>
        (hBr q hq).2.trans (hmr q' hq').1⟩
    · rcases List.mem_append.1 hq with hq | hq
      · exact ⟨(Subtype.coe_lt_coe.2 hrr'.1).trans (hBr q hq).1, (hBr q hq).2.trans_le s'.2.2⟩
      · exact ⟨((Subtype.coe_lt_coe.2 hrx).trans (Subtype.coe_lt_coe.2 hxs')).trans (hmr q hq).1,
          (hmr q hq).2⟩
    · have hj' : Joins c (B.map Prod.snd) p.2.finish := hB ▸ hj.1 ▸ hw p.2
      rcases le_or_gt t r' with h | h
      · have htr : (t : ℝ) ≤ r' := h
        rw [h2 t ⟨ht, h⟩, paint_of_lt fun q hq => ?_]
        rcases List.mem_append.1 hq with hq | hq
        · exact htr.trans_lt (hBr q hq).1
        · linarith [(hmr q hq).1]
      · rcases lt_or_ge t s' with h' | h'
        · rw [hBp t ⟨h, h'⟩, hj.1, paint_append_of_lt fun q hq =>
            (Subtype.coe_lt_coe.2 h').trans (hmr q hq).1]
        · rw [hmp t h', paint_append_of_gt (fun q hq =>
            (hBr q hq).2.trans_le (Subtype.coe_le_coe.2 h')) hj']

omit h in
theorem tendsto_proj_right {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    Tendsto (projIcc (0 : ℝ) 1 zero_le_one) (𝓝[>] y) (𝓝[>] projIcc 0 1 zero_le_one y) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((continuous_projIcc (h := zero_le_one (α := ℝ))).tendsto
    y).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hy.2] with t ht
  exact strictMonoOn_projIcc _ ⟨hy.1, hy.2.le⟩ ⟨hy.1.trans ht.1.le, ht.2.le⟩ ht.1

omit h in
theorem tendsto_proj_left {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    Tendsto (projIcc (0 : ℝ) 1 zero_le_one) (𝓝[<] y) (𝓝[<] projIcc 0 1 zero_le_one y) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((continuous_projIcc (h := zero_le_one (α := ℝ))).tendsto
    y).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hy.1] with t ht
  exact strictMonoOn_projIcc _ ⟨ht.1.le, ht.2.le.trans hy.2⟩ ⟨hy.1.le, hy.2⟩ ht.2

/-- **Every string diagram is drawn by moving lists.** -/
theorem exists_isSweep : ∃ P, IsSweep f g P ∧ φ = sweepDiagram a P := by
  choose L hL hφ using h.exists_isSegment
  have hφ' : ∀ x y : I, φ ![x, y] = paint a (L y) x := fun x y => by
    rw [← hφ, projIcc_val]
  have huniq : ∀ (y : I) (m : List (ℝ × StratumLabel G)), IsSegment a b m →
      (∀ x : I, φ ![x, y] = paint a m x) → m = L y := fun y m hm hy =>
    hm.eq_of_eqOn (hL y) fun x hx => by
      have := (hy ⟨x, Ioo_subset_Icc_self hx⟩).symm.trans (hφ' ⟨x, Ioo_subset_Icc_self hx⟩ y)
      exact this
  have hnear : ∀ {y : I} {F : Filter I}, F ≤ 𝓝 y → ∀ w : StratumLabel G → List (D.D2 × ℤˣ),
      (∀ k, Joins (G := G) k.start ((w k).map .line) k.finish) →
      (∀ x, ∀ᶠ r in 𝓝[<] x, ∀ᶠ s in 𝓝[>] x, ∀ᶠ z in F,
        Crosses (fun t => φ ![t, z]) (φ ![x, y]).start (w (φ ![x, y])) r s) →
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ z in F, Near ε w (L y) (L z) := by
    intro y F hF w hw hrel ε hε
    filter_upwards [h.eventually_near hF hw hrel hε (L y) a 0 (hL y).sorted (hL y).joins
      (fun p hp => ((hL y).mem p hp).1) fun x _ => hφ' x y] with z ⟨m, hm, hms, hmr, hmp⟩
    rwa [← huniq z m ⟨hms, hm.joins hw (hL y).joins, fun q hq => ⟨hmr q hq, by
      rw [hm.dim_eq_one q hq]; exact one_lt_two⟩⟩ fun x => hmp x x.2.1]
  have hend : ∀ (y : I) {v : SurfaceWord D a b}, Crosses (fun x => φ ![x, y]) a v.letters 0 1 →
      (L y).map Prod.snd = v.letters.map .line := by
    intro y v hv
    obtain ⟨B, hs, hB, hr, hp⟩ := hv.exists_list
    have hBs : IsSegment a b B := ⟨hs, hB ▸ joins_line_iff.2 v.isChain, fun q hq => ⟨hr q hq,
      (dim_eq_one_of_map hB hq).trans_lt one_lt_two⟩⟩
    rw [← hB, hBs.eq_of_eqOn (hL y) fun x hx => ?_]
    have := (hp ⟨x, Ioo_subset_Icc_self hx⟩ hx).symm.trans (hφ' ⟨x, Ioo_subset_Icc_self hx⟩ y)
    exact this
  have h1 := hend 1 h.right.2
  have h0 := hend 0 h.left.2
  have hconst1 : ∀ᶠ y in 𝓝 (1 : I), L y = L 1 := h.right.1.mono fun y hy =>
    huniq 1 (L y) (hL y) (fun x => (hy x).symm.trans (hφ' x y))
  have hconst0 : ∀ᶠ y in 𝓝 (0 : I), L y = L 0 := h.left.1.mono fun y hy =>
    huniq 0 (L y) (hL y) (fun x => (hy x).symm.trans (hφ' x y))
  obtain ⟨δ, hδ, hδ1, hδ0⟩ : ∃ δ > 0, (∀ y : ℝ, 1 - δ < y → L (projIcc 0 1 zero_le_one y) = L 1) ∧
      ∀ y < δ, L (projIcc 0 1 zero_le_one y) = L 0 := by
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 hconst1
    obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.eventually_nhds_iff.1 hconst0
    refine ⟨min δ₁ δ₀, lt_min hδ₁ hδ₀, fun y hy => h₁ ?_, fun y hy => h₀ ?_⟩ <;>
      rw [Subtype.dist_eq, Real.dist_eq, coe_projIcc, abs_lt]
    · have := min_le_left δ₁ δ₀
      have h1 : min 1 y ≤ max 0 (min 1 y) := le_max_right _ _
      have h2 : max 0 (min 1 y) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h3 : 1 - δ₁ < min 1 y := lt_min (by linarith) (by linarith)
      constructor <;> simp only [Icc.coe_one] <;> linarith
    · have := min_le_right δ₁ δ₀
      have h1 : 0 ≤ max 0 (min 1 y) := le_max_left _ _
      have h2 : max 0 (min 1 y) < δ₀ := max_lt hδ₀ ((min_le_right _ _).trans_lt (by linarith))
      constructor <;> simp only [Icc.coe_zero] <;> linarith
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have hflat : ∀ y : ℝ, y ∉ Ioo (0 : ℝ) 1 → (∀ᶠ z in 𝓝 y, L (projIcc 0 1 zero_le_one z) =
      L (projIcc 0 1 zero_le_one y)) ∧ ∃ v : List (D.D2 × ℤˣ),
      (L (projIcc 0 1 zero_le_one y)).map Prod.snd = v.map .line := by
    intro y hy
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [hδ0 y (by linarith)]
      exact ⟨(gt_mem_nhds (show y < δ by linarith)).mono hδ0, _, h0⟩
    · have : 1 ≤ y := not_lt.1 fun h => hy ⟨hy0, h⟩
      rw [hδ1 y (by linarith)]
      exact ⟨(lt_mem_nhds (show 1 - δ < y by linarith)).mono hδ1, _, h1⟩
  refine ⟨fun y => L (projIcc 0 1 zero_le_one y), ⟨fun y => hL _, fun y ε hε => ?_,
    fun y ε hε => ?_, fun {y x c} hm => ?_, fun y p hp q hq hpd hqd => ?_,
    ⟨δ, hδ, fun y hy => ?_, fun y hy => ?_⟩, ?_, ?_⟩, ?_⟩
  · by_cases hy : y ∈ Ico (0 : ℝ) 1
    · exact (tendsto_proj_right hy).eventually (hnear nhdsWithin_le_nhds _ StratumLabel.joins_source
        (fun x => (h.relations ![x, projIcc 0 1 zero_le_one y]).mono fun r hr =>
          hr.mono fun s hs => hs.1) hε)
    · obtain ⟨h2, v, hv⟩ := hflat y fun h => hy ⟨h.1.le, h.2⟩
      exact (h2.filter_mono nhdsWithin_le_nhds).mono fun z hz => by
        rw [hz]
        exact Near.refl hε (fun _ => rfl) hv
  · by_cases hy : y ∈ Ioc (0 : ℝ) 1
    · exact (tendsto_proj_left hy).eventually (hnear nhdsWithin_le_nhds _ StratumLabel.joins_target
        (fun x => (h.relations ![x, projIcc 0 1 zero_le_one y]).mono fun r hr =>
          hr.mono fun s hs => hs.2) hε)
    · obtain ⟨h2, v, hv⟩ := hflat y fun h => hy ⟨h.1, h.2.le⟩
      exact (h2.filter_mono nhdsWithin_le_nhds).mono fun z hz => by
        rw [hz]
        exact Near.refl hε (fun _ => rfl) hv
  · by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · have hx := ((hL _).mem _ hm).1
      set p : Fin 2 → I := ![projIcc 0 1 zero_le_one x, projIcc 0 1 zero_le_one y]
      have hp : φ p = .line c := (hφ _ x).trans ((hL _).mem_iff.1 hm).1
      obtain ⟨F, hF, hdep, he⟩ := h.isGraphStratification.1.exists_graph p
      simp only [hp] at hdep he
      have hF' : ContDiff ℝ ∞ fun t : ℝ => F ![0, t] 0 :=
        (contDiff_apply ℝ ℝ 0).comp (hF.comp (contDiff_pi.2 fun i => by
          fin_cases i
          exacts [contDiff_const, contDiff_id]))
      have hval : ∀ q : Fin 2 → I, F (fun l => q l) 0 = F ![0, (q 1 : ℝ)] 0 := fun q =>
        congrFun (hdep _ _ fun i hi => by
          obtain rfl : i = 1 := Fin.ext (by change 1 ≤ i.val at hi; omega)
          rfl) 0
      have e1 : ((p 1 : I) : ℝ) = y := by simp [p, projIcc_of_mem _ (Ioo_subset_Icc_self hy)]
      have e0 : ((p 0 : I) : ℝ) = x := by simp [p, projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
      have hyx : F ![0, y] 0 = x := by
        rw [← e1, ← hval, ← e0]
        exact (he.self_of_nhds.1 (congrArg _ hp) 0 one_pos).symm
      refine ⟨fun t => F ![0, t] 0, hF', hyx, ?_⟩
      have hκ : Continuous fun t : ℝ => (![projIcc 0 1 zero_le_one (F ![0, t] 0),
          projIcc 0 1 zero_le_one t] : Fin 2 → I) := by
        have := continuous_projIcc (h := zero_le_one (α := ℝ))
        have h1 := this.comp hF'.continuous
        exact continuous_pi fun i => by fin_cases i <;> assumption
      have hκy := hκ.tendsto' y p (by rw [hyx])
      filter_upwards [hκy.eventually (he.and (h.eventually_eq p)), isOpen_Ioo.mem_nhds hy,
        (hF'.continuous.tendsto' y x hyx).eventually (isOpen_Ioo.mem_nhds hx)]
        with t ⟨ht1, ht2⟩ ht htx
      rw [(hL _).mem_iff, ← hφ, ht2 ?_, hp]
      · exact ⟨rfl, one_lt_two⟩
      · rw [hp]
        refine ht1.2 fun i hi => ?_
        obtain rfl : i = 0 := Fin.ext (by change i.val < 1 at hi; omega)
        rw [hval]
        simp [projIcc_of_mem _ (Ioo_subset_Icc_self htx), projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
    · exact ⟨fun _ => x, contDiff_const, rfl, (hflat y hy).1.mono fun z hz => hz ▸ hm⟩
  · have key : ∀ r ∈ L (projIcc 0 1 zero_le_one y), ∃ x : I, (x : ℝ) = r.1 ∧
        φ ![x, projIcc 0 1 zero_le_one y] = r.2 := fun r hr =>
      ⟨⟨r.1, Ioo_subset_Icc_self ((hL _).mem r hr).1⟩, rfl, by rw [hφ', ((hL _).mem_iff.1 hr).1]⟩
    obtain ⟨x, hx, hxp⟩ := key p hp
    obtain ⟨x', hx', hxq⟩ := key q hq
    have e : ![x, projIcc 0 1 zero_le_one y] = ![x', projIcc 0 1 zero_le_one y] :=
      h.injOn ((congrArg _ hxp).trans hpd) ((congrArg _ hxq).trans hqd) rfl
    have e' : x = x' := congrFun e 0
    exact Prod.ext (hx.symm.trans (e' ▸ hx')) (hxp.symm.trans (e' ▸ hxq))
  · rw [hp1]; exact hδ1 y hy
  · rw [hp0]; exact hδ0 y hy
  · rw [hp1]; exact h1
  · rw [hp0]; exact h0
  · funext q
    have : q = ![q 0, q 1] := by
      funext i
      fin_cases i <;> rfl
    rw [this, hφ', sweepDiagram]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, projIcc_val]

end IsStringDiagram

end DefectTQFT.StringDiagram
