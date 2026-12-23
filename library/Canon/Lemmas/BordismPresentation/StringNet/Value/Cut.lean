import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscOpen
import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants
import Canon.Lemmas.BordismPresentation.StringNet.Value.Legs
import Canon.Lemmas.BordismPresentation.StringNet.Value.Line

/-!
# Cuts of values

When a line through the interior of a piece meets no point of the graph on the frontier, any
values of the two sides can be turned so that the rule for cuts gives a value of the piece: the
legs on the line are the same on both sides with opposite directions, and each list is
counterclockwise.

## Main definitions and results

* `BordismPresentation.StringNets.IsCutLegs`: the conditions on the legs in the rule for cuts.
* `BordismPresentation.StringNets.exists_cutLegs`: legs of the two sides can be so arranged.
* `BordismPresentation.StringNets.exists_cut`: values of the two sides give one of the piece.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The conditions on the legs in the rule for cuts. -/
structure IsCutLegs (Q : Set ℂ) (n : ℂ) (b : ℝ) (U X W : List (Leg C)) : Prop where
  ne_zero : n ≠ 0
  interior_line : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b
  off_line : ∀ x ∈ U ++ W, (conj n * x.point).re ≠ b
  ascending : X.Pairwise fun x y => (conj n * x.point).im < (conj n * y.point).im
  order : ∃ m ∈ interior Q, ∃ s ∈ frontier Q, ∃ t ∈ frontier Q, (conj n * s).re = b ∧
    (conj n * t).re = b ∧ (conj n * t).im < (conj n * s).im ∧
    ((U.map Leg.point ++ t :: W.map Leg.point).map
      fun z => Complex.arg (-((z - m) / (s - m)))).Pairwise (· < ·)

/-- A list can be arranged by a function without equal values. -/
theorem exists_perm_pairwise_lt {α : Type*} (f : α → ℝ) :
    ∀ l : List α, (l.map f).Nodup →
      ∃ l' : List α, l'.Perm l ∧ l'.Pairwise fun a b => f a < f b
  | [], _ => ⟨[], List.Perm.refl _, .nil⟩
  | a :: l, hl => by
    rw [List.map_cons, List.nodup_cons] at hl
    obtain ⟨t, hp, ht⟩ := exists_perm_pairwise_lt f l hl.2
    refine ⟨t.filter (fun x => decide (f x < f a)) ++
      a :: t.filter (fun x => !decide (f x < f a)), ?_, List.pairwise_append.2 ⟨ht.filter _,
        List.pairwise_cons.2 ⟨fun x hx => ?_, ht.filter _⟩, fun x hx y hy => ?_⟩⟩
    · exact List.perm_middle.trans (((List.filter_append_perm _ t).trans hp).cons a)
    · obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hx2
      exact hx2.lt_of_ne fun e => hl.1 (e ▸ List.mem_map_of_mem (hp.mem_iff.1 hx1))
    · obtain ⟨-, hx2⟩ := List.mem_filter.1 hx
      simp only [decide_eq_true_iff] at hx2
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx2
      · obtain ⟨-, hy2⟩ := List.mem_filter.1 hy
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hy2
        exact hx2.trans_le hy2

/-- A list of legs up to rotation. -/
theorem HasLegs.of_isRotated {S : Type s} {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ}
    {L L' : List (Leg C)} (H : HasLegs G h Q L) (hr : L ~r L') : HasLegs G h Q L' :=
  ⟨fun x hx => H.mem_frontier x (hr.mem_iff.2 hx), fun x hx => H.isLegAt x (hr.mem_iff.2 hx),
    (hr.perm.map Leg.point).nodup_iff.1 H.nodup, fun z hz => (H.isCcw z hz).isRotated hr,
    fun z hz hzs => (H.exists_leg z hz hzs).imp fun _ hx => ⟨hr.mem_iff.1 hx.1, hx.2⟩,
    H.vertex_ne⟩

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ} {n : ℂ} {b : ℝ}

omit [T2Space S] in
/-- At an interior point of the line the two sides see one edge in opposite directions. -/
theorem IsLegAt.eq_flipLeg (G : ColouredGraph C σ U') [PivotalCategoryB C]
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {x y : Leg C}
    (hx : IsLegAt G.toGraphData h (Q ∩ lowerSide n b) x)
    (hy : IsLegAt G.toGraphData h (Q ∩ upperSide n b) y) (hxy : y.point = x.point)
    (hxi : x.point ∈ interior Q) : y = flipLeg x := by
  obtain ⟨e, τ, hτ, he, hc, hev⟩ := hx
  obtain ⟨e', τ', hτ', he', hc', hev'⟩ := hy
  obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ (Ioo_subset_Icc_self hτ')
    (he.trans ((congrArg h hxy.symm).trans he'.symm))
  have hnhds : h '' interior Q ∈ 𝓝 (h x.point) :=
    (isOpen_image_disc hd isOpen_interior hQ.interior_subset_openUnitSquare).mem_nhds
      (mem_image_of_mem h hxi)
  have hin : ∀ᶠ t in 𝓝[≠] τ', G.edge e' t ∈ h '' (Q ∩ lowerSide n b) ∨
      G.edge e' t ∈ h '' (Q ∩ upperSide n b) := by
    have hcont : ContinuousAt (G.edge e') τ' :=
      (continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e').1).continuousAt
        (Icc_mem_nhds hτ.1 hτ.2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcont.preimage_mem_nhds (he ▸ hnhds))]
      with t ⟨w, hw, hwe⟩
    rcases le_total (conj n * w).re b with hle | hle
    · exact .inl ⟨w, ⟨interior_subset hw, hle⟩, hwe⟩
    · exact .inr ⟨w, ⟨interior_subset hw, hle⟩, hwe⟩
  have hsign : x.colour.2 ≠ y.colour.2 := by
    intro heq
    cases hb : x.colour.2
    · obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, ht⟩ := ((((hev.and hev').and hin).filter_mono
        (nhdsLT_le_nhdsNE τ')).and eventually_mem_nhdsWithin).exists
      rw [← heq, hb] at h2
      rw [hb] at h1
      simp only [mem_Iio.1 ht, Bool.false_eq_true, not_true, iff_false] at h1 h2
      exact h3.elim h1 h2
    · obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, ht⟩ := ((((hev.and hev').and hin).filter_mono
        (nhdsGT_le_nhdsNE τ')).and eventually_mem_nhdsWithin).exists
      rw [← heq, hb] at h2
      rw [hb] at h1
      simp only [(mem_Ioi.1 ht).not_gt, iff_true] at h1 h2
      exact h3.elim h1.1 h2.1
  obtain ⟨px, cx, bx⟩ := x
  obtain ⟨py, cy, by'⟩ := y
  simp only at hxy hsign hc hc'
  subst hxy hc hc'
  revert hsign
  cases bx <;> cases by' <;> simp [flipLeg, opposite]

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The frontier points of one side off the line, arranged after a mark. -/
theorem exists_sideLegs {m s t : ℂ} (hQ : IsPiece Q) (H : IsMarkedLine Q n b m s t)
    {G : GraphData C S} {T : Set ℂ} {L : List (Leg C)} (HL : HasLegs G h (Q ∩ T) L)
    (hside : ∀ x ∈ L, (conj n * x.point).re ≠ b → x.point ∈ frontier Q) :
    ∃ l : List (Leg C), l.Perm (L.filter fun x => !decide ((conj n * x.point).re = b)) ∧
      l.Pairwise fun x y => Complex.arg (-((x.point - m) / (s - m))) <
        Complex.arg (-((y.point - m) / (s - m))) := by
  refine exists_perm_pairwise_lt _ _ (List.Nodup.map_on (fun x hx y hy e => ?_)
    (HL.nodup.of_map.filter _))
  obtain ⟨hx, hxb⟩ := List.mem_filter.1 hx
  obtain ⟨hy, hyb⟩ := List.mem_filter.1 hy
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hxb hyb
  by_contra hne
  have hp : x.point ≠ y.point := fun e' => hne (List.inj_on_of_nodup_map HL.nodup hx hy e')
  have hsx : ¬ SameRay ℝ (s - m) (x.point - m) :=
    not_sameRay hQ.convex H.mem_interior H.upper_mem (hside x hx hxb) fun e' =>
      hxb (e' ▸ H.upper_line)
  have hsy : ¬ SameRay ℝ (s - m) (y.point - m) :=
    not_sameRay hQ.convex H.mem_interior H.upper_mem (hside y hy hyb) fun e' =>
      hyb (e' ▸ H.upper_line)
  rcases CcwVec.total hsx (not_sameRay hQ.convex H.mem_interior (hside x hx hxb)
    (hside y hy hyb) hp) hsy with h1 | h1
  · exact ((key_lt_iff hsx hsy).2 h1).ne e
  · exact ((key_lt_iff hsy hsx).2 h1).ne' e

/-- **The legs of the two sides of a cut can be arranged for the rule.** -/
theorem exists_cutLegs [PivotalCategoryB C] (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hn : n ≠ 0)
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b) {L₁ L₂ : List (Leg C)}
    (H₁ : HasLegs G.toGraphData h (Q ∩ lowerSide n b) L₁)
    (H₂ : HasLegs G.toGraphData h (Q ∩ upperSide n b) L₂)
    (hfr : ∀ z ∈ frontier Q, h z ∈ G.support → (conj n * z).re ≠ b) :
    ∃ V X W : List (Leg C), IsCutLegs Q n b V X W ∧ L₁ ~r V ++ X ∧
      L₂ ~r revFlip flipLeg X ++ W ∧ HasLegs G.toGraphData h Q (V ++ W) := by
  classical
  obtain ⟨m, s, t, H⟩ := exists_markedLine hQ hn hl
  set key : ℂ → ℝ := fun z => Complex.arg (-((z - m) / (s - m))) with hkey
  have hs₁ : ∀ x ∈ L₁, (conj n * x.point).re ≠ b →
      x.point ∈ frontier Q ∧ (conj n * x.point).re < b := fun x hx hne =>
    have := (mem_frontier_of_frontier_inter_lowerSide hn (H₁.mem_frontier x hx)).resolve_right hne
    ⟨this.1, this.2.lt_of_ne hne⟩
  have hs₂ : ∀ x ∈ L₂, (conj n * x.point).re ≠ b →
      x.point ∈ frontier Q ∧ b < (conj n * x.point).re := fun x hx hne =>
    have := (mem_frontier_of_frontier_inter_upperSide hn (H₂.mem_frontier x hx)).resolve_right hne
    ⟨this.1, this.2.lt_of_ne hne.symm⟩
  -- legs on the line are interior points of the piece
  have hon : ∀ {T : Set ℂ} {L : List (Leg C)}, IsClosed T →
      HasLegs G.toGraphData h (Q ∩ T) L → ∀ x ∈ L, (conj n * x.point).re = b →
        x.point ∈ interior Q := by
    intro T L hT HL x hx hxb
    have hxQ : x.point ∈ Q ∩ T := (hQ.isClosed.inter hT).frontier_subset (HL.mem_frontier x hx)
    by_contra hni
    exact hfr _ ⟨subset_closure hxQ.1, hni⟩ (mem_support_of_isLegAt (HL.isLegAt x hx)) hxb
  have hon₁ := fun x hx h => hon (isClosed_lowerSide n b) H₁ x hx h
  have hcl : IsClosed (upperSide n b) := upperSide_eq_lowerSide n b ▸ isClosed_lowerSide _ _
  have hon₂ := fun x hx h => hon hcl H₂ x hx h
  -- on the line the two sides have the same legs, reversed
  have hflip : ∀ x, x ∈ L₂ ∧ (conj n * x.point).re = b ↔
      ∃ y ∈ L₁, (conj n * y.point).re = b ∧ flipLeg y = x := by
    intro x
    constructor
    · rintro ⟨hx, hxb⟩
      obtain ⟨y, hy, hyx⟩ := H₁.exists_leg x.point
        (mem_frontier_inter_lowerSide hn (interior_subset (hon₂ x hx hxb)) hxb)
        (mem_support_of_isLegAt (H₂.isLegAt x hx))
      exact ⟨y, hy, hyx ▸ hxb, (IsLegAt.eq_flipLeg G hd hQ (H₁.isLegAt y hy) (H₂.isLegAt x hx)
        hyx.symm (hyx ▸ hon₂ x hx hxb)).symm⟩
    · rintro ⟨y, hy, hyb, rfl⟩
      obtain ⟨x, hx, hxy⟩ := H₂.exists_leg y.point
        (mem_frontier_inter_upperSide hn (interior_subset (hon₁ y hy hyb)) hyb)
        (mem_support_of_isLegAt (H₁.isLegAt y hy))
      rw [← IsLegAt.eq_flipLeg G hd hQ (H₁.isLegAt y hy) (H₂.isLegAt x hx) hxy (hon₁ y hy hyb)]
      exact ⟨hx, hxy ▸ hyb⟩
  obtain ⟨V, hV, hVs⟩ := exists_sideLegs hQ H H₁ fun x hx h => (hs₁ x hx h).1
  obtain ⟨W, hW, hWs⟩ := exists_sideLegs hQ H H₂ fun x hx h => (hs₂ x hx h).1
  obtain ⟨X, hX, hXo⟩ := exists_perm_pairwise_lt (fun x : Leg C => (conj n * x.point).im)
    (L₁.filter fun x : Leg C => decide ((conj n * x.point).re = b))
        (List.Nodup.map_on (fun x hx y hy e => by
      obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
      obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
      simp only [decide_eq_true_iff] at hx2 hy2
      refine List.inj_on_of_nodup_map H₁.nodup hx1 hy1
        (mul_left_cancel₀ (show conj n ≠ 0 by simpa using hn) (Complex.ext (hx2.trans hy2.symm) e)))
      (H₁.nodup.of_map.filter _))
  have hVm : ∀ x, x ∈ V ↔ x ∈ L₁ ∧ (conj n * x.point).re ≠ b := by simp [hV.mem_iff]
  have hWm : ∀ x, x ∈ W ↔ x ∈ L₂ ∧ (conj n * x.point).re ≠ b := by simp [hW.mem_iff]
  have hXm : ∀ x, x ∈ X ↔ x ∈ L₁ ∧ (conj n * x.point).re = b := by simp [hX.mem_iff]
  -- the points of the line lie between its ends
  have hbetween : ∀ x ∈ X, (conj n * x.point).re = b ∧ (conj n * t).im < (conj n * x.point).im ∧
      (conj n * x.point).im < (conj n * s).im := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := (hXm x).1 hx
    have hxi := hon₁ x hx1 hx2
    have hline : ∀ {z : ℂ}, z ∈ frontier Q → (conj n * z).re = b → ∀ w ∈ interior Q,
        (conj n * w).re = b → ∀ q : ℂ, (conj n * q).re = b → q ∈ closure Q →
          ((conj n * z).im - (conj n * w).im) * ((conj n * q).im - (conj n * z).im) ≤ 0 := by
      intro z hz hzb w hw hwb q hqb hq
      by_contra hpos
      rw [not_le] at hpos
      set a := (conj n * z).im - (conj n * w).im
      set c := (conj n * q).im - (conj n * z).im
      -- then the frontier point would be interior
      have hac : a + c ≠ 0 := fun e => by
        rw [show c = -a by linarith] at hpos
        nlinarith [mul_self_nonneg a]
      have hzeq : conj n * z =
          conj n * (((c / (a + c) : ℝ) : ℂ) * w + ((a / (a + c) : ℝ) : ℂ) * q) := by
        rw [mul_add, mul_left_comm (conj n), mul_left_comm (conj n)]
        apply Complex.ext
        · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hzb, hwb, hqb]
          field_simp
          ring
        · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
          field_simp
          simp only [a, c]
          ring
      have hz' := mul_left_cancel₀ (show conj n ≠ 0 by simpa using hn) hzeq
      refine hz.2 (hz' ▸ hQ.convex.openSegment_interior_closure_subset_interior hw hq
        ⟨c / (a + c), a / (a + c), ?_, ?_, by field_simp; ring, by
          simp [Complex.real_smul]⟩)
      · rcases mul_pos_iff.1 hpos with ⟨ha, hc⟩ | ⟨ha, hc⟩
        · positivity
        · exact div_pos_of_neg_of_neg hc (by linarith)
      · rcases mul_pos_iff.1 hpos with ⟨ha, hc⟩ | ⟨ha, hc⟩
        · positivity
        · exact div_pos_of_neg_of_neg ha (by linarith)
    refine ⟨hx2, ?_, ?_⟩
    · have h1 := hline H.lower_mem H.lower_line m H.mem_interior H.mem_line x.point hx2
        (subset_closure (interior_subset hxi))
      refine lt_of_le_of_ne ?_ fun e => ?_
      · by_contra hlt
        nlinarith [H.lower_lt]
      · exact H.lower_mem.2 ((mul_left_cancel₀ (show conj n ≠ 0 by simpa using hn)
          (Complex.ext (H.lower_line.trans hx2.symm) e) : t = x.point) ▸ hxi)
    · have h1 := hline H.upper_mem H.upper_line m H.mem_interior H.mem_line x.point hx2
        (subset_closure (interior_subset hxi))
      refine lt_of_le_of_ne ?_ fun e => ?_
      · by_contra hlt
        nlinarith [H.lt_upper]
      · exact H.upper_mem.2 ((mul_left_cancel₀ (show conj n ≠ 0 by simpa using hn)
          (Complex.ext (hx2.trans H.upper_line.symm) e) : x.point = s) ▸ hxi)
  have hVfr : ∀ x ∈ V, x.point ∈ frontier Q ∧ (conj n * x.point).re < b := fun x hx =>
    hs₁ x ((hVm x).1 hx).1 ((hVm x).1 hx).2
  have hWfr : ∀ x ∈ W, x.point ∈ frontier Q ∧ b < (conj n * x.point).re := fun x hx =>
    hs₂ x ((hWm x).1 hx).1 ((hWm x).1 hx).2
  have hsne : ∀ {z : ℂ}, (conj n * z).re ≠ b → s ≠ z := fun h e => h (e ▸ H.upper_line)
  have hnsr : ∀ {z : ℂ}, z ∈ frontier Q → s ≠ z → ¬ SameRay ℝ (s - m) (z - m) :=
    fun hz hne => not_sameRay hQ.convex H.mem_interior H.upper_mem hz hne
  have hVccw : (V.map Leg.point).Pairwise (Ccw m s) := List.pairwise_map.2
    (hVs.imp_of_mem fun {x y} hx hy h => (key_lt_iff (hnsr (hVfr x hx).1 (hsne (hVfr x hx).2.ne))
      (hnsr (hVfr y hy).1 (hsne (hVfr y hy).2.ne))).1 h)
  have hWccw : (W.map Leg.point).Pairwise (Ccw m s) := List.pairwise_map.2
    (hWs.imp_of_mem fun {x y} hx hy h => (key_lt_iff (hnsr (hWfr x hx).1 (hsne (hWfr x hx).2.ne'))
      (hnsr (hWfr y hy).1 (hsne (hWfr y hy).2.ne'))).1 h)
  have hwt : ∀ w ∈ W, Ccw m s t w.point := fun w hw =>
    ((H.neg.ccw_lower (by simpa [-Complex.mul_re] using (hWfr w hw).2) :
      Ccw m t w.point s)).rotate.rotate
  have hVn : (V.map Leg.point).Nodup :=
    (hV.map _).nodup_iff.2 (H₁.nodup.sublist (List.filter_sublist.map _))
  have hWn : (W.map Leg.point).Nodup :=
    (hW.map _).nodup_iff.2 (H₂.nodup.sublist (List.filter_sublist.map _))
  -- a point on either strict side
  obtain ⟨m₁, hm₁, hm₁b, m₂, hm₂, hm₂b⟩ : ∃ m₁ ∈ interior Q, (conj n * m₁).re < b ∧
      ∃ m₂ ∈ interior Q, b < (conj n * m₂).re := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds H.mem_interior)
    have hnn : 0 < ‖n‖ := norm_pos_iff.2 hn
    set r : ℝ := ε / 2 / ‖n‖ with hr
    have hmem : ∀ σ : ℝ, |σ| = r → m + (σ : ℂ) * n ∈ interior Q := fun σ hσ => hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, hσ, hr, div_mul_cancel₀ _ hnn.ne']
      exact half_lt_self hε)
    have hre : ∀ σ : ℝ, (conj n * (m + (σ : ℂ) * n)).re = b + σ * Complex.normSq n := fun σ => by
      rw [mul_add, Complex.add_re, H.mem_line]
      simp [Complex.mul_re, Complex.normSq_apply]
      ring
    have hrp : 0 < r * Complex.normSq n := mul_pos (by positivity) (Complex.normSq_pos.2 hn)
    exact ⟨_, hmem (-r) (by rw [abs_neg, abs_of_pos (by positivity)]), by rw [hre]; linarith,
      _, hmem r (abs_of_pos (by positivity)), by rw [hre]; linarith⟩
  have hi₁ : m₁ ∈ interior (Q ∩ lowerSide n b) := by
    rw [interior_inter, interior_lowerSide hn]
    exact ⟨hm₁, hm₁b⟩
  have hi₂ : m₂ ∈ interior (Q ∩ upperSide n b) := by
    rw [interior_inter, interior_upperSide hn]
    exact ⟨hm₂, hm₂b⟩
  have hXp : ∀ z ∈ X.map Leg.point, (conj n * z).re = b ∧ (conj n * t).im < (conj n * z).im ∧
      (conj n * z).im < (conj n * s).im := by
    simpa [List.forall_mem_map] using hbetween
  have hc₁ : IsCcwList m₁ Leg.point (V ++ X) := (List.triplewise_map (f := Leg.point)).1 (by
    rw [List.map_append]
    exact isCcwList_side hQ H hm₁ hm₁b (List.forall_mem_map.2 hVfr) hVn hVccw hXp
      (List.pairwise_map.2 hXo))
  have hc₂ : IsCcwList m₂ Leg.point (revFlip flipLeg X ++ W) := by
    refine IsCcwList.append_comm ((List.triplewise_map (f := Leg.point)).1 ?_)
    rw [List.map_append, show (revFlip flipLeg X).map Leg.point = (X.map Leg.point).reverse by
      simp [revFlip, Function.comp_def, List.map_reverse]]
    have neg : ∀ z : ℂ, conj (-n) * z = -(conj n * z) := fun z => by simp
    refine isCcwList_side hQ H.neg hm₂ ?_ (List.forall_mem_map.2 fun w hw => ⟨(hWfr w hw).1, ?_⟩)
      hWn ?_ (fun z hz => ?_) ?_
    · rw [neg, Complex.neg_re]
      exact neg_lt_neg hm₂b
    · rw [neg, Complex.neg_re]
      exact neg_lt_neg (hWfr w hw).2
    · exact hWccw.imp_of_mem fun {x y} hx hy h => by
        obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
        exact (hwt x hx').trans' h
    · obtain ⟨h1, h2, h3⟩ := hXp z (List.mem_reverse.1 hz)
      simp only [neg, Complex.neg_re, Complex.neg_im]
      exact ⟨by rw [h1], neg_lt_neg h3, neg_lt_neg h2⟩
    · rw [List.pairwise_reverse]
      refine List.pairwise_map.2 (hXo.imp fun {x y} h => ?_)
      simp only [neg, Complex.neg_im]
      exact neg_lt_neg h
  -- hence they are rotations of the given lists
  have r₁ : L₁ ~r V ++ X := (H₁.isCcw _ hi₁).isRotated_of_mem_iff hc₁ H₁.nodup.of_map
    (by
      refine List.nodup_append.2 ⟨hVn.of_map, hX.nodup_iff.2 (H₁.nodup.of_map.filter _),
        fun x hx y hy e => ?_⟩
      exact ((hVm x).1 hx).2 (e ▸ ((hXm y).1 hy).2))
    fun x => by
      rw [List.mem_append, hVm, hXm]
      tauto
  have r₂ : L₂ ~r revFlip flipLeg X ++ W := by
    refine (H₂.isCcw _ hi₂).isRotated_of_mem_iff hc₂ H₂.nodup.of_map ?_ fun x => ?_
    · refine List.nodup_append.2 ⟨?_, hWn.of_map, fun x hx y hy e => ?_⟩
      · refine List.nodup_reverse.2
          ((hX.nodup_iff.2 (H₁.nodup.of_map.filter _)).map fun a c e => ?_)
        obtain ⟨pa, ca, ba⟩ := a
        obtain ⟨pc, cc, bc⟩ := c
        simpa [flipLeg, opposite] using e
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
        exact ((hWm y).1 hy).2 (e ▸ ((hXm z).1 hz).2)
    · rw [List.mem_append, hWm, revFlip, List.mem_reverse, List.mem_map]
      constructor
      · intro hx
        by_cases hxb : (conj n * x.point).re = b
        · obtain ⟨y, hy, hyb, e⟩ := (hflip x).1 ⟨hx, hxb⟩
          exact .inl ⟨y, (hXm y).2 ⟨hy, hyb⟩, e⟩
        · exact .inr ⟨hx, hxb⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨hx, -⟩)
        · exact ((hflip _).2 ⟨y, ((hXm y).1 hy).1, ((hXm y).1 hy).2, rfl⟩).1
        · exact hx
  have hts : (conj n * t).im < (conj n * s).im := H.lower_lt.trans H.lt_upper
  have hex : ∃ m ∈ interior Q, ∃ s ∈ frontier Q, ∃ t ∈ frontier Q, (conj n * s).re = b ∧
      (conj n * t).re = b ∧ (conj n * t).im < (conj n * s).im ∧
      ((V.map Leg.point ++ t :: W.map Leg.point).map
        fun z => Complex.arg (-((z - m) / (s - m)))).Pairwise (· < ·) := by
    refine ⟨m, H.mem_interior, s, H.upper_mem, t, H.lower_mem, H.upper_line, H.lower_line, hts,
      List.pairwise_map.2 (List.pairwise_append.2 ⟨List.pairwise_map.2 hVs,
        List.pairwise_cons.2 ⟨?_, List.pairwise_map.2 hWs⟩, ?_⟩)⟩
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      exact (key_lt_iff (hnsr H.lower_mem H.ne)
        (hnsr (hWfr w hw).1 (hsne (hWfr w hw).2.ne'))).2 (hwt w hw)
    · intro z hz y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
      have h1 := H.ccw_lower (hVfr v hv).2
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (key_lt_iff (hnsr (hVfr v hv).1 (hsne (hVfr v hv).2.ne))
          (hnsr H.lower_mem H.ne)).2 h1
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
        exact (key_lt_iff (hnsr (hVfr v hv).1 (hsne (hVfr v hv).2.ne))
          (hnsr (hWfr w hw).1 (hsne (hWfr w hw).2.ne'))).2 (h1.trans (hwt w hw))
  have hXi : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b := fun x hx =>
    ⟨hon₁ x ((hXm x).1 hx).1 ((hXm x).1 hx).2, ((hXm x).1 hx).2⟩
  have hoff : ∀ x ∈ V ++ W, (conj n * x.point).re ≠ b := fun x hx =>
    (List.mem_append.1 hx).elim (fun h => ((hVm x).1 h).2) fun h => ((hWm x).1 h).2
  exact ⟨V, X, W, ⟨hn, hXi, hoff, hXo, hex⟩, r₁, r₂,
    hasLegs_of_cut G hd hQ rfl rfl hn hXi hoff hex (H₁.of_isRotated r₁) (H₂.of_isRotated r₂)⟩

variable [PivotalCategoryB C]

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The rule for a cut with legs so arranged. -/
theorem IsCutLegs.hasValue_glue {G : GraphData C S} {V X W : List (Leg C)}
    (hc : IsCutLegs Q n b V X W) {a₁ : legCalculus.Val (V ++ X)}
    {a₂ : legCalculus.Val (revFlip flipLeg X ++ W)}
    (h₁ : HasValue G h (Q ∩ lowerSide n b) (V ++ X) a₁)
    (h₂ : HasValue G h (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂) :
    HasValue G h Q (V ++ W) (legCalculus.glue V X W a₁ a₂) :=
  StringNets.hasValue_glue hc.ne_zero hc.interior_line hc.off_line hc.ascending hc.order h₁ h₂

/-- **The values of the two sides of a line give a value of the piece.** -/
theorem exists_cut (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hn : n ≠ 0) (hl : ∃ m ∈ interior Q, (conj n * m).re = b)
    (hfr : ∀ z ∈ frontier Q, h z ∈ G.support → (conj n * z).re ≠ b)
    {x₁ x₂ : Σ L : List (Leg C), legCalculus.Val L}
    (h₁ : HasValue G.toGraphData h (Q ∩ lowerSide n b) x₁.1 x₁.2)
    (h₂ : HasValue G.toGraphData h (Q ∩ upperSide n b) x₂.1 x₂.2) :
    ∃ (V X W : List (Leg C)) (a₁ : legCalculus.Val (V ++ X))
      (a₂ : legCalculus.Val (revFlip flipLeg X ++ W)), IsCutLegs Q n b V X W ∧
      Turned x₁ ⟨_, a₁⟩ ∧ Turned x₂ ⟨_, a₂⟩ ∧
      HasValue G.toGraphData h Q (V ++ W) (legCalculus.glue V X W a₁ a₂) := by
  obtain ⟨V, X, W, hc, r₁, r₂, -⟩ := exists_cutLegs G hd hQ hn hl
    (hasLegs_of_hasValue G hd h₁ (hQ.inter_lowerSide n b))
    (hasLegs_of_hasValue G hd h₂ (hQ.inter_upperSide n b)) hfr
  obtain ⟨a₁, t₁⟩ := exists_turned r₁ x₁.2
  obtain ⟨a₂, t₂⟩ := exists_turned r₂ x₂.2
  exact ⟨V, X, W, a₁, a₂, hc, t₁, t₂, hc.hasValue_glue (t₁.hasValue h₁) (t₂.hasValue h₂)⟩

end BordismPresentation.StringNets
