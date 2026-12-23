import Canon.Lemmas.BordismPresentation.StringNet.Value.Crossing
import Canon.Lemmas.BordismPresentation.StringNet.Value.Rearrange

/-!
# Values split by lines

A value is split by a line when the sides have values whose composite is the value up to rotation.
If the two sides of a cut are split by a second line, so is the composite: across the cut by the
exchange law, beside it by associativity.

## Main definitions and results

* `BordismPresentation.StringNets.SplitsAt`: the value is split by the line.
* `BordismPresentation.StringNets.splitsAt_of_cross`: a line crossing the cut.
* `BordismPresentation.StringNets.splitsAt_of_row`: a line on one side of the cut.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- A rotation of a value rotates its legs. -/
theorem Turned.isRotated {x y : Σ L : List (Leg C), legCalculus.Val L} (ht : Turned x y) :
    x.1 ~r y.1 := by
  obtain ⟨U, V, a, rfl, rfl⟩ := ht
  exact List.isRotated_append

/-- The value is split by the line. -/
def SplitsAt (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (n : ℂ) (b : ℝ)
    (x : Σ L : List (Leg C), legCalculus.Val L) : Prop :=
  ∃ (V X W : List (Leg C)) (a₁ : legCalculus.Val (V ++ X))
    (a₂ : legCalculus.Val (revFlip flipLeg X ++ W)), IsCutLegs Q n b V X W ∧
    HasValue G h (Q ∩ lowerSide n b) (V ++ X) a₁ ∧
    HasValue G h (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂ ∧
    Turned ⟨V ++ W, legCalculus.glue V X W a₁ a₂⟩ x

variable {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {n : ℂ} {b : ℝ}
  {x y : Σ L : List (Leg C), legCalculus.Val L}

theorem SplitsAt.turned (hs : SplitsAt G h Q n b x) (ht : Turned x y) : SplitsAt G h Q n b y := by
  obtain ⟨V, X, W, a₁, a₂, hc, h₁, h₂, ht'⟩ := hs
  exact ⟨V, X, W, a₁, a₂, hc, h₁, h₂, ht'.trans ht⟩

/-- A value split by a line is split by the line read in the other direction. -/
theorem SplitsAt.neg (hQ : IsPiece Q) (hl : ∃ m ∈ interior Q, (conj n * m).re = b)
    (hL : HasLegs G h Q x.1) (hs : SplitsAt G h Q n b x) : SplitsAt G h Q (-n) (-b) x := by
  obtain ⟨V, X, W, a₁, a₂, hc, h₁, h₂, ht⟩ := hs
  obtain ⟨a', b', t₁, t₂, t⟩ := turned_glue_comm a₁ a₂
  have hr := ht.isRotated
  refine ⟨W, revFlip flipLeg X, V, a', b',
    hc.neg hQ hl (fun z hz => hL.mem_frontier z (hr.mem_iff.1 hz))
      ((hr.perm.map _).nodup_iff.2 hL.nodup), ?_, ?_, t.symm.trans ht⟩
  · rw [lowerSide_neg]
    exact t₁.hasValue h₂
  · rw [upperSide_neg]
    exact t₂.hasValue h₁

/-- The frontier points of the legs of a list in pairwise cyclic order differ. -/
theorem nodup_of_pairwise_ccw {z e : ℂ} {l : List ℂ} (hl : l.Pairwise (Ccw z e)) : l.Nodup :=
  hl.imp fun {a c} h (e' : a = c) =>
    CcwVec.ne (CcwVec.rotate h) (e' ▸ SameRay.refl _)

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}

/-- The legs of a split value fall on the two sides. -/
theorem mem_iff_of_split (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {L V X W : List (Leg C)} {a₁ : legCalculus.Val (V ++ X)}
    {a₂ : legCalculus.Val (revFlip flipLeg X ++ W)} (hc : IsCutLegs Q n b V X W)
    (h₁ : HasValue G.toGraphData h (Q ∩ lowerSide n b) (V ++ X) a₁)
    (h₂ : HasValue G.toGraphData h (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂)
    (hr : V ++ W ~r L) :
    (∀ z, z ∈ V ↔ z ∈ L ∧ (conj n * z.point).re < b) ∧
      ∀ z, z ∈ W ↔ z ∈ L ∧ b < (conj n * z.point).re := by
  have H₁ := hasLegs_of_hasValue G hd h₁ (hQ.inter_lowerSide n b)
  have H₂ := hasLegs_of_hasValue G hd h₂ (hQ.inter_upperSide n b)
  have hV : ∀ z ∈ V, (conj n * z.point).re < b := fun z hz => by
    have hne := hc.off_line z (List.mem_append_left _ hz)
    exact lt_of_le_of_ne ((mem_frontier_of_frontier_inter_lowerSide hc.ne_zero
      (H₁.mem_frontier z (List.mem_append_left _ hz))).resolve_right hne).2 hne
  have hW : ∀ z ∈ W, b < (conj n * z.point).re := fun z hz => by
    have hne := hc.off_line z (List.mem_append_right _ hz)
    exact lt_of_le_of_ne ((mem_frontier_of_frontier_inter_upperSide hc.ne_zero
      (H₂.mem_frontier z (List.mem_append_right _ hz))).resolve_right hne).2 hne.symm
  refine ⟨fun z => ⟨fun hz => ⟨hr.mem_iff.1 (List.mem_append_left _ hz), hV z hz⟩, fun hz => ?_⟩,
    fun z => ⟨fun hz => ⟨hr.mem_iff.1 (List.mem_append_right _ hz), hW z hz⟩, fun hz => ?_⟩⟩
  · exact (List.mem_append.1 (hr.mem_iff.2 hz.1)).resolve_right fun h => (hW z h).not_gt hz.2
  · exact (List.mem_append.1 (hr.mem_iff.2 hz.1)).resolve_left fun h => (hV z h).not_gt hz.2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- An arrangement of the legs of a piece by the side of a line is the only one. -/
theorem eq_of_sides {L V' W' : List (Leg C)} (hQ : IsPiece Q)
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b) {V X W : List (Leg C)}
    (hc : IsCutLegs Q n b V X W) (hc' : IsCutLegs Q n b V' X W') (hp : (V ++ W).Perm L)
    (hL : (L.map Leg.point).Nodup) (hfr : ∀ z ∈ L, z.point ∈ frontier Q)
    (hnd : (V' ++ W').Nodup) (hV : ∀ z ∈ V, (conj n * z.point).re < b)
    (hW : ∀ z ∈ W, b < (conj n * z.point).re)
    (hV' : ∀ z, z ∈ V' ↔ z ∈ L ∧ (conj n * z.point).re < b)
    (hW' : ∀ z, z ∈ W' ↔ z ∈ L ∧ b < (conj n * z.point).re) : V = V' ∧ W = W' := by
  have hn := (hp.map Leg.point).nodup_iff.2 hL
  obtain ⟨e₁, -, e₃⟩ := hc.eq hQ hl hc' (fun z hz => hfr z (hp.mem_iff.1 hz)) hn
    ((List.perm_ext_iff_of_nodup (List.nodup_append.1 hn.of_map).1
        (List.nodup_append.1 hnd).1).2 fun z => by
      rw [hV']
      refine ⟨fun hz => ⟨hp.mem_iff.1 (List.mem_append_left _ hz), hV z hz⟩, fun ⟨hz, hlt⟩ => ?_⟩
      exact (List.mem_append.1 (hp.mem_iff.2 hz)).resolve_right fun h => (hW z h).not_gt hlt)
    (List.Perm.refl _)
    ((List.perm_ext_iff_of_nodup (List.nodup_append.1 hn.of_map).2.1
        (List.nodup_append.1 hnd).2.1).2 fun z => by
      rw [hW']
      refine ⟨fun hz => ⟨hp.mem_iff.1 (List.mem_append_right _ hz), hW z hz⟩, fun ⟨hz, hlt⟩ => ?_⟩
      exact (List.mem_append.1 (hp.mem_iff.2 hz)).resolve_left fun h => (hV z h).not_gt hlt)
  exact ⟨e₁, e₃⟩

variable {n' : ℂ} {b' : ℝ} {V X W : List (Leg C)} {a₁ : legCalculus.Val (V ++ X)}
  {a₂ : legCalculus.Val (revFlip flipLeg X ++ W)}

/-- The midpoint of an interior point and a frontier point is interior. -/
theorem midpoint_mem_interior (hQ : IsPiece Q) {o e : ℂ} (ho : o ∈ interior Q)
    (he : e ∈ frontier Q) : (1 / 2 : ℝ) • o + (1 / 2 : ℝ) • e ∈ interior Q :=
  hQ.convex.openSegment_interior_closure_subset_interior ho he.1
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

theorem re_conj_mul_midpoint (m o e : ℂ) :
    (conj m * ((1 / 2 : ℝ) • o + (1 / 2 : ℝ) • e)).re =
      ((conj m * o).re + (conj m * e).re) / 2 := by
  rw [mul_add, mul_smul_comm, mul_smul_comm, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The signs of two differences with positive product. -/
theorem lt_iff_lt_of_mul_pos {a b c d : ℝ} (h : 0 < (a - b) * (c - d)) : c < d ↔ a < b := by
  rcases mul_pos_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;> intro <;> linarith

theorem mem_interior_inter_lowerSide (hn : n ≠ 0) {z : ℂ} (hz : z ∈ interior Q)
    (hb : (conj n * z).re < b) : z ∈ interior (Q ∩ lowerSide n b) := by
  rw [interior_inter, interior_lowerSide hn]
  exact ⟨hz, hb⟩

theorem mem_interior_inter_upperSide (hn : n ≠ 0) {z : ℂ} (hz : z ∈ interior Q)
    (hb : b < (conj n * z).re) : z ∈ interior (Q ∩ upperSide n b) := by
  rw [interior_inter, interior_upperSide hn]
  exact ⟨hz, hb⟩

/-- **A line crossing a cut splits the composite.** -/
theorem splitsAt_of_cross (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {o : ℂ} (ho : o ∈ interior Q) (hob : (conj n * o).re = b) (hob' : (conj n' * o).re = b')
    (hD : cross n n' < 0) (hc : IsCutLegs Q n b V X W)
    (h₁ : HasValue G.toGraphData h (Q ∩ lowerSide n b) (V ++ X) a₁)
    (h₂ : HasValue G.toGraphData h (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂)
    (hoff : ∀ z ∈ V ++ X ++ W, (conj n' * z.point).re ≠ b')
    (hs₁ : SplitsAt G.toGraphData h (Q ∩ lowerSide n b) n' b' ⟨V ++ X, a₁⟩)
    (hs₂ : SplitsAt G.toGraphData h (Q ∩ upperSide n b) n' b' ⟨revFlip flipLeg X ++ W, a₂⟩) :
    SplitsAt G.toGraphData h Q n' b' ⟨V ++ W, legCalculus.glue V X W a₁ a₂⟩ := by
  have hn' : n' ≠ 0 := fun e => by simp [e, cross] at hD
  obtain ⟨s, hs, t, ht, hsb, htb, hto, hos⟩ := exists_lineEnds hQ hc.ne_zero ho hob
  have H : IsMarkedLine Q n b o s t := ⟨hc.ne_zero, ho, hob, hs, ht, hsb, htb, hto, hos⟩
  obtain ⟨s', hs', t', ht', hsb', htb', hto', hos'⟩ := exists_lineEnds hQ hn' ho hob'
  have H' : IsMarkedLine Q n' b' o s' t' := ⟨hn', ho, hob', hs', ht', hsb', htb', hto', hos'⟩
  obtain ⟨⟨ht'n, hs'n⟩, hsn', htn'⟩ := ends_of_cross hD H H'
  have HL₁ := hasLegs_of_hasValue G hd h₁ (hQ.inter_lowerSide n b)
  have HL₂ := hasLegs_of_hasValue G hd h₂ (hQ.inter_upperSide n b)
  have HL := hasLegs_of_cut G hd hQ rfl rfl hc.ne_zero hc.interior_line hc.off_line hc.order HL₁ HL₂
  obtain ⟨memV, memW⟩ := mem_iff_of_split G hd hQ hc h₁ h₂ (List.IsRotated.refl _)
  -- the order of all the points
  obtain ⟨P₁, P₂, P₃, P₄, hV, hW, hP₁, hP₂, hP₃, hP₄, hcyc⟩ := isCcwList_cross hD H H' Leg.point
    (fun a ha => ⟨((memV a).1 ha).2, hoff a (List.mem_append_left _ (List.mem_append_left _ ha))⟩)
    (fun a ha => ⟨((memW a).1 ha).2, hoff a (List.mem_append_right _ ha)⟩)
    (hc.isCcwList hQ HL.mem_frontier HL.nodup H ho)
  subst hV hW
  -- the legs on the first line above and below the crossing
  have side : ∀ {x : ℂ}, (conj n * x).re = b → (conj n' * x).re ≠ b' →
      ((conj n * x).im < (conj n * o).im ↔ b' < (conj n' * x).re) := by
    intro x hx hx'
    have h := re_sub_mul_pos (o := o) (cross_swap_pos hD) (hx.trans hob.symm) fun e => hx' (by
      rw [mul_left_cancel₀ (show conj n ≠ 0 by simpa using hc.ne_zero)
        (Complex.ext (hx.trans hob.symm) e)]
      exact hob')
    simp only [conj_neg_mul, Complex.neg_re, hob', neg_sub_neg] at h
    exact lt_iff_lt_of_mul_pos h
  have hXoff : ∀ z ∈ X, (conj n' * z.point).re ≠ b' := fun z hz =>
    hoff z (List.mem_append_left _ (List.mem_append_right _ hz))
  obtain ⟨J₂, J₁, hX, hJ₂, hJ₁⟩ : ∃ J₂ J₁, X = J₂ ++ J₁ ∧
      (∀ z ∈ J₂, b' < (conj n' * z.point).re) ∧ ∀ z ∈ J₁, (conj n' * z.point).re < b' := by
    refine ⟨_, _, eq_filter_append (fun z => decide (b' < (conj n' * z.point).re)) hc.ascending
      fun a ha c hc' hac hp => ?_, fun z hz => of_decide_eq_true (List.mem_filter.1 hz).2,
      fun z hz => ?_⟩
    · simp only [decide_eq_true_eq] at hp ⊢
      exact (side (hc.interior_line a ha).2 (hXoff a ha)).1
        (hac.trans ((side (hc.interior_line c hc').2 (hXoff c hc')).2 hp))
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hz
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h2
      exact h2.lt_of_ne (hXoff z h1)
  subst hX
  have hJ₁i : ∀ z ∈ J₁, z.point ∈ interior Q ∧ (conj n * z.point).re = b := fun z hz =>
    hc.interior_line z (List.mem_append_right _ hz)
  have hJ₂i : ∀ z ∈ J₂, z.point ∈ interior Q ∧ (conj n * z.point).re = b := fun z hz =>
    hc.interior_line z (List.mem_append_left _ hz)
  -- the splittings of the two sides
  obtain ⟨V₁, H₁, W₁, A₁, A₂, hc₁, hA₁, hA₂, tA⟩ := hs₁
  obtain ⟨V₂, H₂, W₂, B₁, B₂, hc₂, hB₁, hB₂, tB⟩ := hs₂
  obtain ⟨memV₁, memW₁⟩ :=
    mem_iff_of_split G hd (hQ.inter_lowerSide n b) hc₁ hA₁ hA₂ tA.isRotated
  obtain ⟨memV₂, memW₂⟩ :=
    mem_iff_of_split G hd (hQ.inter_upperSide n b) hc₂ hB₁ hB₂ tB.isRotated
  have hPW : ∀ z ∈ P₃ ++ P₄, z.point ∈ frontier Q ∧ b < (conj n * z.point).re := fun z hz =>
    ⟨HL.mem_frontier z (List.mem_append_right _ hz), ((memW z).1 hz).2⟩
  have hPV : ∀ z ∈ P₁ ++ P₂, z.point ∈ frontier Q ∧ (conj n * z.point).re < b := fun z hz =>
    ⟨HL.mem_frontier z (List.mem_append_left _ hz), ((memV z).1 hz).2⟩
  have hflip : ∀ {J : List (Leg C)}, (revFlip flipLeg J).map Leg.point =
      (J.map Leg.point).reverse := fun {J} => by
    simp [revFlip, List.map_reverse, Function.comp_def]
  have hm₁ := midpoint_mem_interior hQ ho ht'
  have hm₁b : (conj n * ((1 / 2 : ℝ) • o + (1 / 2 : ℝ) • t')).re < b := by
    rw [re_conj_mul_midpoint, hob]; linarith
  have hm₂ := midpoint_mem_interior hQ ho hs'
  have hm₂b : b < (conj n * ((1 / 2 : ℝ) • o + (1 / 2 : ℝ) • s')).re := by
    rw [re_conj_mul_midpoint, hob]; linarith
  have hmid' : ∀ {e : ℂ}, (conj n' * e).re = b' →
      (conj n' * ((1 / 2 : ℝ) • o + (1 / 2 : ℝ) • e)).re = b' := fun he => by
    rw [re_conj_mul_midpoint, hob', he]; ring
  have hbet : ∀ {x : ℂ}, x ∈ interior Q → (conj n * x).re = b →
      (conj n * t).im < (conj n * x).im ∧ (conj n * x).im < (conj n * s).im :=
    fun hx hxb => H.between hQ hx hxb
  have hoJ : ∀ z ∈ J₁, (conj n * o).im < (conj n * z.point).im := fun z hz => by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun e => ?_
    · exact ((side (hJ₁i z hz).2 (hXoff z (List.mem_append_right _ hz))).1 hlt).not_gt (hJ₁ z hz)
    · exact (hJ₁ z hz).ne (by rw [← mul_left_cancel₀
        (show conj n ≠ 0 by simpa using hc.ne_zero) (Complex.ext (hob.trans (hJ₁i z hz).2.symm) e)]
                              exact hob')
  have hJo : ∀ z ∈ J₂, (conj n * z.point).im < (conj n * o).im := fun z hz =>
    (side (hJ₂i z hz).2 (hXoff z (List.mem_append_left _ hz))).2 (hJ₂ z hz)
  have hasc := List.pairwise_append.1 hc.ascending
  have hline : (J₂.map Leg.point ++ o :: J₁.map Leg.point).Pairwise
      fun x y => (conj n * x).im < (conj n * y).im :=
    List.pairwise_append.2 ⟨List.pairwise_map.2 hasc.1, List.pairwise_cons.2
      ⟨List.forall_mem_map.2 hoJ, List.pairwise_map.2 hasc.2.1⟩, List.forall_mem_map.2 fun z hz =>
        List.forall_mem_cons.2 ⟨hJo z hz, List.forall_mem_map.2 fun w hw => hasc.2.2 z hz w hw⟩⟩
  have hlineB : ∀ x ∈ J₂.map Leg.point ++ o :: J₁.map Leg.point, (conj n * x).re = b ∧
      (conj n * t).im < (conj n * x).im ∧ (conj n * x).im < (conj n * s).im := by
    simp only [List.mem_append, List.mem_cons, List.mem_map]
    rintro _ (⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩)
    · exact ⟨(hJ₂i z hz).2, hbet (hJ₂i z hz).1 (hJ₂i z hz).2⟩
    · exact ⟨hob, hto, hos⟩
    · exact ⟨(hJ₁i z hz).2, hbet (hJ₁i z hz).1 (hJ₁i z hz).2⟩
  have hcs := (List.triplewise_cons.1 hcyc).1
  have hlowU : (P₁.map Leg.point ++ t' :: P₂.map Leg.point).Pairwise (Ccw o s) :=
    (List.pairwise_append.1 hcs).1
  -- from the lower end
  have hcyct : IsCcwList o id (t :: ((P₃.map Leg.point ++ s' :: P₄.map Leg.point) ++
      s :: (P₁.map Leg.point ++ t' :: P₂.map Leg.point))) :=
    IsCcwList.append_comm (U := s :: (P₁.map Leg.point ++ t' :: P₂.map Leg.point))
      (V := t :: (P₃.map Leg.point ++ s' :: P₄.map Leg.point)) hcyc
  have hupU : (P₃.map Leg.point ++ s' :: P₄.map Leg.point).Pairwise (Ccw o t) :=
    (List.pairwise_append.1 (List.triplewise_cons.1 hcyct).1).1
  -- from the ends of the second line
  have hcyc' : IsCcwList o id (s' :: ((P₄.map Leg.point ++ s :: P₁.map Leg.point) ++
      t' :: (P₂.map Leg.point ++ t :: P₃.map Leg.point))) := by
    have := IsCcwList.append_comm (U := s :: ((P₁.map Leg.point ++ t' :: P₂.map Leg.point) ++
      t :: P₃.map Leg.point)) (V := s' :: P₄.map Leg.point)
      (by simpa [List.append_assoc] using hcyc)
    simpa [List.append_assoc] using this
  have hcyct' : IsCcwList o id (t' :: ((P₂.map Leg.point ++ t :: P₃.map Leg.point) ++
      s' :: (P₄.map Leg.point ++ s :: P₁.map Leg.point))) :=
    IsCcwList.append_comm (U := s' :: (P₄.map Leg.point ++ s :: P₁.map Leg.point))
      (V := t' :: (P₂.map Leg.point ++ t :: P₃.map Leg.point)) hcyc'
  -- the first side
  have e₁ : V₁ = J₁ ++ P₁ ∧ W₁ = P₂ ++ J₂ := by
    have hUm : ∀ x ∈ P₁.map Leg.point ++ t' :: P₂.map Leg.point,
        x ∈ frontier Q ∧ (conj n * x).re < b := by
      simp only [List.mem_append, List.mem_cons, List.mem_map]
      rintro _ (⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩)
      · exact hPV z (List.mem_append_left _ hz)
      · exact ⟨ht', ht'n⟩
      · exact hPV z (List.mem_append_right _ hz)
    have hlist := IsCcwList.append_comm
      (U := P₁.map Leg.point ++ t' :: P₂.map Leg.point ++ J₂.map Leg.point)
      (V := o :: J₁.map Leg.point) (by
        simpa [List.append_assoc] using isCcwList_side hQ H hm₁ hm₁b hUm
          (nodup_of_pairwise_ccw hlowU) hlowU hlineB hline)
    have memL : ∀ z, z ∈ (J₁ ++ P₁) ++ (P₂ ++ J₂) ↔ z ∈ (P₁ ++ P₂) ++ (J₂ ++ J₁) := fun z => by
      simp only [List.mem_append]; clear * -; tauto
    have hfr : ∀ z ∈ (J₁ ++ P₁) ++ (P₂ ++ J₂), z.point ∈ frontier (Q ∩ lowerSide n b) ∧
        (conj n' * z.point).re ≠ b' := fun z hz =>
      ⟨HL₁.mem_frontier z ((memL z).1 hz), hoff z (List.mem_append_left _ ((memL z).1 hz))⟩
    have hcut : IsCutLegs (Q ∩ lowerSide n b) n' b' (J₁ ++ P₁) H₁ (P₂ ++ J₂) :=
      IsCutLegs.of_isCcwList (hQ.inter_lowerSide n b) hn'
        (mem_interior_inter_lowerSide hc.ne_zero hm₁ hm₁b)
        (mem_frontier_inter_lowerSide hc.ne_zero (interior_subset ho) hob)
        (mem_frontier_inter ht' hQ.isClosed ht'n.le) hob' htb' hto' hc₁.interior_line hfr
        hc₁.ascending (by simpa [List.append_assoc] using hlist)
    have hl₁ : ∃ m ∈ interior (Q ∩ lowerSide n b), (conj n' * m).re = b' :=
      ⟨_, mem_interior_inter_lowerSide hc.ne_zero hm₁ hm₁b, hmid' htb'⟩
    have hperm : ((J₁ ++ P₁) ++ (P₂ ++ J₂)).Perm ((P₁ ++ P₂) ++ (J₂ ++ J₁)) := by
      classical
      rw [List.perm_iff_count]
      intro z
      simp only [List.count_append]
      omega
    obtain ⟨e1, e3⟩ := eq_of_sides (hQ.inter_lowerSide n b) hl₁ hcut hc₁ hperm HL₁.nodup
      HL₁.mem_frontier (tA.isRotated.perm.nodup_iff.2 HL₁.nodup.of_map)
      (List.forall_mem_append.2 ⟨hJ₁, hP₁⟩) (List.forall_mem_append.2 ⟨hP₂, hJ₂⟩) memV₁ memW₁
    exact ⟨e1.symm, e3.symm⟩
  obtain ⟨rfl, rfl⟩ := e₁
  -- the second side
  have hlineR : ((J₁.map Leg.point).reverse ++ o :: (J₂.map Leg.point).reverse).Pairwise
      fun x y => (conj (-n) * x).im < (conj (-n) * y).im := by
    have := List.pairwise_reverse.2 (hline.imp fun {x y} h =>
      show (conj (-n) * y).im < (conj (-n) * x).im by
        simp only [conj_neg_mul, Complex.neg_im]; linarith)
    simpa [List.append_assoc] using this
  have hlineRB : ∀ x ∈ (J₁.map Leg.point).reverse ++ o :: (J₂.map Leg.point).reverse,
      (conj (-n) * x).re = -b ∧ (conj (-n) * s).im < (conj (-n) * x).im ∧
        (conj (-n) * x).im < (conj (-n) * t).im := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hlineB x (by
      simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hx ⊢
      revert hx; clear * -; tauto)
    simp only [conj_neg_mul, Complex.neg_re, Complex.neg_im]
    exact ⟨by rw [h1], neg_lt_neg h3, neg_lt_neg h2⟩
  have e₂ : V₂ = P₄ ++ revFlip flipLeg J₁ ∧ W₂ = revFlip flipLeg J₂ ++ P₃ := by
    have hUm : ∀ x ∈ P₃.map Leg.point ++ s' :: P₄.map Leg.point,
        x ∈ frontier Q ∧ (conj (-n) * x).re < -b := by
      simp only [List.mem_append, List.mem_cons, List.mem_map, conj_neg_mul, Complex.neg_re,
        neg_lt_neg_iff]
      rintro _ (⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩)
      · exact hPW z (List.mem_append_left _ hz)
      · exact ⟨hs', hs'n⟩
      · exact hPW z (List.mem_append_right _ hz)
    have hlist := IsCcwList.append_comm (U := P₃.map Leg.point)
      (V := s' :: P₄.map Leg.point ++ ((J₁.map Leg.point).reverse ++
        o :: (J₂.map Leg.point).reverse)) (by
        simpa [List.append_assoc] using isCcwList_side hQ H.neg hm₂ (by
          rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg hm₂b) hUm
          (nodup_of_pairwise_ccw hupU) hupU hlineRB hlineR)
    have memL : ∀ z, z ∈ (P₄ ++ revFlip flipLeg J₁) ++ (revFlip flipLeg J₂ ++ P₃) ↔
        z ∈ revFlip flipLeg (J₂ ++ J₁) ++ (P₃ ++ P₄) := fun z => by
      rw [revFlip_append]; simp only [List.mem_append]; clear * -; tauto
    have hflipoff : ∀ {J : List (Leg C)}, (∀ z ∈ J, (conj n' * z.point).re ≠ b') →
        ∀ z ∈ revFlip flipLeg J, (conj n' * z.point).re ≠ b' := fun hJ z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
      exact hJ w hw
    have hfr : ∀ z ∈ (P₄ ++ revFlip flipLeg J₁) ++ (revFlip flipLeg J₂ ++ P₃),
        z.point ∈ frontier (Q ∩ upperSide n b) ∧ (conj n' * z.point).re ≠ b' := fun z hz => by
      refine ⟨HL₂.mem_frontier z ((memL z).1 hz), ?_⟩
      rcases List.mem_append.1 ((memL z).1 hz) with hz | hz
      · exact hflipoff hXoff z hz
      · exact hoff z (List.mem_append_right _ hz)
    have hi₂ := mem_interior_inter_upperSide hc.ne_zero hm₂ hm₂b
    have hcut : IsCutLegs (Q ∩ upperSide n b) n' b' (P₄ ++ revFlip flipLeg J₁) H₂
        (revFlip flipLeg J₂ ++ P₃) :=
      IsCutLegs.of_isCcwList (hQ.inter_upperSide n b) hn' hi₂
        (mem_frontier_inter hs' hQ.isClosed hs'n.le)
        (mem_frontier_inter_upperSide hc.ne_zero (interior_subset ho) hob) hsb' hob' hos'
        hc₂.interior_line hfr hc₂.ascending (by simpa [List.append_assoc, hflip] using hlist)
    have hperm : ((P₄ ++ revFlip flipLeg J₁) ++ (revFlip flipLeg J₂ ++ P₃)).Perm
        (revFlip flipLeg (J₂ ++ J₁) ++ (P₃ ++ P₄)) := by
      classical
      rw [List.perm_iff_count]
      intro z
      simp only [revFlip_append, List.count_append]
      omega
    have hflipside : ∀ {J : List (Leg C)} {p : ℂ → Prop}, (∀ z ∈ J, p z.point) →
        ∀ z ∈ revFlip flipLeg J, p z.point := fun hJ z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
      exact hJ w hw
    obtain ⟨e1, e3⟩ := eq_of_sides (hQ.inter_upperSide n b) ⟨_, hi₂, hmid' hsb'⟩ hcut hc₂ hperm
      HL₂.nodup HL₂.mem_frontier (tB.isRotated.perm.nodup_iff.2 HL₂.nodup.of_map)
      (List.forall_mem_append.2 ⟨hP₄, hflipside (p := fun x => (conj n' * x).re < b') hJ₁⟩)
      (List.forall_mem_append.2 ⟨hflipside (p := fun x => b' < (conj n' * x).re) hJ₂, hP₃⟩)
      memV₂ memW₂
    exact ⟨e1.symm, e3.symm⟩
  obtain ⟨rfl, rfl⟩ := e₂
  obtain ⟨a₁', b₁', a₂', b₂', T, B, u₁, u₂, u₃, u₄, uT, uB, u⟩ :=
    turned_glue_exchange A₁ A₂ B₁ B₂ a₁ a₂ HL₁.nodup.of_map HL₂.nodup.of_map tA tB
  -- the legs on the second line on either side of the crossing
  have hH₁i : ∀ z ∈ H₁, z.point ∈ interior Q ∧ (conj n' * z.point).re = b' ∧
      (conj n' * z.point).im < (conj n' * o).im := fun z hz => by
    obtain ⟨hzi, hzb⟩ := hc₁.interior_line z hz
    rw [interior_inter, interior_lowerSide hc.ne_zero] at hzi
    obtain ⟨hzi, hzn : (conj n * z.point).re < b⟩ := hzi
    have hne : (conj n' * z.point).im ≠ (conj n' * o).im := fun e => hzn.ne (by
      rw [mul_left_cancel₀ (show conj n' ≠ 0 by simpa using hn')
        (Complex.ext (hzb.trans hob'.symm) e)]
      exact hob)
    have := re_sub_mul_pos (o := o) hD (hzb.trans hob'.symm) hne
    rw [hob] at this
    exact ⟨hzi, hzb, (lt_iff_lt_of_mul_pos this).2 hzn⟩
  have hH₂i : ∀ z ∈ H₂, z.point ∈ interior Q ∧ (conj n' * z.point).re = b' ∧
      (conj n' * o).im < (conj n' * z.point).im := fun z hz => by
    obtain ⟨hzi, hzb⟩ := hc₂.interior_line z hz
    rw [interior_inter, interior_upperSide hc.ne_zero] at hzi
    obtain ⟨hzi, hzn : b < (conj n * z.point).re⟩ := hzi
    have hne : (conj n' * z.point).im ≠ (conj n' * o).im := fun e => hzn.ne' (by
      rw [mul_left_cancel₀ (show conj n' ≠ 0 by simpa using hn')
        (Complex.ext (hzb.trans hob'.symm) e)]
      exact hob)
    have := re_sub_mul_pos (o := o) hD (hzb.trans hob'.symm) hne
    rw [hob] at this
    exact ⟨hzi, hzb, lt_of_not_ge fun hge => hzn.not_gt
      ((lt_iff_lt_of_mul_pos this).1 (hge.lt_of_ne hne))⟩
  have hH : (H₁ ++ H₂).Pairwise fun x y => (conj n' * x.point).im < (conj n' * y.point).im :=
    List.pairwise_append.2 ⟨hc₁.ascending, hc₂.ascending,
      fun x hx y hy => (hH₁i x hx).2.2.trans (hH₂i y hy).2.2⟩
  have hline' : (H₁.map Leg.point ++ o :: H₂.map Leg.point).Pairwise
      fun x y => (conj n' * x).im < (conj n' * y).im :=
    List.pairwise_append.2 ⟨List.pairwise_map.2 hc₁.ascending, List.pairwise_cons.2
      ⟨List.forall_mem_map.2 fun z hz => (hH₂i z hz).2.2, List.pairwise_map.2 hc₂.ascending⟩,
      List.forall_mem_map.2 fun z hz => List.forall_mem_cons.2 ⟨(hH₁i z hz).2.2,
        List.forall_mem_map.2 fun w hw => (hH₁i z hz).2.2.trans (hH₂i w hw).2.2⟩⟩
  have hlineB' : ∀ x ∈ H₁.map Leg.point ++ o :: H₂.map Leg.point, (conj n' * x).re = b' ∧
      (conj n' * t').im < (conj n' * x).im ∧ (conj n' * x).im < (conj n' * s').im := by
    simp only [List.mem_append, List.mem_cons, List.mem_map]
    rintro _ (⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩)
    · exact ⟨(hH₁i z hz).2.1, H'.between hQ (hH₁i z hz).1 (hH₁i z hz).2.1⟩
    · exact ⟨hob', hto', hos'⟩
    · exact ⟨(hH₂i z hz).2.1, H'.between hQ (hH₂i z hz).1 (hH₂i z hz).2.1⟩
  -- the upper side of the crossing
  have hT : HasValue G.toGraphData h (Q ∩ lowerSide n' b') _ T := by
    have hsU := (List.pairwise_append.1 (List.triplewise_cons.1 hcyc').1).1
    have hm := midpoint_mem_interior hQ ho hs
    have hmb : (conj n' * ((1 / 2 : ℝ) • o + (1 / 2 : ℝ) • s)).re < b' := by
      rw [re_conj_mul_midpoint, hob']; linarith
    have hi := mem_interior_inter_lowerSide hn' hm hmb
    have hUm : ∀ x ∈ P₄.map Leg.point ++ s :: P₁.map Leg.point,
        x ∈ frontier Q ∧ (conj n' * x).re < b' := by
      simp only [List.mem_append, List.mem_cons, List.mem_map]
      rintro _ (⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩)
      · exact ⟨(hPW z (List.mem_append_right _ hz)).1, hP₄ z hz⟩
      · exact ⟨hs, hsn'⟩
      · exact ⟨(hPV z (List.mem_append_left _ hz)).1, hP₁ z hz⟩
    have hlist := IsCcwList.append_comm (U := P₄.map Leg.point)
      (V := s :: P₁.map Leg.point ++ (H₁.map Leg.point ++ o :: H₂.map Leg.point)) (by
        simpa [List.append_assoc] using isCcwList_side hQ H' hm hmb hUm
          (nodup_of_pairwise_ccw hsU) hsU hlineB' hline')
    refine uT.hasValue (IsCutLegs.hasValue_glue (n := n) (b := b) (IsCutLegs.of_isCcwList
      (hQ.inter_lowerSide n' b') hc.ne_zero hi (mem_frontier_inter hs hQ.isClosed hsn'.le)
      (mem_frontier_inter_lowerSide hn' (interior_subset ho) hob') hsb hob hos
      (fun z hz => ⟨mem_interior_inter_lowerSide hn' (hJ₁i z hz).1 (hJ₁ z hz), (hJ₁i z hz).2⟩)
      (fun z hz => ?_) hasc.2.1 (by simpa [List.append_assoc] using hlist)) ?_ ?_)
    · simp only [List.mem_append] at hz
      rcases hz with (hz | hz) | hz | hz
      · exact ⟨mem_frontier_inter (hPV z (List.mem_append_left _ hz)).1 hQ.isClosed (hP₁ z hz).le,
          (hPV z (List.mem_append_left _ hz)).2.ne⟩
      · exact ⟨mem_frontier_inter_lowerSide hn' (interior_subset (hH₁i z hz).1) (hH₁i z hz).2.1,
          fun e => by
            have := (hc₁.interior_line z hz).1
            rw [interior_inter, interior_lowerSide hc.ne_zero] at this
            exact this.2.ne e⟩
      · exact ⟨mem_frontier_inter_lowerSide hn' (interior_subset (hH₂i z hz).1) (hH₂i z hz).2.1,
          fun e => by
            have := (hc₂.interior_line z hz).1
            rw [interior_inter, interior_upperSide hc.ne_zero] at this
            exact this.2.ne' e⟩
      · exact ⟨mem_frontier_inter (hPW z (List.mem_append_right _ hz)).1 hQ.isClosed (hP₄ z hz).le,
          (hPW z (List.mem_append_right _ hz)).2.ne'⟩
    · rw [inter_right_comm]
      exact u₁.hasValue hA₁
    · rw [inter_right_comm]
      exact u₂.hasValue hB₁
  -- the lower side of the crossing
  have hB : HasValue G.toGraphData h (Q ∩ upperSide n' b') _ B := by
    have htU := (List.pairwise_append.1 (List.triplewise_cons.1 hcyct').1).1
    have hm := midpoint_mem_interior hQ ho ht
    have hmb : b' < (conj n' * ((1 / 2 : ℝ) • o + (1 / 2 : ℝ) • t)).re := by
      rw [re_conj_mul_midpoint, hob']; linarith
    have hi := mem_interior_inter_upperSide hn' hm hmb
    have hUm : ∀ x ∈ P₂.map Leg.point ++ t :: P₃.map Leg.point,
        x ∈ frontier Q ∧ (conj (-n') * x).re < -b' := by
      simp only [List.mem_append, List.mem_cons, List.mem_map, conj_neg_mul, Complex.neg_re,
        neg_lt_neg_iff]
      rintro _ (⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩)
      · exact ⟨(hPV z (List.mem_append_right _ hz)).1, hP₂ z hz⟩
      · exact ⟨ht, htn'⟩
      · exact ⟨(hPW z (List.mem_append_left _ hz)).1, hP₃ z hz⟩
    have hlineR' : ((H₂.map Leg.point).reverse ++ o :: (H₁.map Leg.point).reverse).Pairwise
        fun x y => (conj (-n') * x).im < (conj (-n') * y).im := by
      have := List.pairwise_reverse.2 (hline'.imp fun {x y} h =>
        show (conj (-n') * y).im < (conj (-n') * x).im by
          simp only [conj_neg_mul, Complex.neg_im]; linarith)
      simpa [List.append_assoc] using this
    have hlist := IsCcwList.append_comm
      (U := P₂.map Leg.point ++ t :: P₃.map Leg.point ++ (H₂.map Leg.point).reverse)
      (V := o :: (H₁.map Leg.point).reverse) (by
        simpa [List.append_assoc] using isCcwList_side hQ H'.neg hm (by
          rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg hmb) hUm
          (nodup_of_pairwise_ccw htU) htU (fun x hx => by
            obtain ⟨h1, h2, h3⟩ := hlineB' x (by
              simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hx ⊢
              revert hx; clear * -; tauto)
            simp only [conj_neg_mul, Complex.neg_re, Complex.neg_im]
            exact ⟨by rw [h1], neg_lt_neg h3, neg_lt_neg h2⟩) hlineR')
    refine uB.hasValue (IsCutLegs.hasValue_glue (n := n) (b := b) (IsCutLegs.of_isCcwList
      (hQ.inter_upperSide n' b') hc.ne_zero hi
      (mem_frontier_inter_upperSide hn' (interior_subset ho) hob')
      (mem_frontier_inter ht hQ.isClosed htn'.le) hob htb hto
      (fun z hz => ⟨mem_interior_inter_upperSide hn' (hJ₂i z hz).1 (hJ₂ z hz), (hJ₂i z hz).2⟩)
      (fun z hz => ?_) hasc.1 (by simpa [List.append_assoc, hflip] using hlist)) ?_ ?_)
    · simp only [List.mem_append] at hz
      rcases hz with (hz | hz) | hz | hz
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
        exact ⟨mem_frontier_inter_upperSide hn' (interior_subset (hH₁i w hw).1) (hH₁i w hw).2.1,
          fun e => by
            have := (hc₁.interior_line w hw).1
            rw [interior_inter, interior_lowerSide hc.ne_zero] at this
            exact this.2.ne e⟩
      · exact ⟨mem_frontier_inter (hPV z (List.mem_append_right _ hz)).1 hQ.isClosed (hP₂ z hz).le,
          (hPV z (List.mem_append_right _ hz)).2.ne⟩
      · exact ⟨mem_frontier_inter (hPW z (List.mem_append_left _ hz)).1 hQ.isClosed (hP₃ z hz).le,
          (hPW z (List.mem_append_left _ hz)).2.ne'⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
        exact ⟨mem_frontier_inter_upperSide hn' (interior_subset (hH₂i w hw).1) (hH₂i w hw).2.1,
          fun e => by
            have := (hc₂.interior_line w hw).1
            rw [interior_inter, interior_upperSide hc.ne_zero] at this
            exact this.2.ne' e⟩
    · rw [inter_right_comm]
      exact u₃.hasValue hA₂
    · rw [inter_right_comm]
      exact u₄.hasValue hB₂
  refine ⟨P₄ ++ P₁, H₁ ++ H₂, P₂ ++ P₃, T, B, IsCutLegs.of_isCcwList hQ hn' ho hs' ht' hsb' htb'
    (hto'.trans hos') (fun z hz => ?_) (fun z hz => ?_) hH ?_, hT, hB, u⟩
  · rcases List.mem_append.1 hz with hz | hz
    · exact ⟨(hH₁i z hz).1, (hH₁i z hz).2.1⟩
    · exact ⟨(hH₂i z hz).1, (hH₂i z hz).2.1⟩
  · simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz | hz
    · exact ⟨(hPW z (List.mem_append_right _ hz)).1, (hP₄ z hz).ne⟩
    · exact ⟨(hPV z (List.mem_append_left _ hz)).1, (hP₁ z hz).ne⟩
    · exact ⟨(hPV z (List.mem_append_right _ hz)).1, (hP₂ z hz).ne'⟩
    · exact ⟨(hPW z (List.mem_append_left _ hz)).1, (hP₃ z hz).ne'⟩
  · refine hcyc'.sublist (List.Sublist.cons_cons s' ?_)
    simp only [List.map_append, List.append_assoc]
    exact (List.Sublist.refl _).append (List.Sublist.cons s ((List.Sublist.refl _).append
      (List.Sublist.cons_cons t' ((List.Sublist.refl _).append (List.sublist_cons_self t _)))))

/-- **A line that meets one side of a cut only splits the composite.** -/
theorem splitsAt_of_row (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {m o : ℂ} (hm : m ∈ interior Q) (hmb : (conj n * m).re = b) (ho : o ∈ interior Q)
    (hob : (conj n * o).re < b) (hn' : n' ≠ 0) (hob' : (conj n' * o).re = b')
    (hup : ∀ z ∈ Q, b ≤ (conj n * z).re → b' < (conj n' * z).re) (hc : IsCutLegs Q n b V X W)
    (h₁ : HasValue G.toGraphData h (Q ∩ lowerSide n b) (V ++ X) a₁)
    (h₂ : HasValue G.toGraphData h (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂)
    (hoff : ∀ z ∈ V, (conj n' * z.point).re ≠ b')
    (hs₁ : SplitsAt G.toGraphData h (Q ∩ lowerSide n b) n' b' ⟨V ++ X, a₁⟩) :
    SplitsAt G.toGraphData h Q n' b' ⟨V ++ W, legCalculus.glue V X W a₁ a₂⟩ := by
  obtain ⟨s, hs, t, ht, hsb, htb, htm, hms⟩ := exists_lineEnds hQ hc.ne_zero hm hmb
  have H : IsMarkedLine Q n b m s t := ⟨hc.ne_zero, hm, hmb, hs, ht, hsb, htb, htm, hms⟩
  obtain ⟨s', hs', t', ht', hsb', htb', hto', hos'⟩ := exists_lineEnds hQ hn' ho hob'
  have H' : IsMarkedLine Q n' b' o s' t' := ⟨hn', ho, hob', hs', ht', hsb', htb', hto', hos'⟩
  have low : ∀ z ∈ Q, (conj n' * z).re ≤ b' → (conj n * z).re < b := fun z hz hle =>
    lt_of_not_ge fun h => (hup z hz h).not_ge hle
  have hs'n := low s' (hQ.frontier_subset hs') hsb'.le
  have ht'n := low t' (hQ.frontier_subset ht') htb'.le
  have hm' := hup m (interior_subset hm) hmb.ge
  have hsn' := hup s (hQ.frontier_subset hs) hsb.ge
  have htn' := hup t (hQ.frontier_subset ht) htb.ge
  have HL₁ := hasLegs_of_hasValue G hd h₁ (hQ.inter_lowerSide n b)
  have HL₂ := hasLegs_of_hasValue G hd h₂ (hQ.inter_upperSide n b)
  have HL := hasLegs_of_cut G hd hQ rfl rfl hc.ne_zero hc.interior_line hc.off_line hc.order HL₁ HL₂
  obtain ⟨memV, memW⟩ := mem_iff_of_split G hd hQ hc h₁ h₂ (List.IsRotated.refl _)
  obtain ⟨P₁, P₂, P₃, hV, hP₁, hP₂, hP₃, hcyc⟩ := isCcwList_row hQ H H' hs'n hob hup Leg.point
    (V := V) (W := W) (fun a ha => ⟨HL.mem_frontier a (List.mem_append_left _ ha),
      ((memV a).1 ha).2, hoff a ha⟩)
    (fun a ha => ⟨HL.mem_frontier a (List.mem_append_right _ ha), ((memW a).1 ha).2⟩)
    (hc.isCcwList hQ HL.mem_frontier HL.nodup H ho)
  subst hV
  obtain ⟨V₁, X₁, W₁, A₁, A₂, hc₁, hA₁, hA₂, tA⟩ := hs₁
  obtain ⟨memV₁, memW₁⟩ :=
    mem_iff_of_split G hd (hQ.inter_lowerSide n b) hc₁ hA₁ hA₂ tA.isRotated
  have hPV : ∀ z ∈ P₃ ++ P₁ ++ P₂, z.point ∈ frontier Q ∧ (conj n * z.point).re < b := fun z hz =>
    ⟨HL.mem_frontier z (List.mem_append_left _ hz), ((memV z).1 hz).2⟩
  have hWu : ∀ z ∈ W, z.point ∈ frontier Q ∧ b < (conj n * z.point).re := fun z hz =>
    ⟨HL.mem_frontier z (List.mem_append_right _ hz), ((memW z).1 hz).2⟩
  have hW' : ∀ z ∈ W, b' < (conj n' * z.point).re := fun z hz =>
    hup _ (hQ.frontier_subset (hWu z hz).1) (hWu z hz).2.le
  have hXu : ∀ z ∈ X, b' < (conj n' * z.point).re := fun z hz =>
    hup _ (interior_subset (hc.interior_line z hz).1) (hc.interior_line z hz).2.ge
  have hX₁i : ∀ z ∈ X₁, z.point ∈ interior Q ∧ (conj n' * z.point).re = b' := fun z hz =>
    ⟨interior_mono inter_subset_left (hc₁.interior_line z hz).1, (hc₁.interior_line z hz).2⟩
  have hio : o ∈ interior (Q ∩ lowerSide n b) := mem_interior_inter_lowerSide hc.ne_zero ho hob
  -- the first side
  have e₁ : P₁ = V₁ ∧ P₂ ++ (X ++ P₃) = W₁ := by
    set U₀ := P₃.map Leg.point ++ s' :: (P₁.map Leg.point ++ t' :: P₂.map Leg.point) with hU₀
    have hUm : ∀ x ∈ U₀, x ∈ frontier Q ∧ (conj n * x).re < b := by
      simp only [hU₀, List.mem_append, List.mem_cons, List.mem_map]
      rintro _ (⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩)
      · exact hPV z (List.mem_append_left _ (List.mem_append_left _ hz))
      · exact ⟨hs', hs'n⟩
      · exact hPV z (List.mem_append_left _ (List.mem_append_right _ hz))
      · exact ⟨ht', ht'n⟩
      · exact hPV z (List.mem_append_right _ hz)
    have hUo := (List.pairwise_append.1 (List.triplewise_cons.1 hcyc).1).1
    have hUn := nodup_of_pairwise_ccw hUo
    have hUs : U₀.Pairwise (Ccw m s) := (hUo.and hUn).imp_of_mem fun {x y} hx hy hxy =>
      (ccw_iff_of_interior hQ.convex ho hm hs (hUm x hx).1 (hUm y hy).1
        (fun e => (hUm x hx).2.ne (e ▸ hsb)) hxy.2 (fun e => (hUm y hy).2.ne (e ▸ hsb))).1 hxy.1
    have hXm : ∀ x ∈ X.map Leg.point, (conj n * x).re = b ∧
        (conj n * t).im < (conj n * x).im ∧ (conj n * x).im < (conj n * s).im :=
      List.forall_mem_map.2 fun z hz => ⟨(hc.interior_line z hz).2,
        H.between hQ (hc.interior_line z hz).1 (hc.interior_line z hz).2⟩
    have hlist := IsCcwList.append_comm (U := P₃.map Leg.point)
      (V := s' :: (P₁.map Leg.point ++ t' :: P₂.map Leg.point) ++ X.map Leg.point) (by
        simpa [hU₀, List.append_assoc] using isCcwList_side hQ H ho hob hUm hUn hUs hXm
          (List.pairwise_map.2 hc.ascending))
    have memL : ∀ z, z ∈ P₁ ++ (P₂ ++ (X ++ P₃)) ↔ z ∈ (P₃ ++ P₁ ++ P₂) ++ X := fun z => by
      simp only [List.mem_append]; clear * -; tauto
    have hfr : ∀ z ∈ P₁ ++ (P₂ ++ (X ++ P₃)), z.point ∈ frontier (Q ∩ lowerSide n b) ∧
        (conj n' * z.point).re ≠ b' := fun z hz => by
      refine ⟨HL₁.mem_frontier z ((memL z).1 hz), ?_⟩
      simp only [List.mem_append] at hz
      rcases hz with hz | hz | hz | hz
      · exact (hP₁ z hz).ne
      · exact (hP₂ z hz).ne'
      · exact (hXu z hz).ne'
      · exact (hP₃ z hz).ne'
    have hcut : IsCutLegs (Q ∩ lowerSide n b) n' b' P₁ X₁ (P₂ ++ (X ++ P₃)) :=
      IsCutLegs.of_isCcwList (hQ.inter_lowerSide n b) hn' hio
        (mem_frontier_inter hs' hQ.isClosed hs'n.le) (mem_frontier_inter ht' hQ.isClosed ht'n.le)
        hsb' htb' (hto'.trans hos') hc₁.interior_line hfr hc₁.ascending
        (by simpa [List.append_assoc] using hlist)
    have hperm : (P₁ ++ (P₂ ++ (X ++ P₃))).Perm ((P₃ ++ P₁ ++ P₂) ++ X) := by
      classical
      rw [List.perm_iff_count]
      intro z
      simp only [List.count_append]
      omega
    exact eq_of_sides (hQ.inter_lowerSide n b) ⟨o, hio, hob'⟩ hcut hc₁ hperm HL₁.nodup
      HL₁.mem_frontier (tA.isRotated.perm.nodup_iff.2 HL₁.nodup.of_map) hP₁
      (List.forall_mem_append.2 ⟨hP₂, List.forall_mem_append.2 ⟨hXu, hP₃⟩⟩) memV₁ memW₁
  obtain ⟨rfl, rfl⟩ := e₁
  obtain ⟨a₂', w, u₁, u₂, u⟩ := turned_glue_assoc (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (R := W)
    (X := X₁) (Y := X) A₁ A₂ a₁ a₂ HL₁.nodup.of_map tA
  have hflip : ∀ {J : List (Leg C)}, (revFlip flipLeg J).map Leg.point =
      (J.map Leg.point).reverse := fun {J} => by
    simp [revFlip, List.map_reverse, Function.comp_def]
  -- the upper side of the second line
  have hcyc' : IsCcwList o id (t' :: ((P₂.map Leg.point ++ t :: W.map Leg.point ++
      s :: P₃.map Leg.point) ++ s' :: P₁.map Leg.point)) := by
    have := IsCcwList.append_comm (U := s :: (P₃.map Leg.point ++ s' :: P₁.map Leg.point))
      (V := t' :: (P₂.map Leg.point ++ t :: W.map Leg.point))
      (by simpa [List.append_assoc] using hcyc)
    simpa [List.append_assoc] using this
  have hUp := (List.pairwise_append.1 (List.triplewise_cons.1 hcyc').1).1
  have hUpm : ∀ x ∈ P₂.map Leg.point ++ t :: W.map Leg.point ++ s :: P₃.map Leg.point,
      x ∈ frontier Q ∧ (conj (-n') * x).re < -b' := by
    simp only [List.mem_append, List.mem_cons, List.mem_map, conj_neg_mul, Complex.neg_re,
      neg_lt_neg_iff]
    rintro _ ((⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩) | rfl | ⟨z, hz, rfl⟩)
    · exact ⟨(hPV z (List.mem_append_right _ hz)).1, hP₂ z hz⟩
    · exact ⟨ht, htn'⟩
    · exact ⟨(hWu z hz).1, hW' z hz⟩
    · exact ⟨hs, hsn'⟩
    · exact ⟨(hPV z (List.mem_append_left _ (List.mem_append_left _ hz))).1, hP₃ z hz⟩
  have hX₁m : ∀ x ∈ (X₁.map Leg.point).reverse, (conj (-n') * x).re = -b' ∧
      (conj (-n') * s').im < (conj (-n') * x).im ∧ (conj (-n') * x).im < (conj (-n') * t').im := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
    obtain ⟨h2, h3⟩ := H'.between hQ (hX₁i z hz).1 (hX₁i z hz).2
    simp only [conj_neg_mul, Complex.neg_re, Complex.neg_im]
    exact ⟨by rw [(hX₁i z hz).2], neg_lt_neg h3, neg_lt_neg h2⟩
  have hlist := IsCcwList.append_comm
    (U := P₂.map Leg.point ++ t :: W.map Leg.point)
    (V := s :: P₃.map Leg.point ++ (X₁.map Leg.point).reverse) (by
      simpa [List.append_assoc] using isCcwList_side hQ H'.neg hm (by
        rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg hm') hUpm
        (nodup_of_pairwise_ccw hUp) hUp hX₁m (by
          rw [List.pairwise_reverse, List.pairwise_map]
          exact hc₁.ascending.imp fun {x y} h => by
            simp only [conj_neg_mul, Complex.neg_im]; linarith))
  have him : m ∈ interior (Q ∩ upperSide n' b') := mem_interior_inter_upperSide hn' hm hm'
  have hcw : IsCutLegs (Q ∩ upperSide n' b') n b (P₃ ++ revFlip flipLeg X₁ ++ P₂) X W := by
    refine IsCutLegs.of_isCcwList (hQ.inter_upperSide n' b') hc.ne_zero him
      (mem_frontier_inter hs hQ.isClosed hsn'.le) (mem_frontier_inter ht hQ.isClosed htn'.le)
      hsb htb (htm.trans hms) (fun z hz => ⟨mem_interior_inter_upperSide hn'
        (hc.interior_line z hz).1 (hXu z hz), (hc.interior_line z hz).2⟩) (fun z hz => ?_)
      hc.ascending (by simpa [List.append_assoc, hflip] using hlist)
    simp only [List.mem_append] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · have := hPV z (List.mem_append_left _ (List.mem_append_left _ hz))
      exact ⟨mem_frontier_inter this.1 hQ.isClosed (hP₃ z hz).le, this.2.ne⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
      exact ⟨mem_frontier_inter_upperSide hn' (interior_subset (hX₁i y hy).1) (hX₁i y hy).2,
        (low _ (interior_subset (hX₁i y hy).1) (hX₁i y hy).2.le).ne⟩
    · have := hPV z (List.mem_append_right _ hz)
      exact ⟨mem_frontier_inter this.1 hQ.isClosed (hP₂ z hz).le, this.2.ne⟩
    · exact ⟨mem_frontier_inter (hWu z hz).1 hQ.isClosed (hW' z hz).le, (hWu z hz).2.ne'⟩
  have el : Q ∩ lowerSide n' b' = Q ∩ lowerSide n b ∩ lowerSide n' b' :=
    Set.ext fun z => ⟨fun hz => ⟨⟨hz.1, (low z hz.1 hz.2).le⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  have eu : Q ∩ upperSide n' b' ∩ upperSide n b = Q ∩ upperSide n b :=
    Set.ext fun z => ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, (hup z hz.1 hz.2).le⟩, hz.2⟩⟩
  refine ⟨P₁, X₁, P₂ ++ W ++ P₃, A₁, w, IsCutLegs.of_isCcwList hQ hn' ho hs' ht' hsb' htb'
    (hto'.trans hos') hX₁i (fun z hz => ?_) hc₁.ascending ?_, el ▸ hA₁,
    u₂.hasValue (hcw.hasValue_glue (by rw [inter_right_comm]; exact u₁.hasValue hA₂)
      (eu.symm ▸ h₂)), u⟩
  · simp only [List.mem_append] at hz
    rcases hz with hz | (hz | hz) | hz
    · exact ⟨(hPV z (List.mem_append_left _ (List.mem_append_right _ hz))).1, (hP₁ z hz).ne⟩
    · exact ⟨(hPV z (List.mem_append_right _ hz)).1, (hP₂ z hz).ne'⟩
    · exact ⟨(hWu z hz).1, (hW' z hz).ne'⟩
    · exact ⟨(hPV z (List.mem_append_left _ (List.mem_append_left _ hz))).1, (hP₃ z hz).ne'⟩
  · have := IsCcwList.append_comm (U := s :: P₃.map Leg.point) (V := s' :: (P₁.map Leg.point ++
      t' :: (P₂.map Leg.point ++ t :: W.map Leg.point)))
      (by simpa [List.append_assoc] using hcyc)
    refine this.sublist ?_
    simp only [List.map_append, List.cons_append, List.append_assoc]
    exact List.Sublist.cons_cons s' ((List.Sublist.refl _).append (List.Sublist.cons_cons t'
      ((List.Sublist.refl _).append (List.Sublist.cons t ((List.Sublist.refl _).append
        (List.sublist_cons_self s _))))))

end BordismPresentation.StringNets
