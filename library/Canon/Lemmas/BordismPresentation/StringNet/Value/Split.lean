import Canon.Lemmas.BordismPresentation.StringNet.Forest.Uniqueness
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Value.Splits

/-!
# Every value is split by every generic line

A value of a piece is split by each line through the interior that avoids finitely many points.
At the leaves of a derivation the sides of the line have values, and the composite is the value
as forests have one value; a composite of two split values is split.

## Main result

* `BordismPresentation.StringNets.exists_split`: all but finitely many lines split a value.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate Topology

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- A piece without interior carries the empty value only. -/
theorem eq_of_interior_eq_empty {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hi : interior Q = ∅) (hv : HasValue G h Q L c) :
    (⟨L, c⟩ : Σ L : List (Leg C), legCalculus.Val L) = ⟨[], 𝟙 (𝟙_ C)⟩ := by
  induction hv with
  | empty _ => rfl
  | vertex v m he hs => exact absurd hs.1 (hi ▸ notMem_empty m)
  | strand e p m q φ χ hm => exact absurd hm (hi ▸ notMem_empty m)
  | rotate _ ih => exact absurd (congrArg (fun x => List.length x.1) (ih hi)) (by simp)
  | cut n b h₁ h₂ hn hX hVW _ hex =>
    obtain ⟨m, hm, -⟩ := hex
    exact absurd hm (hi ▸ notMem_empty m)

/-- A composite along no legs with the empty value. -/
theorem glue_nil_unit {U : List (Leg C)} (a : legCalculus.Val (U ++ [])) :
    legCalculus.glue U [] [] a (𝟙 (𝟙_ C)) = a :=
  legCalculus.glue_idv U [] a

/-- A composite along no legs of the empty value is turned to the other value. -/
theorem turned_glue_unit {W : List (Leg C)} (b : legCalculus.Val W) :
    Turned ⟨W, b⟩ ⟨[] ++ W, legCalculus.glue [] [] W (𝟙 (𝟙_ C)) b⟩ := by
  obtain ⟨a', b', t₁, t₂, t⟩ := turned_glue_comm (U := []) (X := []) (V := W) (𝟙 (𝟙_ C)) b
  obtain rfl : 𝟙 (𝟙_ C) = b' := Turned.eq List.nodup_nil t₂
  exact t₁.trans ((glue_nil_unit a').symm ▸ t.symm)

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ} {n n' : ℂ} {b b' : ℝ}

omit [PivotalCategoryB C] [T2Space S] in
/-- An edge through the frontier of a piece with legs is not wholly in the piece. -/
theorem not_image_subset_of_mem_frontier (G : ColouredGraph C σ U') {L : List (Leg C)}
    (H : HasLegs G.toGraphData h Q L) {e : Fin G.numEdges} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ frontier Q) (he : G.edge e τ = h z) :
    ¬ G.edge e '' Icc 0 1 ⊆ h '' Q := by
  intro hwhole
  obtain ⟨x, hx, rfl⟩ := H.exists_leg z hz (.inr (mem_iUnion.2 ⟨e, τ, hτ, he⟩))
  obtain ⟨e', τ', hτ', he', -, hev⟩ := H.isLegAt x hx
  obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ' hτ (he'.trans he.symm)
  have hin : ∀ᶠ t in 𝓝[≠] τ, t < τ ↔ x.colour.2 = true := by
    filter_upwards [hev, nhdsWithin_le_nhds (Icc_mem_nhds hτ'.1 hτ'.2)] with t ht htI
    exact ht.1 (hwhole ⟨t, htI, rfl⟩)
  obtain ⟨t₁, h₁, ht₁⟩ := ((hin.filter_mono (nhdsLT_le_nhdsNE τ)).and self_mem_nhdsWithin).exists
  obtain ⟨t₂, h₂, ht₂⟩ := ((hin.filter_mono (nhdsGT_le_nhdsNE τ)).and self_mem_nhdsWithin).exists
  exact (lt_asymm (h₂.2 (h₁.1 ht₁))) ht₂

/-- A forest's value is split by every line that avoids finitely many points. -/
theorem exists_split_of_forest (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hone : ∀ v w, G.vertex v ∈ h '' Q → G.vertex w ∈ h '' Q → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData h Q L c) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ (n : ℂ) (b : ℝ), n ≠ 0 →
      (∃ m ∈ interior Q, (conj n * m).re = b) → (∀ z ∈ B, (conj n * z).re ≠ b) →
        SplitsAt G.toGraphData h Q n b ⟨L, c⟩ := by
  obtain ⟨B, hB, hsides⟩ := exists_badPoints G hd
  refine ⟨B ∪ {z | ∃ x ∈ L, x.point = z}, hB.union ?_, fun n b hn hl hoff => ?_⟩
  · exact (L.map Leg.point).finite_toSet.subset fun z hz => List.mem_map.2 hz
  have H := hasLegs_of_hasValue G hd hv hQ
  have hi : (interior Q).Nonempty := hl.imp fun m hm => hm.1
  have hfr : ∀ z ∈ frontier Q, h z ∈ G.support → (conj n * z).re ≠ b := fun z hz hzs =>
    hoff z (.inr (H.exists_leg z hz hzs))
  obtain ⟨t₁, t₂⟩ := hsides Q hQ (isTransverse_of_hasLegs G hd hQ hi H) n b hn hl
    (fun z hz => hoff z (.inl hz)) hfr
  obtain ⟨L₁, c₁, h₁⟩ := exists_hasValue G hd (hQ.inter_lowerSide n b) t₁
  obtain ⟨L₂, c₂, h₂⟩ := exists_hasValue G hd (hQ.inter_upperSide n b) t₂
  obtain ⟨V, X, W, a₁, a₂, hc, u₁, u₂, hv'⟩ :=
    exists_cut G hd hQ hn hl hfr (x₁ := ⟨L₁, c₁⟩) (x₂ := ⟨L₂, c₂⟩) h₁ h₂
  obtain ⟨c', t⟩ := exists_turned ((hasLegs_of_hasValue G hd hv' hQ).isRotated G hi H)
    (legCalculus.glue V X W a₁ a₂)
  obtain rfl : c' = c := hasValue_forest_unique hC G hd hQ hone hwhole (t.hasValue hv') hv
  exact ⟨V, X, W, a₁, a₂, hc, u₁.hasValue h₁, u₂.hasValue h₂, t⟩

/-- A line that meets a cut nowhere in the interior splits the composite, if it splits the side
it meets. -/
theorem splitsAt_of_beside (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {m o : ℂ} (hm : m ∈ interior Q) (hmb : (conj n * m).re = b) (ho : o ∈ interior Q)
    (hob : (conj n * o).re < b) (hn' : n' ≠ 0) (hob' : (conj n' * o).re = b')
    (hne : ∀ z ∈ Q, b ≤ (conj n * z).re → (conj n' * z).re ≠ b') {V X W : List (Leg C)}
    {a₁ : legCalculus.Val (V ++ X)} {a₂ : legCalculus.Val (revFlip flipLeg X ++ W)}
    (hc : IsCutLegs Q n b V X W)
    (h₁ : HasValue G.toGraphData h (Q ∩ lowerSide n b) (V ++ X) a₁)
    (h₂ : HasValue G.toGraphData h (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂)
    (hoff : ∀ z ∈ V, (conj n' * z.point).re ≠ b')
    (hs₁ : SplitsAt G.toGraphData h (Q ∩ lowerSide n b) n' b' ⟨V ++ X, a₁⟩) :
    SplitsAt G.toGraphData h Q n' b' ⟨V ++ W, legCalculus.glue V X W a₁ a₂⟩ := by
  have hQu : IsConnected (Q ∩ upperSide n b) :=
    (hQ.inter_upperSide n b).convex.isConnected ⟨m, interior_subset hm, hmb.ge⟩
  have hcont : ContinuousOn (fun z : ℂ => (conj n' * z).re) (Q ∩ upperSide n b) :=
    (Complex.continuous_re.comp (continuous_const.mul continuous_id)).continuousOn
  have side : (∀ z ∈ Q, b ≤ (conj n * z).re → b' < (conj n' * z).re) ∨
      ∀ z ∈ Q, b ≤ (conj n * z).re → (conj n' * z).re < b' := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨x, hx, hxb, hx'⟩, y, hy, hyb, hy'⟩ := hcon
    obtain ⟨z, hz, hzb⟩ := hQu.isPreconnected.intermediate_value ⟨hx, hxb⟩ ⟨hy, hyb⟩ hcont
      ⟨hx', hy'⟩
    exact hne z hz.1 hz.2 hzb
  rcases side with hup | hdown
  · exact splitsAt_of_row G hd hQ hm hmb ho hob hn' hob' hup hc h₁ h₂ hoff hs₁
  · have hio := mem_interior_inter_lowerSide hc.ne_zero ho hob
    have hoff' : ∀ z ∈ V, (conj (-n') * z.point).re ≠ -b' := fun z hz => by
      rw [conj_neg_mul, Complex.neg_re, neg_inj.ne]
      exact hoff z hz
    have hob'' : (conj (-n') * o).re = -b' := by rw [conj_neg_mul, Complex.neg_re, hob']
    have := splitsAt_of_row G hd hQ hm hmb ho hob (neg_ne_zero.2 hn') hob''
      (fun z hz hzb => by rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg (hdown z hz hzb))
      hc h₁ h₂ hoff' (hs₁.neg (hQ.inter_lowerSide n b) ⟨o, hio, hob'⟩
        (hasLegs_of_hasValue G hd h₁ (hQ.inter_lowerSide n b)))
    simpa only [neg_neg] using this.neg hQ ⟨o, ho, hob''⟩
      (hasLegs_of_hasValue G hd (hc.hasValue_glue h₁ h₂) hQ)

/-- A point beyond a line is joined to an interior point before it through an interior point of
the line. -/
theorem exists_mem_interior_line (hQ : IsPiece Q) {x z : ℂ} (hx : x ∈ interior Q) (hz : z ∈ Q)
    (hxb : (conj n * x).re < b) (hzb : b < (conj n * z).re)
    (hxb' : (conj n' * x).re = b') (hzb' : (conj n' * z).re = b') :
    ∃ p ∈ interior Q, (conj n * p).re = b ∧ (conj n' * p).re = b' := by
  set t := (b - (conj n * x).re) / ((conj n * z).re - (conj n * x).re) with ht
  have hd' : 0 < (conj n * z).re - (conj n * x).re := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hd'
  have ht1 : t < 1 := (div_lt_one hd').2 (by linarith)
  refine ⟨(1 - t) • x + t • z,
    hQ.convex.openSegment_interior_closure_subset_interior hx (subset_closure hz)
      ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, ?_, ?_⟩
  · simp only [mul_add, mul_smul_comm, Complex.add_re, Complex.smul_re, smul_eq_mul]
    rw [ht]
    field_simp
    ring
  · simp only [mul_add, mul_smul_comm, Complex.add_re, Complex.smul_re, smul_eq_mul, hxb', hzb']
    ring

/-- A line meeting the interior below a cut, but not the cut inside, meets the closed upper side
nowhere. -/
theorem ne_of_not_cross (hQ : IsPiece Q) {m o s t : ℂ} (H : IsMarkedLine Q n b m s t)
    (ho : o ∈ interior Q) (hob : (conj n * o).re < b) (hob' : (conj n' * o).re = b')
    (hs : (conj n' * s).re ≠ b') (ht : (conj n' * t).re ≠ b')
    (hno : ∀ p ∈ interior Q, (conj n * p).re = b → (conj n' * p).re ≠ b') :
    ∀ z ∈ Q, b ≤ (conj n * z).re → (conj n' * z).re ≠ b' := by
  intro z hz hzb hzb'
  rcases hzb.lt_or_eq with hgt | heq
  · obtain ⟨p, hp, hpb, hpb'⟩ := exists_mem_interior_line hQ ho hz hob hgt hob' hzb'
    exact hno p hp hpb hpb'
  · by_cases hzi : z ∈ interior Q
    · exact hno z hzi heq.symm hzb'
    · rcases H.eq_or_eq hQ ⟨subset_closure hz, hzi⟩ heq.symm with rfl | rfl
      exacts [hs hzb', ht hzb']

/-- A line through an interior point of a cut splits the composite, if it splits both sides. -/
theorem splitsAt_of_meet (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {m o : ℂ} (hmb : (conj n * m).re = b) (hm' : (conj n' * m).re ≠ b')
    (ho : o ∈ interior Q) (hob : (conj n * o).re = b) (hob' : (conj n' * o).re = b')
    {V X W : List (Leg C)}
    {a₁ : legCalculus.Val (V ++ X)} {a₂ : legCalculus.Val (revFlip flipLeg X ++ W)}
    (hc : IsCutLegs Q n b V X W)
    (h₁ : HasValue G.toGraphData h (Q ∩ lowerSide n b) (V ++ X) a₁)
    (h₂ : HasValue G.toGraphData h (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂)
    (hoff : ∀ z ∈ V ++ X ++ W, (conj n' * z.point).re ≠ b')
    (hs₁ : (∃ p ∈ interior (Q ∩ lowerSide n b), (conj n' * p).re = b') →
      SplitsAt G.toGraphData h (Q ∩ lowerSide n b) n' b' ⟨V ++ X, a₁⟩)
    (hs₂ : (∃ p ∈ interior (Q ∩ upperSide n b), (conj n' * p).re = b') →
      SplitsAt G.toGraphData h (Q ∩ upperSide n b) n' b' ⟨revFlip flipLeg X ++ W, a₂⟩) :
    SplitsAt G.toGraphData h Q n' b' ⟨V ++ W, legCalculus.glue V X W a₁ a₂⟩ := by
  have hD0 : cross n n' ≠ 0 := fun e => by
    have h0 := re_conj_mul n' n (m - o)
    rw [show cross n' n = -cross n n' by simp only [cross]; ring, e, mul_sub, mul_sub] at h0
    simp only [Complex.sub_re, hmb, hob, hob', sub_self, mul_zero, neg_zero, zero_mul] at h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact hc.ne_zero (Complex.normSq_eq_zero.1 h0)
    · exact hm' (by linarith)
  obtain ⟨s, hs, t, ht, hsb, htb, hto, hos⟩ := exists_lineEnds hQ hc.ne_zero ho hob
  have H : IsMarkedLine Q n b o s t := ⟨hc.ne_zero, ho, hob, hs, ht, hsb, htb, hto, hos⟩
  have main : ∀ {n'' : ℂ} {b'' : ℝ}, cross n n'' < 0 → (conj n'' * o).re = b'' →
      (∀ z, (conj n'' * z).re = b'' → (conj n' * z).re = b') →
      (∃ p ∈ interior (Q ∩ lowerSide n b), (conj n' * p).re = b') ∧
        ∃ p ∈ interior (Q ∩ upperSide n b), (conj n' * p).re = b' := by
    intro n'' b'' hD ho'' hline
    have hn'' : n'' ≠ 0 := fun e => by simp [e, cross] at hD
    obtain ⟨s', hs', t', ht', hsb', htb', hto', hos'⟩ := exists_lineEnds hQ hn'' ho ho''
    obtain ⟨⟨h1, h2⟩, -⟩ := ends_of_cross hD H
      ⟨hn'', ho, ho'', hs', ht', hsb', htb', hto', hos'⟩
    refine ⟨⟨_, mem_interior_inter_lowerSide hc.ne_zero (midpoint_mem_interior hQ ho ht') ?_,
        hline _ ?_⟩,
      ⟨_, mem_interior_inter_upperSide hc.ne_zero (midpoint_mem_interior hQ ho hs') ?_,
        hline _ ?_⟩⟩ <;> simp only [re_conj_mul_midpoint, hob, ho'', htb', hsb'] <;> linarith
  rcases hD0.lt_or_gt with hD | hD
  · obtain ⟨p₁, p₂⟩ := main hD hob' fun _ => id
    exact splitsAt_of_cross G hd hQ ho hob hob' hD hc h₁ h₂ hoff (hs₁ p₁) (hs₂ p₂)
  · have hD' : cross n (-n') < 0 := by
      simp only [cross, Complex.neg_re, Complex.neg_im] at hD ⊢
      linarith
    have hneg : ∀ z, (conj (-n') * z).re = -b' ↔ (conj n' * z).re = b' := fun z => by
      rw [conj_neg_mul, Complex.neg_re, neg_inj]
    obtain ⟨p₁, p₂⟩ := main hD' ((hneg o).2 hob') fun z => (hneg z).1
    have := splitsAt_of_cross G hd hQ ho hob ((hneg o).2 hob') hD' hc h₁ h₂
      (fun z hz e => hoff z hz ((hneg _).1 e))
      ((hs₁ p₁).neg (hQ.inter_lowerSide n b) p₁
        (hasLegs_of_hasValue G hd h₁ (hQ.inter_lowerSide n b)))
      ((hs₂ p₂).neg (hQ.inter_upperSide n b) p₂
        (hasLegs_of_hasValue G hd h₂ (hQ.inter_upperSide n b)))
    simpa only [neg_neg] using this.neg hQ ⟨o, ho, (hneg o).2 hob'⟩
      (hasLegs_of_hasValue G hd (hc.hasValue_glue h₁ h₂) hQ)

/-- A composite at a cut whose line meets the interior is split, if its sides are. -/
theorem exists_split_of_cut (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) (hl : ∃ m ∈ interior Q, (conj n * m).re = b) {V X W : List (Leg C)}
    {a₁ : legCalculus.Val (V ++ X)} {a₂ : legCalculus.Val (revFlip flipLeg X ++ W)}
    (hc : IsCutLegs Q n b V X W)
    (h₁ : HasValue G.toGraphData h (Q ∩ lowerSide n b) (V ++ X) a₁)
    (h₂ : HasValue G.toGraphData h (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂)
    {B₁ B₂ : Set ℂ} (hB₁ : B₁.Finite) (hB₂ : B₂.Finite)
    (hs₁ : ∀ (n' : ℂ) (b' : ℝ), n' ≠ 0 →
      (∃ p ∈ interior (Q ∩ lowerSide n b), (conj n' * p).re = b') →
      (∀ z ∈ B₁, (conj n' * z).re ≠ b') →
        SplitsAt G.toGraphData h (Q ∩ lowerSide n b) n' b' ⟨V ++ X, a₁⟩)
    (hs₂ : ∀ (n' : ℂ) (b' : ℝ), n' ≠ 0 →
      (∃ p ∈ interior (Q ∩ upperSide n b), (conj n' * p).re = b') →
      (∀ z ∈ B₂, (conj n' * z).re ≠ b') →
        SplitsAt G.toGraphData h (Q ∩ upperSide n b) n' b' ⟨revFlip flipLeg X ++ W, a₂⟩) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ (n' : ℂ) (b' : ℝ), n' ≠ 0 →
      (∃ p ∈ interior Q, (conj n' * p).re = b') → (∀ z ∈ B, (conj n' * z).re ≠ b') →
        SplitsAt G.toGraphData h Q n' b' ⟨V ++ W, legCalculus.glue V X W a₁ a₂⟩ := by
  obtain ⟨m, s, t, H⟩ := exists_markedLine hQ hc.ne_zero hl
  refine ⟨B₁ ∪ B₂ ∪ {z | ∃ x ∈ V ++ X ++ W, x.point = z} ∪ {m, s, t},
    ((hB₁.union hB₂).union ?_).union (toFinite _), fun n' b' hn' ⟨o, ho, hob'⟩ hB => ?_⟩
  · exact ((V ++ X ++ W).map Leg.point).finite_toSet.subset fun z hz => List.mem_map.2 hz
  have hoff : ∀ z ∈ V ++ X ++ W, (conj n' * z.point).re ≠ b' := fun z hz =>
    hB _ (.inl (.inr ⟨z, hz, rfl⟩))
  have hb₁ : ∀ z ∈ B₁, (conj n' * z).re ≠ b' := fun z hz => hB z (.inl (.inl (.inl hz)))
  have hb₂ : ∀ z ∈ B₂, (conj n' * z).re ≠ b' := fun z hz => hB z (.inl (.inl (.inr hz)))
  by_cases hx : ∃ p ∈ interior Q, (conj n * p).re = b ∧ (conj n' * p).re = b'
  · obtain ⟨p, hp, hpb, hpb'⟩ := hx
    exact splitsAt_of_meet G hd hQ H.mem_line (hB m (.inr (.inl rfl))) hp hpb hpb' hc h₁ h₂
      hoff (fun e => hs₁ n' b' hn' e hb₁) fun e => hs₂ n' b' hn' e hb₂
  have hno : ∀ p ∈ interior Q, (conj n * p).re = b → (conj n' * p).re ≠ b' :=
    fun p hp hpb hpb' => hx ⟨p, hp, hpb, hpb'⟩
  have hs' : (conj n' * s).re ≠ b' := hB s (.inr (.inr (.inl rfl)))
  have ht' : (conj n' * t).re ≠ b' := hB t (.inr (.inr (.inr rfl)))
  have hne : (conj n * o).re ≠ b := fun e => hno o ho e hob'
  rcases hne.lt_or_gt with hob | hob
  · exact splitsAt_of_beside G hd hQ H.mem_interior H.mem_line ho hob hn' hob'
      (ne_of_not_cross hQ H ho hob hob' hs' ht' hno) hc h₁ h₂
      (fun z hz => hoff z (List.mem_append_left _ (List.mem_append_left _ hz)))
      (hs₁ n' b' hn' ⟨o, mem_interior_inter_lowerSide hc.ne_zero ho hob, hob'⟩ hb₁)
  · -- the cut read in the other direction
    have HL := hasLegs_of_hasValue G hd (hc.hasValue_glue h₁ h₂) hQ
    have hcn := hc.neg hQ hl HL.mem_frontier HL.nodup
    have hneg : ∀ z, (conj (-n) * z).re = -(conj n * z).re := fun z => by
      rw [conj_neg_mul, Complex.neg_re]
    obtain ⟨a', b'', t₁, t₂, tg⟩ := turned_glue_comm a₁ a₂
    have hob₂ : (conj (-n) * o).re < -b := by rw [hneg]; exact neg_lt_neg hob
    refine (splitsAt_of_beside G hd hQ H.mem_interior (by rw [hneg, H.mem_line]) ho hob₂ hn' hob'
      (ne_of_not_cross hQ H.neg ho hob₂ hob' ht' hs' fun p hp hpb =>
        hno p hp (by rw [hneg, neg_inj] at hpb; exact hpb)) hcn
      (a₁ := a') (a₂ := b'') ?_ ?_
      (fun z hz => hoff z (List.mem_append_right _ hz)) ?_).turned tg.symm
    · rw [lowerSide_neg]
      exact t₁.hasValue h₂
    · rw [upperSide_neg]
      exact t₂.hasValue h₁
    · rw [lowerSide_neg]
      exact (hs₂ n' b' hn' ⟨o, mem_interior_inter_upperSide hc.ne_zero ho hob, hob'⟩ hb₂).turned t₁

/-- A piece on whose interior a linear function is below a number is below it. -/
theorem subset_lowerSide_of_interior (hQ : IsPiece Q) (hi : (interior Q).Nonempty)
    (hlt : ∀ z ∈ interior Q, (conj n * z).re < b) : Q ⊆ lowerSide n b := by
  intro z hz
  have := hQ.convex.closure_interior_eq_closure_of_nonempty_interior hi ▸ subset_closure hz
  exact closure_minimal (fun y hy => (hlt y hy).le) (isClosed_lowerSide n b) this

/-- **Every value is split by all lines but those through finitely many points.** -/
theorem exists_split (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData h Q L c) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ (n : ℂ) (b : ℝ), n ≠ 0 →
      (∃ m ∈ interior Q, (conj n * m).re = b) → (∀ z ∈ B, (conj n * z).re ≠ b) →
        SplitsAt G.toGraphData h Q n b ⟨L, c⟩ := by
  induction hv with
  | empty hdis =>
    exact exists_split_of_forest hC G hd hQ
      (fun v _ hv _ => absurd hv (disjoint_left.1 hdis (.inl ⟨v, rfl⟩)))
      (fun e he => disjoint_left.1 hdis (.inr (mem_iUnion.2 ⟨e, 0, by simp, rfl⟩))
        (he ⟨0, by simp, rfl⟩))
      (HasValue.empty hdis)
  | @vertex Q L v m he hs =>
    have H := hasLegs_of_hasValue G hd (HasValue.vertex v m he hs) hQ
    obtain ⟨-, hq, hlen, -, hψ, hone, -⟩ := id hs
    refine exists_split_of_forest hC G hd hQ (fun u w hu hw => (hone u hu).trans (hone w hw).symm)
      (fun e hwhole => ?_) (HasValue.vertex v m he hs)
    have hsrc : G.source e = v := hone _ (by rw [← G.edge_zero]; exact hwhole ⟨0, by simp, rfl⟩)
    obtain ⟨i, hi, hie⟩ :=
      List.getElem_of_mem ((G.mem_halfEdges v (e, true)).2 (by simpa using hsrc))
    obtain ⟨ψ, -, -, -, hψI, hgerm⟩ := hψ i _ _ (List.getElem?_eq_getElem hi |>.trans (by rw [hie]))
      (List.getElem?_eq_getElem (l := L.map Leg.point) (by rw [hlen]; exact hi))
    have hz := hq _ (List.getElem_mem (l := L.map Leg.point) (n := i) (by rw [hlen]; exact hi))
    exact not_image_subset_of_mem_frontier G H (hψI ⟨zero_le_one, le_rfl⟩) hz
      (by simpa [GraphData.germ] using hgerm 1 ⟨zero_le_one, le_rfl⟩) hwhole
  | strand e p m q φ χ hm hp hq hj hφ hφc hφI hχ hχc hχI hon hsub hdis =>
    refine exists_split_of_forest hC G hd hQ
      (fun v _ hv _ => absurd hv (disjoint_left.1 hdis ⟨v, rfl⟩)) (fun e he => ?_)
      (HasValue.strand e p m q φ χ hm hp hq hj hφ hφc hφI hχ hχc hχI hon hsub hdis)
    exact disjoint_left.1 hdis ⟨G.source e, rfl⟩
      (G.edge_zero e ▸ he ⟨0, by simp, rfl⟩)
  | @rotate Q a L c hv ih =>
    obtain ⟨B, hB, hB'⟩ := ih hQ
    refine ⟨B, hB, fun n b hn hl hb => (hB' n b hn hl hb).turned ⟨[a], L, c, rfl, ?_⟩⟩
    rw [legCalculus_rot_singleton]
  | @cut Q n b V X W L₁ L₂ c₁ c₂ e₁ e₂ hn hX hVW hord hex hv₁ hv₂ ih₁ ih₂ =>
    subst e₁ e₂
    obtain ⟨B₁, hB₁, hs₁⟩ := ih₁ (hQ.inter_lowerSide n b)
    obtain ⟨B₂, hB₂, hs₂⟩ := ih₂ (hQ.inter_upperSide n b)
    have hc : IsCutLegs Q n b V X W := ⟨hn, hX, hVW, hord, hex⟩
    have hval : legCalculus.glue V X W c₁ c₂ = glueLines (V.map Leg.colour) (X.map Leg.colour)
        (W.map Leg.colour) (c₁ ≫ castLine (by simp))
          (c₂ ≫ castLine (by simp [Function.comp_def])) ≫ castLine (by simp) := by
      show lineCalculus.cast _ (glueLines (V.map Leg.colour) (X.map Leg.colour)
        (W.map Leg.colour) (lineCalculus.cast _ c₁) (lineCalculus.cast _ c₂)) = _
      simp only [lineCalculus_cast]
      erw [lineCalculus_cast]
    rw [← hval]
    by_cases hl : ∃ p ∈ interior Q, (conj n * p).re = b
    · exact exists_split_of_cut G hd hQ hl hc hv₁ hv₂ hB₁ hB₂ hs₁ hs₂
    -- the line misses the interior
    obtain ⟨m, hm, -⟩ := id hex
    obtain rfl : X = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => hl ⟨_, hX x hx⟩
    have hcont : ContinuousOn (fun z : ℂ => (conj n * z).re) (interior Q) :=
      (Complex.continuous_re.comp (continuous_const.mul continuous_id)).continuousOn
    have side : (∀ z ∈ interior Q, (conj n * z).re < b) ∨
        ∀ z ∈ interior Q, b < (conj n * z).re := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨x, hx, hxb⟩, y, hy, hyb⟩ := hcon
      exact hl (hQ.convex.interior.isPreconnected.intermediate_value hy hx hcont ⟨hyb, hxb⟩)
    rcases side with hlt | hgt
    · have hsub := subset_lowerSide_of_interior hQ ⟨m, hm⟩ hlt
      have hsame : Q ∩ lowerSide n b = Q := inter_eq_left.2 hsub
      obtain ⟨rfl, hc₂⟩ := Sigma.mk.inj_iff.1 (eq_of_interior_eq_empty (eq_empty_of_forall_notMem
        fun z hz => by
          rw [interior_inter] at hz
          exact (hlt z hz.1).not_ge
            (show b ≤ (conj n * z).re from interior_subset (s := upperSide n b) hz.2))
        hv₂)
      obtain rfl := eq_of_heq hc₂
      refine ⟨B₁, hB₁, fun n' b' hn' hl' hb => ?_⟩
      have := hs₁ n' b' hn' (by rw [← hsame] at hl'; exact hl') hb
      change SplitsAt G.toGraphData h (Q ∩ lowerSide n b) n' b' ⟨V ++ [], c₁⟩ at this
      rw [hsame] at this
      convert this using 2
      exact Sigma.ext rfl (heq_of_eq (glue_nil_unit c₁))
    · have hsub : Q ⊆ upperSide n b := by
        rw [upperSide_eq_lowerSide]
        exact subset_lowerSide_of_interior hQ ⟨m, hm⟩ fun z hz => by
          rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg (hgt z hz)
      have hsame : Q ∩ upperSide n b = Q := inter_eq_left.2 hsub
      obtain ⟨hV, hc₁⟩ := Sigma.mk.inj_iff.1 (eq_of_interior_eq_empty (eq_empty_of_forall_notMem
        fun z hz => by
          rw [interior_inter] at hz
          exact (hgt z hz.1).not_ge
            (show (conj n * z).re ≤ b from interior_subset (s := lowerSide n b) hz.2))
        hv₁)
      rw [List.append_nil] at hV
      subst hV
      obtain rfl := eq_of_heq hc₁
      refine ⟨B₂, hB₂, fun n' b' hn' hl' hb => ?_⟩
      have := hs₂ n' b' hn' (by rw [← hsame] at hl'; exact hl') hb
      change SplitsAt G.toGraphData h (Q ∩ upperSide n b) n' b' ⟨W, c₂⟩ at this
      rw [hsame] at this
      exact this.turned (turned_glue_unit c₂)

end BordismPresentation.StringNets
