/-
An interval of an edge outside a piece completed by straight legs.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Outside
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscInverse
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Paths

/-!
# Intervals completed by legs

An interval of an edge outside a piece, which starts or stops on the frontier, is completed there
by straight legs to points inside, the centres of the legs.  Parametrised by `[0, 1]`, a leg takes
a third of the time and the interval the rest, linearly.

## Main definitions

* `BordismPresentation.StringNets.IsLegCentre`: legs with different centres are disjoint.
* `BordismPresentation.StringNets.newEdge`: the completed interval.

## Main results

* `BordismPresentation.StringNets.newEdge_cases`: its three kinds of points.
* `BordismPresentation.StringNets.eq_of_newEdge_eq`: different intervals give disjoint arcs.
* `BordismPresentation.StringNets.isPLPath_newEdge`: it is piecewise linear.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {S : Type s}

/-- When the interval begins in the parameter of the completed one. -/
noncomputable def joinLo (a : ℝ) : ℝ :=
  if a = 0 then 0 else 1 / 3

/-- When the interval ends in the parameter of the completed one. -/
noncomputable def joinHi (c : ℝ) : ℝ :=
  if c = 1 then 1 else 2 / 3

/-- The time of the interval `[a, c]` at a time of the completed one. -/
noncomputable def joinTime (a c x : ℝ) : ℝ :=
  a + (c - a) / (joinHi c - joinLo a) * (x - joinLo a)

/-- The interval `[a, c]` of the path `γ` completed, where it does not begin or end at an end of
`γ`, by straight segments of the disc `h` to the point `w` reached there from the centre `f w`. -/
noncomputable def newEdge (γ : ℝ → S) (h : ℂ → S) (f : ℂ → ℂ) (a c : ℝ) (x : ℝ) : S :=
  if x < joinLo a then
    h (((1 - 3 * x : ℝ) : ℂ) * f (invFunOn h unitSquare (γ a)) +
      ((3 * x : ℝ) : ℂ) * invFunOn h unitSquare (γ a))
  else if joinHi c < x then
    h (((1 - 3 * (1 - x) : ℝ) : ℂ) * f (invFunOn h unitSquare (γ c)) +
      ((3 * (1 - x) : ℝ) : ℂ) * invFunOn h unitSquare (γ c))
  else γ (joinTime a c x)

/-- Each point of the frontier has a centre inside, and the legs from different centres are
disjoint. -/
structure IsLegCentre (Q : Set ℂ) (f : ℂ → ℂ) : Prop where
  mem_interior : ∀ w ∈ frontier Q, f w ∈ interior Q
  disjoint : ∀ w ∈ frontier Q, ∀ w' ∈ frontier Q, f w ≠ f w' →
    Disjoint (segment ℝ (f w) w) (segment ℝ (f w') w')

theorem IsLegCentre.const {Q : Set ℂ} {z : ℂ} (hz : z ∈ interior Q) :
    IsLegCentre Q fun _ => z :=
  ⟨fun _ _ => hz, fun _ _ _ _ h => absurd rfl h⟩

theorem joinLo_mem (a : ℝ) : joinLo a ∈ Icc (0 : ℝ) (1 / 3) := by
  unfold joinLo; split_ifs <;> norm_num

theorem joinHi_mem (c : ℝ) : joinHi c ∈ Icc (2 / 3 : ℝ) 1 := by
  unfold joinHi; split_ifs <;> norm_num

theorem joinLo_lt_joinHi (a c : ℝ) : joinLo a < joinHi c := by
  linarith [(joinLo_mem a).2, (joinHi_mem c).1]

theorem joinTime_joinLo (a c : ℝ) : joinTime a c (joinLo a) = a := by
  simp [joinTime]

theorem joinTime_joinHi (a c : ℝ) : joinTime a c (joinHi c) = c := by
  rw [joinTime, div_mul_cancel₀ _ (sub_pos.2 (joinLo_lt_joinHi a c)).ne']; ring

theorem strictMono_joinTime {a c : ℝ} (hac : a < c) : StrictMono (joinTime a c) := by
  intro x y hxy
  have := div_pos (sub_pos.2 hac) (sub_pos.2 (joinLo_lt_joinHi a c))
  simp only [joinTime]
  nlinarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S} {G : ColouredGraph C σ U} {Q : Set ℂ}
  {L : List (Leg C)} {p : Fin G.numEdges × ℝ × ℝ}

/-- An end inside an edge, as a point of the frontier of the piece. -/
theorem invFunOn_endTime (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hp : IsOutside G.toGraphData h Q p) {b : Bool} (hb : endTime p b ∈ Ioo (0 : ℝ) 1) :
    invFunOn h unitSquare (G.edge p.1 (endTime p b)) ∈ frontier Q ∧
      h (invFunOn h unitSquare (G.edge p.1 (endTime p b))) = G.edge p.1 (endTime p b) := by
  obtain ⟨w, hw, hwe⟩ := mem_of_mem_breaks (by cases b; exacts [hp.2.1, hp.1]) hb
  rw [← hwe, invFunOn_disc_eq hd (hQ.subset (hQ.frontier_subset hw))]
  exact ⟨hw, rfl⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- An end of an interval is the start or the stop of the edge, or inside it. -/
theorem endTime_cases {G : GraphData C S} {p : Fin G.numEdges × ℝ × ℝ}
    (hp : IsOutside G h Q p) (b : Bool) :
    endTime p b ∈ Ioo (0 : ℝ) 1 ∨ endTime p b = cond b 0 1 := by
  have h1 := breaks_subset _ _ _ _ hp.1
  have h2 := breaks_subset _ _ _ _ hp.2.1
  cases b
  · rcases h2.2.eq_or_lt with e | e
    exacts [.inr e, .inl ⟨h1.1.trans_lt hp.2.2.1, e⟩]
  · rcases h1.1.eq_or_lt with e | e
    exacts [.inr e.symm, .inl ⟨e, hp.2.2.1.trans_le h2.2⟩]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem newEdge_mid {γ : ℝ → S} {f : ℂ → ℂ} {a c x : ℝ} (hx : x ∈ Icc (joinLo a) (joinHi c)) :
    newEdge γ h f a c x = γ (joinTime a c x) := by
  rw [newEdge, if_neg hx.1.not_gt, if_neg hx.2.not_gt]

/-- The straight leg at an end inside an edge, as the first third of a half-edge. -/
theorem newEdge_leg (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hp : IsOutside G.toGraphData h Q p) {b : Bool} (hb : endTime p b ∈ Ioo (0 : ℝ) 1)
    (f : ℂ → ℂ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    newEdge (G.edge p.1) h f p.2.1 p.2.2 (cond b (r / 3) (1 - r / 3)) =
      h (((1 - r : ℝ) : ℂ) * f (invFunOn h unitSquare (G.edge p.1 (endTime p b))) +
        (r : ℂ) * invFunOn h unitSquare (G.edge p.1 (endTime p b))) := by
  have hw := (invFunOn_endTime hd hQ hp hb).2
  cases b
  · have hc : joinHi p.2.2 = 2 / 3 := if_neg hb.2.ne
    have hl : ¬ 1 - r / 3 < joinLo p.2.1 := by linarith [(joinLo_mem p.2.1).2, hr.2]
    rw [cond_false, newEdge, if_neg hl]
    rcases hr.2.eq_or_lt with rfl | h1
    · rw [if_neg (by rw [hc]; norm_num), show (1 : ℝ) - 1 / 3 = joinHi p.2.2 by rw [hc]; norm_num,
        joinTime_joinHi]
      simpa using hw.symm
    · rw [if_pos (by linarith), show 3 * (1 - (1 - r / 3)) = r by ring]
      rfl
  · have hc : joinLo p.2.1 = 1 / 3 := if_neg hb.1.ne'
    rw [cond_true, newEdge]
    rcases hr.2.eq_or_lt with rfl | h1
    · have : ¬ joinHi p.2.2 < 1 / 3 := by linarith [(joinHi_mem p.2.2).1]
      rw [if_neg (by rw [hc]; norm_num), if_neg this,
        show (1 : ℝ) / 3 = joinLo p.2.1 from hc.symm, joinTime_joinLo]
      simpa using hw.symm
    · rw [if_pos (by rw [hc]; linarith), show 3 * (r / 3) = r by ring]
      rfl

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- At an end of the edge the completed interval runs like the edge. -/
theorem newEdge_end {G : GraphData C S} {p : Fin G.numEdges × ℝ × ℝ} (hp : IsOutside G h Q p)
    {b : Bool} (hb : endTime p b = cond b 0 1) (f : ℂ → ℂ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) (p.2.2 - p.2.1)) :
    newEdge (G.edge p.1) h f p.2.1 p.2.2
        (cond b (y * ((joinHi p.2.2 - joinLo p.2.1) / (p.2.2 - p.2.1)))
          (1 - y * ((joinHi p.2.2 - joinLo p.2.1) / (p.2.2 - p.2.1)))) =
      G.edge p.1 (cond b y (1 - y)) := by
  obtain ⟨e, a, c⟩ := p
  have hac : (0 : ℝ) < c - a := sub_pos.2 hp.2.2.1
  have hw := sub_pos.2 (joinLo_lt_joinHi a c)
  simp only at *
  set w := (joinHi c - joinLo a) / (c - a) with hwd
  have hwp : 0 < w := div_pos hw hac
  have hyw : y * w ≤ joinHi c - joinLo a := by
    calc y * w ≤ (c - a) * w := mul_le_mul_of_nonneg_right hy.2 hwp.le
      _ = _ := by rw [hwd, mul_div_cancel₀ _ hac.ne']
  have hy0 : 0 ≤ y * w := mul_nonneg hy.1 hwp.le
  have key : (c - a) / (joinHi c - joinLo a) * (y * w) = y := by rw [hwd]; field_simp
  cases b
  · have hc : c = 1 := hb
    have hcH : joinHi c = 1 := if_pos hc
    rw [cond_false, cond_false, newEdge_mid ⟨by linarith, by linarith⟩]
    congr 1
    rw [joinTime, show 1 - y * w - joinLo a = joinHi c - joinLo a - y * w by rw [hcH]; ring,
      mul_sub, div_mul_cancel₀ _ hw.ne', key, hc]
    ring
  · have ha : a = 0 := hb
    have haL : joinLo a = 0 := if_pos ha
    rw [cond_true, cond_true, newEdge_mid ⟨by linarith, by linarith⟩]
    congr 1
    rw [joinTime, haL, sub_zero, sub_zero]
    rw [haL, sub_zero] at key
    rw [key, ha, zero_add]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Times of the completed interval. -/
theorem time_cases {G : GraphData C S} {p : Fin G.numEdges × ℝ × ℝ} (hp : IsOutside G h Q p)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x ∈ Ioo (joinLo p.2.1) (joinHi p.2.2) ∨
      (∃ b, endTime p b ∈ Ioo (0 : ℝ) 1 ∧ ∃ r ∈ Icc (0 : ℝ) 1, x = cond b (r / 3) (1 - r / 3)) ∨
      ∃ b, endTime p b = cond b 0 1 ∧ x = cond b 0 1 := by
  by_cases hl : x ≤ joinLo p.2.1
  · rcases endTime_cases hp true with h | h
    · have : joinLo p.2.1 = 1 / 3 := if_neg h.1.ne'
      exact .inr (.inl ⟨true, h, 3 * x, ⟨by linarith [hx.1], by linarith⟩, by simp⟩)
    · have : joinLo p.2.1 = 0 := if_pos h
      exact .inr (.inr ⟨true, h, le_antisymm (this ▸ hl) hx.1⟩)
  by_cases hh : joinHi p.2.2 ≤ x
  · rcases endTime_cases hp false with h | h
    · have : joinHi p.2.2 = 2 / 3 := if_neg h.2.ne
      exact .inr (.inl ⟨false, h, 3 * (1 - x), ⟨by linarith [hx.2], by linarith⟩, by simp⟩)
    · have : joinHi p.2.2 = 1 := if_pos h
      exact .inr (.inr ⟨false, h, le_antisymm hx.2 (this ▸ hh)⟩)
  exact .inl ⟨not_le.1 hl, not_le.1 hh⟩

/-- **The points of a completed interval**: outside, on a leg, or an end of the edge outside. -/
theorem newEdge_cases (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hp : IsOutside G.toGraphData h Q p) (f : ℂ → ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (x ∈ Ioo (joinLo p.2.1) (joinHi p.2.2) ∧ joinTime p.2.1 p.2.2 x ∈ Ioo p.2.1 p.2.2 ∧
        newEdge (G.edge p.1) h f p.2.1 p.2.2 x = G.edge p.1 (joinTime p.2.1 p.2.2 x) ∧
        newEdge (G.edge p.1) h f p.2.1 p.2.2 x ∉ h '' Q) ∨
      (∃ b, endTime p b ∈ Ioo (0 : ℝ) 1 ∧ ∃ r ∈ Icc (0 : ℝ) 1, x = cond b (r / 3) (1 - r / 3) ∧
        newEdge (G.edge p.1) h f p.2.1 p.2.2 x =
          h (((1 - r : ℝ) : ℂ) * f (invFunOn h unitSquare (G.edge p.1 (endTime p b))) +
            (r : ℂ) * invFunOn h unitSquare (G.edge p.1 (endTime p b)))) ∨
      ∃ b, endTime p b = cond b 0 1 ∧ x = cond b 0 1 ∧
        newEdge (G.edge p.1) h f p.2.1 p.2.2 x = G.edge p.1 (cond b 0 1) := by
  rcases time_cases hp hx with h1 | ⟨b, hb, r, hr, rfl⟩ | ⟨b, hb, rfl⟩
  · have ht : joinTime p.2.1 p.2.2 x ∈ Ioo p.2.1 p.2.2 :=
      ⟨(joinTime_joinLo p.2.1 p.2.2).symm.trans_lt (strictMono_joinTime hp.2.2.1 h1.1),
        (strictMono_joinTime hp.2.2.1 h1.2).trans_eq (joinTime_joinHi _ _)⟩
    exact .inl ⟨h1, ht, newEdge_mid (Ioo_subset_Icc_self h1),
      newEdge_mid (γ := G.edge p.1) (h := h) (f := f) (Ioo_subset_Icc_self h1) ▸ (hp.2.2.2 _ ht).2⟩
  · exact .inr (.inl ⟨b, hb, r, hr, rfl, newEdge_leg hd hQ hp hb f hr⟩)
  · refine .inr (.inr ⟨b, hb, rfl, ?_⟩)
    have h0 := newEdge_end hp hb f (y := 0) ⟨le_rfl, (sub_pos.2 hp.2.2.1).le⟩
    cases b <;> simpa using h0

/-- The leg of an end lies in the piece. -/
theorem leg_mem (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {f : ℂ → ℂ} (hf : IsLegCentre Q f)
    (hp : IsOutside G.toGraphData h Q p) {b : Bool} (hb : endTime p b ∈ Ioo (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    ((1 - r : ℝ) : ℂ) * f (invFunOn h unitSquare (G.edge p.1 (endTime p b))) +
      (r : ℂ) * invFunOn h unitSquare (G.edge p.1 (endTime p b)) ∈ Q :=
  have hw := (invFunOn_endTime hd hQ hp hb).1
  hQ.segment_subset (hf.mem_interior _ hw) hw (mem_segment_iff_exists.2 ⟨r, hr, rfl⟩)

/-- Two legs meet at their centre only. -/
theorem leg_inj (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hP : HasLegs G.toGraphData h Q L)
    {f : ℂ → ℂ} (hf : IsLegCentre Q f) {p' : Fin G.numEdges × ℝ × ℝ}
    (hp : IsOutside G.toGraphData h Q p) (hp' : IsOutside G.toGraphData h Q p') {b b' : Bool}
    (hb : endTime p b ∈ Ioo (0 : ℝ) 1) (hb' : endTime p' b' ∈ Ioo (0 : ℝ) 1) {r r' : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (e : ((1 - r : ℝ) : ℂ) * f (invFunOn h unitSquare (G.edge p.1 (endTime p b))) +
        (r : ℂ) * invFunOn h unitSquare (G.edge p.1 (endTime p b)) =
      ((1 - r' : ℝ) : ℂ) * f (invFunOn h unitSquare (G.edge p'.1 (endTime p' b'))) +
        (r' : ℂ) * invFunOn h unitSquare (G.edge p'.1 (endTime p' b'))) :
    p = p' ∧ b = b' ∧ r = r' := by
  obtain ⟨hw, hwe⟩ := invFunOn_endTime hd hQ hp hb
  obtain ⟨hw', hwe'⟩ := invFunOn_endTime hd hQ hp' hb'
  set w := invFunOn h unitSquare (G.edge p.1 (endTime p b)) with hwd
  set w' := invFunOn h unitSquare (G.edge p'.1 (endTime p' b')) with hwd'
  have hff : f w' = f w := by
    by_contra hne
    exact disjoint_left.1 (hf.disjoint _ hw _ hw' (Ne.symm hne))
      (mem_segment_iff_exists.2 ⟨r, Ioc_subset_Icc_self hr, rfl⟩)
      (mem_segment_iff_exists.2 ⟨r', hr', e.symm⟩)
  rw [hff] at e
  have hz := hf.mem_interior _ hw
  set z := f w
  have e₁ : r • (w - z) = r' • (w' - z) := by
    simp only [Complex.real_smul]
    push_cast at e
    linear_combination e
  have hwz : w - z ≠ 0 := fun h0 => hw.2 (sub_eq_zero.1 h0 ▸ hz)
  have hww : w = w' := by
    refine eq_of_sameRay hQ.convex hz hw hw' ?_
    have hr0 : r' ≠ 0 := fun h0 => by
      rw [h0, zero_smul, smul_eq_zero] at e₁
      exact e₁.elim hr.1.ne' hwz
    exact .inr (.inr ⟨r, r', hr.1, hr'.1.lt_of_ne hr0.symm, e₁⟩)
  rw [← hww] at e₁
  have hrr : r = r' := smul_left_injective ℝ hwz e₁
  have he : G.edge p.1 (endTime p b) = G.edge p'.1 (endTime p' b') := by rw [← hwe, ← hwe', hww]
  obtain ⟨he₁, he₂⟩ := eq_of_edge_eq G hb (Ioo_subset_Icc_self hb') he
  obtain ⟨a, ha, hc, hae⟩ := exists_leg_of_outside hP hp hb
  obtain ⟨a', ha', hc', hae'⟩ := exists_leg_of_outside hP hp' hb'
  have haa : a = a' := IsLegAt.colour_eq G (hP.isLegAt a ha) (hP.isLegAt a' ha')
    (hd.injOn (hQ.subset (hQ.frontier_subset (hP.mem_frontier a ha)))
      (hQ.subset (hQ.frontier_subset (hP.mem_frontier a' ha'))) (hae.symm.trans (he.trans hae')))
  subst haa
  obtain rfl : b = b' := congrArg Prod.snd (hc.symm.trans hc')
  exact ⟨hp.eq_of_endTime hp' he₁.symm he₂.symm, rfl, hrr⟩

/-- **Completed intervals** are injective inside and disjoint there. -/
theorem eq_of_newEdge_eq (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hP : HasLegs G.toGraphData h Q L) {f : ℂ → ℂ} (hf : IsLegCentre Q f)
    {p' : Fin G.numEdges × ℝ × ℝ} (hp : IsOutside G.toGraphData h Q p)
    (hp' : IsOutside G.toGraphData h Q p') {x x' : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx' : x' ∈ Ioo (0 : ℝ) 1)
    (e : newEdge (G.edge p.1) h f p.2.1 p.2.2 x = newEdge (G.edge p'.1) h f p'.2.1 p'.2.2 x') :
    p = p' ∧ x = x' := by
  rcases newEdge_cases hd hQ hp f (Ioo_subset_Icc_self hx) with
    ⟨-, ht, hv, hn⟩ | ⟨b, hb, r, hr, hxr, hv⟩ | ⟨b, -, hxb, -⟩
  · rcases newEdge_cases hd hQ hp' f (Ioo_subset_Icc_self hx') with
      ⟨-, ht', hv', -⟩ | ⟨b, hb, r, hr, -, hv'⟩ | ⟨b, -, hxb, -⟩
    · rw [hv, hv'] at e
      have hb0 := breaks_subset _ _ _ _ hp.1
      have hb1 := breaks_subset _ _ _ _ hp.2.1
      have hb0' := breaks_subset _ _ _ _ hp'.1
      have hb1' := breaks_subset _ _ _ _ hp'.2.1
      obtain ⟨h1, h2⟩ := eq_of_edge_eq G ⟨hb0.1.trans_lt ht.1, ht.2.trans_le hb1.2⟩
        ⟨hb0'.1.trans ht'.1.le, ht'.2.le.trans hb1'.2⟩ e
      obtain rfl := hp.eq_of_lt hp' h1.symm ht (h2 ▸ ht')
      exact ⟨rfl, (strictMono_joinTime hp.2.2.1).injective h2.symm⟩
    · exact absurd ⟨_, leg_mem hd hQ hf hp' hb hr, (e.trans hv').symm⟩ hn
    · cases b <;> simp [hxb] at hx'
  · have hr0 : 0 < r := by
      rcases hr.1.eq_or_lt with e0 | e0
      · subst e0; cases b <;> simp [hxr] at hx
      · exact e0
    rcases newEdge_cases hd hQ hp' f (Ioo_subset_Icc_self hx') with
      ⟨-, -, -, hn⟩ | ⟨b', hb', r', hr', hxr', hv'⟩ | ⟨b', -, hxb, -⟩
    · exact absurd ⟨_, leg_mem hd hQ hf hp hb hr, hv.symm.trans e⟩ hn
    · rw [hv, hv'] at e
      obtain ⟨rfl, rfl, rfl⟩ := leg_inj hd hQ hP hf hp hp' hb hb' ⟨hr0, hr.2⟩ hr'
        (hd.injOn (hQ.subset (leg_mem hd hQ hf hp hb hr))
          (hQ.subset (leg_mem hd hQ hf hp' hb' hr')) e)
      exact ⟨rfl, hxr.trans hxr'.symm⟩
    · cases b' <;> simp [hxb] at hx'
  · cases b <;> simp [hxb] at hx

/-- A completed interval is a piecewise-linear path. -/
theorem isPLPath_newEdge (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {f : ℂ → ℂ}
    (hf : IsLegCentre Q f) (hp : IsOutside G.toGraphData h Q p) :
    IsPLPath (newEdge (G.edge p.1) h f p.2.1 p.2.2) := by
  set a := p.2.1
  set c := p.2.2
  have hac : a < c := hp.2.2.1
  have hA := joinLo_mem a
  have hB := joinHi_mem c
  have hmid : PL.IsPLMap 𝓘(ℝ, ℂ)
      ((Icc (joinLo a) (joinHi c)).domRestrict (newEdge (G.edge p.1) h f a c)) := by
    refine isPLMap_congr (isPLMap_comp_affine (G.isPLPath p.1)
      (AffineMap.const ℝ ℝ (joinTime a c 0) +
        ((c - a) / (joinHi c - joinLo a)) • AffineMap.id ℝ ℝ) fun x hx => ?_) fun x hx => ?_
    · have e : (AffineMap.const ℝ ℝ (joinTime a c 0) +
          ((c - a) / (joinHi c - joinLo a)) • AffineMap.id ℝ ℝ) x = joinTime a c x := by
        simp [joinTime]; ring
      rw [e]
      exact ⟨(breaks_subset _ _ _ _ hp.1).1.trans ((joinTime_joinLo a c).symm.trans_le
          ((strictMono_joinTime hac).monotone hx.1)),
        (((strictMono_joinTime hac).monotone hx.2).trans_eq (joinTime_joinHi a c)).trans
          (breaks_subset _ _ _ _ hp.2.1).2⟩
    · rw [newEdge_mid hx]
      simp only [comp_apply]
      congr 1
      simp [joinTime]; ring
  -- one leg at each end
  have hend : ∀ b, PL.IsPLMap 𝓘(ℝ, ℂ)
      ((cond b (Icc 0 (joinLo a)) (Icc (joinHi c) 1)).domRestrict
        (newEdge (G.edge p.1) h f a c)) := by
    intro b
    rcases endTime_cases hp b with hb | hb
    · have hseg := fun (A : ℝ →ᵃ[ℝ] ℝ) (P : Set ℝ) (hA : MapsTo A P (Icc 0 1)) =>
        have hw := (invFunOn_endTime hd hQ hp hb).1
        isPLMap_segment hd (m := f (invFunOn h unitSquare (G.edge p.1 (endTime p b))))
          (z := invFunOn h unitSquare (G.edge p.1 (endTime p b)))
          ((hQ.segment_subset (hf.mem_interior _ hw) hw).trans hQ.subset) A hA
      cases b
      · have hc : joinHi c = 2 / 3 := if_neg hb.2.ne
        refine isPLMap_congr (hseg (AffineMap.const ℝ ℝ 3 + (-3 : ℝ) • AffineMap.id ℝ ℝ) _
          fun x hx => ?_) fun x hx => ?_
        · simp only [cond_false, mem_Icc, hc] at hx
          constructor <;> simp <;> linarith
        · simp only [cond_false, mem_Icc, hc] at hx
          have h3 : (3 : ℝ) + -3 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have := newEdge_leg hd hQ hp hb f h3
          rw [cond_false, show 1 - (3 + -3 * x) / 3 = x by ring] at this
          simpa using this
      · have hc : joinLo a = 1 / 3 := if_neg hb.1.ne'
        refine isPLMap_congr (hseg ((3 : ℝ) • AffineMap.id ℝ ℝ) _ fun x hx => ?_) fun x hx => ?_
        · simp only [cond_true, mem_Icc, hc] at hx
          constructor <;> simp <;> linarith
        · simp only [cond_true, mem_Icc, hc] at hx
          have h3 : 3 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have := newEdge_leg hd hQ hp hb f h3
          rw [cond_true, show 3 * x / 3 = x by ring] at this
          simpa using this
    · refine isPLMap_congr (isPLMap_comp_affine hmid (AffineMap.id ℝ ℝ) fun x hx => ?_)
        fun x _ => rfl
      cases b
      · have hc : joinHi c = 1 := if_pos hb
        simp only [cond_false, mem_Icc] at hx
        exact ⟨by simp; linarith [hA.2, hB.1], by simpa [hc] using hx.2⟩
      · have hc : joinLo a = 0 := if_pos hb
        simp only [cond_true, mem_Icc] at hx
        exact ⟨by simpa [hc] using hx.1, by simp; linarith [hA.2, hB.1]⟩
  have h01 : Icc (0 : ℝ) 1 = Icc 0 (joinLo a) ∪ Icc (joinLo a) (joinHi c) ∪ Icc (joinHi c) 1 := by
    rw [Icc_union_Icc_eq_Icc hA.1 (joinLo_lt_joinHi a c).le,
      Icc_union_Icc_eq_Icc (hA.1.trans (joinLo_lt_joinHi a c).le) hB.2]
  rw [IsPLPath, h01]
  exact isPLMap_union (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    (isPLMap_union isClosed_Icc isClosed_Icc (hend true) hmid) (hend false)

end BordismPresentation.StringNets
