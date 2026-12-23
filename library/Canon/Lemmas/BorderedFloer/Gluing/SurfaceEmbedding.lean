/-
The glued surface embedded through embeddings of the two punctured surfaces.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Diagram
import Canon.Lemmas.BorderedFloer.Gluing.PieceEmbedding

/-!
# The glued surface in a space

Two punctured surfaces in a space run out to one circle along the angles of their turns, in
opposite directions.  Each piece, pushed out to that circle along the turns interpolated as the
curves of the neck, gives an embedding of the glued surface, under which the glued arcs are the
arcs of both diagrams with the points of the circle between them.

## Main definitions

* `BorderedFloer.Gluing.neckTurn`: the interpolated turn.
* `BorderedFloer.Gluing.IsGluedEmbedding`: the properties of the embedding.

## Main results

* `BorderedFloer.Gluing.exists_isGluedEmbedding`: the embedding.
* `BorderedFloer.Gluing.IsGluedEmbedding.image_gluedArc`: the glued arcs.
-/

open scoped Real Topology
open Set Metric Function MonotoneInterpolation

noncomputable section

namespace BorderedFloer.Gluing

/-- From the turn `a₁` of the first diagram to the turn `a₂` of the second, read backwards, at the
radius `r` of the first chart. -/
def neckTurn (a₁ a₂ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  (1 - bend r) * a₁ t + bend r * (-(a₂ (1 - t)) - 2 * π)

/-- The same at the radius `r` of the second chart. -/
def neckTurn' (a₁ a₂ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  -(neckTurn a₁ a₂ (1 / (16 * r)) (1 - t)) - 2 * π

theorem continuous_bend : Continuous bend :=
  continuous_const.sub (contDiff_switch (3 / 16) (3 / 8)).continuous

private theorem flip_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

section

variable {a₁ a₂ : ℝ → ℝ} (h₁ : a₁ 0 = 0 ∧ a₁ 1 = -(2 * π)) (h₂ : a₂ 0 = 0 ∧ a₂ 1 = -(2 * π))

include h₁ h₂

theorem neckTurn_zero (r : ℝ) : neckTurn a₁ a₂ r 0 = 0 := by
  rw [neckTurn, h₁.1, sub_zero, h₂.2]; ring

theorem neckTurn_one (r : ℝ) : neckTurn a₁ a₂ r 1 = -(2 * π) := by
  rw [neckTurn, h₁.2, sub_self, h₂.1]; ring

theorem neckTurn'_zero (r : ℝ) : neckTurn' a₁ a₂ r 0 = 0 := by
  rw [neckTurn', sub_zero, neckTurn_one h₁ h₂]; ring

theorem neckTurn'_one (r : ℝ) : neckTurn' a₁ a₂ r 1 = -(2 * π) := by
  rw [neckTurn', sub_self, neckTurn_zero h₁ h₂]; ring

end

section

variable {a₁ a₂ : ℝ → ℝ} (h₁ : StrictAntiOn a₁ (Icc 0 1)) (h₂ : StrictAntiOn a₂ (Icc 0 1))

include h₁ h₂

theorem neckTurn_strictAntiOn (r : ℝ) : StrictAntiOn (neckTurn a₁ a₂ r) (Icc 0 1) := by
  intro t ht t' ht' hlt
  obtain ⟨h0, h1⟩ := bend_mem r
  have ha := h₁ ht ht' hlt
  have hb := h₂ (flip_mem ht') (flip_mem ht) (by linarith)
  simp only [neckTurn]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith

theorem neckTurn'_strictAntiOn (r : ℝ) : StrictAntiOn (neckTurn' a₁ a₂ r) (Icc 0 1) := by
  intro t ht t' ht' hlt
  have := neckTurn_strictAntiOn h₁ h₂ (1 / (16 * r)) (flip_mem ht') (flip_mem ht) (by linarith)
  simp only [neckTurn']
  linarith

end

/-- The neck turns are continuous. -/
theorem continuousOn_neckTurn {a₁ a₂ : ℝ → ℝ} (h₁ : ContinuousOn a₁ (Icc 0 1))
    (h₂ : ContinuousOn a₂ (Icc 0 1)) :
    ContinuousOn (uncurry (neckTurn a₁ a₂)) (univ ×ˢ Icc 0 1) := by
  have hb : ContinuousOn (fun v : ℝ × ℝ => bend v.1) (univ ×ˢ Icc 0 1) :=
    (continuous_bend.comp continuous_fst).continuousOn
  refine ((continuousOn_const.sub hb).mul (h₁.comp continuousOn_snd fun v hv => hv.2)).add
    (hb.mul (((h₂.comp (continuousOn_const.sub continuousOn_snd) fun v hv => flip_mem hv.2)).neg.sub
      continuousOn_const))

theorem continuousOn_neckTurn' {a₁ a₂ : ℝ → ℝ} (h₁ : ContinuousOn a₁ (Icc 0 1))
    (h₂ : ContinuousOn a₂ (Icc 0 1)) :
    ContinuousOn (uncurry (neckTurn' a₁ a₂)) (Icc (1 / 4) (1 / 2) ×ˢ Icc 0 1) := by
  refine (((continuousOn_neckTurn h₁ h₂).comp (ContinuousOn.prodMk
    (continuousOn_const.div (continuousOn_const.mul continuousOn_fst) fun v hv => ?_)
    (continuousOn_const.sub continuousOn_snd)) fun v hv => ⟨mem_univ _, flip_mem hv.2⟩).neg.sub
    continuousOn_const)
  exact mul_ne_zero (by norm_num) (ne_of_gt (show 0 < v.1 by linarith [hv.1.1]))

/-- A neck turn is continuous. -/
theorem continuousOn_neckTurn_right {a₁ a₂ : ℝ → ℝ} (h₁ : ContinuousOn a₁ (Icc 0 1))
    (h₂ : ContinuousOn a₂ (Icc 0 1)) (r : ℝ) : ContinuousOn (neckTurn a₁ a₂ r) (Icc 0 1) :=
  (continuousOn_const.mul h₁).add (continuousOn_const.mul
    ((h₂.comp (continuousOn_const.sub continuousOn_id) fun _ ht => flip_mem ht).neg.sub
      continuousOn_const))

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W) {M : Type*} [TopologicalSpace M]

/-- The middle of the side `q`, as a proportion of the whole turn. -/
def middle (q : Fin (4 * k)) : ℝ := ((q : ℝ) + 1 / 2) / (4 * k)

theorem middle_mem (q : Fin (4 * k)) : middle q ∈ Icc (0 : ℝ) 1 := by
  have h : (q : ℝ) + 1 ≤ 4 * k := by exact_mod_cast q.2
  have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem middle_rev (q : Fin (4 * k)) : middle q.rev = 1 - middle q := by
  have h : (q.rev : ℕ) + q + 1 = 4 * k := by rw [Fin.val_rev]; omega
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at h'
  have hk : (k : ℝ) ≠ 0 := by
    have := q.2
    exact_mod_cast show k ≠ 0 by omega
  rw [middle, middle, show ((q.rev : ℕ) : ℝ) = 4 * k - q - 1 by linarith]
  field_simp
  ring

theorem turn_middle {m : ℕ} {Z : PointedMatchedCircle m} {H : AnalyticBorderedDiagram Z}
    {a : ℝ → ℝ} (h : AnalyticBorderedDiagram.IsTurn H.angle a) (q : Fin (4 * m)) :
    a (middle q) = H.angle q := by
  rw [middle, ← h.2.2.2.2 q]
  push_cast
  rfl

/-- An embedding of the glued surface which is the given map on either diagram outside the discs
of radius `1/2` and pushes the neck out to the circle `bd` at the radius `1/4`. -/
structure IsGluedEmbedding (e₁ : H₁.Surface → M) (e₂ : H₂.Surface → M) (bd : ℝ → M)
    (a₁ a₂ : ℝ → ℝ) (θ : GluedSurface H₁ H₂ → M) : Prop where
  /-- It is an embedding. -/
  isEmbedding : Topology.IsEmbedding θ
  /-- It is onto the two surfaces and the circle. -/
  range_eq : range θ = e₁ '' {H₁.puncture}ᶜ ∪ e₂ '' {H₂.puncture}ᶜ ∪ bd '' Icc (0 : ℝ) 1
  /-- Outside the first disc it is the first map. -/
  apply_left : ∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), θ (left H₁ H₂ x) = e₁ x
  /-- Outside the second disc it is the second map. -/
  apply_right : ∀ y ∉ H₂.endChart.symm '' ball 0 (1 / 2), θ (right H₁ H₂ y) = e₂ y
  /-- The neck in the first chart. -/
  apply_neck : ∀ r ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
    θ (left H₁ H₂ (chartPolar H₁ r (neckTurn a₁ a₂ r t))) =
      if r = 1 / 4 then bd t else e₁ (chartPolar H₁ (2 * (r - 1 / 4)) (a₁ t))
  /-- The neck in the second chart. -/
  apply_neck' : ∀ r ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
    θ (right H₁ H₂ (chartPolar H₂ r (neckTurn' a₁ a₂ r t))) =
      if r = 1 / 4 then bd (1 - t) else e₂ (chartPolar H₂ (2 * (r - 1 / 4)) (a₂ t))

variable {H₁ H₂} {e₁ : H₁.Surface → M} {e₂ : H₂.Surface → M} {bd : ℝ → M} {a₁ a₂ : ℝ → ℝ}

/-- **The glued surface in a space.** -/
theorem exists_isGluedEmbedding [T2Space M]
    (he₁ : Topology.IsEmbedding (({H₁.puncture}ᶜ : Set H₁.Surface).domRestrict e₁))
    (he₂ : Topology.IsEmbedding (({H₂.puncture}ᶜ : Set H₂.Surface).domRestrict e₂))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, bd t = bd t' ↔ SameTurn t t')
    (hn₁ : ∀ x, x ≠ H₁.puncture → ∀ t ∈ Icc (0 : ℝ) 1, e₁ x ≠ bd t)
    (hn₂ : ∀ y, y ≠ H₂.puncture → ∀ t ∈ Icc (0 : ℝ) 1, e₂ y ≠ bd t)
    (hdisj : ∀ x, x ≠ H₁.puncture → ∀ y, y ≠ H₂.puncture → e₁ x ≠ e₂ y)
    (ha₁ : AnalyticBorderedDiagram.IsTurn H₁.angle a₁)
    (ha₂ : AnalyticBorderedDiagram.IsTurn H₂.angle a₂)
    (hend₁ : ContinuousOn (fun v : ℝ × ℝ =>
      if v.2 = 0 then bd v.1 else e₁ (chartPolar H₁ v.2 (a₁ v.1))) (Icc 0 1 ×ˢ Ico 0 1))
    (hend₂ : ContinuousOn (fun v : ℝ × ℝ =>
      if v.2 = 0 then bd (1 - v.1) else e₂ (chartPolar H₂ v.2 (a₂ v.1))) (Icc 0 1 ×ˢ Ico 0 1)) :
    ∃ θ, IsGluedEmbedding H₁ H₂ e₁ e₂ bd a₁ a₂ θ := by
  classical
  have hz₁ : a₁ 0 = 0 ∧ a₁ 1 = -(2 * π) := ⟨ha₁.2.2.1, ha₁.2.2.2.1⟩
  have hz₂ : a₂ 0 = 0 ∧ a₂ 1 = -(2 * π) := ⟨ha₂.2.2.1, ha₂.2.2.2.1⟩
  have hsame : ∀ {t t' : ℝ}, SameTurn (1 - t) (1 - t') ↔ SameTurn t t' := fun {t t'} => by
    simp only [SameTurn, sub_right_inj, sub_eq_zero, sub_eq_self]
    constructor <;> rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩) <;>
      first
        | exact .inl h
        | exact .inr (.inl ⟨by linarith, by linarith⟩)
        | exact .inr (.inr ⟨by linarith, by linarith⟩)
  obtain ⟨f₁, hf₁, hr₁, ho₁, hk₁⟩ := exists_pieceEmbedding H₁ (Θ := neckTurn a₁ a₂) he₁ hbd hn₁ ha₁
    hend₁ ((continuousOn_neckTurn ha₁.1 ha₂.1).mono (prod_mono_left (subset_univ _)))
    (fun r _ => neckTurn_strictAntiOn ha₁.2.1 ha₂.2.1 r) (neckTurn_zero hz₁ hz₂)
    (neckTurn_one hz₁ hz₂) fun t _ => by
      rw [neckTurn, bend_of_ge (by norm_num)]; ring
  obtain ⟨f₂, hf₂, hr₂, ho₂, hk₂⟩ := exists_pieceEmbedding H₂ (Θ := neckTurn' a₁ a₂)
    (bd := fun t => bd (1 - t)) he₂
    (fun t ht t' ht' => (hbd _ (flip_mem ht) _ (flip_mem ht')).trans hsame)
    (fun y hy t ht => hn₂ y hy _ (flip_mem ht)) ha₂ hend₂ (continuousOn_neckTurn' ha₁.1 ha₂.1)
    (fun r _ => neckTurn'_strictAntiOn ha₁.2.1 ha₂.2.1 r) (neckTurn'_zero hz₁ hz₂)
    (neckTurn'_one hz₁ hz₂) fun t _ => by
      rw [neckTurn', neckTurn, bend_of_le (by norm_num), sub_sub_cancel]; ring
  set K₁ : Set H₁.Surface := (H₁.endChart.symm '' ball 0 (1 / 4))ᶜ
  set K₂ : Set H₂.Surface := (H₂.endChart.symm '' ball 0 (1 / 4))ᶜ
  have hK₁ : ∀ x ∈ K₁, x ∈ (left H₁ H₂).source := fun x hx => by
    rw [left_source]
    exact fun h => hx (image_mono (closedBall_subset_ball (by norm_num)) h)
  have hK₂ : ∀ y ∈ K₂, y ∈ (right H₁ H₂).source := fun y hy => by
    rw [right_source]
    exact fun h => hy (image_mono (closedBall_subset_ball (by norm_num)) h)
  have hcpt : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z),
      CompactSpace ↥(H.endChart.symm '' ball (0 : ℂ) (1 / 4))ᶜ := fun H =>
    isCompact_iff_compactSpace.1 (H.endChart.symm.isOpen_image_of_subset_source isOpen_ball
      (fun z hz => mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num)))
      ).isClosed_compl.isCompact
  have : CompactSpace K₁ := hcpt H₁
  have : CompactSpace K₂ := hcpt H₂
  let q : K₁ ⊕ K₂ → GluedSurface H₁ H₂ :=
    Sum.elim (fun x => left H₁ H₂ x) fun y => right H₁ H₂ y
  let F : K₁ ⊕ K₂ → M := Sum.elim (fun x => f₁ x) fun y => f₂ y
  have hq : Continuous q := continuous_sum_dom.2
    ⟨(left H₁ H₂).continuousOn.comp_continuous continuous_subtype_val fun x => hK₁ x x.2,
      (right H₁ H₂).continuousOn.comp_continuous continuous_subtype_val fun y => hK₂ y y.2⟩
  have hqs : Surjective q := fun p => by
    rcases exists_left_or_right H₁ H₂ p with ⟨x, hx, -, rfl⟩ | ⟨y, hy, -, rfl⟩
    exacts [⟨.inl ⟨x, hx⟩, rfl⟩, ⟨.inr ⟨y, hy⟩, rfl⟩]
  have hFc : Continuous F := continuous_sum_dom.2 ⟨hf₁.continuous, hf₂.continuous⟩
  have hi₁ : InjOn f₁ K₁ := fun x hx x' hx' h => congrArg Subtype.val
    (hf₁.injective (show K₁.domRestrict f₁ ⟨x, hx⟩ = K₁.domRestrict f₁ ⟨x', hx'⟩ from h))
  have hi₂ : InjOn f₂ K₂ := fun x hx x' hx' h => congrArg Subtype.val
    (hf₂.injective (show K₂.domRestrict f₂ ⟨x, hx⟩ = K₂.domRestrict f₂ ⟨x', hx'⟩ from h))
  have hmem : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z) (φ : ℝ),
      chartPolar H (1 / 4) φ ∈ (H.endChart.symm '' ball (0 : ℂ) (1 / 4))ᶜ := fun H φ h =>
    lt_irrefl _ ((chartPolar_mem_ball_iff H ⟨by norm_num, by norm_num⟩ (by norm_num)).1 h)
  have hv₁ : ∀ t ∈ Icc (0 : ℝ) 1,
      f₁ (chartPolar H₁ (1 / 4) (neckTurn a₁ a₂ (1 / 4) t)) = bd t := fun t ht => by
    rw [hk₁ _ ⟨le_rfl, by norm_num⟩ t ht, if_pos rfl]
  have hv₂ : ∀ t ∈ Icc (0 : ℝ) 1,
      f₂ (chartPolar H₂ (1 / 4) (neckTurn' a₁ a₂ (1 / 4) t)) = bd (1 - t) := fun t ht => by
    rw [hk₂ _ ⟨le_rfl, by norm_num⟩ t ht, if_pos rfl]
  -- the two circles of radius `1/4` are one
  have hcirc : ∀ φ : ℝ, H₂.endChart.symm
      (1 / (16 * (((1 / 4 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) =
      chartPolar H₂ (1 / 4) (-φ - 2 * π) := fun φ => by
    rw [chartPolar]
    congr 1
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, neg_mul, Complex.exp_neg]
    field_simp
    norm_num
  have hcross : ∀ (x : K₁) (y : K₂),
      left H₁ H₂ x = right H₁ H₂ y ↔ f₁ x = f₂ y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    constructor
    · intro h
      obtain ⟨z, hz1, hz2, rfl, rfl⟩ :=
        (left_eq_right_iff H₁ H₂ (hK₁ x hx) (hK₂ y hy)).1 h
      have h1 : 1 / 4 ≤ ‖z‖ := not_lt.1 fun h' => hx ⟨z, mem_ball_zero_iff.2 h', rfl⟩
      have h2 : 1 / 4 ≤ ‖1 / (16 * z)‖ :=
        not_lt.1 fun h' => hy ⟨_, mem_ball_zero_iff.2 h', rfl⟩
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, le_div_iff₀ (by linarith)] at h2
      have hz : ‖z‖ = 1 / 4 := by linarith
      obtain ⟨t, ht, hzt⟩ := exists_turn_eq (a := neckTurn a₁ a₂ (1 / 4)) (z := z)
        (continuousOn_neckTurn_right ha₁.1 ha₂.1 _) (neckTurn_zero hz₁ hz₂ _)
        (neckTurn_one hz₁ hz₂ _)
      rw [hz] at hzt
      show f₁ (H₁.endChart.symm z) = f₂ (H₂.endChart.symm (1 / (16 * z)))
      rw [hzt, show H₁.endChart.symm _ = chartPolar H₁ (1 / 4) _ from rfl, hv₁ t ht, hcirc,
        show -neckTurn a₁ a₂ (1 / 4) t - 2 * π = neckTurn' a₁ a₂ (1 / 4) (1 - t) by
          rw [neckTurn']; norm_num,
        hv₂ _ (flip_mem ht), sub_sub_cancel]
    · intro h
      have h₁ : f₁ x ∈ e₁ '' {H₁.puncture}ᶜ ∪ bd '' Icc 0 1 := hr₁ ▸ mem_image_of_mem f₁ hx
      have h₂ : f₂ y ∈ e₂ '' {H₂.puncture}ᶜ ∪ (fun t => bd (1 - t)) '' Icc 0 1 :=
        hr₂ ▸ mem_image_of_mem f₂ hy
      rcases h₁ with ⟨a, ha, hax⟩ | ⟨t, ht, htx⟩
      · rcases h₂ with ⟨b, hb, hby⟩ | ⟨s, hs, hsy⟩
        · exact absurd (hax.trans (h.trans hby.symm)) (hdisj a ha b hb)
        · exact absurd (hax.trans (h.trans hsy.symm)) (hn₁ a ha _ (flip_mem hs))
      have hx' : x = chartPolar H₁ (1 / 4) (neckTurn a₁ a₂ (1 / 4) t) :=
        hi₁ hx (hmem H₁ _) (htx.symm.trans (hv₁ t ht).symm)
      have hy' : y = chartPolar H₂ (1 / 4) (neckTurn' a₁ a₂ (1 / 4) (1 - t)) := by
        refine hi₂ hy (hmem H₂ _) (h.symm.trans ?_)
        rw [hv₂ _ (flip_mem ht), sub_sub_cancel, htx]
      refine (left_eq_right_iff H₁ H₂ (hK₁ x hx) (hK₂ y hy)).2
        ⟨((1 / 4 : ℝ) : ℂ) * Complex.exp ((neckTurn a₁ a₂ (1 / 4) t : ℂ) * Complex.I), ?_, ?_,
          hx', ?_⟩
      · rw [norm_polar (by norm_num)]; norm_num
      · rw [norm_polar (by norm_num)]; norm_num
      · rw [hy', hcirc, neckTurn']
        norm_num
  have hfib : ∀ a b, q a = q b ↔ F a = F b := by
    rintro (x | x) (y | y)
    · exact ⟨fun h => congrArg f₁ ((left H₁ H₂).injOn (hK₁ _ x.2) (hK₁ _ y.2) h),
        fun h => congrArg (left H₁ H₂) (hi₁ x.2 y.2 h)⟩
    · exact hcross x y
    · rw [eq_comm, @eq_comm _ (F _)]; exact hcross y x
    · exact ⟨fun h => congrArg f₂ ((right H₁ H₂).injOn (hK₂ _ x.2) (hK₂ _ y.2) h),
        fun h => congrArg (right H₁ H₂) (hi₂ x.2 y.2 h)⟩
  have : Nonempty M := ⟨bd 0⟩
  obtain ⟨θ, hθ, hθr, hθq⟩ := exists_embedding_of_fibres hq hqs hFc hfib
  have hhalf : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z) (x),
      x ∉ H.endChart.symm '' ball (0 : ℂ) (1 / 2) → x ∈ (H.endChart.symm '' ball 0 (1 / 4))ᶜ :=
    fun H x hx h => hx (image_mono (ball_subset_ball (by norm_num)) h)
  have hring : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z) (r φ : ℝ),
      r ∈ Icc (1 / 4 : ℝ) (1 / 2) → chartPolar H r φ ∈ (H.endChart.symm '' ball 0 (1 / 4))ᶜ :=
    fun H r φ hr h => not_lt.2 hr.1 ((chartPolar_mem_ball_iff H
      ⟨by linarith [hr.1], by linarith [hr.2]⟩ (by norm_num)).1 h)
  refine ⟨θ, hθ, ?_, fun x hx => ?_, fun y hy => ?_, fun r hr t ht => ?_, fun r hr t ht => ?_⟩
  · have hflip : (fun t => bd (1 - t)) '' Icc (0 : ℝ) 1 = bd '' Icc 0 1 := by
      rw [show (fun t => bd (1 - t)) = bd ∘ (fun t => 1 - t) from rfl, image_comp,
        image_const_sub_Icc, sub_self, sub_zero]
    rw [hθr, Set.Sum.elim_range, ← image_eq_range, ← image_eq_range, hr₁, hr₂, hflip,
      union_union_union_comm, union_self]
  · exact (hθq (.inl ⟨x, hhalf H₁ x hx⟩)).trans (ho₁ x hx)
  · exact (hθq (.inr ⟨y, hhalf H₂ y hy⟩)).trans (ho₂ y hy)
  · exact (hθq (.inl ⟨_, hring H₁ r _ hr⟩)).trans (hk₁ r hr t ht)
  · exact (hθq (.inr ⟨_, hring H₂ r _ hr⟩)).trans (hk₂ r hr t ht)

variable {θ : GluedSurface H₁ H₂ → M}

/-- The basepoint goes to the basepoint of the circle. -/
theorem IsGluedEmbedding.apply_basepoint (h : IsGluedEmbedding H₁ H₂ e₁ e₂ bd a₁ a₂ θ)
    (ha₁ : AnalyticBorderedDiagram.IsTurn H₁.angle a₁)
    (ha₂ : AnalyticBorderedDiagram.IsTurn H₂.angle a₂) :
    θ (gluedBasepoint H₁ H₂) = bd 0 := by
  have := h.apply_neck (1 / 4) ⟨le_rfl, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩
  rwa [neckTurn_zero ⟨ha₁.2.2.1, ha₁.2.2.2.1⟩ ⟨ha₂.2.2.1, ha₂.2.2.2.1⟩, if_pos rfl] at this

/-- **The image of a glued arc.** -/
theorem IsGluedEmbedding.image_gluedArc (h : IsGluedEmbedding H₁ H₂ e₁ e₂ bd a₁ a₂ θ)
    (ha₁ : AnalyticBorderedDiagram.IsTurn H₁.angle a₁)
    (ha₂ : AnalyticBorderedDiagram.IsTurn H₂.angle a₂) (i : Fin (2 * k)) :
    θ '' gluedArc H₁ H₂ i =
      e₁ '' (range (H₁.arc i) \ {H₁.puncture}) ∪ e₂ '' (range (H₂.arc i) \ {H₂.puncture}) ∪
        bd '' (middle '' {q | W.reverse.matching q = i}) := by
  have hturn : ∀ q r, neckTurn a₁ a₂ r (middle q) = neckAngle H₁ H₂ q r := fun q r => by
    rw [neckTurn, neckAngle, ← middle_rev, turn_middle ha₁, turn_middle ha₂]
  have hleft : ∀ (q : Fin (4 * k)) (r : ℝ), r ∈ Icc (1 / 4 : ℝ) (1 / 2) →
      θ (neckPoint H₁ H₂ q r) =
        if r = 1 / 4 then bd (middle q) else e₁ (rayPoint H₁ q (2 * (r - 1 / 4))) :=
    fun q r hr => by
      have := h.apply_neck r hr (middle q) (middle_mem q)
      rw [hturn, turn_middle ha₁] at this
      exact this
  have hright : ∀ (q : Fin (4 * k)) (r : ℝ), r ∈ Icc (1 / 8 : ℝ) (1 / 4) →
      θ (neckPoint H₁ H₂ q r) = if r = 1 / 4 then bd (middle q)
        else e₂ (rayPoint H₂ q.rev (2 * (1 / (16 * r) - 1 / 4))) := by
    intro q r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hs : 1 / (16 * r) ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
      constructor
      · rw [le_div_iff₀ (by linarith)]; linarith [hr.2]
      · rw [div_le_iff₀ (by linarith)]; linarith [hr.1]
    have := h.apply_neck' _ hs (middle q.rev) (middle_mem _)
    rw [turn_middle ha₂] at this
    rw [(neckPoint_spec H₁ H₂ q ⟨by linarith [hr.1], by linarith [hr.2]⟩).2]
    refine Eq.trans (congrArg θ (congrArg (right H₁ H₂) ?_)) (this.trans ?_)
    · rw [neckTurn', middle_rev, sub_sub_cancel, hturn, chartPolar,
        show 1 / (16 * (1 / (16 * r))) = r by field_simp]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    · have hiff : 1 / (16 * r) = 1 / 4 ↔ r = 1 / 4 := by
        rw [div_eq_iff (by linarith : (16 * r : ℝ) ≠ 0)]
        constructor <;> intro e <;> linarith
      simp only [hiff, middle_rev, sub_sub_cancel]
      rfl
  have hout : ∀ {m : ℕ} {Z : PointedMatchedCircle m} {H : AnalyticBorderedDiagram Z}
      {x : H.Surface}, x ∉ H.endChart.symm '' ball 0 (1 / 2) → x ≠ H.puncture := fun hx he =>
    hx (he ▸ puncture_mem _ (by norm_num))
  have hsmall : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
      {j : Fin (2 * m)} {x : H.Surface}, x ∈ range (H.arc j) \ {H.puncture} →
      x ∈ H.endChart.symm '' ball 0 (1 / 2) →
      ∃ q ρ, Z.matching q = j ∧ ρ ∈ Ioo (0 : ℝ) (1 / 2) ∧ x = rayPoint H q ρ := by
    rintro m Z H j _ ⟨hxa, hxp⟩ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    have ht := mem_endChart_target H (hz.trans (by norm_num))
    obtain ⟨q, hq, hρ, hx⟩ := exists_rayPoint H hxa (H.endChart.map_target ht) hxp
    rw [H.endChart.right_inv ht] at hρ hx
    exact ⟨q, ‖z‖, hq, ⟨hρ.1, hz⟩, hx⟩
  ext p
  constructor
  · rintro ⟨_, ((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨q, hq, r, hr, rfl⟩), rfl⟩
    · exact .inl (.inl ⟨x, ⟨hx.1, hout hx.2⟩, (h.apply_left x hx.2).symm⟩)
    · exact .inl (.inr ⟨y, ⟨hy.1, hout hy.2⟩, (h.apply_right y hy.2).symm⟩)
    rcases lt_trichotomy r (1 / 4) with h4 | h4 | h4
    · rw [hright q r ⟨hr.1, h4.le⟩, if_neg h4.ne]
      have hr0 : 0 < r := by linarith [hr.1]
      have hρ : 2 * (1 / (16 * r) - 1 / 4) ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · have : 1 / 4 < 1 / (16 * r) := by rw [lt_div_iff₀ (by linarith)]; linarith
          linarith
        · have : 1 / (16 * r) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith [hr.1]
          linarith
      obtain ⟨-, hne, -, harc⟩ := rayPoint_spec H₂ q.rev hρ
      exact .inl (.inr ⟨_, ⟨(show W.matching q.rev = i from hq) ▸ harc, hne⟩, rfl⟩)
    · rw [hleft q r ⟨h4.ge, hr.2⟩, if_pos h4]
      exact .inr ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    · rw [hleft q r ⟨h4.le, hr.2⟩, if_neg h4.ne']
      obtain ⟨-, hne, -, harc⟩ := rayPoint_spec H₁ q (r := 2 * (r - 1 / 4))
        ⟨by linarith, by linarith [hr.2]⟩
      exact .inl (.inl ⟨_, ⟨hq ▸ harc, hne⟩, rfl⟩)
  · rintro ((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
    · by_cases hd : x ∈ H₁.endChart.symm '' ball 0 (1 / 2)
      · obtain ⟨q, ρ, hq, hρ, rfl⟩ := hsmall H₁ hx hd
        refine ⟨_, .inr ⟨q, hq, 1 / 4 + ρ / 2, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, rfl⟩, ?_⟩
        rw [hleft q _ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, if_neg (by linarith [hρ.1]),
          show 2 * (1 / 4 + ρ / 2 - 1 / 4) = ρ by ring]
      · exact ⟨_, .inl (.inl ⟨x, ⟨hx.1, hd⟩, rfl⟩), h.apply_left x hd⟩
    · by_cases hd : y ∈ H₂.endChart.symm '' ball 0 (1 / 2)
      · obtain ⟨q, ρ, hq, hρ, rfl⟩ := hsmall H₂ hy hd
        set s := 1 / 4 + ρ / 2 with hs
        have h1 : 1 / 4 < s := by linarith [hρ.1]
        have h2 : s < 1 / 2 := by linarith [hρ.2]
        have hr : 1 / (16 * s) ∈ Icc (1 / 8 : ℝ) (1 / 4) := by
          constructor
          · rw [le_div_iff₀ (by linarith)]; linarith
          · rw [div_le_iff₀ (by linarith)]; linarith
        have hne : 1 / (16 * s) ≠ 1 / 4 := by
          intro e
          rw [div_eq_iff (by linarith : (16 * s : ℝ) ≠ 0)] at e
          linarith
        refine ⟨_, .inr ⟨q.rev, ?_, 1 / (16 * s), ⟨hr.1, hr.2.trans (by norm_num)⟩, rfl⟩, ?_⟩
        · show W.matching q.rev.rev = i
          rwa [Fin.rev_rev]
        · rw [hright _ _ hr, if_neg hne, Fin.rev_rev,
            show 2 * (1 / (16 * (1 / (16 * s))) - 1 / 4) = ρ by
              rw [show 1 / (16 * (1 / (16 * s))) = s by field_simp, hs]; ring]
      · exact ⟨_, .inl (.inr ⟨y, ⟨hy.1, hd⟩, rfl⟩), h.apply_right y hd⟩
    · refine ⟨_, .inr ⟨q, hq, 1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
      rw [hleft q _ ⟨le_rfl, by norm_num⟩, if_pos rfl]

end BorderedFloer.Gluing
