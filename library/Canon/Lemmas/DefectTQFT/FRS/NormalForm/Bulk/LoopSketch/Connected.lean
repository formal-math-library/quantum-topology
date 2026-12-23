/-
The loop in the plane of its sketch is connected without a point of a side.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Network

/-!
# The loop without a point of a side

The rectangles and ribbons of the loop hang together: the vertex above the field with the exit,
the leg out and the three edges, and the two sides with the pair below.  A point of one side
between the levels `11 / 10` and `5 / 2` does not disconnect them.

## Main results

* `DefectTQFT.FRS.isPreconnected_loopPlaces`: the places of the loop without such a point.
-/

open Set

noncomputable section

namespace DefectTQFT.FRS

/-- Points of a ribbon over a connected set of levels are connected. -/
private theorem isPreconnected_graph (r : LoopRibbon) {s : Set ℝ} (hs : IsPreconnected s) :
    IsPreconnected ((fun y => (r.place y, y)) '' s) :=
  hs.image _ (r.contDiff_place.continuous.prodMk continuous_id).continuousOn

/-- A rectangle is connected. -/
private theorem isPreconnected_rect (c : LoopCoupon) :
    IsPreconnected (Icc c.rect.1.1 c.rect.1.2 ×ˢ Icc c.rect.2.1 c.rect.2.2) :=
  isPreconnected_Icc.prod isPreconnected_Icc

/-- The places in question: off the point of the side, off the exit below `291 / 100`, below
`47 / 10`. -/
private def puncturedPlaces (r : LoopRibbon) (y₀ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ loopPlaces | p ≠ (r.place y₀, y₀) ∧
    ¬(p.1 = 2 ∧ p.2 ∈ Icc (5 / 2 : ℝ) (291 / 100)) ∧ p.2 < 47 / 10}

/-- The side of the loop over against a side. -/
private def otherSide (r : LoopRibbon) : LoopRibbon :=
  if r = .armLeft then .armRight else .armLeft

/-- The points of a ribbon over levels. -/
private def graphOn (r : LoopRibbon) (t : Set ℝ) : Set (ℝ × ℝ) :=
  (fun y => (r.place y, y)) '' t

/-- A rectangle. -/
private def rectSet (c : LoopCoupon) : Set (ℝ × ℝ) :=
  Icc c.rect.1.1 c.rect.1.2 ×ˢ Icc c.rect.2.1 c.rect.2.2

/-- The pieces of the loop without the point, each meeting one before it. -/
private def pieces (r : LoopRibbon) (y₀ : ℝ) : Set (ℝ × ℝ) :=
  ((((((((((((rectSet .fan ∪ graphOn .out (Ico (121 / 40) (47 / 10))) ∪
    graphOn .legExit (Icc (121 / 40) (61 / 20))) ∪ rectSet .edgeExit) ∪
    graphOn (.base .exit) (Ioc (291 / 100) (61 / 20))) ∪
    graphOn .legLeft (Icc (121 / 40) (13 / 4))) ∪ rectSet .edgeLeft) ∪
    graphOn .legRight (Icc (121 / 40) (63 / 20))) ∪ rectSet .edgeRight) ∪
    graphOn (otherSide r) (Icc (otherSide r).levels.1 (otherSide r).levels.2)) ∪
    rectSet .loopPair) ∪ graphOn r (Ico r.levels.1 y₀)) ∪ graphOn r (Ioc y₀ r.levels.2))

private theorem exit_place {y : ℝ} (h : y ≤ 59 / 20) : (LoopRibbon.base .exit).place y = 2 :=
  exitPath_of_le h

/-- The places in question are in the pieces. -/
private theorem puncturedPlaces_subset {r : LoopRibbon} (hr : r = .armLeft ∨ r = .armRight)
    (y₀ : ℝ) : puncturedPlaces r y₀ ⊆ pieces r y₀ := by
  rintro ⟨x, y⟩ ⟨hp, h1, h2, h3⟩
  rcases hp with ⟨q, hq, ⟨hy, hy'⟩, hx⟩ | ⟨c, hc, hx, hy⟩
  · change x = q.place y at hx
    subst hx
    change q.loopStart ≤ y at hy
    change y ≤ q.levels.2 at hy'
    change y < 47 / 10 at h3
    have hyl : q = .armLeft ∨ q = .armRight → q.levels.1 ≤ y := by
      rintro (rfl | rfl) <;> exact hy
    have hG : ∀ t : Set ℝ, y ∈ t → (q.place y, y) ∈ graphOn q t :=
          fun t h => mem_image_of_mem _ h
    rcases q with b | _ | _ | _ | _ | _ | _
    case base =>
      obtain rfl := hq b rfl
      have hy'' : 291 / 100 < y := lt_of_not_ge fun h =>
        h2 ⟨exit_place (by linarith), hy, h⟩
      simp [pieces, hG (Ioc (291 / 100) (61 / 20)) ⟨hy'', hy'⟩]
    case legExit => simp [pieces, hG (Icc (121 / 40) (61 / 20)) ⟨hy, hy'⟩]
    case legLeft => simp [pieces, hG (Icc (121 / 40) (13 / 4)) ⟨hy, hy'⟩]
    case legRight => simp [pieces, hG (Icc (121 / 40) (63 / 20)) ⟨hy, hy'⟩]
    case out => simp [pieces, hG (Ico (121 / 40) (47 / 10)) ⟨hy, h3⟩]
    all_goals
      have hy'' := hyl (by simp)
      rcases hr with rfl | rfl
    all_goals first
      | (simp [pieces, otherSide, hG (Icc _ _) ⟨hy'', hy'⟩]; done)
      | (rcases lt_trichotomy y y₀ with h | rfl | h
         · simp [pieces, hG (Ico _ y₀) ⟨hy'', h⟩]
         · exact absurd rfl h1
         · simp [pieces, hG (Ioc y₀ _) ⟨h, hy'⟩])
  · have hR : (x, y) ∈ rectSet c := ⟨hx, hy⟩
    rcases c with b | _ | _ | _ | _ | _
    case base => exact absurd rfl (hc b)
    all_goals simp [pieces, hR]

/-- The pieces are among the places in question. -/
private theorem pieces_subset {r : LoopRibbon} (hr : r = .armLeft ∨ r = .armRight) {y₀ : ℝ}
    (h₀ : 11 / 10 < y₀) (h₀' : y₀ < 5 / 2) : pieces r y₀ ⊆ puncturedPlaces r y₀ := by
  have hε := chartEps_pos
  have hε' := chartEps_le
  have hne : r.place y₀ ≠ (otherSide r).place y₀ := by
    have := (loopWidth_mem y₀).1
    rcases hr with rfl | rfl <;> simp [otherSide, LoopRibbon.place] <;> linarith
  rintro ⟨x, y⟩ hp
  have hG : ∀ (q : LoopRibbon) (t : Set ℝ), q ∈ LoopRibbon.loop → (x, y) ∈ graphOn q t →
      t ⊆ Icc q.loopStart q.levels.2 → (x, y) ∈ loopPlaces ∧ x = q.place y ∧ y ∈ t := by
    rintro q t hq ⟨z, hz, hzx⟩ ht
    cases hzx
    exact ⟨Or.inl ⟨q, hq, ht hz, rfl⟩, rfl, hz⟩
  have hR : ∀ c : LoopCoupon, c ∈ LoopCoupon.loop → (x, y) ∈ rectSet c →
      (x, y) ∈ loopPlaces := fun c hc h => Or.inr ⟨c, hc, h.1, h.2⟩
  have hloop : r ∈ LoopRibbon.loop ∧ otherSide r ∈ LoopRibbon.loop ∧
      r.loopStart = r.levels.1 ∧ (otherSide r).loopStart = (otherSide r).levels.1 := by
    rcases hr with rfl | rfl <;> simp [otherSide, LoopRibbon.loop, LoopRibbon.loopStart]
  -- away from the point and the two cuts
  have key : (x, y) ∈ loopPlaces → (y = y₀ → x ≠ r.place y₀) →
      (y ∈ Icc (5 / 2) (291 / 100) → x ≠ 2) → y < 47 / 10 →
      (x, y) ∈ puncturedPlaces r y₀ :=
    fun a b c d => ⟨a, fun e => b (congrArg Prod.snd e) (congrArg Prod.fst e),
      fun e => c e.2 e.1, d⟩
  have hside : ∀ q : LoopRibbon, q = .armLeft ∨ q = .armRight → y ≤ q.levels.2 →
      q.place y ≠ 2 ∧ y < 47 / 10 := by
    intro q hq hy
    have := (loopWidth_mem y).1
    rcases hq with rfl | rfl <;> simp only [LoopRibbon.place, LoopRibbon.levels] at hy ⊢ <;>
      exact ⟨by intro h; linarith, by linarith⟩
  have hside' : otherSide r = .armLeft ∨ otherSide r = .armRight := by
    rcases hr with rfl | rfl <;> simp [otherSide]
  -- a ribbon above the field and a rectangle
  have high : ∀ (q : LoopRibbon) (t : Set ℝ), q ∈ LoopRibbon.loop → (x, y) ∈ graphOn q t →
      t ⊆ Icc q.loopStart q.levels.2 → t ⊆ Ioo (291 / 100) (47 / 10) →
      (x, y) ∈ puncturedPlaces r y₀ := by
    intro q t hq h ht ht'
    obtain ⟨hm, -, hy⟩ := hG q t hq h ht
    obtain ⟨hy1, hy2⟩ := ht' hy
    exact key hm (fun e => absurd e (by intro e; linarith))
      (fun e => absurd e.2 (by linarith)) hy2
  have rect : ∀ c : LoopCoupon, c ∈ LoopCoupon.loop → (x, y) ∈ rectSet c →
      (x, y) ∈ puncturedPlaces r y₀ := by
    intro c hc h
    have hy : y < 1 ∨ 3 ≤ y ∧ y < 47 / 10 := by
      obtain ⟨-, hy1, hy2⟩ := h
      rcases c with b | _ | _ | _ | _ | _
      case base => exact absurd rfl (hc b)
      all_goals
        simp only [LoopCoupon.rect] at hy1 hy2
        first
          | exact Or.inl (by linarith)
          | exact Or.inr ⟨by linarith, by linarith⟩
    exact key (hR c hc h) (fun e => by rcases hy with hy | ⟨hy, -⟩ <;> linarith)
      (fun e => by rcases hy with hy | ⟨hy, -⟩ <;> linarith [e.1, e.2])
      (by rcases hy with hy | ⟨-, hy⟩ <;> linarith)
  have arm : ∀ (q : LoopRibbon) (t : Set ℝ), q ∈ LoopRibbon.loop →
      q = .armLeft ∨ q = .armRight → (x, y) ∈ graphOn q t → t ⊆ Icc q.loopStart q.levels.2 →
      (y = y₀ → y ∈ t → q.place y₀ ≠ r.place y₀) →
      (x, y) ∈ puncturedPlaces r y₀ := by
    intro q t hq hq' h ht hne'
    obtain ⟨hm, hx, hy⟩ := hG q t hq h ht
    obtain ⟨e, e'⟩ := hside q hq' (ht hy).2
    exact key hm (fun e₀ => hx ▸ e₀ ▸ hne' e₀ hy) (fun _ => hx ▸ e) e'
  have hlev : r.levels.1 < y₀ ∧ y₀ < r.levels.2 := by
    rcases hr with rfl | rfl <;> simp only [LoopRibbon.levels] <;>
      constructor <;> linarith
  simp only [pieces, mem_union] at hp
  obtain ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) := hp
  · exact rect _ (by simp [LoopCoupon.loop]) h
  · exact high _ _ (by simp [LoopRibbon.loop]) h (Ico_subset_Icc_self.trans
      (Icc_subset_Icc le_rfl (by norm_num [LoopRibbon.levels])))
      (fun z hz => ⟨by linarith [hz.1], hz.2⟩)
  · exact high _ _ (by simp [LoopRibbon.loop]) h Subset.rfl
      (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  · exact rect _ (by simp [LoopCoupon.loop]) h
  · exact high _ _ (by simp [LoopRibbon.loop]) h (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc (by norm_num [LoopRibbon.loopStart]) le_rfl))
      (fun z hz => ⟨hz.1, by linarith [hz.2]⟩)
  · exact high _ _ (by simp [LoopRibbon.loop]) h Subset.rfl
      (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  · exact rect _ (by simp [LoopCoupon.loop]) h
  · exact high _ _ (by simp [LoopRibbon.loop]) h Subset.rfl
      (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  · exact rect _ (by simp [LoopCoupon.loop]) h
  · exact arm _ _ hloop.2.1 hside' h (by rw [hloop.2.2.2]) fun _ _ => hne.symm
  · exact rect _ (by simp [LoopCoupon.loop]) h
  · exact arm _ _ hloop.1 hr h
      (by rw [hloop.2.2.1]; exact Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hlev.2.le))
      (fun e hy => absurd e hy.2.ne)
  · exact arm _ _ hloop.1 hr h
      (by rw [hloop.2.2.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc hlev.1.le le_rfl))
      (fun e hy => absurd e hy.1.ne')

/-- **The loop is connected without one point of a side**, also when the exit is cut at
`291 / 100` and the leg out at `47 / 10`. -/
theorem isPreconnected_loopPlaces {r : LoopRibbon} (hr : r = .armLeft ∨ r = .armRight) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Ioo (11 / 10 : ℝ) (5 / 2)) :
    IsPreconnected {p ∈ loopPlaces | p ≠ (r.place y₀, y₀) ∧
      ¬(p.1 = 2 ∧ p.2 ∈ Icc (5 / 2 : ℝ) (291 / 100)) ∧ p.2 < 47 / 10} := by
  have hε := chartEps_pos
  have hε' := chartEps_le
  obtain ⟨h₀, h₀'⟩ := hy₀
  have hexit : (LoopRibbon.base .exit).place (61 / 20) = 1 := exitPath_of_ge (by norm_num)
  have hw : loopWidth (13 / 4) = 2 ∧ loopWidth (63 / 20) = 2 ∧
      loopWidth (1 - 23 / 4 * chartEps) = 1 / 10 :=
    ⟨loopWidth_of_ge (by norm_num), loopWidth_of_ge (by norm_num), loopWidth_of_le (by linarith)⟩
  change IsPreconnected (puncturedPlaces r y₀)
  rw [(puncturedPlaces_subset hr y₀).antisymm (pieces_subset hr h₀ h₀')]
  -- the chain
  have hjoin : ∀ {A B : Set (ℝ × ℝ)} (p : ℝ × ℝ), IsPreconnected A → IsPreconnected B →
      p ∈ A → p ∈ B → IsPreconnected (A ∪ B) := fun p ha hb a b => ha.union p a b hb
  have hmem : ∀ (q : LoopRibbon) (t : Set ℝ) (x z : ℝ), z ∈ t → x = q.place z →
      (x, z) ∈ graphOn q t := fun q t x z h e => e ▸ mem_image_of_mem _ h
  have h1 := hjoin (2, 121 / 40) (A := rectSet .fan)
    (B := graphOn .out (Ico (121 / 40) (47 / 10))) (isPreconnected_rect _)
      (isPreconnected_graph _ isPreconnected_Ico)
      (by simp [rectSet, LoopCoupon.rect]; norm_num)
      (hmem _ _ _ _ ⟨le_rfl, by norm_num⟩ rfl)
  have h2 := hjoin (27 / 20, 121 / 40) (B := graphOn .legExit (Icc (121 / 40) (61 / 20))) h1
      (isPreconnected_graph _ isPreconnected_Icc)
      (Or.inl (by simp [rectSet, LoopCoupon.rect]; norm_num))
      (hmem _ _ _ _ ⟨le_rfl, by norm_num⟩ rfl)
  have h3 := hjoin (27 / 20, 61 / 20) (B := rectSet .edgeExit) h2
      (isPreconnected_rect _)
      (Or.inr (hmem _ _ _ _ ⟨by norm_num, le_rfl⟩ rfl))
      (by simp [rectSet, LoopCoupon.rect]; norm_num)
  have h4 := hjoin (1, 61 / 20) (B := graphOn (.base .exit) (Ioc (291 / 100) (61 / 20))) h3
      (isPreconnected_graph _ isPreconnected_Ioc)
      (Or.inr (by simp [rectSet, LoopCoupon.rect]; norm_num))
      (hmem _ _ _ _ ⟨by norm_num, le_rfl⟩ hexit.symm)
  have h5 := hjoin (7 / 4, 121 / 40) (B := graphOn .legLeft (Icc (121 / 40) (13 / 4))) h4
      (isPreconnected_graph _ isPreconnected_Icc)
      (Or.inl (Or.inl (Or.inl (Or.inl (by simp [rectSet, LoopCoupon.rect]; norm_num)))))
      (hmem _ _ _ _ ⟨le_rfl, by norm_num⟩ rfl)
  have h6 := hjoin (7 / 4, 13 / 4) (B := rectSet .edgeLeft) h5
      (isPreconnected_rect _)
      (Or.inr (hmem _ _ _ _ ⟨by norm_num, le_rfl⟩ rfl))
      (by simp [rectSet, LoopCoupon.rect]; norm_num)
  have h7 := hjoin (5 / 2, 121 / 40) (B := graphOn .legRight (Icc (121 / 40) (63 / 20))) h6
      (isPreconnected_graph _ isPreconnected_Icc)
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (by simp [rectSet, LoopCoupon.rect]; norm_num)))))))
      (hmem _ _ _ _ ⟨le_rfl, by norm_num⟩ rfl)
  have h8 := hjoin (5 / 2, 63 / 20) (B := rectSet .edgeRight) h7
      (isPreconnected_rect _)
      (Or.inr (hmem _ _ _ _ ⟨by norm_num, le_rfl⟩ rfl))
      (by simp [rectSet, LoopCoupon.rect]; norm_num)
  have hpair : ∀ x ∈ Icc (7 / 4 : ℝ) (9 / 4), (x, 1 - 23 / 4 * chartEps) ∈ rectSet .loopPair :=
    fun x hx => ⟨hx, by constructor <;> simp only [LoopCoupon.rect] <;> linarith⟩
  rcases hr with rfl | rfl
  all_goals simp only [pieces, otherSide, reduceCtorEq, if_true, if_false, LoopRibbon.levels]
  · have h9 := hjoin (4, 63 / 20)
      (B := graphOn .armRight (Icc (1 - 23 / 4 * chartEps) (63 / 20))) h8
      (isPreconnected_graph _ isPreconnected_Icc)
      (Or.inr (by simp [rectSet, LoopCoupon.rect]; norm_num))
      (hmem _ _ _ _ ⟨by linarith, le_rfl⟩ (by simp [LoopRibbon.place, hw]; norm_num))
    have h10 := hjoin (2 + 1 / 10, 1 - 23 / 4 * chartEps) (B := rectSet .loopPair) h9
      (isPreconnected_rect _)
      (Or.inr (hmem _ _ _ _ ⟨le_rfl, by linarith⟩ (by simp [LoopRibbon.place, hw])))
      (hpair _ ⟨by norm_num, by norm_num⟩)
    have h11 := hjoin (2 - 1 / 10, 1 - 23 / 4 * chartEps)
      (B := graphOn .armLeft (Ico (1 - 23 / 4 * chartEps) y₀)) h10
      (isPreconnected_graph _ isPreconnected_Ico)
      (Or.inr (hpair _ ⟨by norm_num, by norm_num⟩))
      (hmem _ _ _ _ ⟨le_rfl, by linarith⟩ (by simp [LoopRibbon.place, hw]))
    exact hjoin (0, 13 / 4) (B := graphOn .armLeft (Ioc y₀ (13 / 4))) h11
      (isPreconnected_graph _ isPreconnected_Ioc)
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (by simp [rectSet, LoopCoupon.rect]; norm_num)))))))
      (hmem _ _ _ _ ⟨by linarith, le_rfl⟩ (by simp [LoopRibbon.place, hw]))
  · have h9 := hjoin (0, 13 / 4)
      (B := graphOn .armLeft (Icc (1 - 23 / 4 * chartEps) (13 / 4))) h8
      (isPreconnected_graph _ isPreconnected_Icc)
      (Or.inl (Or.inl (Or.inr (by simp [rectSet, LoopCoupon.rect]; norm_num))))
      (hmem _ _ _ _ ⟨by linarith, le_rfl⟩ (by simp [LoopRibbon.place, hw]))
    have h10 := hjoin (2 - 1 / 10, 1 - 23 / 4 * chartEps) (B := rectSet .loopPair) h9
      (isPreconnected_rect _)
      (Or.inr (hmem _ _ _ _ ⟨le_rfl, by linarith⟩ (by simp [LoopRibbon.place, hw])))
      (hpair _ ⟨by norm_num, by norm_num⟩)
    have h11 := hjoin (2 + 1 / 10, 1 - 23 / 4 * chartEps)
      (B := graphOn .armRight (Ico (1 - 23 / 4 * chartEps) y₀)) h10
      (isPreconnected_graph _ isPreconnected_Ico)
      (Or.inr (hpair _ ⟨by norm_num, by norm_num⟩))
      (hmem _ _ _ _ ⟨le_rfl, by linarith⟩ (by simp [LoopRibbon.place, hw]))
    exact hjoin (4, 63 / 20) (B := graphOn .armRight (Ioc y₀ (63 / 20))) h11
      (isPreconnected_graph _ isPreconnected_Ioc)
      (Or.inl (Or.inl (Or.inl (Or.inr (by simp [rectSet, LoopCoupon.rect]; norm_num)))))
      (hmem _ _ _ _ ⟨by linarith, le_rfl⟩ (by simp [LoopRibbon.place, hw]; norm_num))

end DefectTQFT.FRS

end
