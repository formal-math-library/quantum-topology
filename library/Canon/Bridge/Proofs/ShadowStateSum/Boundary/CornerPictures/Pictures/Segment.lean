/-
The segment of a band of a block on the path through a corner.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.BlockTree
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.TriangleTori.HalfAngle
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Rim

/-!
# The segment of a band

When a band of a pair of balls is measured by the path through a triangle and the angles there, it
is over a segment of the path times the whole circle of the triangle, and the point across it
gives a point of the circle: the two balls the two half circles, in the same or the other order,
the line where the halves meet over `±1`.

## Main results

* `Canon.ShadowRow.mem_bandPart_iff_pathPlace`: the band is the segment times the circle;
* `Canon.ShadowRow.IsVertexAngles.exists_bandBase`: the point of the circle.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
  Topology
open Canon.CraneYetter (sideSign)

noncomputable section

namespace Canon.ShadowRow

/-- A point between two ends is at a part of the way from the first to the second. -/
theorem exists_add_mul_eq_of_mem_uIcc {lo hi x : ℝ} (hne : lo ≠ hi) (hx : x ∈ uIcc lo hi) :
    (x - lo) / (hi - lo) ∈ Icc (0 : ℝ) 1 ∧ lo + (hi - lo) * ((x - lo) / (hi - lo)) = x := by
  refine ⟨?_, by field_simp [sub_ne_zero.2 hne.symm]; ring⟩
  rcases lt_or_gt_of_ne hne with h | h
  · rw [uIcc_of_le h.le] at hx
    exact ⟨div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hx.2])⟩
  · rw [uIcc_of_ge h.le] at hx
    exact ⟨div_nonneg_of_nonpos (by linarith [hx.2]) (by linarith),
      (div_le_one_of_neg (by linarith)).2 (by linarith [hx.1])⟩

theorem add_mul_mem_uIcc {lo hi a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    lo + (hi - lo) * a ∈ uIcc lo hi := by
  rcases le_total lo hi with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [ha.1, ha.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [ha.1, ha.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {v : E} {A : Bool → Set E}
  {ends : facesAt K X v 3 → Bool → facesAt K X v 2} {θ : facesAt K X v 3 → Bool → E → ℝ}

/-- **The band is the segment times the circle.** -/
theorem mem_bandPart_iff_pathPlace {N B : Type} {Q : BallPair E N B}
    {G : RibbonFigure TwoSphere N B} (hG : ∀ c, Q.figure c = G) (h : IsVertexCut K X v A)
    (hθ : IsVertexAngles A ends θ) (hcov : cornerPiece K X v ⊆ A true ∪ A false) {e : Bool}
    {j : B} {t : facesAt K X v 3} {lo hi : ℝ} {σ : Bool} (hne : lo ≠ hi)
    (hband : ∀ c y, ∀ p ∈ bandDomain, (y ∈ Q.side c ∧ Q.toBall c y = G.band j p) ↔
      (y ∈ bandSet K X v A t (xor c e) ∧ pathCoord ends θ t (xor c e) y = bandPlace lo hi σ p))
    (y : E) : y ∈ Q.bandPart j ↔ y ∈ cornerPiece K X v ∩ levelPiece K X t ∧
      pathPlace K t (ends t false) (ends t true) y ∈ uIcc lo hi := by
  constructor
  · rintro ⟨c, hy, p, hp, he⟩
    rw [hG] at he
    obtain ⟨hb, hc⟩ := (hband c y p hp).1 ⟨hy, he⟩
    refine ⟨hb.1, ?_⟩
    rw [show pathPlace K t (ends t false) (ends t true) y = lo + (hi - lo) * p.1 from
      congrArg Prod.fst hc]
    exact add_mul_mem_uIcc hp.1
  · rintro ⟨hy, hp⟩
    obtain ⟨b, hb⟩ : ∃ b, y ∈ A b := (hcov hy.1).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    have hf : fibrePoint K t y ∈ levelFibre K X t ∩ A b :=
      ⟨(fibrePoint_spec t.2.1.2 ⟨v, t.2.2.1⟩ hy.2).1,
        (h.fibrePoint_iff b t t.2.1 t.2.2.1 y hy.2).2 hb⟩
    obtain ⟨ha, ha'⟩ := exists_add_mul_eq_of_mem_uIcc hne hp
    set r := θ t b (fibrePoint K t y)
    have hr : cond σ (-r) r ∈ Icc (-1 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := (hθ.bijOn t b).mapsTo hf
      cases σ
      exacts [⟨h1, h2⟩, ⟨by simp only [cond_true]; linarith, by simp only [cond_true]; linarith⟩]
    have hpd : ((((pathPlace K t (ends t false) (ends t true) y - lo) / (hi - lo)), cond σ (-r) r) :
      ℝ × ℝ) ∈ bandDomain := ⟨ha, hr⟩
    obtain ⟨hy', he⟩ := (hband (xor b e) y _ hpd).2
      ⟨⟨hy, by rwa [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]⟩, Prod.ext ha'.symm (by
        rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        cases σ <;> simp [pathCoord, bandPlace, bandFlip, r])⟩
    exact ⟨_, hy', _, hpd, by rw [hG]; exact he⟩

/-- **The point of the circle** of a band: the half circle of each half, the angle kept or
reflected. -/
theorem IsVertexAngles.exists_bandBase [FiniteDimensional ℝ E] (h : IsVertexCut K X v A)
    (hθ : IsVertexAngles A ends θ) (hcov : cornerPiece K X v ⊆ A true ∪ A false)
    (t : facesAt K X v 3) (σ e : Bool) :
    ∃ base : E → Circle, ContinuousOn base (levelFibre K X t) ∧ InjOn base (levelFibre K X t) ∧
      (∀ b, ∀ z ∈ levelFibre K X t ∩ A b,
        base z = circleOver (xor b e) (cond σ (-θ t b z) (θ t b z))) ∧
      ∀ z ∈ levelFibre K X t, ((base z : ℂ).im = 0 ↔ z ∈ A true ∩ A false) := by
  classical
  let f : Bool → E → Circle := fun b z => circleOver (xor b e) (cond σ (-θ t b z) (θ t b z))
  let base : E → Circle := fun z => if z ∈ A true then f true z else f false z
  have hr : ∀ b, ∀ z ∈ levelFibre K X t ∩ A b,
      cond σ (-θ t b z) (θ t b z) ∈ Icc (-1 : ℝ) 1 := fun b z hz => by
    obtain ⟨h1, h2⟩ := (hθ.bijOn t b).mapsTo hz
    cases σ
    exacts [⟨h1, h2⟩, ⟨by simp only [cond_true]; linarith, by simp only [cond_true]; linarith⟩]
  have hiff : ∀ b, ∀ z ∈ levelFibre K X t ∩ A b,
      ((f b z : ℂ).im = 0 ↔ z ∈ A (!b)) := fun b z hz => by
    rw [← h.abs_angle_eq_one_iff t.2 (hθ.continuousOn t b) (hθ.bijOn t b) hz,
      (circleOver_re_im _ (hr b z hz)).2]
    have hs : sideSign (xor b e) ≠ 0 := by cases (xor b e) <;> simp [sideSign]
    rw [mul_eq_zero, or_iff_right hs, Real.sqrt_eq_zero', sub_nonpos, one_le_sq_iff_one_le_abs]
    obtain ⟨h1, h2⟩ := hr b z hz
    constructor
    · intro h'
      rcases le_abs.1 h' with h' | h' <;> cases σ <;> simp only [cond_true, cond_false] at h' h1 h2
      exacts [.inr (le_antisymm h2 h'), .inl (by linarith), .inl (by linarith), .inr (by linarith)]
    · rintro (h' | h') <;> cases σ <;> simp [h']
  have hagree : ∀ z ∈ levelFibre K X t ∩ (A true ∩ A false), f true z = f false z := by
    rintro z ⟨hz, h1, h2⟩
    simp only [f, hθ.eqOn t ⟨hz, h1, h2⟩]
    have hu := (h.abs_angle_eq_one_iff t.2 (hθ.continuousOn t false) (hθ.bijOn t false)
      ⟨hz, h2⟩).2 h1
    have hu' : cond σ (-θ t false z) (θ t false z) = -1 ∨
        cond σ (-θ t false z) (θ t false z) = 1 := by
      rcases hu with hu | hu <;> cases σ <;> simp [hu]
    rw [circleOver_eq_of_ends hu' (xor true e), circleOver_eq_of_ends hu' (xor false e)]
  have hbase : ∀ b, ∀ z ∈ levelFibre K X t ∩ A b, base z = f b z := fun b z hz => by
    by_cases h1 : z ∈ A true
    · simp only [base, if_pos h1]
      cases b
      exacts [hagree z ⟨hz.1, h1, hz.2⟩, rfl]
    · simp only [base, if_neg h1]
      cases b
      exacts [rfl, absurd hz.2 h1]
  have hfib : ∀ z ∈ levelFibre K X t, ∃ b, z ∈ levelFibre K X t ∩ A b := fun z hz => by
    obtain ⟨x, hx, e'⟩ := (bijOn_pathPlace h.card_le t.2 (ends t false).2 (ends t true).2
      (hθ.union_ends t)).surjOn (show ((0 : ℝ), z) ∈ Icc (0 : ℝ) 1 ×ˢ levelFibre K X t from
        ⟨⟨le_rfl, zero_le_one⟩, hz⟩)
    have e'' : fibrePoint K t x = z := congrArg Prod.snd e'
    obtain ⟨b, hb⟩ : ∃ b, x ∈ A b := (hcov hx.1).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    exact ⟨b, hz, e'' ▸ (h.fibrePoint_iff b t t.2.1 t.2.2.1 x hx.2).2 hb⟩
  refine ⟨base, ?_, ?_, hbase, fun z hz => ?_⟩
  · have hc : ∀ b, ContinuousOn base (levelFibre K X t ∩ A b) := fun b => by
      refine ContinuousOn.congr ?_ (hbase b)
      have hu : ContinuousOn (fun z => cond σ (-θ t b z) (θ t b z)) (levelFibre K X t ∩ A b) := by
        cases σ
        exacts [hθ.continuousOn t b, (hθ.continuousOn t b).neg]
      exact Circle.exp.continuous.comp_continuousOn
        (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn hu))
    have hclosed : IsClosed (levelFibre K X t) :=
      (isCompact_levelFibre h.finite t.2.1.2 ⟨v, t.2.2.1⟩ h.card_le).isClosed
    refine (((hc true).union_of_isClosed (hc false) ?_ ?_).mono fun z hz => ?_)
    · exact hclosed.inter (h.isClosed_side true)
    · exact hclosed.inter (h.isClosed_side false)
    · obtain ⟨b, hb⟩ := hfib z hz
      cases b
      exacts [.inr hb, .inl hb]
  · intro z hz w hw he
    obtain ⟨b, hb⟩ := hfib z hz
    obtain ⟨b', hb'⟩ := hfib w hw
    rw [hbase b z hb, hbase b' w hb'] at he
    have hre := congrArg (fun u : Circle => (u : ℂ).re) he
    simp only [f, (circleOver_re_im _ (hr b z hb)).1, (circleOver_re_im _ (hr b' w hb')).1] at hre
    have hsame : ∀ c, z ∈ A c → w ∈ A c → z = w := fun c hzc hwc => by
      have e₁ : f c z = f c w := by
        rw [← hbase c z ⟨hz, hzc⟩, ← hbase c w ⟨hw, hwc⟩, hbase b z hb, hbase b' w hb', he]
      have h₁ := congrArg (fun u : Circle => (u : ℂ).re) e₁
      simp only [f, (circleOver_re_im _ (hr c z ⟨hz, hzc⟩)).1,
        (circleOver_re_im _ (hr c w ⟨hw, hwc⟩)).1] at h₁
      refine (hθ.bijOn t c).injOn ⟨hz, hzc⟩ ⟨hw, hwc⟩ ?_
      cases σ
      exacts [h₁, neg_injective h₁]
    by_cases hbb : b = b'
    · exact hsame b hb.2 (hbb ▸ hb'.2)
    obtain rfl : b' = !b := Bool.eq_not.2 (Ne.symm hbb)
    have him := congrArg (fun u : Circle => (u : ℂ).im) he
    have i₁ : (f b z : ℂ).im = _ := (circleOver_re_im _ (hr b z hb)).2
    have i₂ : (f (!b) w : ℂ).im = _ := (circleOver_re_im _ (hr (!b) w hb')).2
    have hs : sideSign (xor (!b) e) = -sideSign (xor b e) := by
      cases b <;> cases e <;> simp [sideSign]
    have h0 : (f b z : ℂ).im = 0 := by
      change (f b z : ℂ).im = (f (!b) w : ℂ).im at him
      rw [i₁, i₂, hre, hs] at him
      rw [i₁, hre]
      linarith
    exact hsame (!b) ((hiff b z hb).1 h0) hb'.2
  · obtain ⟨b, hb⟩ := hfib z hz
    rw [hbase b z hb, hiff b z hb]
    cases b
    exacts [⟨fun h' => ⟨h', hb.2⟩, fun h' => h'.1⟩, ⟨fun h' => ⟨hb.2, h'⟩, fun h' => h'.2⟩]

end Canon.ShadowRow

end
