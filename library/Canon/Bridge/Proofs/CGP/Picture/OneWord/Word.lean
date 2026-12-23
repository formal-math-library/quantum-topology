import Canon.Bridge.Proofs.CGP.Picture.OneWord.Agreement

/-!
# Pictures of one word agree

Two pictures that show one word of slices agree: in every slice the elementary tangles agree
along a change of heights that takes event to event, the strands beside them are in the same
order, and slices that agree stack, since at a height without two points over one place of the
plane the order from left to right determines the correspondence.

## Main results

* `Canon.Skein.OneWord.exists_agrees_of_isWordPicture`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.Skein.OneWord

open RibbonTangle (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P P' Q Q' Q₁ Q₂ Q₁' Q₂' : SpacePicture κ Coupon} {a b c a' b' c' : ℝ}

section HeightMaps

/-- An interval is mapped onto another by an increasing affine map. -/
lemma exists_affineMap (h : a < b) (h' : a' < b') :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧ StrictMonoOn g (Icc a b) ∧ g a = a' ∧ g b = b' ∧
      ∀ u : ℝ, g (a + (b - a) * u) = a' + (b' - a') * u := by
  have h0 : 0 < b - a := sub_pos.2 h
  refine ⟨fun y => a' + (b' - a') * ((y - a) / (b - a)), by fun_prop, fun x _ y _ hxy => ?_,
    by simp, by simp [h0.ne'], fun u => by field_simp; ring⟩
  have := sub_pos.2 h'
  dsimp only
  gcongr

/-- Increasing maps of adjacent intervals that agree at the common end join to one. -/
lemma exists_glued {g₁ g₂ : ℝ → ℝ} (hac : a ≤ c) (hcb : c ≤ b) (h1 : ContinuousOn g₁ (Icc a c))
    (h2 : ContinuousOn g₂ (Icc c b)) (m1 : StrictMonoOn g₁ (Icc a c))
    (m2 : StrictMonoOn g₂ (Icc c b)) (he : g₁ c = g₂ c) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧ StrictMonoOn g (Icc a b) ∧
      EqOn g g₁ (Icc a c) ∧ EqOn g g₂ (Icc c b) := by
  set g : ℝ → ℝ := fun y => if y ≤ c then g₁ y else g₂ y
  have e1 : EqOn g g₁ (Icc a c) := fun y hy => if_pos hy.2
  have e2 : EqOn g g₂ (Icc c b) := fun y hy => by
    rcases hy.1.eq_or_lt with rfl | h
    · exact (if_pos le_rfl).trans he
    · exact if_neg (not_le.2 h)
  refine ⟨g, ?_, ?_, e1, e2⟩
  · rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact (h1.congr e1).union_of_isClosed (h2.congr e2) isClosed_Icc isClosed_Icc
  · intro x hx y hy hxy
    rcases le_total y c with hyc | hyc
    · rw [e1 ⟨hx.1, hxy.le.trans hyc⟩, e1 ⟨hy.1, hyc⟩]
      exact m1 ⟨hx.1, hxy.le.trans hyc⟩ ⟨hy.1, hyc⟩ hxy
    rcases le_total c x with hxc | hxc
    · rw [e2 ⟨hxc, hx.2⟩, e2 ⟨hyc, hy.2⟩]
      exact m2 ⟨hxc, hx.2⟩ ⟨hyc, hy.2⟩ hxy
    rw [e1 ⟨hx.1, hxc⟩, e2 ⟨hyc, hy.2⟩]
    rcases hxc.eq_or_lt with rfl | h
    · rw [he]
      exact m2 (left_mem_Icc.2 hcb) ⟨hyc, hy.2⟩ hxy
    · calc g₁ x < g₁ c := m1 ⟨hx.1, hxc⟩ (right_mem_Icc.2 hac) h
        _ = g₂ c := he
        _ ≤ g₂ y := m2.monotoneOn (left_mem_Icc.2 hcb) ⟨hyc, hy.2⟩ hyc

/-- A height between `a` and `b` is mapped to one between `a'` and `b'`. -/
lemma exists_heightMap {m m' : ℝ} (hm : m ∈ Ioo a b) (hm' : m' ∈ Ioo a' b') :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧ StrictMonoOn g (Icc a b) ∧ g a = a' ∧ g b = b' ∧
      g m = m' := by
  obtain ⟨g₁, c1, m1, a1, b1, -⟩ := exists_affineMap hm.1 hm'.1
  obtain ⟨g₂, c2, m2, a2, b2, -⟩ := exists_affineMap hm.2 hm'.2
  obtain ⟨g, hg, hmono, e1, e2⟩ :=
    exists_glued hm.1.le hm.2.le c1 c2 m1 m2 (b1.trans a2.symm)
  exact ⟨g, hg, hmono, (e1 (left_mem_Icc.2 hm.1.le)).trans a1,
    (e2 (right_mem_Icc.2 hm.2.le)).trans b2, (e1 (right_mem_Icc.2 hm.1.le)).trans b1⟩

/-- A band between `a` and `b` is mapped affinely to one between `a'` and `b'`. -/
lemma exists_bandMap {q h q' h' : ℝ} (ha : a < q) (hh : 0 < h) (hb : q + h < b) (ha' : a' < q')
    (hh' : 0 < h') (hb' : q' + h' < b') :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧ StrictMonoOn g (Icc a b) ∧ g a = a' ∧ g b = b' ∧
      ∀ u ∈ Icc (0 : ℝ) 1, g (q + h * u) = q' + h' * u := by
  obtain ⟨g₁, c1, m1, a1, b1, -⟩ := exists_affineMap ha ha'
  obtain ⟨g₂, c2, m2, a2, b2, aff⟩ :=
    exists_affineMap (lt_add_of_pos_right q hh) (lt_add_of_pos_right q' hh')
  obtain ⟨g₃, c3, m3, a3, b3, -⟩ := exists_affineMap hb hb'
  obtain ⟨g₄, c4, m4, e1, e2⟩ :=
    exists_glued ha.le (by linarith) c1 c2 m1 m2 (b1.trans a2.symm)
  obtain ⟨g, hg, hmono, e4, e3⟩ := exists_glued (by linarith : a ≤ q + h) hb.le c4 c3 m4 m3
    ((e2 (right_mem_Icc.2 (by linarith))).trans (b2.trans a3.symm))
  refine ⟨g, hg, hmono, ?_, ?_, fun u hu => ?_⟩
  · rw [e4 ⟨le_rfl, by linarith⟩, e1 ⟨le_rfl, ha.le⟩, a1]
  · rw [e3 (right_mem_Icc.2 hb.le), b3]
  · have hq : q + h * u ∈ Icc q (q + h) := by
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hu.2 hh.le, mul_nonneg hh.le hu.1]
    rw [e4 ⟨ha.le.trans hq.1, hq.2⟩, e2 hq]
    simpa using aff u

end HeightMaps

section Elementary

/-- The two strands of an elementary tangle. -/
lemma eq_zero_one_of_lt {i j : Fin 2} (h : i < j) : i = 0 ∧ j = 1 := by omega

variable {s : List (TangleEnd κ)} {g : ℝ → ℝ}

/-- Pictures of vertical strands with the same ends agree along any change of heights. -/
lemma exists_agrees_of_isVertical (hQ : IsVertical Q s a b) (hQ' : IsVertical Q' s a' b')
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) (hmono : StrictMonoOn g (Icc a b))
    (ha : g a = a') (hb : g b = b') :
    ∃ R, Agrees Q Q' g a b a' b' R ∅ := by
  obtain ⟨hc, γ, hγ, ho⟩ := hQ
  obtain ⟨hc', γ', hγ', ho'⟩ := hQ'
  refine ⟨_, agrees_of_strands hγ hγ' hab hg hmono ha hb (fun _ => ⟨le_rfl, hab.le, le_rfl⟩)
    (fun _ => ha) (fun _ => hb) (fun i j hij y hy _ => .inr ⟨?_, fun _ => (ho i j hij y hy).ne⟩)
    (by simpa using hc) (by simpa using hc') (by simp) (pairwise_empty _)⟩
  refine .of_lt (ho i j hij y hy) (ho' i j hij (g y) ⟨?_, ?_⟩)
  · rw [← ha]; exact hmono.monotoneOn (left_mem_Icc.2 hab.le) hy hy.1
  · rw [← hb]; exact hmono.monotoneOn hy (right_mem_Icc.2 hab.le) hy.2

/-- Two pictures of one elementary tangle agree. -/
theorem exists_agrees_of_isElementary : ∀ {x : SlicedTangle.Generator κ Coupon},
    IsElementary Q a b x → IsElementary Q' a' b' x → ∃ g R C, Agrees Q Q' g a b a' b' R C
  | .crossing _ _ o, ⟨hc, γ, m, hm, hγ, hl, hr, he, hz⟩,
      ⟨hc', γ', m', hm', hγ', hl', hr', he', hz'⟩ => by
    obtain ⟨g, hg, hmono, ha, hb, hgm⟩ := exists_heightMap hm hm'
    have hab := hm.1.trans hm.2
    refine ⟨g, _, ∅, agrees_of_strands hγ hγ' hab hg hmono ha hb
      (fun _ => ⟨le_rfl, hab.le, le_rfl⟩) (fun _ => ha) (fun _ => hb) (fun i j hij y hy _ => ?_)
      (by simpa using hc) (by simpa using hc') (by simp) (pairwise_empty _)⟩
    obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt hij
    right
    have hmem : m ∈ Icc a b := Ioo_subset_Icc_self hm
    rcases lt_trichotomy y m with h | rfl | h
    · have h1 : g a ≤ g y := hmono.monotoneOn (left_mem_Icc.2 hab.le) hy hy.1
      have h2 : g y < g m := hmono hy hmem h
      rw [ha] at h1
      rw [hgm] at h2
      exact ⟨.of_lt (hl y ⟨hy.1, h⟩) (hl' _ ⟨h1, h2⟩), fun _ => (hl y ⟨hy.1, h⟩).ne⟩
    · refine ⟨.inr ⟨he.symm, by rw [hgm, he'], ?_⟩,
        fun h => (h.elim hm.1.ne' hm.2.ne).elim⟩
      rw [hgm]
      cases o <;> simp only [cond_true, cond_false] at hz hz' <;> nlinarith
    · have h1 : g y ≤ g b := hmono.monotoneOn hy (right_mem_Icc.2 hab.le) hy.2
      have h2 : g m < g y := hmono hmem hy h
      rw [hb] at h1
      rw [hgm] at h2
      exact ⟨(SameSide.of_lt (hr y ⟨h, hy.2⟩) (hr' _ ⟨h2, h1⟩)).symm,
        fun _ => (hr y ⟨h, hy.2⟩).ne'⟩
  | .cup _, ⟨hc, γ, m, hm, hγ, he, ho⟩, ⟨hc', γ', m', hm', hγ', he', ho'⟩ => by
    obtain ⟨g, hg, hmono, ha, hb, hgm⟩ := exists_heightMap hm hm'
    have hab := hm.1.trans hm.2
    refine ⟨g, _, ∅, agrees_of_strands hγ hγ' hab hg hmono ha hb
      (fun _ => ⟨hm.1.le, hm.2.le, le_rfl⟩) (fun _ => hgm) (fun _ => hb)
      (fun i j hij y hy _ => ?_) (by simpa using hc) (by simpa using hc') (by simp)
      (pairwise_empty _)⟩
    obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt hij
    have hy' : y ∈ Icc a b := ⟨hm.1.le.trans hy.1, hy.2⟩
    rcases hy.1.eq_or_lt with rfl | h
    · exact .inl ⟨he, by rw [hgm]; exact he', hm.1.ne', hm.2.ne⟩
    · have h1 : g y ≤ g b := hmono.monotoneOn hy' (right_mem_Icc.2 hab.le) hy.2
      have h2 : g m < g y := hmono (Ioo_subset_Icc_self hm) hy' h
      rw [hb] at h1
      rw [hgm] at h2
      exact .inr ⟨.of_lt (ho y ⟨h, hy.2⟩) (ho' _ ⟨h2, h1⟩), fun _ => (ho y ⟨h, hy.2⟩).ne⟩
  | .cap _, ⟨hc, γ, m, hm, hγ, he, ho⟩, ⟨hc', γ', m', hm', hγ', he', ho'⟩ => by
    obtain ⟨g, hg, hmono, ha, hb, hgm⟩ := exists_heightMap hm hm'
    have hab := hm.1.trans hm.2
    refine ⟨g, _, ∅, agrees_of_strands hγ hγ' hab hg hmono ha hb
      (fun _ => ⟨le_rfl, hm.1.le, hm.2.le⟩) (fun _ => ha) (fun _ => hgm)
      (fun i j hij y hy _ => ?_) (by simpa using hc) (by simpa using hc') (by simp)
      (pairwise_empty _)⟩
    obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt hij
    have hy' : y ∈ Icc a b := ⟨hy.1, hy.2.trans hm.2.le⟩
    rcases hy.2.eq_or_lt with rfl | h
    · exact .inl ⟨he, by rw [hgm]; exact he', hm.1.ne', hm.2.ne⟩
    · have h1 : g a ≤ g y := hmono.monotoneOn (left_mem_Icc.2 hab.le) hy' hy.1
      have h2 : g y < g m := hmono hy' (Ioo_subset_Icc_self hm) h
      rw [ha] at h1
      rw [hgm] at h2
      exact .inr ⟨.of_lt (ho y ⟨hy.1, h⟩) (ho' _ ⟨h1, h2⟩), fun _ => (ho y ⟨hy.1, h⟩).ne⟩
  | .coupon (s := s) (t := t) box, ⟨q, r, h, γ, hr, hh, hqa, hqb, hc, hγ, hbot, htop, hob, hot⟩,
      ⟨q', r', h', γ', hr', hh', hqa', hqb', hc', hγ', hbot', htop', hob', hot'⟩ => by
    obtain ⟨g, hg, hmono, ha, hb, haff⟩ := exists_bandMap hqa hh hqb hqa' hh' hqb'
    have hab : a < b := by linarith
    have hq : g (q 1) = q' 1 := by simpa using haff 0 ⟨le_rfl, zero_le_one⟩
    have hqh : g (q 1 + h) = q' 1 + h' := by simpa using haff 1 ⟨zero_le_one, le_rfl⟩
    let l : CouponLabel κ Coupon := ⟨s, t, box⟩
    let C : CouponPair κ Coupon := ⟨q, q', r, h, r', h', l⟩
    set lo : Fin (s.length + t.length) → ℝ := Fin.append (fun _ => a) fun _ => q 1 + h with hlo
    set hi : Fin (s.length + t.length) → ℝ := Fin.append (fun _ => q 1) fun _ => b with hhi
    have hgl : ∀ y ∈ Icc a (q 1), g y ∈ Icc a' (q' 1) := fun y hy => by
      rw [← ha, ← hq]
      exact ⟨hmono.monotoneOn (left_mem_Icc.2 hab.le) ⟨hy.1, by linarith [hy.2]⟩ hy.1,
        hmono.monotoneOn ⟨hy.1, by linarith [hy.2]⟩ ⟨hqa.le, by linarith⟩ hy.2⟩
    have hgh : ∀ y ∈ Icc (q 1 + h) b, g y ∈ Icc (q' 1 + h') b' := fun y hy => by
      rw [← hb, ← hqh]
      exact ⟨hmono.monotoneOn ⟨by linarith, hqb.le⟩ ⟨by linarith [hy.1], hy.2⟩ hy.1,
        hmono.monotoneOn ⟨by linarith [hy.1], hy.2⟩ (right_mem_Icc.2 hab.le) hy.2⟩
    refine ⟨g, strandPairs g lo hi γ γ', {C}, agrees_of_strands hγ hγ' hab hg hmono ha hb
      (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i j hij y hy hy' => ?_)
      (by rw [hc, image_singleton]; rfl) (by rw [hc', image_singleton]; rfl) ?_
      (pairwise_singleton _ _)⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [lo, hi] <;> constructor <;>
        linarith
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [lo, ha, hqh]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hi, hb, hq]
    · right
      revert hij hy hy'
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [lo, hi] <;>
        intro hij hy1 hy2
      · intro hy3 hy4
        have hy1 := (⟨hy3, hy4⟩ : y ∈ Icc a (q 1))
        have hij' : i < j := hij
        exact ⟨.of_lt (hob i j hij' y hy1) (hob' i j hij' _ (hgl y hy1)),
          fun _ => (hob i j hij' y hy1).ne⟩
      · intro hy3 hy4
        linarith
      · intro hy3 hy4
        linarith
      · intro hy3 hy4
        have hy1 := (⟨hy3, hy4⟩ : y ∈ Icc (q 1 + h) b)
        have hij' : i < j := hij
        exact ⟨.of_lt (hot i j hij' y hy1) (hot' i j hij' _ (hgh y hy1)),
          fun _ => (hot i j hij' y hy1).ne⟩
    · rintro _ rfl
      refine ⟨hr, hh, hr', hh', hqa, hqb, haff, ?_, fun p hp hpy => .inr (.inr ?_)⟩
      · rintro (i | i)
        · refine mem_iUnion.2 ⟨Fin.castAdd _ i, q 1, ?_, Prod.ext (hbot i) ?_⟩
          · simp [lo, hi, hqa.le]
          · show γ' _ (g (q 1)) = _
            rw [hq]
            exact hbot' i
        · refine mem_iUnion.2 ⟨Fin.natAdd _ i, q 1 + h, ?_, Prod.ext (htop i) ?_⟩
          · simp [lo, hi, hqb.le]
          · show γ' _ (g (q 1 + h)) = _
            rw [hqh]
            exact htop' i
      · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hp
        change γ i y 1 ∈ Icc (q 1) (q 1 + h) at hpy
        rw [hγ.2.1 i y hy] at hpy
        revert hy
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro hy <;>
          simp [lo, hi] at hy
        · obtain rfl : y = q 1 := le_antisymm hy.2 hpy.1
          exact ⟨.inl i, hbot i, by show γ' _ (g (q 1)) = _; rw [hq]; exact hbot' i⟩
        · obtain rfl : y = q 1 + h := le_antisymm hpy.2 hy.1
          exact ⟨.inr i, htop i, by show γ' _ (g (q 1 + h)) = _; rw [hqh]; exact htop' i⟩

end Elementary

section Beside

lemma points_union (Q₁ Q₂ : SpacePicture κ Coupon) :
    (Q₁.union Q₂).points = Q₁.points ∪ Q₂.points := by
  simp only [RibbonPicture.points, RibbonPicture.ribbonSet, RibbonPicture.union,
    RibbonPicture.ribbons, RibbonPicture.coupons, image_union, biUnion_union]
  ac_rfl

variable {g : ℝ → ℝ} {R₁ R₂ : Set (Space × Space)} {C₁ C₂ : Set (CouponPair κ Coupon)}

/-- The points of a coupon of the first picture are points of it, and likewise in the second. -/
lemma Agrees.point_mem (hA : Agrees P P' g a b a' b' R₁ C₁) {d : CouponPair κ Coupon}
    (hd : d ∈ C₁) {u : ℝ × ℝ} (hu : u ∈ Icc (0 : ℝ × ℝ) 1) :
    d.point u ∈ P.points ∧ d.point' u ∈ P'.points := by
  refine ⟨.inr (mem_biUnion (hA.coupons ▸ mem_image_of_mem _ hd) ⟨⟨u, hu⟩, rfl⟩), .inr ?_⟩
  exact mem_biUnion (hA.coupons' ▸ mem_image_of_mem _ hd) ⟨⟨u, hu⟩, rfl⟩

/-- At the height of a coupon the two sides of the corresponding coupons are at corresponding
heights. -/
lemma CouponPair.exists_level {d : CouponPair κ Coupon} {R : Set (Space × Space)}
    (hd : d.Fits g R a b) {y : ℝ} (hy : y ∈ d.band) (x : ℝ) :
    ∃ v ∈ Icc (0 : ℝ) 1, d.point (x, v) 1 = y ∧ d.point' (x, v) 1 = g y := by
  have h := hd.height_pos
  refine ⟨(y - d.corner 1) / d.height,
    ⟨div_nonneg (by linarith [hy.1]) h.le, (div_le_one h).2 (by linarith [hy.2])⟩, ?_⟩
  have e : d.corner 1 + d.height * ((y - d.corner 1) / d.height) = y := by field_simp; ring
  have e' := hd.map_height _ (show (y - d.corner 1) / d.height ∈ Icc (0 : ℝ) 1 from
    ⟨div_nonneg (by linarith [hy.1]) h.le, (div_le_one h).2 (by linarith [hy.2])⟩)
  rw [e] at e'
  constructor
  · simp [flatCoupon, e]
  · simp [flatCoupon, e']

/-- Agreeing pictures side by side agree. -/
theorem Agrees.beside (h₁ : Agrees Q₁ Q₁' g a b a' b' R₁ C₁)
    (h₂ : Agrees Q₂ Q₂' g a b a' b' R₂ C₂) (hsep : ∀ z ∈ Q₁.points, ∀ w ∈ Q₂.points,
      z 1 = w 1 → z 0 < w 0)
    (hsep' : ∀ z ∈ Q₁'.points, ∀ w ∈ Q₂'.points, z 1 = w 1 → z 0 < w 0)
    (hC : C₁ = ∅ ∨ C₂ = ∅) :
    Agrees (Q₁.union Q₂) (Q₁'.union Q₂') g a b a' b' (R₁ ∪ R₂) (C₁ ∪ C₂) := by
  have hrs : (Q₁.union Q₂).ribbonSet = Q₁.ribbonSet ∪ Q₂.ribbonSet := image_union ..
  have hrs' : (Q₁'.union Q₂').ribbonSet = Q₁'.ribbonSet ∪ Q₂'.ribbonSet := image_union ..
  have hlt : ∀ p ∈ R₁, ∀ q ∈ R₂, p.1 1 = q.1 1 → p.1 0 < q.1 0 ∧ p.2 0 < q.2 0 :=
    fun p hp q hq he => by
      obtain ⟨m1, m1', -, e1⟩ := h₁.mem p hp
      obtain ⟨m2, m2', -, e2⟩ := h₂.mem q hq
      exact ⟨hsep _ (.inl m1) _ (.inl m2) he, hsep' _ (.inl m1') _ (.inl m2') (by rw [e1, e2, he])⟩
  refine
    { lt := h₁.lt, continuousOn := h₁.continuousOn, strictMonoOn := h₁.strictMonoOn
      map_left := h₁.map_left, map_right := h₁.map_right
      isCompact := h₁.isCompact.union h₂.isCompact
      mem := ?_, covered := ?_, covered' := ?_, order := ?_
      finite_level := fun y => ((h₁.finite_level y).union (h₂.finite_level y)).subset ?_
      apart := ?_, framed := fun d hd => hd.elim (h₁.framed d) (h₂.framed d)
      framed' := fun d hd => hd.elim (h₁.framed' d) (h₂.framed' d), directed := ?_
      coupons := ?_, coupons' := ?_, fits := ?_, disjoint := ?_ }
  · rintro p (hp | hp)
    · obtain ⟨m, m', h⟩ := h₁.mem p hp
      exact ⟨hrs ▸ .inl m, hrs' ▸ .inl m', h⟩
    · obtain ⟨m, m', h⟩ := h₂.mem p hp
      exact ⟨hrs ▸ .inr m, hrs' ▸ .inr m', h⟩
  · rw [hrs]
    rintro z (hz | hz)
    exacts [(h₁.covered z hz).imp fun _ => .inl, (h₂.covered z hz).imp fun _ => .inr]
  · rw [hrs']
    rintro w (hw | hw)
    exacts [(h₁.covered' w hw).imp fun _ => .inl, (h₂.covered' w hw).imp fun _ => .inr]
  · rintro p (hp | hp) q (hq | hq) hne he
    · exact h₁.order p hp q hq hne he
    · exact .of_lt (hlt p hp q hq he).1 (hlt p hp q hq he).2
    · exact (SameSide.of_lt (hlt q hq p hp he.symm).1 (hlt q hq p hp he.symm).2).symm
    · exact h₂.order p hp q hq hne he
  · rintro p ⟨hp | hp, e⟩
    exacts [.inl ⟨hp, e⟩, .inr ⟨hp, e⟩]
  · rintro p (hp | hp) q (hq | hq) hne he hy
    · exact h₁.apart p hp q hq hne he hy
    · exact (hlt p hp q hq he).1.ne
    · exact (hlt q hq p hp he.symm).1.ne'
    · exact h₂.apart p hp q hq hne he hy
  · obtain ⟨E₁, f₁, hE₁⟩ := h₁.directed
    obtain ⟨E₂, f₂, hE₂⟩ := h₂.directed
    refine ⟨E₁ ∪ E₂, f₁.union f₂, ?_⟩
    rintro p (hp | hp) hpE d hd hdp d' hd' hdp'
    · obtain ⟨m, m', -, -⟩ := h₁.mem p hp
      refine hE₁ p hp (fun h => hpE (.inl h)) d (hd.resolve_right fun hd => ?_) hdp d'
        (hd'.resolve_right fun hd => ?_) hdp'
      · exact lt_irrefl _ (hsep _ (.inl m) _ (.inl ⟨d, hd, hdp⟩) rfl)
      · exact lt_irrefl _ (hsep' _ (.inl m') _ (.inl ⟨d', hd, hdp'⟩) rfl)
    · obtain ⟨m, m', -, -⟩ := h₂.mem p hp
      refine hE₂ p hp (fun h => hpE (.inr h)) d (hd.resolve_left fun hd => ?_) hdp d'
        (hd'.resolve_left fun hd => ?_) hdp'
      · exact lt_irrefl _ (hsep _ (.inl ⟨d, hd, hdp⟩) _ (.inl m) rfl)
      · exact lt_irrefl _ (hsep' _ (.inl ⟨d', hd, hdp'⟩) _ (.inl m') rfl)
  · rw [image_union, ← h₁.coupons, ← h₂.coupons]; rfl
  · rw [image_union, ← h₁.coupons', ← h₂.coupons']; rfl
  · rintro d (hd | hd)
    · have F := h₁.fits d hd
      refine { F with port := fun j => .inl (F.port j), side := ?_ }
      rintro p (hp | hp) hy
      · exact F.side p hp hy
      · obtain ⟨m, m', -, e⟩ := h₂.mem p hp
        obtain ⟨v, hv, ev, ev'⟩ := CouponPair.exists_level F hy 1
        have hu : ((1 : ℝ), v) ∈ Icc (0 : ℝ × ℝ) 1 := ⟨⟨zero_le_one, hv.1⟩, le_rfl, hv.2⟩
        obtain ⟨n, n'⟩ := h₁.point_mem hd hu
        exact .inr (.inl ⟨by simpa [flatCoupon] using hsep _ n _ (.inl m) ev,
          by simpa [flatCoupon] using hsep' _ n' _ (.inl m') (ev'.trans e.symm)⟩)
    · have F := h₂.fits d hd
      refine { F with port := fun j => .inr (F.port j), side := ?_ }
      rintro p (hp | hp) hy
      · obtain ⟨m, m', -, e⟩ := h₁.mem p hp
        obtain ⟨v, hv, ev, ev'⟩ := CouponPair.exists_level F hy 0
        have hu : ((0 : ℝ), v) ∈ Icc (0 : ℝ × ℝ) 1 := ⟨⟨le_rfl, hv.1⟩, zero_le_one, hv.2⟩
        obtain ⟨n, n'⟩ := h₂.point_mem hd hu
        exact .inl ⟨by simpa [flatCoupon] using hsep _ (.inl m) _ n ev.symm,
          by simpa [flatCoupon] using hsep' _ (.inl m') _ n' (e.trans ev'.symm)⟩
      · exact F.side p hp hy
  · rcases hC with rfl | rfl <;> simpa using by first | exact h₂.disjoint | exact h₁.disjoint

end Beside

section Slabs

variable {g : ℝ → ℝ} {R R₁ R₂ : Set (Space × Space)} {C C₁ C₂ : Set (CouponPair κ Coupon)}

/-- The points at heights from `a` to `b`. -/
def slab (a b : ℝ) : Set Space := {z | z 1 ∈ Icc a b}

/-- In a slab the walls of a slice cut a picture into three. -/
lemma restrict_slab_eq_union {p q : ℝ → ℝ}
    (havoid : ∀ z ∈ P.points, z 1 ∈ Icc a b → z 0 ≠ p (z 1) ∧ z 0 ≠ q (z 1)) :
    P.restrict (slab a b) =
      ((P.restrict {z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}).union
        (P.restrict {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)})).union
        (P.restrict {z | z 1 ∈ Icc a b ∧ q (z 1) < z 0}) := by
  have key : ∀ z ∈ P.points, (z ∈ slab a b ↔ ((z 1 ∈ Icc a b ∧ z 0 < p (z 1)) ∨
      (z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1))) ∨ (z 1 ∈ Icc a b ∧ q (z 1) < z 0)) := by
    intro z hz
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := havoid z hz h
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · exact .inl (.inl ⟨h, h1⟩)
      rcases lt_or_gt_of_ne h2 with h2 | h2
      exacts [.inl (.inr ⟨h, h1, h2⟩), .inr ⟨h, h2⟩]
    · rintro ((h | h) | h) <;> exact h.1
  refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun d => ?_)
  · refine ⟨fun ⟨hd, h⟩ => ?_, ?_⟩
    · exact ((key _ (.inl ⟨d, hd, rfl⟩)).1 h).imp (Or.imp (⟨hd, ·⟩) (⟨hd, ·⟩)) (⟨hd, ·⟩)
    · rintro ((h | h) | h) <;> exact ⟨h.1, h.2.1⟩
  · refine ⟨fun ⟨hd, t, ht⟩ => ?_, ?_⟩
    · exact ((key _ (.inr (mem_biUnion hd ⟨t, rfl⟩))).1 ht).imp
        (Or.imp (⟨hd, t, ·⟩) (⟨hd, t, ·⟩)) (⟨hd, t, ·⟩)
    · rintro ((⟨hd, t, ht⟩ | ⟨hd, t, ht⟩) | ⟨hd, t, ht⟩) <;> exact ⟨hd, t, ht.1⟩

/-- The points of vertical strands are in their slab and on their side of a wall. -/
lemma forall_mem_points_of_isVertical {U : Set Space} {s : List (TangleEnd κ)}
    (h : IsVertical (P.restrict U) s a b) : ∀ z ∈ (P.restrict U).points, z ∈ U := by
  rintro z (⟨d, hd, rfl⟩ | hz)
  · exact hd.2
  · rw [h.1] at hz
    simp at hz

/-- A picture of an elementary tangle between two walls lies between them. -/
lemma forall_mem_points_of_isElementary {p q : ℝ → ℝ} (hp : ContinuousOn p (Icc a b))
    (hq : ContinuousOn q (Icc a b))
    (havoid : ∀ z ∈ P.points, z 1 ∈ Icc a b → z 0 ≠ p (z 1) ∧ z 0 ≠ q (z 1))
    {U : Set Space} (hU : U = {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}) :
    ∀ {x : SlicedTangle.Generator κ Coupon}, IsElementary (P.restrict U) a b x →
      ∀ z ∈ (P.restrict U).points, z ∈ U := by
  have base : ∀ (x : Space), x ∈ (P.restrict U).ribbonSet → x ∈ U := by
    rintro _ ⟨d, hd, rfl⟩; exact hd.2
  rintro x hx z (hz | hz)
  · exact base z hz
  cases x with
  | crossing _ _ _ => rw [hx.1] at hz; simp at hz
  | cup _ => rw [hx.1] at hz; simp at hz
  | cap _ => rw [hx.1] at hz; simp at hz
  | coupon box =>
    obtain ⟨c, r, h, γ, hr, hh, hca, hcb, hc, -⟩ := hx
    obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 hz
    obtain ⟨⟨-, t₀, ht₀⟩, hdeq⟩ := (⟨hd, hc ▸ hd⟩ : d ∈ (P.restrict U).coupons ∧ d ∈ _)
    rw [mem_singleton_iff] at hdeq
    obtain ⟨t, rfl⟩ := hzd
    have hmem : ∀ u ∈ Icc (0 : ℝ × ℝ) 1,
        flatCoupon c r h u ∈ P.points ∧ flatCoupon c r h u 1 ∈ Icc a b := fun u hu => by
      refine ⟨.inr (mem_biUnion hd.1 ⟨⟨u, hu⟩, by rw [hdeq]⟩), ?_⟩
      have : 0 ≤ u.2 := hu.1.2
      have : u.2 ≤ 1 := hu.2.2
      simp [flatCoupon]
      constructor <;> nlinarith
    have hconn : IsPreconnected (flatCoupon c r h '' Icc (0 : ℝ × ℝ) 1) :=
      (show IsPreconnected (Icc ((0, 0) : ℝ × ℝ) (1, 1)) from Icc_prod_Icc (0 : ℝ) 1 (0 : ℝ) 1 ▸
        isPreconnected_Icc.prod isPreconnected_Icc).image _ (by unfold flatCoupon; fun_prop)
    have ht₀' : flatCoupon c r h t₀ ∈ U := by simpa [hdeq] using ht₀
    show d.1 t ∈ U
    rw [hdeq]
    subst hU
    have side : ∀ (w : ℝ → ℝ), ContinuousOn w (Icc a b) →
        (∀ z ∈ P.points, z 1 ∈ Icc a b → z 0 ≠ w (z 1)) →
        ∀ u ∈ Icc (0 : ℝ × ℝ) 1, ∀ v ∈ Icc (0 : ℝ × ℝ) 1,
          w (flatCoupon c r h u 1) < flatCoupon c r h u 0 →
            w (flatCoupon c r h v 1) < flatCoupon c r h v 0 := fun w hw hne u hu v hv hlt => by
      by_contra hle
      have hcont : ContinuousOn (fun z : Space => z 0 - w (z 1))
          (flatCoupon c r h '' Icc (0 : ℝ × ℝ) 1) := by
        refine (Continuous.continuousOn (by fun_prop)).sub (hw.comp
          (Continuous.continuousOn (by fun_prop)) ?_)
        rintro _ ⟨u, hu, rfl⟩
        exact (hmem u hu).2
      obtain ⟨_, ⟨e, he, rfl⟩, h0⟩ := hconn.intermediate_value (mem_image_of_mem _ hv)
        (mem_image_of_mem _ hu) hcont (show (0 : ℝ) ∈ Icc _ _ from
          ⟨by linarith [not_lt.1 hle], by linarith⟩)
      exact hne _ (hmem e he).1 (hmem e he).2 (sub_eq_zero.1 h0)
    refine ⟨(hmem t t.2).2, side p hp (fun z hz hy => (havoid z hz hy).1) t₀ t₀.2 t t.2
      ht₀'.2.1, ?_⟩
    by_contra hle
    have hgt : q (flatCoupon c r h t 1) < flatCoupon c r h t 0 :=
      (not_lt.1 hle).lt_of_ne' (havoid _ (hmem t t.2).1 (hmem t t.2).2).2
    exact (side q hq (fun z hz hy => (havoid z hz hy).2) t t.2 t₀ t₀.2 hgt).not_gt ht₀'.2.2

/-- Two pictures of one slice agree. -/
theorem exists_agrees_of_isSlice {x : SlicedTangle.Slice κ Coupon} (hP : IsSlice P x a b)
    (hP' : IsSlice P' x a' b') :
    ∃ g R C, Agrees (P.restrict (slab a b)) (P'.restrict (slab a' b')) g a b a' b' R C := by
  obtain ⟨p, q, hp, hq, hpq, hav, hL, hM, hR⟩ := hP
  obtain ⟨p', q', hp', hq', hpq', hav', hL', hM', hR'⟩ := hP'
  obtain ⟨g, RM, CM, hAM⟩ := exists_agrees_of_isElementary hM hM'
  obtain ⟨RL, hAL⟩ := exists_agrees_of_isVertical hL hL' hAM.lt hAM.continuousOn
    hAM.strictMonoOn hAM.map_left hAM.map_right
  obtain ⟨RR, hAR⟩ := exists_agrees_of_isVertical hR hR' hAM.lt hAM.continuousOn
    hAM.strictMonoOn hAM.map_left hAM.map_right
  rw [restrict_slab_eq_union hav, restrict_slab_eq_union hav']
  have mL := forall_mem_points_of_isVertical hL
  have mL' := forall_mem_points_of_isVertical hL'
  have mR := forall_mem_points_of_isVertical hR
  have mR' := forall_mem_points_of_isVertical hR'
  have mM := forall_mem_points_of_isElementary hp hq hav rfl hM
  have mM' := forall_mem_points_of_isElementary hp' hq' hav' rfl hM'
  refine ⟨g, _, _,
    (hAL.beside hAM (fun z hz w hw e => ?_) (fun z hz w hw e => ?_) (.inl rfl)).beside
    hAR (fun z hz w hw e => ?_) (fun z hz w hw e => ?_) (.inr rfl)⟩
  · exact (mL z hz).2.trans (e ▸ (mM w hw).2.1)
  · exact (mL' z hz).2.trans (e ▸ (mM' w hw).2.1)
  · rw [points_union] at hz
    rcases hz with hz | hz
    · exact (mL z hz).2.trans ((hpq _ (mL z hz).1).trans (e ▸ (mR w hw).2))
    · exact (mM z hz).2.2.trans (e ▸ (mR w hw).2)
  · rw [points_union] at hz
    rcases hz with hz | hz
    · exact (mL' z hz).2.trans ((hpq' _ (mL' z hz).1).trans (e ▸ (mR' w hw).2))
    · exact (mM' z hz).2.2.trans (e ▸ (mR' w hw).2)

/-- Agreeing slabs that meet have the same correspondence at the common height. -/
lemma Agrees.level_subset {g₁ g₂ : ℝ → ℝ}
    (h₁ : Agrees (P.restrict (slab a c)) (P'.restrict (slab a' c')) g₁ a c a' c' R₁ C₁)
    (h₂ : Agrees (P.restrict (slab c b)) (P'.restrict (slab c' b')) g₂ c b c' b' R₂ C₂) :
    ∀ p ∈ R₁, p.1 1 = c → p ∈ R₂ := by
  intro p hp hpc
  set A : Set (Space × Space) := {r ∈ R₁ | r.1 1 = c}
  set B : Set (Space × Space) := {r ∈ R₂ | r.1 1 = c}
  have hwm : ∀ r ∈ R₁, r.1 1 = c → r.2 1 = c' := fun r hr e => by
    rw [(h₁.mem r hr).2.2.2, e, h₁.map_right]
  have hwm' : ∀ r ∈ R₂, r.1 1 = c → r.2 1 = c' := fun r hr e => by
    rw [(h₂.mem r hr).2.2.2, e, h₂.map_left]
  have inA : ∀ r ∈ A, (∃ w, (r.1, w) ∈ B) ∧ ∃ z, (z, r.2) ∈ B := by
    rintro r ⟨hr, e⟩
    obtain ⟨⟨d, ⟨hd, -⟩, hd1⟩, ⟨d', ⟨hd', -⟩, hd2⟩, -, -⟩ := h₁.mem r hr
    obtain ⟨w, hw⟩ := h₂.covered r.1 ⟨d, ⟨hd, by
      show d.framed.proj 1 ∈ Icc c b
      exact (show d.framed.proj = r.1 from hd1) ▸ e.symm ▸ left_mem_Icc.2 h₂.lt.le⟩, hd1⟩
    obtain ⟨z, hz⟩ := h₂.covered' r.2 ⟨d', ⟨hd', by
      show d'.framed.proj 1 ∈ Icc c' b'
      have := h₂.strictMonoOn.monotoneOn (left_mem_Icc.2 h₂.lt.le) (right_mem_Icc.2 h₂.lt.le)
        h₂.lt.le
      rw [h₂.map_left, h₂.map_right] at this
      exact (show d'.framed.proj = r.2 from hd2) ▸ (hwm r hr e).symm ▸ left_mem_Icc.2 this⟩, hd2⟩
    refine ⟨⟨w, hw, e⟩, ⟨z, hz, ?_⟩⟩
    exact h₂.strictMonoOn.injOn (h₂.mem _ hz).2.2.1 (left_mem_Icc.2 h₂.lt.le)
      (((h₂.mem _ hz).2.2.2.symm.trans (hwm r hr e)).trans h₂.map_left.symm)
  have inB : ∀ r ∈ B, (∃ w, (r.1, w) ∈ A) ∧ ∃ z, (z, r.2) ∈ A := by
    rintro r ⟨hr, e⟩
    obtain ⟨⟨d, ⟨hd, -⟩, hd1⟩, ⟨d', ⟨hd', -⟩, hd2⟩, -, -⟩ := h₂.mem r hr
    obtain ⟨w, hw⟩ := h₁.covered r.1 ⟨d, ⟨hd, by
      show d.framed.proj 1 ∈ Icc a c
      exact (show d.framed.proj = r.1 from hd1) ▸ e.symm ▸ right_mem_Icc.2 h₁.lt.le⟩, hd1⟩
    obtain ⟨z, hz⟩ := h₁.covered' r.2 ⟨d', ⟨hd', by
      show d'.framed.proj 1 ∈ Icc a' c'
      have := h₁.strictMonoOn.monotoneOn (left_mem_Icc.2 h₁.lt.le) (right_mem_Icc.2 h₁.lt.le)
        h₁.lt.le
      rw [h₁.map_left, h₁.map_right] at this
      exact (show d'.framed.proj = r.2 from hd2) ▸ (hwm' r hr e).symm ▸ right_mem_Icc.2 this⟩, hd2⟩
    refine ⟨⟨w, hw, e⟩, ⟨z, hz, ?_⟩⟩
    exact h₁.strictMonoOn.injOn (h₁.mem _ hz).2.2.1 (right_mem_Icc.2 h₁.lt.le)
      (((h₁.mem _ hz).2.2.2.symm.trans (hwm' r hr e)).trans h₁.map_right.symm)
  -- within one level, both coordinates order the pairs in the same way
  have ordA : ∀ r ∈ A, ∀ r' ∈ A, r ≠ r' → 0 < (r'.1 0 - r.1 0) * (r'.2 0 - r.2 0) :=
    fun r hr r' hr' hne => (h₁.order r hr.1 r' hr'.1 hne (hr.2.trans hr'.2.symm)).resolve_right
      fun h => h₁.apart r hr.1 r' hr'.1 hne (hr.2.trans hr'.2.symm) (.inr hr.2) h.1.symm
  have ordB : ∀ r ∈ B, ∀ r' ∈ B, r ≠ r' → 0 < (r'.1 0 - r.1 0) * (r'.2 0 - r.2 0) :=
    fun r hr r' hr' hne => (h₂.order r hr.1 r' hr'.1 hne (hr.2.trans hr'.2.symm)).resolve_right
      fun h => h₂.apart r hr.1 r' hr'.1 hne (hr.2.trans hr'.2.symm) (.inl hr.2) h.1.symm
  have count : ∀ {S : Set (Space × Space)},
      (∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → 0 < (r'.1 0 - r.1 0) * (r'.2 0 - r.2 0)) →
      ∀ r ∈ S, (Prod.fst '' S ∩ {z | z 0 < r.1 0}).ncard =
        (Prod.snd '' S ∩ {z | z 0 < r.2 0}).ncard := by
    intro S ord r hr
    have h1 : InjOn Prod.fst S := fun x hx y hy e => by_contra fun hne => by
      have := ord x hx y hy hne
      rw [e] at this
      simp at this
    have h2 : InjOn Prod.snd S := fun x hx y hy e => by_contra fun hne => by
      have := ord x hx y hy hne
      rw [e] at this
      simp at this
    have e : Prod.fst '' S ∩ {z | z 0 < r.1 0} = Prod.fst '' {x ∈ S | x.1 0 < r.1 0} := by
      ext z; constructor
      · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, h⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h⟩
    have e' : Prod.snd '' S ∩ {z | z 0 < r.2 0} = Prod.snd '' {x ∈ S | x.1 0 < r.1 0} := by
      ext z; constructor
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        change x.2 0 < r.2 0 at h
        have := ord x hx r hr (by rintro rfl; exact lt_irrefl _ h)
        nlinarith
      · rintro ⟨x, ⟨hx, h⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        show x.2 0 < r.2 0
        have := ord x hx r hr (by rintro rfl; exact lt_irrefl _ h)
        nlinarith
    rw [e, e', (h1.mono (sep_subset _ _)).ncard_image, (h2.mono (sep_subset _ _)).ncard_image]
  have hfst : Prod.fst '' A = Prod.fst '' B := by
    ext z; constructor
    · rintro ⟨r, hr, rfl⟩; obtain ⟨w, hw⟩ := (inA r hr).1; exact ⟨_, hw, rfl⟩
    · rintro ⟨r, hr, rfl⟩; obtain ⟨w, hw⟩ := (inB r hr).1; exact ⟨_, hw, rfl⟩
  have hsnd : Prod.snd '' A = Prod.snd '' B := by
    ext z; constructor
    · rintro ⟨r, hr, rfl⟩; obtain ⟨w, hw⟩ := (inA r hr).2; exact ⟨_, hw, rfl⟩
    · rintro ⟨r, hr, rfl⟩; obtain ⟨w, hw⟩ := (inB r hr).2; exact ⟨_, hw, rfl⟩
  have hpA : p ∈ A := ⟨hp, hpc⟩
  obtain ⟨⟨w, hw⟩, -⟩ := inA p hpA
  have hcnt : (Prod.snd '' A ∩ {z | z 0 < p.2 0}).ncard =
      (Prod.snd '' A ∩ {z | z 0 < w 0}).ncard := by
    rw [← count ordA p hpA, hfst, hsnd, ← count ordB _ hw]
  suffices p.2 = w by
    rw [show p = (p.1, w) from Prod.ext rfl this]
    exact hw.1
  by_contra hne
  obtain ⟨r, hr, hrw⟩ : ∃ r ∈ A, r.2 = w := by
    obtain ⟨z, hz⟩ := (inB _ hw).2
    exact ⟨_, hz, rfl⟩
  have hne' : p ≠ r := fun e => hne (e ▸ hrw)
  have hd := ordA p hpA r hr hne'
  rw [hrw] at hd
  have hfin : ∀ x : ℝ, (Prod.snd '' A ∩ {z | z 0 < x}).Finite := fun x =>
    ((h₁.finite_level c).image _).subset inter_subset_left
  rcases lt_trichotomy (p.2 0) (w 0) with h | h | h
  · refine (ncard_lt_ncard ?_ (hfin _)).ne hcnt
    exact ⟨inter_subset_inter_right _ fun z (hz : z 0 < p.2 0) => hz.trans h,
      fun hs => lt_irrefl (p.2 0) (hs ⟨⟨p, hpA, rfl⟩, h⟩ : p.2 ∈ _ ∩ {z : Space | z 0 < p.2 0}).2⟩
  · rw [h] at hd
    simp at hd
  · refine (ncard_lt_ncard ?_ (hfin _)).ne hcnt.symm
    exact ⟨inter_subset_inter_right _ fun z (hz : z 0 < w 0) => hz.trans h,
      fun hs => lt_irrefl (w 0) (hs ⟨⟨r, hr, hrw⟩, h⟩ : w ∈ _ ∩ {z : Space | z 0 < w 0}).2⟩

/-- Agreeing slabs stack. -/
theorem Agrees.exists_stack {g₁ g₂ : ℝ → ℝ}
    (h₁ : Agrees (P.restrict (slab a c)) (P'.restrict (slab a' c')) g₁ a c a' c' R₁ C₁)
    (h₂ : Agrees (P.restrict (slab c b)) (P'.restrict (slab c' b')) g₂ c b c' b' R₂ C₂) :
    ∃ g, Agrees (P.restrict (slab a b)) (P'.restrict (slab a' b')) g a b a' b'
      (R₁ ∪ R₂) (C₁ ∪ C₂) := by
  obtain ⟨g, hg, hmono, e1, e2⟩ := exists_glued h₁.lt.le h₂.lt.le h₁.continuousOn
    h₂.continuousOn h₁.strictMonoOn h₂.strictMonoOn (h₁.map_right.trans h₂.map_left.symm)
  refine ⟨g, ?_⟩
  have hab := h₁.lt.trans h₂.lt
  have hga : g a = a' := (e1 (left_mem_Icc.2 h₁.lt.le)).trans h₁.map_left
  have hgb : g b = b' := (e2 (right_mem_Icc.2 h₂.lt.le)).trans h₂.map_right
  have hc : a' < c' := h₁.map_left ▸ h₁.map_right ▸
    h₁.strictMonoOn (left_mem_Icc.2 h₁.lt.le) (right_mem_Icc.2 h₁.lt.le) h₁.lt
  have hc' : c' < b' := h₂.map_left ▸ h₂.map_right ▸
    h₂.strictMonoOn (left_mem_Icc.2 h₂.lt.le) (right_mem_Icc.2 h₂.lt.le) h₂.lt
  have hmem : ∀ p ∈ R₁ ∪ R₂, p.1 ∈ (P.restrict (slab a b)).ribbonSet ∧
      p.2 ∈ (P'.restrict (slab a' b')).ribbonSet ∧ p.1 1 ∈ Icc a b ∧ p.2 1 = g (p.1 1) := by
    rintro p (hp | hp)
    · obtain ⟨⟨d, hd, e⟩, ⟨d', hd', e'⟩, hy, hw⟩ := h₁.mem p hp
      exact ⟨⟨d, ⟨hd.1, hd.2.1, hd.2.2.trans h₂.lt.le⟩, e⟩,
        ⟨d', ⟨hd'.1, hd'.2.1, hd'.2.2.trans hc'.le⟩, e'⟩, ⟨hy.1, hy.2.trans h₂.lt.le⟩,
        hw.trans (e1 hy).symm⟩
    · obtain ⟨⟨d, hd, e⟩, ⟨d', hd', e'⟩, hy, hw⟩ := h₂.mem p hp
      exact ⟨⟨d, ⟨hd.1, h₁.lt.le.trans hd.2.1, hd.2.2⟩, e⟩,
        ⟨d', ⟨hd'.1, hc.le.trans hd'.2.1, hd'.2.2⟩, e'⟩, ⟨h₁.lt.le.trans hy.1, hy.2⟩,
        hw.trans (e2 hy).symm⟩
  -- pairs of the two slabs at one height are pairs of the upper one
  have hup : ∀ p ∈ R₁, ∀ q ∈ R₂, p.1 1 = q.1 1 → p ∈ R₂ := fun p hp q hq e =>
    h₁.level_subset h₂ p hp (le_antisymm (h₁.mem p hp).2.2.1.2 (e ▸ (h₂.mem q hq).2.2.1.1))
  have hrib : ∀ {Q : SpacePicture κ Coupon} {x y : ℝ} (d), d ∈ (Q.restrict (slab x y)).ribbons →
      ∀ z, x ≤ z → z ≤ y → d ∈ (Q.restrict (slab x z)).ribbons ∨
        d ∈ (Q.restrict (slab z y)).ribbons := fun d hd z _ _ =>
    (le_total (d.framed.proj 1) z).imp (fun h => ⟨hd.1, hd.2.1, h⟩) fun h => ⟨hd.1, h, hd.2.2⟩
  refine
    { lt := hab, continuousOn := hg, strictMonoOn := hmono, map_left := hga, map_right := hgb
      isCompact := h₁.isCompact.union h₂.isCompact
      mem := hmem, covered := ?_, covered' := ?_, order := ?_
      finite_level := fun y => ((h₁.finite_level y).union (h₂.finite_level y)).subset ?_
      apart := ?_, framed := ?_, framed' := ?_, directed := ?_
      coupons := ?_, coupons' := ?_, fits := ?_, disjoint := ?_ }
  · rintro z ⟨d, hd, rfl⟩
    rcases hrib d hd c h₁.lt.le h₂.lt.le with h | h
    exacts [(h₁.covered _ ⟨d, h, rfl⟩).imp fun _ => .inl,
      (h₂.covered _ ⟨d, h, rfl⟩).imp fun _ => .inr]
  · rintro w ⟨d, hd, rfl⟩
    rcases hrib d hd c' hc.le hc'.le with h | h
    exacts [(h₁.covered' _ ⟨d, h, rfl⟩).imp fun _ => .inl,
      (h₂.covered' _ ⟨d, h, rfl⟩).imp fun _ => .inr]
  · rintro p (hp | hp) q (hq | hq) hne he
    exacts [h₁.order p hp q hq hne he, h₂.order p (hup p hp q hq he) q hq hne he,
      h₂.order p hp q (hup q hq p hp he.symm) hne he, h₂.order p hp q hq hne he]
  · rintro p ⟨hp | hp, e⟩
    exacts [.inl ⟨hp, e⟩, .inr ⟨hp, e⟩]
  · rintro p (hp | hp) q (hq | hq) hne he (hy | hy)
    · exact h₁.apart p hp q hq hne he (.inl hy)
    · exact absurd (hy ▸ (h₁.mem p hp).2.2.1.2) (not_le.2 h₂.lt)
    · exact absurd ((he ▸ hy) ▸ (h₂.mem q hq).2.2.1.1) (not_le.2 h₁.lt)
    · exact absurd (hy ▸ (h₁.mem p hp).2.2.1.2) (not_le.2 h₂.lt)
    · exact absurd (hy ▸ (h₂.mem p hp).2.2.1.1) (not_le.2 h₁.lt)
    · exact absurd ((he ▸ hy) ▸ (h₁.mem q hq).2.2.1.2) (not_le.2 h₂.lt)
    · exact absurd (hy ▸ (h₂.mem p hp).2.2.1.1) (not_le.2 h₁.lt)
    · exact h₂.apart p hp q hq hne he (.inr hy)
  · intro d hd
    exact (hrib d hd c h₁.lt.le h₂.lt.le).elim (h₁.framed d) (h₂.framed d)
  · intro d hd
    exact (hrib d hd c' hc.le hc'.le).elim (h₁.framed' d) (h₂.framed' d)
  · obtain ⟨E₁, f₁, hE₁⟩ := h₁.directed
    obtain ⟨E₂, f₂, hE₂⟩ := h₂.directed
    refine ⟨E₁ ∪ E₂ ∪ {c}, (f₁.union f₂).union (finite_singleton c), ?_⟩
    intro p hp hpE d hd hdp d' hd' hdp'
    obtain ⟨-, -, -, hw⟩ := hmem p hp
    rcases hp with hp | hp
    · have hy := (h₁.mem p hp).2.2.1
      refine hE₁ p hp (fun h => hpE (.inl (.inl h))) d ⟨hd.1, ?_⟩ hdp d' ⟨hd'.1, ?_⟩ hdp'
      · change d.framed.proj 1 ∈ Icc _ _
        rw [hdp]; exact hy
      · change d'.framed.proj 1 ∈ Icc _ _
        rw [hdp', (h₁.mem p hp).2.2.2, ← h₁.map_left, ← h₁.map_right]
        exact ⟨h₁.strictMonoOn.monotoneOn (left_mem_Icc.2 h₁.lt.le) hy hy.1,
          h₁.strictMonoOn.monotoneOn hy (right_mem_Icc.2 h₁.lt.le) hy.2⟩
    · have hy := (h₂.mem p hp).2.2.1
      refine hE₂ p hp (fun h => hpE (.inl (.inr h))) d ⟨hd.1, ?_⟩ hdp d' ⟨hd'.1, ?_⟩ hdp'
      · change d.framed.proj 1 ∈ Icc _ _
        rw [hdp]; exact hy
      · change d'.framed.proj 1 ∈ Icc _ _
        rw [hdp', (h₂.mem p hp).2.2.2, ← h₂.map_left, ← h₂.map_right]
        exact ⟨h₂.strictMonoOn.monotoneOn (left_mem_Icc.2 h₂.lt.le) hy hy.1,
          h₂.strictMonoOn.monotoneOn hy (right_mem_Icc.2 h₂.lt.le) hy.2⟩
  · rw [image_union, ← h₁.coupons, ← h₂.coupons]
    ext d
    refine ⟨fun ⟨hd, t, ht⟩ => (le_total (d.1 t 1) c).imp (fun h => ⟨hd, t, ht.1, h⟩)
      fun h => ⟨hd, t, h, ht.2⟩, ?_⟩
    rintro (⟨hd, t, ht⟩ | ⟨hd, t, ht⟩)
    exacts [⟨hd, t, ht.1, ht.2.trans h₂.lt.le⟩, ⟨hd, t, h₁.lt.le.trans ht.1, ht.2⟩]
  · rw [image_union, ← h₁.coupons', ← h₂.coupons']
    ext d
    refine ⟨fun ⟨hd, t, ht⟩ => (le_total (d.1 t 1) c').imp (fun h => ⟨hd, t, ht.1, h⟩)
      fun h => ⟨hd, t, h, ht.2⟩, ?_⟩
    rintro (⟨hd, t, ht⟩ | ⟨hd, t, ht⟩)
    exacts [⟨hd, t, ht.1, ht.2.trans hc'.le⟩, ⟨hd, t, hc.le.trans ht.1, ht.2⟩]
  · rintro d (hd | hd)
    · have F := h₁.fits d hd
      have hband : ∀ u ∈ Icc (0 : ℝ) 1, d.corner 1 + d.height * u ∈ Icc a c := fun u hu => by
        have := F.lt_left
        have := F.lt_right
        have := F.height_pos
        constructor <;> nlinarith [hu.1, hu.2]
      refine { F with lt_right := F.lt_right.trans h₂.lt, port := fun j => .inl (F.port j)
                      map_height := fun u hu => (e1 (hband u hu)).trans (F.map_height u hu)
                      side := ?_ }
      rintro p (hp | hp) hy
      · exact F.side p hp hy
      · exact absurd ((h₂.mem p hp).2.2.1.1.trans hy.2) (not_le.2 F.lt_right)
    · have F := h₂.fits d hd
      have hband : ∀ u ∈ Icc (0 : ℝ) 1, d.corner 1 + d.height * u ∈ Icc c b := fun u hu => by
        have := F.lt_left
        have := F.lt_right
        have := F.height_pos
        constructor <;> nlinarith [hu.1, hu.2]
      refine { F with lt_left := h₁.lt.trans F.lt_left, port := fun j => .inr (F.port j)
                      map_height := fun u hu => (e2 (hband u hu)).trans (F.map_height u hu)
                      side := ?_ }
      rintro p (hp | hp) hy
      · exact absurd (hy.1.trans (h₁.mem p hp).2.2.1.2) (not_le.2 F.lt_left)
      · exact F.side p hp hy
  · intro d hd d' hd' hne
    have lo : ∀ {x : CouponPair κ Coupon}, x ∈ C₁ → ∀ {y}, y ∈ x.band → y < c := fun hx _ hy =>
      hy.2.trans_lt (h₁.fits _ hx).lt_right
    have hi : ∀ {x : CouponPair κ Coupon}, x ∈ C₂ → ∀ {y}, y ∈ x.band → c < y := fun hx _ hy =>
      (h₂.fits _ hx).lt_left.trans_le hy.1
    rcases hd with hd | hd <;> rcases hd' with hd' | hd'
    · exact h₁.disjoint hd hd' hne
    · exact disjoint_left.2 fun y hy hy' => (lo hd hy).not_gt (hi hd' hy')
    · exact disjoint_left.2 fun y hy hy' => (lo hd' hy').not_gt (hi hd hy)
    · exact h₂.disjoint hd hd' hne

/-- **Two pictures of one word of slices agree.** -/
theorem exists_agrees_of_isWordPicture : ∀ {w : List (SlicedTangle.Slice κ Coupon)}
    {s : List (TangleEnd κ)} {a b a' b' : ℝ}, IsWordPicture P w s a b →
    IsWordPicture P' w s a' b' → a < b → a' < b' →
    ∃ g R C, Agrees (P.restrict (slab a b)) (P'.restrict (slab a' b')) g a b a' b' R C
  | [], _, a, b, a', b', hP, hP', hab, hab' => by
    obtain ⟨g, hg, hmono, ha, hb, -⟩ := exists_affineMap hab hab'
    obtain ⟨R, hR⟩ := exists_agrees_of_isVertical hP hP' hab hg hmono ha hb
    exact ⟨g, R, ∅, hR⟩
  | x :: w, _, a, b, a', b', ⟨c, hc, hx, hw⟩, ⟨c', hc', hx', hw'⟩, _, _ => by
    obtain ⟨g₁, R₁, C₁, h₁⟩ := exists_agrees_of_isSlice hx hx'
    obtain ⟨g₂, R₂, C₂, h₂⟩ := exists_agrees_of_isWordPicture hw hw' hc.2 hc'.2
    obtain ⟨g, h⟩ := h₁.exists_stack h₂
    exact ⟨g, _, _, h⟩

/-- A drawing is its part between the heights `-1` and `1`. -/
lemma restrict_slab_of_isDrawing {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    (h : IsDrawing P d) : P.restrict (slab (-1) 1) = P := by
  have hz : ∀ z ∈ P.points, z ∈ slab (-1) 1 := fun z hz => abs_le.1 (h.1 z hz).2.1
  refine Prod.ext (Set.ext fun e => ⟨fun he => he.1, fun he => ⟨he, hz _ (.inl ⟨e, he, rfl⟩)⟩⟩)
    (Set.ext fun e => ⟨fun he => he.1, fun he => ⟨he, ⟨0, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩⟩)
  exact hz _ (.inr (mem_biUnion he ⟨_, rfl⟩))

/-- **Two drawings of one sliced diagram agree.** -/
theorem exists_agrees_of_isDrawing {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    (h : IsDrawing P d) (h' : IsDrawing P' d) :
    ∃ g R C, Agrees P P' g (-1) 1 (-1) 1 R C := by
  obtain ⟨g, R, C, hA⟩ := exists_agrees_of_isWordPicture h.2.1 h'.2.1 (by norm_num) (by norm_num)
  rw [restrict_slab_of_isDrawing h, restrict_slab_of_isDrawing h'] at hA
  exact ⟨g, R, C, hA⟩

end Slabs

end Canon.Skein.OneWord

end
