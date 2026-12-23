/-
The faces of a starred network with stars in the discs.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.RayData
import Canon.Lemmas.DefectTQFT.FRS.Net.DiscGlue

/-!
# The faces stay discs

Collapsing the squares of a starred network along the radii and bending the rays at the edges
changes the faces by homeomorphisms, so beyond the line of depth `1` they are still discs.

## Main results

* `DefectTQFT.FRS.Network.RayData.hasDiscFaces`: the faces with stars in all discs are discs.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.Net

/-- The point lies on one of the rays of angles `t` from the origin. -/
def OnRays {n : ℕ} (t : Fin n → ℝ) (w : Plane) : Prop :=
  ∃ j, w = ‖w‖ • dir (t j)

theorem onRays_smul {n : ℕ} {t : Fin n → ℝ} {s : ℝ} (hs : 0 < s) (w : Plane) :
    OnRays t (s • w) ↔ OnRays t w := by
  refine exists_congr fun j => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_smul]
  exact (smul_right_injective Plane hs.ne').eq_iff

theorem mem_rays_iff_sub {n : ℕ} {c : Plane} {θ : Fin n → ℝ → ℝ} {R : ℝ} {z : Plane}
    (hz : dist z c ≤ R) :
    z ∈ rays c θ R ↔ z = c ∨ OnRays (fun j => θ j ‖z - c‖) (z - c) := by
  simp only [rays, mem_insert_iff, mem_iUnion, mem_image, OnRays]
  refine or_congr_right (exists_congr fun j => ⟨?_, fun h => ?_⟩)
  · rintro ⟨ρ, hρ, rfl⟩
    have h : ‖polar c ρ (θ j ρ) - c‖ = ρ := by
      rw [← dist_eq_norm, dist_polar, abs_of_nonneg hρ.1]
    rw [h]
    simp [polar]
  · exact ⟨‖z - c‖, ⟨norm_nonneg _, by rwa [← dist_eq_norm]⟩, by
      rw [polar, ← h, add_sub_cancel]⟩

namespace Disc

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The point of an interior disc with given coordinates from the centre. -/
theorem exists_point (V : Disc X) (hV : V.radius < V.centre 0) {w : Plane}
    (hw : ‖w‖ ≤ V.radius) : ∃ y ∈ V.carrier, V.coord y - V.centre = w := by
  have hb : V.centre + w ∈ closedBall V.centre V.radius := by
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have h1 : dist ((V.centre + w) 0) (V.centre 0) ≤ dist (V.centre + w) V.centre :=
    PiLp.dist_apply_le _ _ 0
  rw [Real.dist_eq] at h1
  have hu : V.centre + w ∈ upper := by
    show 0 ≤ (V.centre + w) 0
    linarith [(abs_le.1 (h1.trans hb)).1]
  have ht := V.mem_target hb hu
  exact ⟨V.coord.symm (V.centre + w), ⟨V.coord_source ▸ V.coord.map_target ht,
    show V.coord (V.coord.symm _) ∈ closedBall V.centre V.radius by
      rw [V.coord.right_inv ht]; exact hb⟩, by rw [V.coord.right_inv ht, add_sub_cancel_left]⟩

end Disc

end DefectTQFT.Net

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {N : Network X} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier}

/-- The coupons at the insertions are not outer. -/
theorem IsSettled.not_fragment (hN : N.IsSettled D depth proj W) (c : {c // N.IsOuterCoupon W c})
    (b : X.Bulk) : N.kind c.1 ≠ .pair b ∧ N.kind c.1 ≠ .bulkField b := by
  have key : ¬ N.plaque c.1 '' RibbonGraphB.unitSquare ⊆ (W b).openPart := fun h => by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ RibbonGraphB.unitSquare := by
      constructor <;> simp
    exact disjoint_left.1 (c.2 b) (mem_image_of_mem _ h0)
      ((W b).openPart_subset_carrier (h (mem_image_of_mem _ h0)))
  exact ⟨fun e => key ((hN.fragment b).2.2 c.1 (Or.inl e)).2,
    fun e => key ((hN.fragment b).2.2 c.1 (Or.inr e)).2⟩

/-- At an outer coupon moving along a radius keeps being beyond depth `1`. -/
theorem IsStarred.one_lt_depth_of_smul (hN : N.IsSettled D depth proj W)
    (hstar : N.IsStarred W U depth proj) (c : {c // N.IsOuterCoupon W c}) {x y : X.carrier}
    (hx : x ∈ (U c).carrier) (hy : y ∈ (U c).carrier) {s : ℝ} (hs : 0 < s)
    (he : (U c).coord x - (U c).centre = s • ((U c).coord y - (U c).centre))
    (hd : 1 < depth y) : 1 < depth x := by
  by_cases hb : (∃ b, N.kind c.1 = .boundaryField b) ∨ ∃ z, N.kind c.1 = .boundaryVertex z
  · have hl := (hstar.star c).line hb
    obtain ⟨-, e1, e2⟩ := hl.1 x hx
    obtain ⟨-, f1, f2⟩ := hl.1 y hy
    have hy0 : (U c).coord y 0 < (U c).centre 0 :=
      lt_of_le_of_ne (not_lt.1 fun h => not_lt.2 hd.le (f2.2 h)) fun h => hd.ne' (f1.2 h)
    have h0 : (U c).coord x 0 - (U c).centre 0 = s * ((U c).coord y 0 - (U c).centre 0) := by
      simpa using congrArg (fun w : Net.Plane => w 0) he
    have hx0 : (U c).coord x 0 < (U c).centre 0 := by
      nlinarith [mul_neg_of_pos_of_neg hs (sub_neg.2 hy0)]
    exact lt_of_le_of_ne (not_lt.1 fun h => not_lt.2 hx0.le (e2.1 h)) fun h => hx0.ne (e1.1 h.symm)
  · refine (hstar.star c).deep ?_ x hx
    cases hk : N.kind c.1 with
    | vertex => exact Or.inl rfl
    | edge => exact Or.inr rfl
    | pair b => exact absurd hk (hN.not_fragment c b).1
    | bulkField b => exact absurd hk (hN.not_fragment c b).2
    | boundaryVertex z => exact absurd (Or.inr ⟨z, hk⟩) hb
    | boundaryField b => exact absurd (Or.inl ⟨b, hk⟩) hb

namespace RayData

variable (P : RayData N U)

/-- The straight rays at a centre. -/
abbrev straight (i : N.Centre W) : Fin (P.count i) → ℝ → ℝ :=
  fun j _ => P.angle i j (P.core i)

theorem hasRays_straight (i : N.Centre W) :
    N.HasRays (centreDisc U i) (P.core i) (P.straight i) :=
  ⟨(P.hasRays i).pos, (P.hasRays i).radius, (P.hasRays i).lt, (P.hasRays i).interior,
    fun _ => contDiff_const, fun _ => (P.hasRays i).separated _, fun _ _ _ => rfl,
    (P.hasRays i).trace_iff⟩

variable (hN : N.IsSettled D depth proj W) (hW : IsInsertionDiscs W)
  (hstar : N.IsStarred W U depth proj)
include hW hstar

theorem disjoint_centreDisc :
    Pairwise fun i j => Disjoint (centreDisc U i).carrier (centreDisc U j).carrier := by
  rintro (c | b) (c' | b') h
  · exact hstar.disjoint c c' fun e => h (congrArg Sum.inl e)
  · exact hstar.apart c b'
  · exact (hstar.apart c' b).symm
  · exact hW.disjoint b b' fun e => h (congrArg Sum.inr e)

omit hW in
theorem disjoint_outer : Pairwise fun c c' => Disjoint (U c).carrier (U c').carrier := by
  intro c c' h
  exact hstar.disjoint c c' h

omit hW hstar in
/-- At an insertion the cone is the straight star. -/
theorem cone_eq_starSet (b : X.Bulk) :
    (W b).cone N.trace = (W b).starSet (P.straight (Sum.inr b)) := by
  have h := P.hasRays_straight (Sum.inr b)
  have hW' : (W b).radius < (W b).centre 0 := h.interior
  ext x
  constructor
  · rintro ⟨hx, p, ⟨hpT, hp⟩, s, hs, he⟩
    have hpd : dist ((W b).coord p) (W b).centre = (W b).radius := hp.2
    obtain ⟨j, hj⟩ := (h.trace_iff p ((W b).rim_subset_carrier hp) (hpd ▸ h.lt.le)).1 hpT
    refine (h.mem_starSet_iff hx).2 (mem_insert_of_mem _ (mem_iUnion.2
      ⟨j, s * (W b).radius, ⟨mul_nonneg hs.1 (W b).radius_pos.le,
        mul_le_of_le_one_left (W b).radius_pos.le hs.2⟩, ?_⟩))
    show Net.polar (W b).centre (s * (W b).radius) (P.straight (Sum.inr b) j (P.core (Sum.inr b)))
      = (W b).coord x
    rw [he, show (centreDisc U (Sum.inr b)) = W b from rfl] at *
    rw [hj, hpd]
    simp [Net.polar, smul_smul]
  · intro hs
    have hx : x ∈ (W b).carrier := h.starSet_subset hs
    rcases mem_insert_iff.1 ((h.mem_starSet_iff hx).1 hs) with he | he
    · -- the centre lies on every cone with a point on the circle
      obtain ⟨y, hy, hey⟩ := (W b).exists_point hW'
        (w := (W b).radius • Net.dir (P.straight (Sum.inr b) ⟨0, h.pos⟩ (P.core (Sum.inr b))))
        (by simp [norm_smul, abs_of_pos (W b).radius_pos])
      have hd : dist ((W b).coord y) (W b).centre = (W b).radius := by
        rw [dist_eq_norm, hey]
        simp [norm_smul, abs_of_pos (W b).radius_pos]
      refine ⟨hx, y, ⟨(h.trace_iff y hy (hd ▸ h.lt.le)).2 ⟨⟨0, h.pos⟩, ?_⟩, hy.1, hd⟩, 0, by simp,
        by simpa using he⟩
      show (W b).coord y = Net.polar (W b).centre (dist ((W b).coord y) (W b).centre) _
      rw [hd, Net.polar, ← hey, add_sub_cancel]
    · obtain ⟨j, ρ, hρ, he⟩ := mem_iUnion.1 he
      obtain ⟨y, hy, hey⟩ := (W b).exists_point hW'
        (w := (W b).radius • Net.dir (P.straight (Sum.inr b) j ρ))
        (by simp [norm_smul, abs_of_pos (W b).radius_pos])
      have hd : dist ((W b).coord y) (W b).centre = (W b).radius := by
        rw [dist_eq_norm, hey]
        simp [norm_smul, abs_of_pos (W b).radius_pos]
      refine ⟨hx, y, ⟨(h.trace_iff y hy (hd ▸ h.lt.le)).2 ⟨j, ?_⟩, hy.1, hd⟩,
        ρ / (W b).radius, ⟨div_nonneg hρ.1 (W b).radius_pos.le,
          (div_le_one (W b).radius_pos).2 hρ.2⟩, ?_⟩
      · show (W b).coord y = Net.polar (W b).centre (dist ((W b).coord y) (W b).centre) _
        rw [hd, Net.polar, ← hey, add_sub_cancel]
      · rw [hey, smul_smul, div_mul_cancel₀ _ (W b).radius_pos.ne']
        exact he.symm

include hN

omit hN hW in
/-- In the disc of an outer coupon the coned network is the square with its rays. -/
theorem coned_iff {c : {c // N.IsOuterCoupon W c}} {x : X.carrier} (hx : x ∈ (U c).carrier) :
    ∃ a, 0 < a ∧ a * 2 < (U c).radius ∧ (x ∈ N.coned W ↔
      Net.maxAbs ((U c).coord x - (U c).centre) ≤ a ∨
        Net.OnRays (fun j => P.angle (Sum.inl c) j (P.core (Sum.inl c)))
          ((U c).coord x - (U c).centre)) ∧
      ∀ y, y ∈ N.plaque c.1 '' RibbonGraphB.unitSquare ↔ y ∈ (U c).chart.source ∧
        Net.maxAbs ((U c).coord y - (U c).centre) ≤ a := by
  obtain ⟨a, ha, haR, hsq, htr⟩ := P.square c
  have hnotW : ∀ b, x ∉ (W b).carrier := fun b hb => disjoint_left.1 (hstar.apart c b) hx hb
  have hA : x ∈ N.coned W ↔ x ∈ N.trace := by
    refine ⟨?_, fun hT => Or.inl ⟨hT, fun h => ?_⟩⟩
    · rintro (⟨hT, -⟩ | h)
      · exact hT
      · obtain ⟨b, hb⟩ := mem_iUnion.1 h
        exact absurd hb.1 (hnotW b)
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h
      exact hnotW b ((W b).openPart_subset_carrier hb)
  refine ⟨a, ha, haR.trans (P.hasRays (Sum.inl c)).lt, ?_, hsq⟩
  rw [hA]
  by_cases hs : x ∈ N.plaque c.1 '' RibbonGraphB.unitSquare
  · exact iff_of_true (Or.inl (mem_iUnion.2 ⟨c.1, hs⟩)) (Or.inl ((hsq x).1 hs).2)
  · rw [htr x hx hs, or_iff_right fun h => hs ((hsq x).2 ⟨hx.1, h⟩)]
    refine exists_congr fun j => ?_
    rw [dist_eq_norm, Net.polar]
    exact ⟨fun e => sub_eq_iff_eq_add'.2 e, fun e => sub_eq_iff_eq_add'.1 e⟩

/-- **First step: the squares collapse.** -/
theorem exists_homeomorph_straight :
    ∀ y ∉ N.starred (centreDisc U) P.straight, 1 < depth y →
      ∃ x ∉ N.coned W, 1 < depth x ∧ Nonempty (connectedComponentIn (N.coned W)ᶜ x ≃ₜ
        connectedComponentIn (N.starred (centreDisc U) P.straight)ᶜ y) := by
  set B := N.starred (centreDisc U) P.straight with hB
  have hr := P.hasRays_straight
  have hd := disjoint_centreDisc (N := N) hW hstar
  have hBU : ∀ c, ∀ x ∈ (U c).carrier, x ∈ B ↔ (U c).coord x - (U c).centre = 0 ∨
      Net.OnRays (fun j => P.angle (Sum.inl c) j (P.core (Sum.inl c)))
        ((U c).coord x - (U c).centre) := by
    intro c x hx
    have h : x ∈ B ↔ x ∈ (U c).starSet (P.straight (Sum.inl c)) := by
      have he : B ∩ (U c).carrier = (U c).starSet (P.straight (Sum.inl c)) :=
        starred_inter_carrier hr hd (Sum.inl c)
      rw [← he]
      exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
    rw [h, (show N.HasRays (U c) _ (P.straight (Sum.inl c)) from hr (Sum.inl c)).mem_starSet_iff
      hx, Net.mem_rays_iff_sub hx.2, ← sub_eq_zero]
  have hnorm : ∀ c, ∀ x ∈ (U c).carrier, ‖(U c).coord x - (U c).centre‖ ≤ (U c).radius :=
    fun c x hx => by rw [← dist_eq_norm]; exact hx.2
  choose a ha haR hsqt using fun c => (P.square c)
  have haU : ∀ c, 2 * a c < (U c).radius := fun c => by
    have h : P.core (Sum.inl c) < (U c).radius := (P.hasRays (Sum.inl c)).lt
    linarith [haR c]
  have hAU : ∀ c, ∀ x ∈ (U c).carrier, x ∈ N.coned W ↔
      Net.maxAbs ((U c).coord x - (U c).centre) ≤ a c ∨
        Net.OnRays (fun j => P.angle (Sum.inl c) j (P.core (Sum.inl c)))
          ((U c).coord x - (U c).centre) := by
    intro c x hx
    obtain ⟨a', -, -, hiff, hsq'⟩ := P.coned_iff hstar hx
    rw [hiff]
    refine or_congr_left ⟨fun h => ?_, fun h => ?_⟩
    · exact ((hsqt c).1 x).1 ((hsq' x).2 ⟨hx.1, h⟩) |>.2
    · exact ((hsq' x).1 (((hsqt c).1 x).2 ⟨hx.1, h⟩)).2
  have hne : ∀ c, ∀ x ∈ (U c).carrier, x ∉ N.coned W →
      a c < Net.maxAbs ((U c).coord x - (U c).centre) := fun c x hx h =>
    not_le.1 fun h' => h ((hAU c x hx).2 (Or.inl h'))
  have hne0 : ∀ c, ∀ x ∈ (U c).carrier, x ∉ B → (U c).coord x - (U c).centre ≠ 0 :=
    fun c x hx h h' => h ((hBU c x hx).2 (Or.inl h'))
  have hcollapse0 : ∀ c, ∀ x ∈ (U c).carrier, x ∉ N.coned W →
      (U c).coord x - (U c).centre ≠ 0 := fun c x hx h h' => by
    have := hne c x hx h
    simp [h', Net.maxAbs] at this
    linarith [ha c]
  refine Exists.elim (Net.exists_homeomorph_compl (D := U)
    (f := fun c => Net.collapse (a c) (U c).radius) (g := fun c => Net.expand (a c) (U c).radius)
    (A := N.coned W) (B := B) (disjoint_outer (N := N) hstar)
    (fun c => (P.hasRays (Sum.inl c)).interior) ?_ ?_ ?_ ?_ ?_ ?_)
    fun e he => ?_
  · -- outside the discs nothing changes
    intro x hx
    by_cases hb : ∃ b, x ∈ (W b).carrier
    · obtain ⟨b, hb⟩ := hb
      have hBW : x ∈ B ↔ x ∈ (W b).starSet (P.straight (Sum.inr b)) := by
        have he : B ∩ (W b).carrier = (W b).starSet (P.straight (Sum.inr b)) :=
          starred_inter_carrier hr hd (Sum.inr b)
        rw [← he]
        exact ⟨fun h => ⟨h, hb⟩, fun h => h.1⟩
      rw [hBW, ← P.cone_eq_starSet b]
      refine ⟨?_, fun h => Or.inr (mem_iUnion.2 ⟨b, h⟩)⟩
      rintro (⟨hT, hout⟩ | h)
      · refine ((P.cone_eq_starSet b).symm ▸
          ((hr (Sum.inr b)).mem_starSet_iff_trace hb ?_).2 hT)
        by_contra hlt
        exact hout (mem_iUnion.2 ⟨b, hb.1, (not_le.1 hlt).trans (hr (Sum.inr b)).lt⟩)
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 h
        obtain rfl : b' = b := by
          by_contra hne'
          exact disjoint_left.1 (hW.disjoint _ _ hne') hb'.1 hb
        exact hb'
    · have hnb := not_exists.1 hb
      have hA : x ∈ N.coned W ↔ x ∈ N.trace := by
        refine ⟨?_, fun hT => Or.inl ⟨hT, fun h => ?_⟩⟩
        · rintro (⟨hT, -⟩ | h)
          · exact hT
          · obtain ⟨b, hb'⟩ := mem_iUnion.1 h
            exact absurd hb'.1 (hnb b)
        · obtain ⟨b, hb'⟩ := mem_iUnion.1 h
          exact hnb b ((W b).openPart_subset_carrier hb')
      rw [hA, hB, mem_starred_iff hr hd]
      rintro (c | b) hc
      · refine (hr (Sum.inl c)).lt.le.trans ?_
        by_contra hlt
        exact hx c ⟨hc.1, not_le.1 hlt⟩
      · exact absurd hc (hnb b)
  · intro c
    refine (Net.continuousOn_collapse (ha c) (haU c)).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hcollapse0 c x hx.2 hx.1
  · intro c
    refine Net.continuousOn_expand.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hne0 c x hx.2 hx.1
  · intro c x hx hxA
    obtain ⟨h0, hR, hinv⟩ := Net.collapse_mem (ha c) (haU c) (hne c x hx hxA) (hnorm c x hx)
    obtain ⟨y, hy, hyw⟩ := (U c).exists_point (P.hasRays (Sum.inl c)).interior hR
    refine ⟨y, hy, fun h => ?_, hyw.symm, hinv⟩
    rcases (hBU c y hy).1 h with h | h
    · exact h0 (hyw.symm.trans h)
    · rw [hyw, Net.collapse,
        Net.onRays_smul (Net.collapse_factor_pos (ha c) (haU c) (hne c x hx hxA))] at h
      exact hxA ((hAU c x hx).2 (Or.inr h))
  · intro c y hy hyB
    obtain ⟨hm, hR, hinv⟩ := Net.expand_mem (ha c) (haU c) (hne0 c y hy hyB) (hnorm c y hy)
    obtain ⟨x, hx, hxw⟩ := (U c).exists_point (P.hasRays (Sum.inl c)).interior hR
    refine ⟨x, hx, fun h => ?_, hxw.symm, hinv⟩
    rcases (hAU c x hx).1 h with h | h
    · rw [hxw] at h
      exact not_lt.2 h hm
    · rw [hxw, Net.expand,
        Net.onRays_smul (Net.expand_factor_pos (ha c) (haU c) (hne0 c y hy hyB))] at h
      exact hyB ((hBU c y hy).2 (Or.inr h))
  · intro c x hx hxA
    have hw : ‖(U c).coord x - (U c).centre‖ = (U c).radius := by
      rw [← dist_eq_norm]; exact hx.2
    have h1 := Net.collapse_eq_self (ha c) (haU c) hw
    refine ⟨h1, ?_⟩
    conv_lhs => rw [← h1]
    exact (Net.collapse_mem (ha c) (haU c)
      (hne c x ((U c).rim_subset_carrier hx) hxA) hw.le).2.2
  · intro y hy hdy
    set x := e.symm ⟨y, hy⟩ with hxdef
    have hex : (e x).1 = y := by rw [hxdef, e.apply_symm_apply]
    refine ⟨x.1, x.2, ?_, ?_⟩
    · rcases he x with ⟨-, hfix⟩ | ⟨c, hxc, hyc, hfc⟩
      · rwa [← hfix, hex]
      · rw [hex] at hyc hfc
        refine IsStarred.one_lt_depth_of_smul hN hstar c hxc hyc
          (Net.expand_factor_pos (ha c) (haU c) (hne0 c y hyc hy)) ?_ hdy
        show _ = Net.expand (a c) (U c).radius _
        rw [hfc, (Net.collapse_mem (ha c) (haU c) (hne c _ hxc x.2) (hnorm c _ hxc)).2.2]
    · have h := Net.homeomorph_connectedComponentIn e x.2
      rwa [hex] at h

omit hN in
/-- **Second step: the rays at the edges are bent.** -/
theorem exists_homeomorph_bent :
    ∀ y ∉ N.starred (centreDisc U) P.angle, 1 < depth y →
      ∃ x ∉ N.starred (centreDisc U) P.straight, 1 < depth x ∧
        Nonempty (connectedComponentIn (N.starred (centreDisc U) P.straight)ᶜ x ≃ₜ
          connectedComponentIn (N.starred (centreDisc U) P.angle)ᶜ y) := by
  classical
  set B₁ := N.starred (centreDisc U) P.straight with hB₁
  set B := N.starred (centreDisc U) P.angle with hB
  have hr := P.hasRays
  have hr₁ := P.hasRays_straight
  have hd := disjoint_centreDisc (N := N) hW hstar
  let E := {c : {c // N.IsOuterCoupon W c} // N.kind c.1 = .edge}
  choose d β hβ hbent using fun c : E => P.bent c.1 c.2
  set R : E → ℝ := fun c => P.core (Sum.inl c.1)
  set a : E → ℝ → ℝ := fun c _ => Real.cos (β c)
  set b : E → ℝ → ℝ := fun c ρ => Real.cos (Net.bentAngle (β c) (R c) ρ)
  have ha : ∀ c ρ, a c ρ ∈ Ioo (-1 : ℝ) 1 := fun c _ => Net.cos_mem (hβ c)
  have hb : ∀ c ρ, b c ρ ∈ Ioo (-1 : ℝ) 1 := fun c ρ => Net.cos_mem (Net.bentAngle_mem (hβ c) ρ)
  have hR0 : ∀ c, 0 < R c := fun c => (hr (Sum.inl c.1)).radius
  have hon₁ : ∀ c : E, ∀ w : Net.Plane, w ≠ 0 →
      (Net.OnRays (fun j => P.angle (Sum.inl c.1) j (R c)) w ↔
        ⟪w, Net.dir (d c)⟫ = ‖w‖ * a c ‖w‖) := by
    intro c w hw
    have hn := norm_pos_iff.2 hw
    have hs : 0 < R c / ‖w‖ := div_pos (hR0 c) hn
    have hns : ‖(R c / ‖w‖) • w‖ = R c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, div_mul_cancel₀ _ hn.ne']
    rw [← Net.onRays_smul hs w]
    have h := hbent c ((R c / ‖w‖) • w)
    rw [hns, real_inner_smul_left, Net.bentAngle_of_le (hR0 c) le_rfl] at h
    show (∃ j, (R c / ‖w‖) • w = ‖(R c / ‖w‖) • w‖ • Net.dir _) ↔ _
    rw [hns, h, div_mul_eq_mul_div, div_eq_iff hn.ne', mul_assoc, mul_right_inj' (hR0 c).ne',
      mul_comm (Real.cos _)]
  have hB₁U : ∀ c : E, ∀ x ∈ (U c.1).carrier, (U c.1).coord x - (U c.1).centre ≠ 0 →
      (x ∈ B₁ ↔ ⟪(U c.1).coord x - (U c.1).centre, Net.dir (d c)⟫ =
        ‖(U c.1).coord x - (U c.1).centre‖ * a c ‖(U c.1).coord x - (U c.1).centre‖) := by
    intro c x hx h0
    have h : x ∈ B₁ ↔ x ∈ (U c.1).starSet (P.straight (Sum.inl c.1)) := by
      have he : B₁ ∩ (U c.1).carrier = (U c.1).starSet (P.straight (Sum.inl c.1)) :=
        starred_inter_carrier hr₁ hd (Sum.inl c.1)
      rw [← he]
      exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
    rw [h, (show N.HasRays (U c.1) _ (P.straight (Sum.inl c.1)) from
      hr₁ (Sum.inl c.1)).mem_starSet_iff hx, Net.mem_rays_iff_sub hx.2, ← sub_eq_zero,
      or_iff_right h0, ← hon₁ c _ h0]
  have hBU : ∀ c : E, ∀ x ∈ (U c.1).carrier, (U c.1).coord x - (U c.1).centre ≠ 0 →
      (x ∈ B ↔ ⟪(U c.1).coord x - (U c.1).centre, Net.dir (d c)⟫ =
        ‖(U c.1).coord x - (U c.1).centre‖ * b c ‖(U c.1).coord x - (U c.1).centre‖) := by
    intro c x hx h0
    have h : x ∈ B ↔ x ∈ (U c.1).starSet (P.angle (Sum.inl c.1)) := by
      have he : B ∩ (U c.1).carrier = (U c.1).starSet (P.angle (Sum.inl c.1)) :=
        starred_inter_carrier hr hd (Sum.inl c.1)
      rw [← he]
      exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
    rw [h, (show N.HasRays (U c.1) _ (P.angle (Sum.inl c.1)) from
      hr (Sum.inl c.1)).mem_starSet_iff hx, Net.mem_rays_iff_sub hx.2, ← sub_eq_zero,
      or_iff_right h0]
    exact hbent c _
  have hcentre : ∀ c : E, ∀ x ∈ (U c.1).carrier, (U c.1).coord x - (U c.1).centre = 0 →
      x ∈ B₁ ∧ x ∈ B := by
    intro c x hx h0
    have h : ∀ θ : ∀ i, Fin (P.count i) → ℝ → ℝ,
        (∀ i, N.HasRays (centreDisc U i) (P.core i) (θ i)) →
        x ∈ N.starred (centreDisc U) θ := fun θ hθ => Or.inr (mem_iUnion.2
      ⟨Sum.inl c.1, ((hθ (Sum.inl c.1)).mem_starSet_iff hx).2
        ((Net.mem_rays_iff_sub hx.2).2 (Or.inl (sub_eq_zero.1 h0)))⟩)
    exact ⟨h _ hr₁, h _ hr⟩
  have hnorm : ∀ c : E, ∀ x ∈ (U c.1).carrier,
      ‖(U c.1).coord x - (U c.1).centre‖ ≤ (U c.1).radius :=
    fun c x hx => by rw [← dist_eq_norm]; exact hx.2
  refine Exists.elim (Net.exists_homeomorph_compl (D := fun c : E => U c.1)
    (f := fun c => Net.bendTwist (d c) (a c) (b c)) (g := fun c => Net.bendTwist (d c) (b c) (a c))
    (A := B₁) (B := B)
    (fun c c' h => disjoint_outer (N := N) hstar fun he => h (Subtype.ext he))
    (fun c => (P.hasRays (Sum.inl c.1)).interior) ?_ ?_ ?_ ?_ ?_ ?_)
    fun e he => ?_
  · intro x hx
    have key : ∀ i, x ∈ (centreDisc U i).carrier →
        (x ∈ (centreDisc U i).starSet (P.straight i) ↔
          x ∈ (centreDisc U i).starSet (P.angle i)) := by
      intro i hi
      by_cases hfull : ∀ c, i = Sum.inl c → N.kind c.1 ≠ .edge
      · rw [show P.straight i = P.angle i from
          funext fun j => funext fun ρ => (P.constant i hfull j ρ).symm]
      · push Not at hfull
        obtain ⟨c, rfl, hc⟩ := hfull
        have hd' : P.core (Sum.inl c) ≤ dist ((U c).coord x) (U c).centre := by
          refine (hr (Sum.inl c)).lt.le.trans ?_
          by_contra hlt
          exact hx ⟨c, hc⟩ ⟨hi.1, not_le.1 hlt⟩
        rw [(hr (Sum.inl c)).mem_starSet_iff_trace hi hd',
          (hr₁ (Sum.inl c)).mem_starSet_iff_trace hi hd']
    by_cases h : ∃ i, x ∈ (centreDisc U i).carrier
    · obtain ⟨i, hi⟩ := h
      have h1 : x ∈ B₁ ↔ x ∈ (centreDisc U i).starSet (P.straight i) := by
        rw [← show B₁ ∩ (centreDisc U i).carrier = _ from starred_inter_carrier hr₁ hd i]
        exact ⟨fun h => ⟨h, hi⟩, fun h => h.1⟩
      have h2 : x ∈ B ↔ x ∈ (centreDisc U i).starSet (P.angle i) := by
        rw [← show B ∩ (centreDisc U i).carrier = _ from starred_inter_carrier hr hd i]
        exact ⟨fun h => ⟨h, hi⟩, fun h => h.1⟩
      rw [h1, h2, key i hi]
    · have h' := not_exists.1 h
      rw [hB₁, hB, mem_starred_iff hr₁ hd fun i hi => absurd hi (h' i),
        mem_starred_iff hr hd fun i hi => absurd hi (h' i)]
  · intro c
    refine (Net.continuousOn_bendTwist (ha c) continuous_const
      (Real.continuous_cos.comp Net.contDiff_bentAngle.continuous)).mono ?_
    rintro _ ⟨x, hx, rfl⟩ h0
    exact hx.1 (hcentre c x hx.2 h0).1
  · intro c
    refine (Net.continuousOn_bendTwist (hb c)
      (Real.continuous_cos.comp Net.contDiff_bentAngle.continuous) continuous_const).mono ?_
    rintro _ ⟨x, hx, rfl⟩ h0
    exact hx.1 (hcentre c x hx.2 h0).2
  · intro c x hx hxA
    have h0 : (U c.1).coord x - (U c.1).centre ≠ 0 := fun h => hxA (hcentre c x hx h).1
    obtain ⟨-, -, hn⟩ := Net.bendTwist_frame (d := d c) (ha c) (hb c) ((U c.1).coord x - (U c.1).centre)
    obtain ⟨y, hy, hyw⟩ := (U c.1).exists_point (P.hasRays (Sum.inl c.1)).interior
      (hn.trans_le (hnorm c x hx))
    have hy0 : (U c.1).coord y - (U c.1).centre ≠ 0 := by
      rw [← norm_ne_zero_iff, hyw, hn]
      exact norm_ne_zero_iff.2 h0
    refine ⟨y, hy, fun h => ?_, hyw.symm, Net.bendTwist_bendTwist (ha c) (hb c) h0⟩
    rw [hBU c y hy hy0, hyw, Net.bendTwist_mem_rays_iff (ha c) (hb c) h0, ← hB₁U c x hx h0] at h
    exact hxA h
  · intro c y hy hyB
    have h0 : (U c.1).coord y - (U c.1).centre ≠ 0 := fun h => hyB (hcentre c y hy h).2
    obtain ⟨-, -, hn⟩ := Net.bendTwist_frame (d := d c) (hb c) (ha c) ((U c.1).coord y - (U c.1).centre)
    obtain ⟨x, hx, hxw⟩ := (U c.1).exists_point (P.hasRays (Sum.inl c.1)).interior
      (hn.trans_le (hnorm c y hy))
    have hx0 : (U c.1).coord x - (U c.1).centre ≠ 0 := by
      rw [← norm_ne_zero_iff, hxw, hn]
      exact norm_ne_zero_iff.2 h0
    refine ⟨x, hx, fun h => ?_, hxw.symm, Net.bendTwist_bendTwist (hb c) (ha c) h0⟩
    rw [hB₁U c x hx hx0, hxw, Net.bendTwist_mem_rays_iff (hb c) (ha c) h0, ← hBU c y hy h0] at h
    exact hyB h
  · intro c x hx _
    have hw : ‖(U c.1).coord x - (U c.1).centre‖ = (U c.1).radius := by
      rw [← dist_eq_norm]; exact hx.2
    have h0 : (U c.1).coord x - (U c.1).centre ≠ 0 := fun h => by
      simp [h] at hw
      linarith [(U c.1).radius_pos]
    have hab : a c ‖(U c.1).coord x - (U c.1).centre‖ = b c ‖(U c.1).coord x - (U c.1).centre‖ := by
      show Real.cos (β c) = Real.cos _
      rw [hw, Net.bentAngle_of_le (hR0 c)
        (show R c ≤ (U c.1).radius from (hr (Sum.inl c.1)).lt.le)]
    exact ⟨Net.bendTwist_eq_self (ha c) h0 hab, Net.bendTwist_eq_self (hb c) h0 hab.symm⟩
  · intro y hy hdy
    set x := e.symm ⟨y, hy⟩ with hxdef
    have hex : (e x).1 = y := by rw [hxdef, e.apply_symm_apply]
    refine ⟨x.1, x.2, ?_, ?_⟩
    · rcases he x with ⟨-, hfix⟩ | ⟨c, hxc, -, -⟩
      · rwa [← hfix, hex]
      · exact (hstar.star c.1).deep (Or.inr c.2) _ hxc
    · have h := Net.homeomorph_connectedComponentIn e x.2
      rwa [hex] at h

/-- **The faces stay discs.** -/
theorem hasDiscFaces : HasDiscFaces depth (N.starred (centreDisc U) P.angle) := by
  intro y hy hdy
  obtain ⟨z, hz, hdz, ⟨e₁⟩⟩ := P.exists_homeomorph_bent hW hstar y hy hdy
  obtain ⟨x, hx, hdx, ⟨e₂⟩⟩ := P.exists_homeomorph_straight hN hW hstar z hz hdz
  obtain ⟨e₃⟩ := hN.faces x hx hdx
  exact ⟨(e₂.trans e₁).symm.trans e₃⟩

end RayData

end DefectTQFT.FRS.Network

end
