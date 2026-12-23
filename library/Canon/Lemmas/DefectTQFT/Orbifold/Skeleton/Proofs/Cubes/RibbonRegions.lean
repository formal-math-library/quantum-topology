/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Cubes.CouponBall
import Canon.Lemmas.Topology.SeparatedRegions

/-!
# Regions round the ribbons between coupons

The coupons of a diagram are standard in disjoint balls.  Outside the cubes about the coupons, the
ribbons between them have disjoint neighbourhoods that meet nothing else of the diagram.

## Main definitions

* `DefectTQFT.halfPlace`: the halves of the unit interval.
* `DefectTQFT.ballBox`: the cube about a coupon.
* `DefectTQFT.legRegion`, `DefectTQFT.legCollar`: parts of a ball above and below its coupon.

## Main results

* `DefectTQFT.IsCouponBall.exists_time`: above and below the coupon the ribbons in its ball are the
  legs.
* `DefectTQFT.exists_ribbonRegions`: the neighbourhoods.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open RibbonDiagramB (leg square leg_apply legStep_of_free)
open TangleB (revParam revParam_contDiff revParam_mem_Ioo)
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT

/-- The left or right half of the unit interval. -/
def halfPlace (right : Bool) (y : ℝ) : ℝ :=
  (y + level right) / 2

/-- The cube of a ball in which a coupon is standard: the coupon is between the heights `0` and `1`,
and its legs are straight below and above. -/
def ballBox : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc (-2 : ℝ) 2}

section Ball

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {c : Fin D.graph.coupons}
  {x : ∀ top, Fin (D.graph.legs c top).length → ℝ} {O : Set (ℝ × ℝ × ℝ)}
  {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {τ : ∀ top, Fin (D.graph.legs c top).length → ℝ → ℝ}

/-- The coordinates carry open sets to open sets. -/
theorem IsCouponBall.isOpen_image (h : IsCouponBall D c x O K τ) {W : Set (ℝ × ℝ × ℝ)}
    (hW : IsOpen W) : IsOpen (K '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  have hs : Function.Surjective (fderiv ℝ K p) := LinearMap.injective_iff_surjective.1
    (show Function.Injective (fderiv ℝ K p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) from
      injective_of_det3_pos _ (h.det3_pos p))
  rw [← (h.contDiff.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 hs)]
  exact Filter.image_mem_map (hW.mem_nhds hp)

/-- Far from the coupon the standard legs are vertical. -/
theorem leg_of_le (top : Bool) (y : ℝ) {t : ℝ} (ht : 2 / 3 ≤ t) :
    leg top y (revParam (!top) t) = (1 / 2, y, 1 / 3 + level top / 3 + outward top * t / 3) := by
  refine Prod.ext rfl (Prod.ext ?_ (leg_height top y t))
  rw [leg_apply, legStep_of_free, zero_mul, add_zero]
  cases top <;> simp only [revParam, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
    if_true] <;> linarith

/-- The part of a ball above or below the coupon, in the left or in the right half. -/
def legRegion (top right : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p | 2 * p.2.1 - level right ∈ Icc (0 : ℝ) 1 ∧ level top ≤ outward top * p.2.2}

theorem isClosed_legRegion (top right : Bool) : IsClosed (legRegion top right) :=
  (isClosed_Icc.preimage (f := fun p : ℝ × ℝ × ℝ => 2 * p.2.1 - level right) (by fun_prop)).inter
    (isClosed_le (g := fun p : ℝ × ℝ × ℝ => outward top * p.2.2) continuous_const (by fun_prop))

/-- Above and below the coupon, the ribbons in the ball are the legs. -/
theorem IsCouponBall.exists_time (h : IsCouponBall D c x O K τ) (hm : ∀ top, StrictMono (x top))
    (hx : ∀ top i, ∃ right, x top i = halfPlace right (1 / 2)) {top right : Bool}
    {l : Fin (D.graph.legs c top).length} (hl : x top l = halfPlace right (1 / 2))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ legRegion top right) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (e : D.strand r s = K p) :
    ((D.graph.legs c top).get l).1 = r ∧ ∃ t, p.2.2 = 1 / 3 + level top / 3 + outward top * t / 3 ∧
      s = revParam ((D.graph.legs c top).get l).2 (τ top l t) := by
  obtain ⟨top', i, rfl, t, ht, rfl⟩ := h.strand_mem r s hs ⟨_, e.symm⟩
  obtain rfl := h.injective ((h.leg_eq top' i t ht).trans e)
  obtain ⟨hy, hz⟩ := hp
  rw [leg_height] at hz
  have ht' : top' = top ∧ 2 / 3 ≤ t := by
    cases top' <;> cases top <;>
      simp only [level, outward, Bool.false_eq_true, if_false, if_true, true_and] at hz ⊢ <;>
        linarith
  obtain ⟨rfl, ht'⟩ := ht'
  obtain ⟨right', h'⟩ := hx top' i
  rw [leg_of_le _ _ ht', h'] at hy
  obtain rfl : right' = right := by
    cases right' <;> cases right <;>
      simp only [level, halfPlace, Bool.false_eq_true, if_false, if_true, mem_Icc] at hy ⊢ <;>
        linarith [hy.1, hy.2]
  obtain rfl := (hm top').injective (h'.trans hl.symm)
  exact ⟨rfl, t, leg_height _ _ _, rfl⟩

end Ball

/-- A base of a ribbon is attached only once. -/
theorem eq_of_get_legs_eq {Γ : RibbonGraphB} {c c' : Fin Γ.coupons} {top top' : Bool}
    {i : Fin (Γ.legs c top).length} {i' : Fin (Γ.legs c' top').length}
    (h : (Γ.legs c top).get i = (Γ.legs c' top').get i') : c = c' ∧ top = top' ∧ HEq i i' := by
  have h' : (c, top) = (c', top') := by
    by_contra hne
    exact Γ.legs_disjoint c top c' top' hne (List.get_mem _ i) (h ▸ List.get_mem _ i')
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h'
  exact ⟨rfl, rfl, heq_of_eq ((Γ.legs_nodup c top).injective_get h)⟩

section Ribbons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {O : Set (ℝ × ℝ × ℝ)}
  {x : ∀ c top, Fin (D.graph.legs c top).length → ℝ}
  {K : Fin D.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : ∀ c top, Fin (D.graph.legs c top).length → ℝ → ℝ}

/-- Different balls have no point in common. -/
theorem eq_of_ball_eq (hK : ∀ c, IsCouponBall D c (x c) O (K c) (τ c))
    (hd : Pairwise fun c c' => Disjoint (range (K c)) (range (K c'))) {c c' : Fin D.graph.coupons}
    {p p' : ℝ × ℝ × ℝ} (h : K c p = K c' p') : c = c' ∧ p = p' := by
  obtain rfl : c = c' := by
    by_contra hne
    exact (hd hne).le_bot ⟨⟨p, rfl⟩, ⟨p', h.symm⟩⟩
  exact ⟨rfl, (hK c).injective h⟩

/-- The part of a ball just above or below the standard cube, in the left or right half. -/
def legCollar (top right : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ 2 * p.2.1 - level right ∈ Ioo (0 : ℝ) 1 ∧
    outward top * p.2.2 ∈ Ioo (2 : ℝ) 4}

theorem isOpen_legCollar (top right : Bool) : IsOpen (legCollar top right) :=
  (isOpen_Ioo.preimage continuous_fst).inter ((isOpen_Ioo.preimage (f := fun p : ℝ × ℝ × ℝ =>
    2 * p.2.1 - level right) (by fun_prop)).inter (isOpen_Ioo.preimage (f := fun p : ℝ × ℝ × ℝ =>
      outward top * p.2.2) (by fun_prop)))

theorem legCollar_subset (top right : Bool) :
    legCollar top right ⊆ Icc (0, 0, -4) (1, 1, 4) ∩ legRegion top right := by
  rintro p ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
  refine ⟨⟨⟨h1.le, ?_, ?_⟩, h2.le, ?_, ?_⟩, ⟨h3.le, h4.le⟩, ?_⟩ <;> cases top <;> cases right <;>
    simp only [level, outward, Bool.false_eq_true, if_false, if_true] at h3 h4 h5 h6 ⊢ <;> linarith

/-- **Regions round the middles of ribbons.**  The ribbon `rib i` goes from the top of one coupon to
the bottom of another one.  Outside the cubes of the balls it has a neighbourhood that meets nothing
else. -/
theorem exists_ribbonRegions (hO : IsOpen O) (hK : ∀ c, IsCouponBall D c (x c) O (K c) (τ c))
    (hd : Pairwise fun c c' => Disjoint (range (K c)) (range (K c')))
    (hm : ∀ c top, StrictMono (x c top))
    (hx : ∀ c top i, ∃ right, x c top i = halfPlace right (1 / 2)) {ι : Type*} [Finite ι]
    {rib : ι → Fin D.graph.ribbons} (hrib : Function.Injective rib)
    (hribO : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, D.strand (rib i) s ∈ O) {e : ι → Bool}
    {c : ι → Bool → Fin D.graph.coupons} {l : ∀ i top, Fin (D.graph.legs (c i top) top).length}
    (hl : ∀ i top, (D.graph.legs (c i top) top).get (l i top) = (rib i, e i == top))
    {right : ι → Bool → Bool}
    (hr : ∀ i top, x (c i top) top (l i top) = halfPlace (right i top) (1 / 2)) {a b : ι → ℝ}
    (ha : ∀ i, ∃ t > 4, a i = τ (c i true) true (l i true) t)
    (hb : ∀ i, ∃ t > 7, b i = 1 - τ (c i false) false (l i false) t) :
    ∃ V : ι → Set (ℝ × ℝ × ℝ), (∀ i, IsOpen (V i) ∧ V i ⊆ O ∧
      (∀ top, K (c i top) '' legCollar top (right i top) ⊆ V i) ∧
      (∀ s ∈ Icc (a i) (b i), D.strand (rib i) (revParam (e i) s) ∈ V i) ∧
      (∀ c, Disjoint (V i) (K c '' ballBox)) ∧
      (∀ r ≠ rib i, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∉ V i) ∧
      ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∉ V i) ∧ Pairwise (Function.onFun Disjoint V) := by
  have hmono : ∀ c top i, StrictMono (τ c top i) := fun c top i =>
    strictMono_of_deriv_pos ((hK c).time_pos top i)
  have hab : ∀ i, ∀ s ∈ Icc (a i) (b i), s ∈ Ioo (0 : ℝ) 1 := fun i s hs => by
    obtain ⟨t, ht, h⟩ := ha i
    obtain ⟨t', ht', h'⟩ := hb i
    have h1 := hmono _ _ (l i true) (show (0 : ℝ) < t by linarith)
    have h2 := hmono _ _ (l i false) (show (0 : ℝ) < t' by linarith)
    rw [(hK _).time_zero] at h1 h2
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hab' : ∀ i, ∀ s ∈ Icc (a i) (b i), revParam (e i) s ∈ Icc (0 : ℝ) 1 := fun i s hs =>
    revParam_mem_Icc_iff.2 (Ioo_subset_Icc_self (hab i s hs))
  have hbox : ballBox = Icc (0, 0, -2) (1, 1, 2) := by
    ext p
    simp only [ballBox, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc, Prod.le_def]
    tauto
  -- the ribbons in the balls
  have hstrand : ∀ i top p r, ∀ s ∈ Icc (0 : ℝ) 1, p ∈ legRegion top (right i top) →
      D.strand r s = K (c i top) p → r = rib i := fun i top p r s hs hp h => by
    have := ((hK _).exists_time (hm _) (hx _) (hr i top) hp hs h).1
    rw [hl] at this
    exact this.symm
  -- the three kinds of sets
  let P (i : ι) : Set (ℝ × ℝ × ℝ) := ⋃ top, K (c i top) '' legCollar top (right i top)
  let M (i : ι) : Set (ℝ × ℝ × ℝ) :=
    (fun s => D.strand (rib i) (revParam (e i) s)) '' Icc (a i) (b i)
  let N (i : ι) : Set (ℝ × ℝ × ℝ) := (⋃ c, K c '' ballBox) ∪
    ((⋃ r ∈ {r | r ≠ rib i}, D.strand r '' Icc 0 1) ∪ ⋃ c, D.plaque c '' unitSquare)
  have hN : ∀ i, IsClosed (N i) := fun i =>
    ((isCompact_iUnion fun c => (hbox ▸ isCompact_Icc).image (hK c).contDiff.continuous).union
      (((toFinite _).isCompact_biUnion fun r _ =>
        isCompact_Icc.image (D.strand_contDiff r).continuous).union (isCompact_iUnion fun c =>
          (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous))).isClosed
  have hM : ∀ i, IsCompact (M i) := fun i =>
    isCompact_Icc.image ((D.strand_contDiff _).comp (revParam_contDiff _)).continuous
  have hP : ∀ i, IsOpen (P i) := fun i => isOpen_iUnion fun top =>
    (hK _).isOpen_image (isOpen_legCollar _ _)
  have hPN : ∀ i, Disjoint (P i) (N i) := fun i => disjoint_left.2 fun z hz hz' => by
    obtain ⟨top, p, hp, rfl⟩ := mem_iUnion.1 hz
    have hp2 := hp.2.2.1
    rcases hz' with h | h | h
    · obtain ⟨c', p', hp', h⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := eq_of_ball_eq hK hd h
      obtain ⟨-, h1, h2⟩ := hp'
      cases top <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hp2 <;> linarith
    · obtain ⟨r, hr', s, hs, h⟩ := mem_iUnion₂.1 h
      exact hr' (hstrand i top p r s hs ((legCollar_subset _ _ hp).2) h)
    · obtain ⟨c', q, hq, h⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := eq_of_ball_eq hK hd (((hK c').plaque_eq q hq).trans h)
      obtain ⟨-, h1, h2⟩ := hq
      cases top <;> simp only [outward, square, Bool.false_eq_true, if_false, if_true] at hp2 <;>
        linarith
  have hMN : ∀ i, Disjoint (M i) (N i) := fun i => disjoint_left.2 fun z hz hz' => by
    obtain ⟨s, hs, rfl⟩ := hz
    rcases hz' with h | h | h
    · obtain ⟨c', p, hp, h⟩ := mem_iUnion.1 h
      obtain ⟨top, j, hj, t, ht, h'⟩ := (hK c').strand_mem _ _ (hab' i s hs) ⟨p, h⟩
      have he := (hK c').leg_eq top j t ht
      rw [hj, ← h'] at he
      obtain rfl := (hK c').injective (he.trans h.symm)
      obtain ⟨-, h1, h2⟩ := hp
      rw [leg_height] at h1 h2
      obtain ⟨top', ht'⟩ : ∃ top', ((D.graph.legs c' top).get j).2 = (e i == top') :=
        ⟨e i == ((D.graph.legs c' top).get j).2, by
          cases e i <;> cases ((D.graph.legs c' top).get j).2 <;> rfl⟩
      obtain ⟨rfl, rfl, hj'⟩ := eq_of_get_legs_eq ((Prod.ext hj ht').trans (hl i top').symm)
      obtain rfl := eq_of_heq hj'
      rw [ht'] at h'
      cases top
      · obtain ⟨t', ht', hb⟩ := hb i
        have := hmono _ _ (l i false) (show t < t' by
          simp only [level, outward, Bool.false_eq_true, if_false] at h1; linarith)
        have : s = 1 - τ (c i false) false (l i false) t := by
          cases he : e i <;> simp [he, revParam] at h' <;> linarith
        linarith [hs.2]
      · obtain ⟨t', ht', ha⟩ := ha i
        have := hmono _ _ (l i true) (show t < t' by
          simp only [level, outward, if_true] at h2; linarith)
        have : s = τ (c i true) true (l i true) t := by
          cases he : e i <;> simp [he, revParam] at h' <;> linarith
        linarith [hs.1]
    · obtain ⟨r, hr', s', hs', h⟩ := mem_iUnion₂.1 h
      exact hr' (D.strand_injective _ _ _ _ hs' (hab' i s hs) h).1
    · obtain ⟨c', q, hq, h⟩ := mem_iUnion.1 h
      obtain ⟨e', -, -, h', -⟩ := D.strand_plaque _ _ _ _ (hab' i s hs) hq h.symm
      have := revParam_mem_Ioo (e i) (hab i s hs)
      rw [h'] at this
      cases e' <;> simp [level] at this
  have hget : ∀ {c c' top} {l : Fin (D.graph.legs c top).length}
      {l' : Fin (D.graph.legs c' top).length}, c = c' → x c top l = x c' top l' →
        (D.graph.legs c top).get l = (D.graph.legs c' top).get l' := by
    rintro c _ top l l' rfl h
    rw [(hm c top).injective h]
  have hPP : Pairwise (Function.onFun Disjoint P) := fun i j hij => disjoint_left.2 fun z h h' => by
    obtain ⟨top, p, hp, rfl⟩ := mem_iUnion.1 h
    obtain ⟨top', p', hp', h⟩ := mem_iUnion.1 h'
    obtain ⟨hc, rfl⟩ := eq_of_ball_eq hK hd h
    obtain rfl : top' = top := by
      have h1 := hp.2.2.1
      have h2 := hp'.2.2.1
      cases top <;> cases top' <;>
        simp only [outward, Bool.false_eq_true, if_false, if_true] at h1 h2 ⊢ <;> linarith
    have hright : right j top' = right i top' := by
      have h1 := hp.2.1
      have h2 := hp'.2.1
      cases h3 : right j top' <;> cases h4 : right i top' <;>
        simp only [h3, h4, level, Bool.false_eq_true, if_false, if_true, mem_Ioo] at h1 h2 ⊢ <;>
          linarith [h1.1, h1.2, h2.1, h2.2]
    have := hget hc ((hr j top').trans (hright ▸ (hr i top').symm))
    rw [hl, hl] at this
    exact hij (hrib (congrArg Prod.fst this).symm)
  have hMM : Pairwise (Function.onFun Disjoint M) := fun i j hij => disjoint_left.2 fun z h h' => by
    obtain ⟨s, hs, rfl⟩ := h
    obtain ⟨s', hs', h⟩ := h'
    exact hij (hrib (D.strand_injective _ _ _ _ (hab' j s' hs') (hab' i s hs) h).1.symm)
  have hMP : ∀ i j, i ≠ j → Disjoint (M i) (closure (P j)) := fun i j hij => by
    have hc : IsCompact (⋃ top, K (c j top) '' (Icc (0, 0, -4) (1, 1, 4) ∩
        legRegion top (right j top))) := isCompact_iUnion fun top =>
      (isCompact_Icc.inter_right (isClosed_legRegion _ _)).image (hK _).contDiff.continuous
    have hcl := closure_minimal (iUnion_mono fun top =>
      image_mono (legCollar_subset top (right j top))) hc.isClosed
    refine Disjoint.mono_right hcl (disjoint_left.2 fun z h h' => ?_)
    obtain ⟨s, hs, rfl⟩ := h
    obtain ⟨top, p, hp, h⟩ := mem_iUnion.1 h'
    exact hij (hrib (hstrand j top p _ _ (hab' i s hs) hp.2 h.symm))
  obtain ⟨V, hV, hVV⟩ := exists_isOpen_pairwise_disjoint_union hP hM hN hPN hMN hPP hMM hMP
  refine ⟨fun i => V i ∩ O, fun i => ⟨(hV i).1.inter hO, inter_subset_right, fun top =>
    subset_inter ((subset_iUnion _ top).trans (hV i).2.1)
      (image_subset_iff.2 fun p _ => (hK _).mem p), fun s hs => ⟨(hV i).2.2.1 ⟨s, hs, rfl⟩,
    hribO i _ (hab' i s hs)⟩, fun c => ?_, fun r hr s hs h => ?_, fun c q hq h => ?_⟩,
    fun i j hij => (hVV hij).mono inter_subset_left inter_subset_left⟩
  · exact (hV i).2.2.2.mono inter_subset_left ((subset_iUnion (fun c => K c '' ballBox) c).trans
      subset_union_left)
  · exact (hV i).2.2.2.le_bot ⟨h.1, .inr (.inl (mem_iUnion₂.2 ⟨r, hr, s, hs, rfl⟩))⟩
  · exact (hV i).2.2.2.le_bot ⟨h.1, .inr (.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))⟩

end Ribbons

end DefectTQFT

end
