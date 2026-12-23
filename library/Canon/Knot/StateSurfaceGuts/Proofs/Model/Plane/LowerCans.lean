/-
The cans seen from the body under the middle level.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Sides

/-!
# The cans seen from below

Below the plane and off the surface the points under a can, inside its circle and above its floor,
are open and closed. In the body under the middle level the band of a crossing falls apart into its
two halves, as its middle is off the body, so there the surface falls apart into the cans with
their half bands: a connected part of it with points on two walls has them on one circle.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.underCan`: the points under a can.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.mem_underCan_iff_of_isPreconnected`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.exists_cans_halfBands`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.circle_eq_of_isPreconnected`
-/

open Real Set Topology Metric Filter

noncomputable section

namespace SkeinStructure.StateSurface

/-- A connected set in finitely many disjoint closed sets lies in one of them. -/
theorem eq_of_mem_of_mem_of_isPreconnected {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {Z : ι → Set α} (hZ : ∀ i, IsClosed (Z i)) (hd : Pairwise fun i k => Disjoint (Z i) (Z k))
    {A : Set α} (hA : IsPreconnected A) (hcov : A ⊆ ⋃ i, Z i) {a b : α} (ha : a ∈ A) (hb : b ∈ A)
    {i k : ι} (hai : a ∈ Z i) (hbk : b ∈ Z k) : i = k := by
  by_contra hik
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hA (Z i) (⋃ l ∈ {l | l ≠ i}, Z l) (hZ i)
    ((Set.toFinite _).isClosed_biUnion fun l _ => hZ l)
    (fun y hy => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov hy)
      rcases eq_or_ne l i with rfl | hne
      · exact Or.inl hl
      · exact Or.inr (mem_biUnion hne hl))
    ⟨a, ha, hai⟩ ⟨b, hb, mem_biUnion (Ne.symm hik) hbk⟩
  obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy'
  exact disjoint_left.1 (hd hl) hyl hy

end SkeinStructure.StateSurface

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D) {r R : ℝ}

/-- The middle of a band is off the body of the middle level. -/
theorem ne_zero_of_band_mem_underBody (hr : r ∈ Ioo 0 outer) {x : D.crossings} {p u : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1)
    (h : X.boxSpace x (p, u * p, u * bandProfile p) ∈ X.underBody r R 0) : p ≠ 0 := by
  rintro rfl
  have hη : 0 < bandProfile 0 :=
    isHeight_bandProfile.pos.trans_le (isHeight_bandProfile.le_self 0 (by
      rw [abs_zero]; exact isHeight_bandProfile.pos.le))
  rcases h with ⟨q, z, e, -, -, hz⟩ | h
  · obtain ⟨-, e2⟩ := lift_inj.1 e
    simp only at e2
    simp only [SkeinStructure.Guts.BoxLeaf.floor, speed, add_zero, abs_two, sub_self,
      mul_zero] at hz
    nlinarith [hu.1, hu.2, isHeight_bandProfile.le_quarter 0]
  obtain ⟨y, Q, ⟨p', hp', t, ht, l, hl, rfl⟩, e⟩ := mem_iUnion.1 h
  have hfst : (point bandProfile r crossingWidth p' t l).1 = p' := rfl
  have hbd : |(point bandProfile r crossingWidth p' t l).1| ≤ 2 ∧
      |(point bandProfile r crossingWidth p' t l).2.1| ≤ 2 :=
    ⟨hfst.symm ▸ (abs_le.2 hp').trans one_le_two,
      (abs_point_snd_le hr hp' hl).trans (by norm_num)⟩
  obtain ⟨rfl, -⟩ := X.boxPlane_inj (x := y) (y := x) (b := ((0 : ℝ), u * 0))
    (a := ((point bandProfile r crossingWidth p' t l).1,
      (point bandProfile r crossingWidth p' t l).2.1))
    hbd ⟨by norm_num, by norm_num⟩ (lift_inj.1 e).1
  have e' := X.boxSpace_inj hbd
    (show |((0 : ℝ), u * 0, u * bandProfile 0).1| ≤ 2 ∧
      |((0 : ℝ), u * 0, u * bandProfile 0).2.1| ≤ 2 from ⟨by norm_num, by norm_num⟩) e
  obtain rfl : p' = 0 := congrArg Prod.fst e'
  have htw : t ∈ Icc (-width) width := by
    simp only [width, add_zero] at ht ⊢
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases hl.1.eq_or_lt with rfl | hl0
  swap
  · exact point_ne_band isHeight_bandProfile hr hp' htw ⟨hl0, hl.2⟩ hu e'
  simp only [add_zero] at ht
  have hτ : innerParam crossingWidth 0 t ∈ Icc 0 (2 * π) := by
    simp only [innerParam, mul_zero, add_zero]
    constructor <;> linarith [ht.1, ht.2, pi_gt_three]
  rw [point_zero, innerRadius_of_mem hτ, innerAngle_of_mem hτ] at e'
  simp only [SkeinStructure.Guts.BoxLeaf.sectionPoint, innerParam, mul_zero, add_zero, neg_zero,
    zero_add, zero_mul, zero_sub, Prod.mk.injEq, true_and] at e'
  rw [add_comm π t, sin_add_pi, cos_add_pi] at e'
  obtain ⟨e1, e2⟩ := e'
  have hsin : sin t = 0 := by
    by_contra hne
    exact mul_ne_zero hr.1.ne' (mul_ne_zero hη.ne' hne) (by linarith)
  obtain rfl : t = 0 := (sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1, pi_gt_three])
    (by linarith [ht.2, pi_gt_three])).1 hsin
  rw [cos_zero] at e2
  nlinarith [hu.1, hr.1, hη]

namespace StateDiscs

variable {X} (S : X.StateDiscs)

/-- The points under a can: inside its circle and above its floor. -/
def underCan (j : Fin S.count) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {Q | vertProj Q ∈ S.openDisc j ∧ -(3 + S.depth j (vertProj Q)) < Q 2}

/-- **Below the plane and off the surface a connected set keeps under a can or out of it.** -/
theorem mem_underCan_iff_of_isPreconnected (j : Fin S.count)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsPreconnected A)
    (hAsub : A ⊆ {Q | Q 2 < 0} \ S.canSurface (1 / 4) one_pos) {P Q : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ A) (hQ : Q ∈ A) : P ∈ S.underCan j ↔ Q ∈ S.underCan j := by
  have hz : Continuous fun Q : EuclideanSpace ℝ (Fin 3) => Q 2 := by fun_prop
  have hd := ((S.continuous_depth j).comp continuous_vertProj).const_add 3
  set U₂ : Set (EuclideanSpace ℝ (Fin 3)) :=
    {Q | vertProj Q ∉ S.disc j} ∪ {Q | Q 2 < -(3 + S.depth j (vertProj Q))}
  have h1 : IsOpen (S.underCan j) :=
    (((S.param j).isOpenMap _ isOpen_ball).preimage continuous_vertProj).inter
      (isOpen_lt hd.neg hz)
  have h2 : IsOpen U₂ :=
    ((S.isCompact_disc j).isClosed.isOpen_compl.preimage continuous_vertProj).union
      (isOpen_lt hz hd.neg)
  have hdisj : Disjoint (S.underCan j) U₂ := disjoint_left.2 fun Q hQ hQ' =>
    hQ'.elim (fun h => h (S.openDisc_subset_disc j hQ.1)) fun h => (lt_trans h hQ.2).false
  have hcov : A ⊆ S.underCan j ∪ U₂ := by
    intro Q hQ
    obtain ⟨hQz, hQF⟩ := hAsub hQ
    have he : Q = lift (vertProj Q) (Q 2) := (liftHomeo.apply_symm_apply Q).symm
    by_cases hdisc : vertProj Q ∈ S.disc j
    swap
    · exact Or.inr (Or.inl hdisc)
    rcases lt_trichotomy (Q 2) (-(3 + S.depth j (vertProj Q))) with h | h | h
    · exact Or.inr (Or.inr h)
    · exact absurd (he ▸ (S.mem_canSurface_iff one_pos).2
        (Or.inr (Or.inl ⟨j, hdisc, by linarith⟩))) hQF
    obtain ⟨v, hv, hvq⟩ := hdisc
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hv' | hv'
    · exact Or.inl ⟨⟨v, mem_ball_zero_iff.2 hv', hvq⟩, h⟩
    · have hc : vertProj Q ∈ S.circle j := ⟨v, mem_sphere_zero_iff_norm.2 hv', hvq⟩
      refine absurd (he ▸ (S.mem_canSurface_iff one_pos).2 (Or.inl ⟨?_, ?_, hQz.le⟩)) hQF
      · exact S.circle_subset j hc
      · have := S.depth_eq_zero hc
        linarith
  rcases hA.subset_or_subset h1 h2 hdisj hcov with h | h
  · exact iff_of_true (h hP) (h hQ)
  · exact iff_of_false (disjoint_right.1 hdisj (h hP)) (disjoint_right.1 hdisj (h hQ))

/-- A point of two cans is in one of them. -/
theorem can_eq {j k : Fin S.count} {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hj : (q ∈ S.circle j ∧ z ∈ Icc (-3 : ℝ) 0) ∨ (q ∈ S.disc j ∧ z = -(3 + S.depth j q)))
    (hk : (q ∈ S.circle k ∧ z ∈ Icc (-3 : ℝ) 0) ∨ (q ∈ S.disc k ∧ z = -(3 + S.depth k q))) :
    j = k := by
  by_contra hjk
  have hcirc : ∀ {a b : Fin S.count}, a ≠ b → q ∈ S.circle a → z ∈ Icc (-3 : ℝ) 0 →
      q ∈ S.disc b → z = -(3 + S.depth b q) → False := by
    intro a b hab ha hza hb hzb
    obtain ⟨v, hv, hvq⟩ := hb
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hv' | hv'
    · linarith [S.depth_pos (j := b) ⟨v, mem_ball_zero_iff.2 hv', hvq⟩, hza.1]
    · exact disjoint_left.1 (S.disjoint hab) ha ⟨v, mem_sphere_zero_iff_norm.2 hv', hvq⟩
  rcases hj with ⟨hj, hzj⟩ | ⟨hj, hzj⟩ <;> rcases hk with ⟨hk, hzk⟩ | ⟨hk, hzk⟩
  · exact disjoint_left.1 (S.disjoint hjk) hj hk
  · exact hcirc hjk hj hzj hk hzk
  · exact hcirc (Ne.symm hjk) hk hzk hj hzj
  · rcases S.nested_or_disjoint hjk with h | h | h
    · linarith [S.depth_lt h hk]
    · linarith [S.depth_lt h hj]
    · exact disjoint_left.1 h hj hk

/-- **In the body the surface falls apart into the cans with their half bands**: closed disjoint
parts, one for each circle, which hold the walls and the half bands that end on the circle. -/
theorem exists_cans_halfBands (hr : r ∈ Ioo 0 outer) :
    ∃ Z : Fin S.count → Set (EuclideanSpace ℝ (Fin 3)), (∀ l, IsClosed (Z l)) ∧
      (Pairwise fun a c => Disjoint (Z a) (Z c)) ∧
      S.canSurface (1 / 4) one_pos ∩ X.underBody r R 0 ⊆ ⋃ l, Z l ∧
      (∀ {l q z}, q ∈ S.circle l → z ∈ Icc (-3 : ℝ) 0 → lift q z ∈ Z l) ∧
      ∀ {x l} {p u : ℝ}, p ∈ Icc (-1 : ℝ) 1 → u ∈ Icc (-1 : ℝ) 1 →
        X.boxPlane x (if 0 ≤ p then 1 else -1, 0) ∈ S.circle l →
        X.boxSpace x (p, u * p, u * bandProfile p) ∈ X.underBody r R 0 →
        X.boxSpace x (p, u * p, u * bandProfile p) ∈ Z l := by
  set U := X.underBody r R 0
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn : ∀ b, |sgn b| = 1 := fun b => by cases b <;> simp [sgn]
  let half : D.crossings → Bool → Set (EuclideanSpace ℝ (Fin 3)) := fun x b =>
    (fun a : ℝ × ℝ => X.boxSpace x (a.1, a.2 * a.1, a.2 * bandProfile a.1)) ''
      ((Icc (-1) 1 ∩ {p | 0 ≤ sgn b * p}) ×ˢ Icc (-1) 1) ∩ U
  let can : Fin S.count → Set (EuclideanSpace ℝ (Fin 3)) := fun l =>
    range fun w : closedBall (0 : ℂ) 1 => S.canHomeo one_pos l ((w : ℂ), 0)
  let Z : Fin S.count → Set (EuclideanSpace ℝ (Fin 3)) := fun l =>
    can l ∪ ⋃ a ∈ {a : D.crossings × Bool | X.boxPlane a.1 (sgn a.2, 0) ∈ S.circle l}, half a.1 a.2
  have hcan : ∀ {l q z}, lift q z ∈ can l ↔ (q ∈ S.circle l ∧ z ∈ Icc (-3 : ℝ) 0) ∨
      (q ∈ S.disc l ∧ z = -(3 + S.depth l q)) := fun {l q z} => by
    have := S.mem_range_can_iff one_pos l (q := q) (z := z)
    simpa only [mul_one] using this
  have hhalf : ∀ {x b P}, P ∈ half x b → ∃ p u, p ∈ Icc (-1 : ℝ) 1 ∧ u ∈ Icc (-1 : ℝ) 1 ∧
      0 < sgn b * p ∧ P = X.boxSpace x (p, u * p, u * bandProfile p) := by
    rintro x b _ ⟨⟨⟨p, u⟩, ⟨⟨hp, hs⟩, hu⟩, rfl⟩, hU⟩
    refine ⟨p, u, hp, hu, lt_of_le_of_ne hs fun h0 => ?_, rfl⟩
    exact X.ne_zero_of_band_mem_underBody hr hu hU
      ((mul_eq_zero.1 h0.symm).resolve_left (by cases b <;> simp [sgn]))
  have hup : ∀ {p u : ℝ}, p ∈ Icc (-1 : ℝ) 1 → u ∈ Icc (-1 : ℝ) 1 → |u * p| ≤ 1 :=
    fun hp hu => by
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.2 hu) (abs_nonneg _) (abs_le.2 hp)
  have hmixed : ∀ {l l' x b P}, P ∈ can l → P ∈ half x b →
      X.boxPlane x (sgn b, 0) ∈ S.circle l' → l = l' := by
    intro l l' x b P hPc hPh hseam
    obtain ⟨p, u, hp, hu, hs, rfl⟩ := hhalf hPh
    have hu1 : |u * bandProfile p| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (isHeight_bandProfile.nonneg p)]
      nlinarith [abs_le.2 hu, isHeight_bandProfile.le_quarter p, abs_nonneg u,
        isHeight_bandProfile.nonneg p]
    rcases hcan.1 hPc with ⟨hc, -⟩ | ⟨-, hz⟩
    swap
    · linarith [(abs_le.1 hu1).1, S.depth_nonneg l (X.boxPlane x (p, u * p))]
    simp only at hc
    have hp1 : |p| = 1 := le_antisymm (abs_le.2 hp) (not_lt.1 fun h =>
      X.boxPlane_notMem_stateCurves x h ((hup hp hu).trans one_le_two) (S.circle_subset l hc))
    have hps : p = sgn b := by
      rcases eq_or_eq_neg_of_abs_eq hp1 with rfl | rfl <;> cases b <;> simp_all [sgn] <;> linarith
    subst hps
    refine eq_of_mem_of_mem_of_isPreconnected
      (fun l => ((isCompact_sphere (0 : ℂ) 1).image (S.param l).continuous).isClosed)
      (fun a c hac => S.disjoint hac) (isPreconnected_Icc.image (fun a => X.boxPlane x (sgn b, a))
        ((X.continuous_boxPlane x).comp (continuous_const.prodMk continuous_id)).continuousOn)
      ?_ ⟨u * sgn b, abs_le.1 (hup hp hu), rfl⟩
      ⟨0, by norm_num, rfl⟩ hc hseam
    rintro _ ⟨a, ha, rfl⟩
    exact S.iUnion_eq ▸ X.boxPlane_mem_stateCurves x hp1 (abs_le.2 ha)
  have hZc : ∀ l, IsClosed (Z l) := fun l =>
    ((isCompact_range (by fun_prop)).union ((Set.toFinite _).isCompact_biUnion fun a _ =>
      (((isCompact_Icc.inter_right (isClosed_le continuous_const
        (continuous_const.mul continuous_id))).prod isCompact_Icc).image
          ((X.continuous_boxSpace a.1).comp (continuous_fst.prodMk
            ((continuous_snd.mul continuous_fst).prodMk (continuous_snd.mul
              (isHeight_bandProfile.continuous.comp continuous_fst)))))).inter_right
        (X.isCompact_underBody r R 0).isClosed)).isClosed
  have hZd : Pairwise fun a c => Disjoint (Z a) (Z c) := by
    intro a c hac
    refine disjoint_left.2 fun P hPa hPc => hac ?_
    rcases hPa with hPa | hPa <;> rcases hPc with hPc | hPc
    · have he : P = lift (vertProj P) (P 2) := (liftHomeo.apply_symm_apply P).symm
      rw [he] at hPa hPc
      exact S.can_eq (hcan.1 hPa) (hcan.1 hPc)
    · obtain ⟨⟨x, b⟩, hs, hPh⟩ := mem_iUnion₂.1 hPc
      exact hmixed hPa hPh hs
    · obtain ⟨⟨x, b⟩, hs, hPh⟩ := mem_iUnion₂.1 hPa
      exact (hmixed hPc hPh hs).symm
    · obtain ⟨⟨x, b⟩, hs, hPh⟩ := mem_iUnion₂.1 hPa
      obtain ⟨⟨y, d⟩, ht, hPk⟩ := mem_iUnion₂.1 hPc
      obtain ⟨p, u, hp, hu, hb, rfl⟩ := hhalf hPh
      obtain ⟨p', u', hp', hu', hd, e⟩ := hhalf hPk
      obtain ⟨rfl, e'⟩ := X.boxPlane_inj (x := x) (y := y) (a := (p, u * p))
        (b := (p', u' * p')) ⟨(abs_le.2 hp).trans one_le_two, (hup hp hu).trans one_le_two⟩
        ⟨(abs_le.2 hp').trans one_le_two, (hup hp' hu').trans one_le_two⟩ (lift_inj.1 e).1
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, -⟩ := e'
      obtain rfl : b = d := by cases b <;> cases d <;> simp [sgn] at hb hd ⊢ <;> linarith
      by_contra hne
      exact disjoint_left.1 (S.disjoint hne) hs ht
  refine ⟨Z, hZc, hZd, ?_, fun hq hz => Or.inl (hcan.2 (Or.inl ⟨hq, hz⟩)),
    fun {x l p u} hp hu hl hU => ?_⟩
  swap
  · refine Or.inr (mem_iUnion₂.2 ⟨(x, decide (0 ≤ p)), ?_, ⟨(p, u), ⟨⟨hp, ?_⟩, hu⟩, rfl⟩, hU⟩)
    · by_cases h : 0 ≤ p <;> simpa [sgn, h] using hl
    · rcases le_or_gt 0 p with h | h
      · simp [sgn, h]
      · simp [sgn, h.not_ge, h.le]
  rintro P ⟨hPF, hPU⟩
  rcases hPF with hPF | hPF
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hPF
    exact mem_iUnion.2 ⟨l, Or.inl hl⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hPF
  obtain ⟨p, hp, u, hu, rfl⟩ := X.exists_boxSpace_of_mem_band x hx
  obtain ⟨b, hb⟩ : ∃ b, 0 ≤ sgn b * p := by
    rcases le_total 0 p with h | h
    · exact ⟨true, by simpa [sgn] using h⟩
    · exact ⟨false, by simpa [sgn] using h⟩
  have hseam : X.boxPlane x (sgn b, 0) ∈ X.stateCurves :=
    X.boxPlane_mem_stateCurves x (hsgn b) (by norm_num)
  rw [← S.iUnion_eq] at hseam
  obtain ⟨l, hl⟩ := mem_iUnion.1 hseam
  exact mem_iUnion.2 ⟨l, Or.inr (mem_iUnion₂.2
    ⟨(x, b), hl, ⟨⟨(p, u), ⟨⟨hp, hb⟩, hu⟩, rfl⟩, hPU⟩⟩)⟩

/-- **In the body a connected part of the surface meets one wall only.** -/
theorem circle_eq_of_isPreconnected (hr : r ∈ Ioo 0 outer) {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsPreconnected A) (hAsub : A ⊆ S.canSurface (1 / 4) one_pos ∩ X.underBody r R 0)
    {j k : Fin S.count} {q q' : EuclideanSpace ℝ (Fin 2)} {z z' : ℝ}
    (hP : lift q z ∈ A) (hQ : lift q' z' ∈ A) (hq : q ∈ S.circle j) (hq' : q' ∈ S.circle k)
    (hz : z ∈ Icc (-3 : ℝ) (-(1 / 2))) (hz' : z' ∈ Icc (-3 : ℝ) (-(1 / 2))) : j = k := by
  obtain ⟨Z, hZc, hZd, hcov, hwall, -⟩ := S.exists_cans_halfBands (R := R) hr
  exact eq_of_mem_of_mem_of_isPreconnected hZc hZd hA (hAsub.trans hcov) hP hQ
    (hwall hq ⟨hz.1, by linarith [hz.2]⟩) (hwall hq' ⟨hz'.1, by linarith [hz'.2]⟩)

/-- **In the body a connected part of the surface with points on the two halves of a band has both
ends of the band on one circle.** -/
theorem exists_circle_of_isPreconnected (hr : r ∈ Ioo 0 outer)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsPreconnected A)
    (hAsub : A ⊆ S.canSurface (1 / 4) one_pos ∩ X.underBody r R 0) {x : D.crossings}
    {p p' u u' : ℝ} (hp : p ∈ Ico (-1 : ℝ) 0) (hp' : p' ∈ Ioc (0 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) (hu' : u' ∈ Icc (-1 : ℝ) 1)
    (hP : X.boxSpace x (p, u * p, u * bandProfile p) ∈ A)
    (hQ : X.boxSpace x (p', u' * p', u' * bandProfile p') ∈ A) :
    ∃ l, X.boxPlane x (-1, 0) ∈ S.circle l ∧ X.boxPlane x (1, 0) ∈ S.circle l := by
  obtain ⟨Z, hZc, hZd, hcov, -, hhalf⟩ := S.exists_cans_halfBands (R := R) hr
  have hseam : ∀ a : ℝ, |a| = 1 → ∃ l, X.boxPlane x (a, 0) ∈ S.circle l := fun a ha =>
    mem_iUnion.1 (S.iUnion_eq.symm ▸ X.boxPlane_mem_stateCurves x ha (by norm_num))
  obtain ⟨l, hl⟩ := hseam (-1) (by norm_num)
  obtain ⟨l', hl'⟩ := hseam 1 (by norm_num)
  obtain rfl := eq_of_mem_of_mem_of_isPreconnected hZc hZd hA (hAsub.trans hcov) hP hQ
    (hhalf ⟨hp.1, hp.2.le.trans zero_le_one⟩ hu (by rwa [if_neg hp.2.not_ge]) (hAsub hP).2)
    (hhalf ⟨by linarith [hp'.1], hp'.2⟩ hu' (by rwa [if_pos hp'.1.le]) (hAsub hQ).2)
  exact ⟨l, hl, hl'⟩

end StateDiscs

end SkeinStructure.StateSurface.BoxSystem

end
