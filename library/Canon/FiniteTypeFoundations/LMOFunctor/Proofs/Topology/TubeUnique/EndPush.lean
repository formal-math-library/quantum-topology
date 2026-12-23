/-
Soft tubes made straight on whole discs at the ends of the arcs.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.EndCoordinates
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.Chart
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.BoundedDisplacement
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Straight ends on whole discs

Soft tubes that run straight into the cube near the cores at the ends of their arcs run straight
there on discs of radius `3 / 2` after a homeomorphism of the cube that is the identity outside
the interior and near the cores: the tubes are continued straight out of the cube, and a shift
along them is undone by the same shift along the vertical.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsSoftTubes.exists_end_push`
-/

open Set Filter Topology Metric Function Module
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k : ℕ}

/-- A family of disjoint embeddings of an open set of `ℝ × ℂ` carries a homeomorphism supported in
a compact part to a homeomorphism of space. -/
private theorem exists_homeomorph_carried_family {X : Type*} [Finite X]
    {F : X → ℝ × ℂ → Space} {W S : Set (ℝ × ℂ)} (hW : IsOpen W)
    (hF : ∀ x, ContinuousOn (F x) W)
    (hinj : ∀ x y, ∀ p ∈ W, ∀ q ∈ W, F x p = F y q → x = y ∧ p = q) (hS : IsCompact S)
    (hSW : S ⊆ W) (Λ : ℝ × ℂ ≃ₜ ℝ × ℂ) (hΛ : ∀ p ∉ S, Λ p = p) :
    ∃ H : Space ≃ₜ Space, (∀ x, ∀ p ∈ W, H (F x p) = F x (Λ p)) ∧
      ∀ y, (∀ x, ∀ p ∈ S, F x p ≠ y) → H y = y := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨Homeomorph.refl _, fun x => isEmptyElim x, fun y _ => rfl⟩
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  set C : X × ℝ × ℂ → Space := fun p => F p.1 p.2
  have hC : ContinuousOn C (univ ×ˢ W) := continuousOn_prod_of_discrete_left.2 fun x => by
    simpa [C] using hF x
  have hCi : InjOn C (univ ×ˢ W) := fun p hp q hq e => by
    obtain ⟨h1, h2⟩ := hinj _ _ _ hp.2 _ hq.2 e
    exact Prod.ext h1 h2
  have hopen : ∀ U ⊆ (univ : Set X) ×ˢ W, IsOpen U → IsOpen (C '' U) := fun U hUW hU => by
    have e : C '' U = ⋃ x, F x '' {p | (x, p) ∈ U} := by
      ext y
      simp only [mem_image, mem_iUnion, C, mem_ofPred_eq, Prod.exists]
    rw [e]
    refine isOpen_iUnion fun x => Brouwer.isOpen_image_of_injOn_of_finrank_eq
      (by simp [Complex.finrank_real_complex]) (hU.preimage (Continuous.prodMk_right x))
      ((hF x).mono fun p hp => (hUW hp).2) fun p hp q hq e => ?_
    exact (hinj x x p (hUW hp).2 q (hUW hq).2 e).2
  have hinv : ContinuousOn (invFunOn C (univ ×ˢ W)) (C '' (univ ×ˢ W)) := by
    refine (continuousOn_open_iff (hopen _ subset_rfl (isOpen_univ.prod hW))).2 fun U hU => ?_
    convert hopen _ inter_subset_left ((isOpen_univ.prod hW).inter hU) using 1
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩
      exact ⟨p, ⟨hp, by rwa [mem_preimage, hCi.leftInvOn_invFunOn hp] at hy⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem C hp.1, by rw [mem_preimage, hCi.leftInvOn_invFunOn hp.1]; exact hp.2⟩
  obtain ⟨H, hH, hfix⟩ := exists_homeomorph_carried_chart hC hCi
    (hopen _ subset_rfl (isOpen_univ.prod hW)) hinv (isCompact_univ.prod hS)
    (prod_mono subset_rfl hSW) ((Homeomorph.refl X).prodCongr Λ) fun p hp => by
      refine Prod.ext rfl (hΛ p.2 fun h => hp ⟨trivial, h⟩)
  exact ⟨H, fun x p hp => hH (x, p) ⟨trivial, hp⟩,
    fun y hy => hfix y fun ⟨p, hp, e⟩ => hy p.1 p.2 hp.2 e⟩

/-- A shift of small heights: `τ` is `1` just below the disc. -/
private theorem exists_shift {d : ℝ} (hd : 0 < d) :
    ∃ Λ : ℝ × ℂ ≃ₜ ℝ × ℂ,
      (∀ p ∉ Icc (-(d / 2)) (d / 2) ×ˢ closedBall (0 : ℂ) (7 / 4), Λ p = p) ∧
      (∀ p, (Λ p).2 = p.2 ∧ p.1 ≤ (Λ p).1) ∧
      ∀ u w, u ∈ Icc (-(d / 8)) 0 → ‖w‖ ≤ 3 / 2 → Λ (u, w) = (u + d / 8, w) := by
  set τ : ℝ → ℝ := fun u => max 0 (min 1 (min ((u + d / 2) * (8 / (3 * d))) ((d / 2 - u) * (2 / d))))
  set a : ℂ → ℝ := fun w => d / 8 * max 0 (min 1 (4 * (7 / 4 - ‖w‖)))
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have ha : ∀ w, a w ∈ Icc 0 (d / 8) := fun w =>
    ⟨mul_nonneg (by linarith) (le_max_left _ _), mul_le_of_le_one_right (by linarith)
      (max_le zero_le_one (min_le_left _ _))⟩
  have hlip : ∀ u v, u ≤ v → τ u - τ v ≤ 8 / (3 * d) * (v - u) := fun u v huv => by
    have h1 : (d / 2 - u) * (2 / d) ≤ (d / 2 - v) * (2 / d) + 8 / (3 * d) * (v - u) := by
      have : 2 / d * (v - u) ≤ 8 / (3 * d) * (v - u) := by
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 huv)
        rw [div_le_div_iff₀ hd (by positivity)]
        linarith
      linarith
    have h2 : (u + d / 2) * (8 / (3 * d)) ≤ (v + d / 2) * (8 / (3 * d)) + 8 / (3 * d) * (v - u) := by
      have : 0 ≤ 8 / (3 * d) * (v - u) := mul_nonneg (by positivity) (sub_nonneg.2 huv)
      linarith
    have hnn : 0 ≤ 8 / (3 * d) * (v - u) := mul_nonneg (by positivity) (sub_nonneg.2 huv)
    simp only [τ]
    rw [sub_le_iff_le_add']
    refine max_le (add_nonneg (le_max_left _ _) hnn) ?_
    refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
    rw [min_add, min_add]
    exact le_min ((min_le_left _ _).trans (by linarith))
      (le_min ((min_le_right _ _).trans ((min_le_left _ _).trans h2))
        ((min_le_right _ _).trans ((min_le_right _ _).trans h1)))
  have hG : Continuous fun p : ℝ × ℂ => (p.1 + a p.2 * τ p.1, p.2) := by fun_prop
  obtain ⟨Λ, hΛ⟩ := Canon.exists_homeomorph_of_bounded_displacement hG (C := d / 8)
    (fun p q e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext ?_ e2
      rw [e2] at e1
      have hmono : StrictMono fun u => u + a q.2 * τ u := fun u v huv => by
        have h := hlip u v huv.le
        have h' : a q.2 * (τ u - τ v) ≤ d / 8 * (8 / (3 * d) * (v - u)) :=
          (mul_le_mul_of_nonneg_left h (ha q.2).1).trans
            (mul_le_mul_of_nonneg_right (ha q.2).2 (mul_nonneg (by positivity) (by linarith)))
        rw [show d / 8 * (8 / (3 * d) * (v - u)) = (v - u) / 3 by field_simp] at h'
        simp only
        linarith
      exact hmono.injective e1)
    fun p => by
      rw [Prod.norm_def]
      refine max_le ?_ (by simp; linarith)
      simp only [Prod.fst_sub, add_sub_cancel_left, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (ha p.2).1, abs_of_nonneg (hτ p.1).1]
      exact (mul_le_of_le_one_right (ha p.2).1 (hτ p.1).2).trans (ha p.2).2
  refine ⟨Λ, fun p hp => ?_, fun p => ?_, fun u w hu hw => ?_⟩ <;> rw [hΛ]
  · refine Prod.ext ?_ rfl
    simp only [add_eq_left, mul_eq_zero]
    by_contra hne
    push Not at hne
    refine hp ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hlt
      refine hne.2 (max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans ?_)))
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    · by_contra hlt
      refine hne.2 (max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans ?_)))
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    · rw [mem_closedBall_zero_iff]
      by_contra hlt
      refine hne.1 ?_
      simp only [a]
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
  · exact ⟨rfl, le_add_of_nonneg_right (mul_nonneg (ha _).1 (hτ _).1)⟩
  · have h1 : τ u = 1 := by
      refine le_antisymm (hτ u).2 (le_max_of_le_right (le_min le_rfl (le_min ?_ ?_))) <;>
        rw [mul_div, one_le_div (by positivity)] <;> linarith [hu.1, hu.2]
    have h2 : a w = d / 8 := by
      simp only [a]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    simp [h1, h2]

/-- The straight tube at an end, of speed `c`. -/
def straightEnd (c : ℝ) (x : ArcIndex g f × Bool) (p : ℝ × ℂ) : Space :=
  endChart x.1 x.2 (c * p.1, p.2)

theorem straightEnd_eq (c : ℝ) (x : ArcIndex g f × Bool) (p : ℝ × ℂ) :
    straightEnd c x p = flatEnd x.1 x.2 p.2 + (c * p.1) • inward x.1 :=
  endChart_apply _ _ _

theorem continuous_straightEnd (c : ℝ) (x : ArcIndex g f × Bool) :
    Continuous (straightEnd c x) :=
  (endChart x.1 x.2).continuous.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)

/-- The height of a point of a straight end. -/
private theorem straightEnd_height (c : ℝ) (x : ArcIndex g f × Bool) (p : ℝ × ℂ) :
    straightEnd c x p 2 = faceHeight (ArcIndex.isTop x.1) * (1 - c * p.1) := by
  rw [straightEnd_eq]
  simp [flatEnd, inward]
  ring

/-- The horizontal coordinates of a point of a straight end lie strictly inside the face. -/
private theorem abs_straightEnd_lt (c : ℝ) (x : ArcIndex g f × Bool) {p : ℝ × ℂ}
    (hp : ‖p.2‖ ≤ 2) : |straightEnd c x p 0| < 1 ∧ |straightEnd c x p 1| < 1 := by
  rw [straightEnd_eq]
  have hcube : ∀ w : ℂ, ‖w‖ ≤ 3 → |flatEnd x.1 x.2 w 0| ≤ 1 := fun w hw => by
    rw [flatEnd_eq _ _ hw]
    exact ((mem_modelSurface_zero.1 (endPoint x.1 x.2 w).2).1).1
  have hI : ∀ s : ℝ, |s| = 1 → ‖p.2 + s * Complex.I‖ ≤ 3 := fun s hs =>
    (norm_add_le _ _).trans (by simp [hs]; linarith)
  have h1 := hcube _ (hI 1 abs_one)
  have h2 := hcube _ (hI (-1) (by simp))
  have hre := abs_le.1 ((Complex.abs_re_le_norm p.2).trans hp)
  have hfw : 0 < ArcIndex.footWidth x.1 := ArcIndex.footWidth_pos _
  constructor
  · rw [abs_le] at h1 h2
    rw [abs_lt]
    by_cases hb : ArcIndex.rightEnd x.1 x.2 <;> simp [flatEnd, inward, hb] at h1 h2 ⊢ <;>
      constructor <;> nlinarith
  · rw [abs_lt]
    simp [flatEnd, inward]
    constructor <;> linarith

/-- The straight ends are above the faces exactly for positive parameters. -/
private theorem straightEnd_mem_openCube_iff {c : ℝ} (hc : 0 < c) (x : ArcIndex g f × Bool)
    {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 2) (hlt : c * p.1 < 1) :
    straightEnd c x p ∈ openCube ↔ 0 < p.1 := by
  obtain ⟨h0, h1⟩ := abs_straightEnd_lt c x hp
  have e : |straightEnd c x p 2| = 1 - c * p.1 := by
    rw [straightEnd_height, abs_mul, abs_of_pos (sub_pos.2 hlt)]
    cases ArcIndex.isTop x.1 <;> simp [faceHeight]
  constructor
  · intro h
    have := h.2.2
    rw [e] at this
    nlinarith
  · exact fun h => ⟨h0, h1, by rw [e]; nlinarith⟩

namespace IsSoftTubes

variable {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
  {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}

/-- The end discs of different ends are disjoint. -/
theorem flatEnd_inj (h : IsSoftTubes S B K J) {x y : ArcIndex g f × Bool} {v w : ℂ}
    (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2) (e : flatEnd x.1 x.2 v = flatEnd y.1 y.2 w) :
    x = y ∧ v = w := by
  have hk : ∀ (x : ArcIndex g f × Bool) (v : ℂ), ‖v‖ ≤ 2 →
      K x.1 (if x.2 then 1 else 0, v) = flatEnd x.1 x.2 v := by
    rintro ⟨a, b⟩ v hv
    rw [flatEnd_eq _ _ (hv.trans (by norm_num))]
    cases b
    · exact (h.arc_ends a v hv).1
    · exact (h.arc_ends a v hv).2
  rw [← hk x v hv, ← hk y w hw] at e
  have := h.arc_injOn (x₁ := (x.1, _, v)) (x₂ := (y.1, _, w))
    ⟨by cases x.2 <;> simp, hv⟩ ⟨by cases y.2 <;> simp, hw⟩ e
  simp only [Prod.mk.injEq] at this
  refine ⟨Prod.ext this.1 ?_, this.2.2⟩
  revert this
  rintro ⟨-, h2, -⟩
  cases hx : x.2 <;> cases hy : y.2 <;> simp [hx, hy] at h2 ⊢

/-- The straight ends are disjoint. -/
private theorem straightEnd_inj (h : IsSoftTubes S B K J) {c : ℝ} (hc : 0 < c)
    {x y : ArcIndex g f × Bool} {p q : ℝ × ℂ} (hp : ‖p.2‖ ≤ 2) (hq : ‖q.2‖ ≤ 2)
    (hp1 : c * p.1 < 1) (hq1 : c * q.1 < 1) (e : straightEnd c x p = straightEnd c y q) :
    x = y ∧ p = q := by
  have e2 := congrArg (fun z : Space => z 2) e
  simp only [straightEnd_height] at e2
  have hface : faceHeight (ArcIndex.isTop x.1) = faceHeight (ArcIndex.isTop y.1) := by
    cases hx : ArcIndex.isTop x.1 <;> cases hy : ArcIndex.isTop y.1 <;>
      simp [hx, hy, faceHeight] at e2 ⊢ <;> linarith
  have hne : faceHeight (ArcIndex.isTop x.1) ≠ 0 := by
    cases ArcIndex.isTop x.1 <;> simp [faceHeight]
  rw [← hface] at e2
  have ht : p.1 = q.1 := mul_left_cancel₀ hc.ne' (by linarith [mul_left_cancel₀ hne e2])
  have hin : inward x.1 = inward y.1 := by simp only [inward, hface]
  rw [straightEnd_eq, straightEnd_eq, ← hin, ← ht] at e
  obtain ⟨h1, h2⟩ := h.flatEnd_inj hp hq (add_right_cancel e)
  exact ⟨h1, Prod.ext ht h2⟩

/-- A point of a tube read at an end is inside the cube when its parameter is positive. -/
private theorem endParam_interior (h : IsSoftTubes S B K J) (x : ArcIndex g f × Bool) {p : ℝ × ℂ}
    (h0 : 0 < p.1) (h1 : p.1 < 1) (hp : ‖p.2‖ ≤ 2) :
    K x.1 (endParam x.2 p) ∈ openCube := by
  obtain ⟨t, w⟩ := p
  refine h.arc_interior _ _ ?_ _ hp
  cases x.2
  · exact ⟨h0, h1⟩
  · exact ⟨show (0 : ℝ) < 1 - t by simpa using h1, show 1 - t < 1 by simpa using h0⟩

/-- **Soft tubes straight near the cores at the ends become straight on discs of radius `3 / 2`**,
their germs along the cores unchanged. -/
theorem exists_end_push (h : IsSoftTubes S B K J) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hst : IsStraightNear K c δ δ) :
    ∃ (K' : ArcIndex g f → ℝ × ℂ → Space) (J' : Fin k → ℝ × ℂ → Space) (η : ℝ),
      IsSoftTubes S B K' J' ∧ 0 < η ∧ η ≤ 1 / 4 ∧ c * η < 1 ∧
      (∀ a b t w, t ∈ Icc 0 η → ‖w‖ ≤ 3 / 2 →
        K' a (endParam b (t, w)) = straightEnd c (a, b) (t, w)) ∧
      (∀ a, ∀ t ∈ Icc (0 : ℝ) 1, K' a =ᶠ[𝓝 (t, 0)] K a) ∧
      ∀ j t, J' j =ᶠ[𝓝 (t, 0)] J j := by
  classical
  set δ₁ := min δ 2 with hδ₁def
  have hδ₁ : 0 < δ₁ := lt_min hδ two_pos
  have hst₁ : ∀ x t w, |t| < δ₁ → ‖w‖ < δ₁ →
      K x.1 (endParam x.2 (t, w)) = straightEnd c x (t, w) := by
    rintro ⟨a, b⟩ t w ht hw
    rw [straightEnd_eq]
    cases b
    · simpa [endParam] using (hst a w t (ht.trans_le (min_le_left _ _))
        (hw.trans_le (min_le_left _ _))).1
    · simpa [endParam, ← sub_eq_add_neg] using (hst a w (-t)
        (by rw [abs_neg]; exact ht.trans_le (min_le_left _ _))
        (hw.trans_le (min_le_left _ _))).2
  -- the cores away from the straight parts lie deep in the cube
  set N₀ : Set Space := ⋃ x : ArcIndex g f × Bool,
    straightEnd c x '' (Ioo (-min δ₁ (1 / c)) (min δ₁ (1 / c)) ×ˢ ball (0 : ℂ) δ₁) with hN₀
  have hopen : ∀ (x : ArcIndex g f × Bool) (U : Set (ℝ × ℂ)), IsOpen U →
      IsOpen (straightEnd c x '' U) := fun x U hU =>
    (((Homeomorph.mulLeft₀ c hc.ne').prodCongr (Homeomorph.refl ℂ)).trans
      (endChart x.1 x.2)).isOpenMap U hU
  set cores : Set Space := (⋃ a, K a '' (Icc 0 1 ×ˢ {(0 : ℂ)})) ∪
    ⋃ j, J j '' (Icc 0 1 ×ˢ {(0 : ℂ)}) with hcores
  have hcpt : IsCompact cores := by
    refine (isCompact_iUnion fun a => ?_).union (isCompact_iUnion fun j => ?_) <;>
      refine (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn ?_
    · exact (h.arc_continuous a).mono (prod_mono subset_rfl (by simp))
    · exact (h.circle_continuous j).mono (prod_mono (subset_univ _) (by simp))
  have hmin : 0 < min δ₁ (1 / c) := lt_min hδ₁ (by positivity)
  have hdeep : cores \ N₀ ⊆ openCube := by
    rintro z ⟨hz | hz, hzN⟩
    · obtain ⟨a, ⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := mem_iUnion.1 hz
      obtain rfl : w = 0 := hw
      rcases ht.1.eq_or_lt with h0 | h0
      · refine (hzN (mem_iUnion.2 ⟨(a, false), (0, 0), ⟨⟨neg_neg_of_pos hmin, hmin⟩,
          mem_ball_self hδ₁⟩, ?_⟩)).elim
        rw [← hst₁ (a, false) 0 0 (by simpa) (by simpa), show t = 0 from h0.symm]
        rfl
      rcases ht.2.eq_or_lt with h1 | h1
      · refine (hzN (mem_iUnion.2 ⟨(a, true), (0, 0), ⟨⟨neg_neg_of_pos hmin, hmin⟩,
          mem_ball_self hδ₁⟩, ?_⟩)).elim
        rw [← hst₁ (a, true) 0 0 (by simpa) (by simpa), show t = 1 from h1]
        simp [endParam]
      exact h.arc_interior a t ⟨h0, h1⟩ 0 (by simp)
    · obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hz
      obtain rfl : w = 0 := hw
      exact (h.circle_interior j t 0 (by simp)).1
  obtain ⟨μ, hμ, hdeepμ⟩ : ∃ μ > 0, ∀ z ∈ cores \ N₀, |z 2| ≤ 1 - μ := by
    have hK' : IsCompact (cores \ N₀) := hcpt.diff (isOpen_iUnion fun x =>
      hopen x _ (isOpen_Ioo.prod isOpen_ball))
    rcases (cores \ N₀).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨z, hz, hmax⟩ := hK'.exists_isMaxOn hne
      ((PiLp.continuous_apply 2 _ (2 : Fin 3)).abs.continuousOn)
    exact ⟨1 - |z 2|, sub_pos.2 (hdeep hz).2.2, fun z' hz' => by
      simpa using hmax hz'⟩
  set d : ℝ := min (min δ₁ (1 / 4)) (min (1 / (2 * c)) (μ / c)) with hddef
  have hd : 0 < d := lt_min (lt_min hδ₁ (by norm_num)) (lt_min (by positivity) (by positivity))
  have hdδ : d ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hd4 : d ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hcd : c * d ≤ 1 / 2 := by
    calc c * d ≤ c * (1 / (2 * c)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hc.le
      _ = 1 / 2 := by field_simp
  have hcμ : c * d ≤ μ := by
    calc c * d ≤ c * (μ / c) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hc.le
      _ = μ := by field_simp
  -- the tubes continued straight out of the cube
  set W : Set (ℝ × ℂ) := Ioo (-d) d ×ˢ ball (0 : ℂ) 2 with hWdef
  set Sc : Set (ℝ × ℂ) := Icc (-(d / 2)) (d / 2) ×ˢ closedBall (0 : ℂ) (7 / 4) with hScdef
  have hScW : Sc ⊆ W := prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (closedBall_subset_ball (by norm_num))
  let P : ArcIndex g f × Bool → ℝ × ℂ → Space := fun x p =>
    if 0 ≤ p.1 then K x.1 (endParam x.2 p) else straightEnd c x p
  have hcp : ∀ p ∈ W, c * p.1 < 1 := fun p hp => by
    have := mul_lt_mul_of_pos_left hp.1.2 hc
    linarith
  have hnorm : ∀ p ∈ W, ‖p.2‖ ≤ 2 := fun p hp => (mem_ball_zero_iff.1 hp.2).le
  have hP0 : ∀ x w, ‖w‖ ≤ 2 → K x.1 (endParam x.2 (0, w)) = straightEnd c x (0, w) := by
    rintro ⟨a, b⟩ w hw
    rw [straightEnd_eq, mul_zero, zero_smul, add_zero, flatEnd_eq _ _ (hw.trans (by norm_num))]
    cases b
    · simpa [endParam] using (h.arc_ends a w hw).1
    · simpa [endParam] using (h.arc_ends a w hw).2
  have hPneg : ∀ x, ∀ p ∈ W, p.1 ≤ 0 → P x p = straightEnd c x p := by
    intro x p hp hp0
    rcases hp0.eq_or_lt with e | e
    · obtain ⟨t, w⟩ := p
      simp only at e
      subst e
      simp [P, hP0 x w (hnorm _ hp)]
    · simp [P, not_le.2 e]
  have hPpos : ∀ x, ∀ p ∈ W, 0 < p.1 → P x p ∈ openCube := fun x p hp hp0 => by
    simp only [P, if_pos hp0.le]
    exact h.endParam_interior x hp0 (by linarith [hp.1.2]) (hnorm p hp)
  have hPout : ∀ x, ∀ p ∈ W, p.1 ≤ 0 → P x p ∉ openCube := fun x p hp hp0 => by
    rw [hPneg x p hp hp0, straightEnd_mem_openCube_iff hc x (hnorm p hp) (hcp p hp)]
    linarith
  have hPinj : ∀ x y, ∀ p ∈ W, ∀ q ∈ W, P x p = P y q → x = y ∧ p = q := by
    intro x y p hp q hq e
    rcases lt_or_ge 0 p.1 with hp0 | hp0 <;> rcases lt_or_ge 0 q.1 with hq0 | hq0
    · simp only [P, if_pos hp0.le, if_pos hq0.le] at e
      have := h.arc_injOn (x₁ := (x.1, endParam x.2 p)) (x₂ := (y.1, endParam y.2 q))
        ⟨endParam_mem_Icc p.2 ⟨hp0.le, by linarith [hp.1.2]⟩, hnorm p hp⟩
        ⟨endParam_mem_Icc q.2 ⟨hq0.le, by linarith [hq.1.2]⟩, hnorm q hq⟩ e
      obtain ⟨ha, he⟩ := Prod.mk.inj this
      obtain ⟨a, b⟩ := x
      obtain ⟨a', b'⟩ := y
      obtain rfl : a = a' := ha
      obtain rfl : b = b' := by
        have h1 := congrArg Prod.fst he
        cases b <;> cases b' <;> simp [endParam] at h1 ⊢ <;> linarith [hp.1.2, hq.1.2]
      exact ⟨rfl, by rw [← endParam_endParam b p, show endParam b p = endParam b q from he,
        endParam_endParam]⟩
    · exact absurd (e ▸ hPpos x p hp hp0) (hPout y q hq hq0)
    · exact absurd (e.symm ▸ hPpos y q hq hq0) (hPout x p hp hp0)
    · rw [hPneg x p hp hp0, hPneg y q hq hq0] at e
      exact h.straightEnd_inj hc (hnorm p hp) (hnorm q hq) (hcp p hp) (hcp q hq) e
  have hPc : ∀ x, ContinuousOn (P x) W := by
    intro x
    refine ContinuousOn.if (fun p hp => ?_) ?_ ((continuous_straightEnd c x).continuousOn)
    · have h0 : p.1 = 0 := (frontier_le_subset_eq continuous_const continuous_fst hp.2).symm
      obtain ⟨t, w⟩ := p
      obtain rfl : t = 0 := h0
      exact hP0 x w (hnorm _ hp.1)
    · refine (h.arc_continuous x.1).comp (contDiff_endParam x.2).continuous.continuousOn ?_
      intro p hp
      refine ⟨endParam_mem_Icc p.2 ⟨?_, by linarith [hp.1.1.2]⟩,
        mem_closedBall_zero_iff.2 (hnorm p hp.1)⟩
      exact (isClosed_le continuous_const continuous_fst).closure_subset hp.2
  obtain ⟨Λ, hΛ, hΛup, hΛin⟩ := exists_shift hd
  obtain ⟨HP, hHP, hHPfix⟩ := exists_homeomorph_carried_family (isOpen_Ioo.prod isOpen_ball) hPc
    hPinj (isCompact_Icc.prod (isCompact_closedBall _ _)) hScW Λ hΛ
  obtain ⟨HV, hHV, hHVfix⟩ := exists_homeomorph_carried_family (F := straightEnd (g := g) (f := f) c)
    (isOpen_Ioo.prod isOpen_ball) (fun x => (continuous_straightEnd c x).continuousOn)
    (fun x y p hp q hq e => h.straightEnd_inj hc (hnorm p hp) (hnorm q hq) (hcp p hp) (hcp q hq) e)
    (isCompact_Icc.prod (isCompact_closedBall _ _)) hScW Λ hΛ
  set G : Space ≃ₜ Space := HP.symm.trans HV with hGdef
  have hΛW : ∀ p ∈ W, Λ.symm p ∈ W := fun p hp => by
    by_cases hq : Λ.symm p ∈ Sc
    · exact hScW hq
    · have e := hΛ _ hq
      rw [Λ.apply_symm_apply] at e
      rwa [← e]
  have hGP : ∀ x, ∀ p ∈ W, G (P x p) = HV (P x (Λ.symm p)) := fun x p hp => by
    show HV (HP.symm (P x p)) = _
    congr 1
    rw [Homeomorph.symm_apply_eq, hHP x _ (hΛW p hp), Λ.apply_symm_apply]
  have hGlow : ∀ x, ∀ p ∈ W, (Λ.symm p).1 ≤ 0 → G (P x p) = straightEnd c x p := fun x p hp hp0 => by
    rw [hGP x p hp, hPneg x _ (hΛW p hp) hp0, hHV x _ (hΛW p hp), Λ.apply_symm_apply]
  have hdown : ∀ p, (Λ.symm p).1 ≤ p.1 := fun p => by
    simpa using (hΛup (Λ.symm p)).2
  have hG : ∀ y ∉ openCube, G y = y := by
    intro y hy
    by_cases he : ∃ x : ArcIndex g f × Bool, ∃ p ∈ Sc, straightEnd c x p = y
    · obtain ⟨x, p, hp, rfl⟩ := he
      have hp0 : p.1 ≤ 0 := not_lt.1 fun h0 => hy
        ((straightEnd_mem_openCube_iff hc x (hnorm p (hScW hp)) (hcp p (hScW hp))).2 h0)
      rw [← hPneg x p (hScW hp) hp0]
      rw [hGlow x p (hScW hp) ((hdown p).trans hp0)]
      exact (hPneg x p (hScW hp) hp0).symm
    · push Not at he
      show HV (HP.symm y) = y
      rw [show HP.symm y = y by
        rw [Homeomorph.symm_apply_eq, hHPfix y fun x p hp e => ?_]
        rcases lt_or_ge 0 p.1 with h0 | h0
        · exact hy (e ▸ hPpos x p (hScW hp) h0)
        · exact he x p hp ((hPneg x p (hScW hp) h0).symm.trans e), hHVfix y he]
  -- nothing moves near the cores
  set N₁ : Set Space := ⋃ x : ArcIndex g f × Bool,
    straightEnd c x '' (Ioo (-d) d ×ˢ ball (0 : ℂ) δ₁) with hN₁
  have hN₁fix : ∀ z ∈ N₁, G z = z := by
    intro z hz
    obtain ⟨x, ⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := mem_iUnion.1 hz
    have hw' : ‖w‖ < δ₁ := mem_ball_zero_iff.1 hw
    have hW' : ((t, w) : ℝ × ℂ) ∈ W :=
      ⟨ht, mem_ball_zero_iff.2 (hw'.trans_le (min_le_right _ _))⟩
    have hPS : ∀ p ∈ W, ‖p.2‖ < δ₁ → P x p = straightEnd c x p := fun p hp hpw => by
      rcases le_or_gt p.1 0 with h0 | h0
      · exact hPneg x p hp h0
      · simp only [P, if_pos h0.le]
        exact hst₁ x p.1 p.2 ((abs_lt.2 hp.1).trans_le hdδ) hpw
    have hsnd : (Λ.symm (t, w)).2 = w := by simpa using (hΛup (Λ.symm (t, w))).1.symm
    rw [← hPS _ hW' hw', hGP x _ hW', hPS _ (hΛW _ hW') (by rw [hsnd]; exact hw'),
      hHV x _ (hΛW _ hW'), Λ.apply_symm_apply]
    exact (hPS _ hW' hw').symm
  have hsub : ∀ q ∈ openCube, q ∈ standardCube := fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  have hcore : ∀ z ∈ cores, G =ᶠ[𝓝 z] id := by
    intro z hz
    by_cases hzN : z ∈ N₁
    · filter_upwards [(isOpen_iUnion fun x => hopen x _ (isOpen_Ioo.prod isOpen_ball)).mem_nhds hzN]
        with y hy
      exact hN₁fix y hy
    set CS : Set Space := (⋃ x, P x '' Sc) ∪ ⋃ x, straightEnd c x '' Sc with hCS
    have hSc : IsCompact Sc := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hclosed : IsClosed CS :=
      (isClosed_iUnion_of_finite fun x =>
        (hSc.image_of_continuousOn ((hPc x).mono hScW)).isClosed).union
      (isClosed_iUnion_of_finite fun x =>
        (hSc.image (continuous_straightEnd c x)).isClosed)
    have hzCS : z ∉ CS := by
      rintro (hm | hm) <;> obtain ⟨x, ⟨t, w⟩, hp, e⟩ := mem_iUnion.1 hm
      · -- on a continued tube
        apply hzN
        have hW' := hScW hp
        have ht : 0 ≤ t := by
          by_contra ht0
          have ht := not_le.1 ht0
          have hout := hPneg x (t, w) hW' ht.le
          rw [e] at hout
          have hzc : z ∈ standardCube := by
            rcases hz with hz | hz
            · obtain ⟨a, ⟨s, v⟩, ⟨hs, hv⟩, rfl⟩ := mem_iUnion.1 hz
              obtain rfl : v = 0 := hv
              rcases hs.1.eq_or_lt with h0 | h0
              · rw [show s = 0 from h0.symm, (h.arc_ends a 0 (by simp)).1]
                exact (mem_modelSurface_zero.1 (endPoint a false 0).2).1
              rcases hs.2.eq_or_lt with h1 | h1
              · rw [show s = 1 from h1, (h.arc_ends a 0 (by simp)).2]
                exact (mem_modelSurface_zero.1 (endPoint a true 0).2).1
              exact hsub _ (h.arc_interior a s ⟨h0, h1⟩ 0 (by simp))
            · obtain ⟨j, ⟨s, v⟩, ⟨-, hv⟩, rfl⟩ := mem_iUnion.1 hz
              obtain rfl : v = 0 := hv
              exact hsub _ (h.circle_interior j s 0 (by simp)).1
          have h2 := hzc.2.2
          rw [hout, straightEnd_height, abs_mul, abs_of_pos (sub_pos.2 (hcp _ hW'))] at h2
          have := mul_neg_of_pos_of_neg hc ht
          cases hT : ArcIndex.isTop x.1 <;> simp [hT, faceHeight] at h2 <;> linarith
        simp only [P, if_pos ht] at e
        have hd' : |t| < d := abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        rcases hz with hz | hz
        · obtain ⟨a, ⟨s, v⟩, ⟨hs, hv⟩, rfl⟩ := mem_iUnion.1 hz
          obtain rfl : v = 0 := hv
          have := h.arc_injOn (x₁ := (x.1, endParam x.2 (t, w))) (x₂ := (a, s, 0))
            ⟨endParam_mem_Icc w ⟨ht, by linarith [hp.1.2]⟩, hnorm (t, w) hW'⟩ ⟨hs, by simp⟩ e
          obtain rfl : w = 0 := congrArg (fun q : ArcIndex g f × ℝ × ℂ => q.2.2) this
          refine mem_iUnion.2 ⟨x, (t, 0), ⟨abs_lt.1 hd', mem_ball_self hδ₁⟩, ?_⟩
          rw [← e, hst₁ x t 0 (hd'.trans_le hdδ) (by simpa)]
        · obtain ⟨j, ⟨s, v⟩, ⟨-, hv⟩, rfl⟩ := mem_iUnion.1 hz
          obtain rfl : v = 0 := hv
          exact absurd e (h.disjoint x.1 j _ w s 0
            (endParam_mem_Icc w ⟨ht, by linarith [hp.1.2]⟩) (hnorm _ hW') (by simp))
      · -- on a straight end
        apply hzN
        by_cases hz0 : z ∈ N₀
        · obtain ⟨y, ⟨t', w'⟩, ⟨ht', hw'⟩, e'⟩ := mem_iUnion.1 hz0
          have hct : c * t' < 1 := by
            calc c * t' < c * (1 / c) :=
                  mul_lt_mul_of_pos_left (ht'.2.trans_le (min_le_right _ _)) hc
              _ = 1 := by field_simp
          obtain ⟨rfl, hpq⟩ := h.straightEnd_inj hc (hnorm _ (hScW hp))
            ((mem_ball_zero_iff.1 hw').le.trans (min_le_right _ _)) (hcp _ (hScW hp)) hct
            (e.trans e'.symm)
          refine mem_iUnion.2 ⟨x, (t, w), ⟨(hScW hp).1, ?_⟩, e⟩
          rw [show w = w' from congrArg Prod.snd hpq]
          exact hw'
        · have h2 := hdeepμ z ⟨hz, hz0⟩
          rw [← e, straightEnd_height, abs_mul,
            abs_of_pos (sub_pos.2 (hcp _ (hScW hp)))] at h2
          have := mul_lt_mul_of_pos_left (hScW hp).1.2 hc
          cases hT : ArcIndex.isTop x.1 <;> simp [hT, faceHeight] at h2 <;> linarith
    filter_upwards [hclosed.isOpen_compl.mem_nhds hzCS] with y hy
    show HV (HP.symm y) = y
    rw [show HP.symm y = y by
      rw [Homeomorph.symm_apply_eq,
        hHPfix y fun x p hp e => hy (Or.inl (mem_iUnion.2 ⟨x, p, hp, e⟩))],
      hHVfix y fun x p hp e => hy (Or.inr (mem_iUnion.2 ⟨x, p, hp, e⟩))]
  have hKc : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, (G ∘ K a) =ᶠ[𝓝 (t, 0)] K a := fun a t ht =>
    (((h.arc_core a t ht).1.self_of_nhds.continuousAt).eventually
      (hcore _ (Or.inl (mem_iUnion.2 ⟨a, (t, 0), ⟨ht, rfl⟩, rfl⟩))) :)
  have hJc : ∀ j t, (G ∘ J j) =ᶠ[𝓝 (t, 0)] J j := fun j t => by
    refine (((h.circle_core j t trivial).1.self_of_nhds.continuousAt).eventually (hcore _ ?_) :)
    refine Or.inr (mem_iUnion.2 ⟨j, (Int.fract t, 0),
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩, ?_⟩)
    have hper : Periodic (fun s => J j (s, 0)) 1 := fun s => (h.circle_interior j s 0 (by simp)).2
    have := hper.sub_int_mul_eq ⌊t⌋ (x := t)
    simp only [mul_one] at this
    exact this
  have hcong : ∀ {γ v : ℝ → Space} {s : Set ℝ} {F F' : ℝ × ℂ → Space},
      IsCoreAlong γ v s F → (∀ t ∈ s, F' =ᶠ[𝓝 (t, 0)] F) → IsCoreAlong γ v s F' := by
    intro γ v s F F' hF he t ht
    obtain ⟨h1, h2, h3⟩ := hF t ht
    refine ⟨?_, (he t ht).self_of_nhds.trans h2, by rw [(he t ht).fderiv_eq]; exact h3⟩
    filter_upwards [h1, (he t ht).eventuallyEq_nhds] with p hp hpe
    exact hp.congr_of_eventuallyEq hpe
  refine ⟨fun a => G ∘ K a, fun j => G ∘ J j, d / 8, ?_, by positivity, by linarith,
    by nlinarith, fun a b t w ht hw => ?_, hKc, hJc⟩
  · exact h.moved G hG h.width h.height (fun a => eqOn_refl _ _) (fun j => eqOn_refl _ _)
      (fun a => hcong (h.arc_core a) (hKc a))
      (fun j => hcong (h.circle_core j) fun t _ => hJc j t)
  · have hW' : ((t, w) : ℝ × ℂ) ∈ W :=
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_ball_zero_iff.2 (by linarith)⟩
    have e : P (a, b) (t, w) = K a (endParam b (t, w)) := if_pos ht.1
    show G (K a (endParam b (t, w))) = _
    rw [← e]
    refine hGlow (a, b) _ hW' ?_
    rw [show Λ.symm (t, w) = (t - d / 8, w) by
      rw [Homeomorph.symm_apply_eq, hΛin _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ hw,
        sub_add_cancel]]
    linarith [ht.2]

end IsSoftTubes

end FiniteTypeFoundations.RelativeKirby

end
