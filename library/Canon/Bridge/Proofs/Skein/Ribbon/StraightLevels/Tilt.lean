import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.TiltPoint
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.HeightMove

/-!
# Removing horizontal tangents at a level

Ordered paths over the heights with ends except at one level, whose framings turn the directions
anticlockwise, become a row of graphs with these ends by adding to the height small functions of the
first coordinate near the points of the level. The shear keeps how the framings turn.

## Main results

* `RibbonSkein.OtherBridge.exists_tilted`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation)
open Canon.Skein (RibbonPoint IsPositiveEmbedding coord columnBox evenCutoff contDiff_evenCutoff
  evenCutoff_of_le_abs evenCutoff_of_abs_le)
open Canon.Skein.RibbonExamples (Space)
open Canon.Skein.RibbonTangle (IsEnd)

universe u v w

/-- The unit vector upwards. -/
def upward : Space := EuclideanSpace.single (1 : Fin 3) 1

/-- The shear that adds to the height a function of the first coordinate. -/
def heightShear (v : ℝ → ℝ) (q : Space) : Space := q + v (q 0) • upward

/-- The derivative of such a shear. -/
theorem fderiv_heightShear {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (q z : Space) :
    fderiv ℝ (heightShear v) q z = z + (deriv v (q 0) * z 0) • upward := by
  have h : HasFDerivAt (heightShear v) (ContinuousLinearMap.id ℝ Space +
      ((deriv v (q 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Space →L[ℝ] ℝ)).smulRight
        upward) q :=
    (hasFDerivAt_id q).add (((hv.differentiable (by simp) (q 0)).hasDerivAt.comp_hasFDerivAt q
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt).smul_const upward)
  rw [h.fderiv]
  simp

/-- Paths that are apart at a level are apart near it. -/
theorem exists_separation {n : ℕ} {lo hi c : ℝ} (hc : c ∈ Ioo lo hi) {γ : Fin n → ℝ → Space}
    (hγ : ∀ k, ContinuousOn (γ k) (Icc lo hi)) (hin : ∀ k, |γ k c 0| < 1)
    (hmono : StrictMono fun k => γ k c 0) :
    ∃ δ₁ w₀ : ℝ, 0 < δ₁ ∧ 0 < w₀ ∧ (∀ k, |γ k c 0| + w₀ < 1) ∧
      Icc (c - δ₁) (c + δ₁) ⊆ Ioo lo hi ∧
      (∀ k, ∀ y ∈ Icc (c - δ₁) (c + δ₁), |γ k y 0 - γ k c 0| < w₀) ∧
      ∀ i j, i < j → γ i c 0 + 4 * w₀ < γ j c 0 := by
  set x₀ : Fin n → ℝ := fun k => γ k c 0
  have hlh : lo ≤ hi := (hc.1.trans hc.2).le
  have hcI : c ∈ Icc lo hi := Ioo_subset_Icc_self hc
  set γ' : Fin n → ℝ → Space := fun k => IccExtend hlh ((Icc lo hi).domRestrict (γ k))
  have hγ'c : ∀ k, Continuous (γ' k) := fun k =>
    continuous_IccExtend_iff.2 (continuousOn_iff_continuous_domRestrict.1 (hγ k))
  have hγ' : ∀ k, EqOn (γ' k) (γ k) (Icc lo hi) := fun k y hy' =>
    IccExtend_of_mem hlh _ hy'
  have hw : ∀ᶠ w₀ in 𝓝 (0 : ℝ), (∀ k, |x₀ k| + w₀ < 1) ∧
      ∀ i j, i < j → x₀ i + 4 * w₀ < x₀ j := by
    refine (eventually_all.2 fun k => ?_).and (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 fun hij => ?_)
    · exact (continuousAt_const.add continuousAt_id).eventually_lt continuousAt_const
        (by simpa using hin k)
    · exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_lt
        continuousAt_const (by simpa using hmono hij)
  obtain ⟨ρ, hρ, hρw⟩ := Metric.eventually_nhds_iff.1 hw
  have hev : ∀ᶠ y in 𝓝 c, y ∈ Ioo lo hi ∧ ∀ k, |γ' k y 0 - x₀ k| < ρ / 2 := by
    refine Filter.Eventually.and (isOpen_Ioo.mem_nhds hc)
      (eventually_all.2 fun k => ?_)
    have hcont : Continuous fun y => |γ' k y 0 - x₀ k| :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (hγ'c k)).sub
        continuous_const).abs
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    simp [hγ' k hcI, x₀, half_pos hρ]
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 hev
  have hd : dist (ρ / 2) 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hρ)]
    linarith
  have hball : ∀ y ∈ Icc (c - δ / 2) (c + δ / 2), dist y c < δ := fun y hy' => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy'.1, hy'.2]
  refine ⟨δ / 2, ρ / 2, half_pos hδ, half_pos hρ, (hρw hd).1,
    fun y hy' => (hδev (hball y hy')).1, fun k y hy' => ?_, (hρw hd).2⟩
  have := (hδev (hball y hy')).2 k
  rwa [hγ' k (Ioo_subset_Icc_self (hδev (hball y hy')).1)] at this

/-- Paths inside the box keep away from its faces in depth. -/
theorem exists_depth {n : ℕ} {lo hi : ℝ} {γ : Fin n → ℝ → Space}
    (hγ : ∀ k, ContinuousOn (γ k) (Icc lo hi)) (hin : ∀ k, ∀ y ∈ Icc lo hi, |γ k y 2| < 1) :
    ∃ Z, 0 ≤ Z ∧ Z < 1 ∧ ∀ k, ∀ y ∈ Icc lo hi, |γ k y 2| < Z := by
  have hc : ∀ k, IsCompact ((fun y => |γ k y 2|) '' Icc lo hi) := fun k =>
    isCompact_Icc.image_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn (hγ k)).abs
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m, 0 ≤ m ∧ m < 1 ∧
      ∀ x ∈ ⋃ k, (fun y => |γ k y 2|) '' Icc lo hi, x ≤ m := by
    rcases (⋃ k, (fun y => |γ k y 2|) '' Icc lo hi).eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, zero_lt_one, by simp [h]⟩
    obtain ⟨m, hm, hmax⟩ := (isCompact_iUnion hc).exists_isGreatest h
    obtain ⟨k, y, hy', rfl⟩ := mem_iUnion.1 hm
    exact ⟨_, abs_nonneg _, hin k y hy', fun x hx => hmax hx⟩
  exact ⟨(m + 1) / 2, by linarith, by linarith, fun k y hy' =>
    lt_of_le_of_lt (hm _ (mem_iUnion.2 ⟨k, y, hy', rfl⟩)) (by linarith)⟩

/-- A point moved by such a shear. -/
theorem movePoint_heightShear {κ : Type u} {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) {f : Space → Space}
    {d : RibbonPoint κ (𝓡 3) Space} (hd : d.direction.proj = d.framed.proj)
    (he : f =ᶠ[𝓝 d.framed.proj] heightShear W) :
    coord 1 (movePoint f d).direction =
        coord 1 d.direction + deriv W (d.framed.proj 0) * coord 0 d.direction ∧
      planeDet (movePoint f d) = planeDet d := by
  have hfd : ∀ z : Space, fderiv ℝ (heightShear W) d.framed.proj z 0 = 1 * z 0 + 0 * z 1 ∧
      fderiv ℝ (heightShear W) d.framed.proj z 1 =
        deriv W (d.framed.proj 0) * z 0 + 1 * z 1 := fun z => by
    rw [fderiv_heightShear hW]
    constructor <;> simp [upward, add_comm]
  rw [movePoint_congr he hd]
  refine ⟨?_, by rw [planeDet_movePoint hd hfd]; ring⟩
  show coord 1 (tangentMap (𝓡 3) (𝓡 3) (heightShear W) d.direction) = _
  rw [coord_tangentMap, hd]
  refine ((hfd _).2).trans ?_
  show deriv W _ * (show Space from d.direction.2) 0 + 1 * (show Space from d.direction.2) 1 =
    (show Space from d.direction.2) 1 + deriv W _ * (show Space from d.direction.2) 0
  ring

/-- Such a shear is an immersion. -/
theorem injective_fderiv_heightShear {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (q : Space) :
    Injective (fderiv ℝ (heightShear W) q) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  rw [fderiv_heightShear hW] at hz
  have hk : ∀ i, (z + (deriv W (q 0) * z 0) • upward) i = 0 := fun i => by rw [hz]; rfl
  have h0 : z 0 = 0 := by simpa [upward] using hk 0
  ext i
  fin_cases i
  · exact h0
  · simpa [upward, h0] using hk 1
  · simpa [upward] using hk 2

/-- Scaling a small change of a parameter keeps it increasing. -/
theorem strictMono_add_mul {a : ℝ → ℝ} (h : StrictMono fun y => y + a y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : StrictMono fun y => y + s * a y := fun p q hpq => by
  have h' := h hpq
  simp only at h' ⊢
  rcases hs.1.eq_or_lt with h0 | h0
  · subst h0; simpa using hpq
  · nlinarith [mul_lt_mul_of_pos_left h' h0, mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hpq).le]

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] in
/-- A move that keeps the coupons keeps a region free of them. -/
theorem disjoint_couponSet_of_isMovedIn {C D : Set Space}
    {T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (hD : Disjoint (couponSet φ T) D) (hmv : IsMovedIn φ C T T')
    (hpic : (spacePicture φ T').coupons ⊆ (spacePicture φ T).coupons) :
    Disjoint (couponSet φ T') D := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨c', p, hp, he⟩ := mem_iUnion.1 hz
  have hold : ∀ i, T.1.coupon i p = φ z → False := fun i hi' =>
    disjoint_left.1 hD (mem_iUnion.2 ⟨i, p, hp, hi'⟩) hz'
  by_cases hin' : ∀ p' : Icc (0 : ℝ × ℝ) 1, T'.1.coupon c' p' ∈ φ '' C
  · choose q _ hq using hin'
    obtain ⟨i, hi'⟩ := hpic (show ((q, T'.1.label c') : (Icc (0 : ℝ × ℝ) 1 → Space) × _) ∈
      (spacePicture φ T').coupons from ⟨c', Prod.ext (funext fun p' => (hq p').symm) rfl⟩)
    exact hold i ((congrFun (congrArg Prod.fst hi') ⟨p, hp⟩).trans ((hq ⟨p, hp⟩).trans he))
  · push Not at hin'
    obtain ⟨p', hp'⟩ := hin'
    obtain ⟨⟨i, hi'⟩, -⟩ := (congrArg Prod.snd hmv.2).subset ⟨⟨c', rfl⟩, p', hp'⟩
    exact hold i ((congrFun (congrArg Prod.fst hi') ⟨p, hp⟩).trans he)

/-- **Removing horizontal tangents at a level.** -/
theorem exists_tilted [T2Space M] (hφ : IsPositiveEmbedding o φ) {n : ℕ} {lo hi c : ℝ}
    (hc : c ∈ Ioo lo hi) {γ : Fin n → ℝ → Space} {e : Fin n → TangleEnd κ}
    (hγ : ∀ k, ContinuousOn (γ k) (Icc lo hi)) (hy : ∀ k, ∀ y ∈ Icc lo hi, γ k y 1 = y)
    (hmono : ∀ y ∈ Icc lo hi, StrictMono fun k => γ k y 0)
    (hin : ∀ k, ∀ y ∈ Icc lo hi, |γ k y 0| < 1 ∧ |γ k y 2| < 1)
    (hcover : strandSet φ T ∩ columnBox lo hi = ⋃ k, γ k '' Icc lo hi)
    (hcoupon : Disjoint (couponSet φ T) (columnBox lo hi))
    (hleft : ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj ∈ columnBox lo hi → 0 < planeDet d)
    (hend : ∀ d ∈ (spacePicture φ T).ribbons, ∀ k, ∀ y ∈ Icc lo hi, y ≠ c →
      d.framed.proj = γ k y → IsEnd d (e k)) :
    ∃ (lo' hi' : ℝ) (T' : ClosedEmbeddedRibbonGraph κ Coupon I M),
      lo < lo' ∧ lo' ≤ hi' ∧ hi' < hi ∧ IsMovedIn φ (columnBox lo' hi') T T' ∧
      (∀ d ∈ (spacePicture φ T').ribbons, d.framed.proj ∈ columnBox lo hi → 0 < planeDet d) ∧
      ∃ g : Fin n → ℝ → Space, IsGraphRow φ T' g e lo hi := by
  classical
  have hlh : lo ≤ hi := (hc.1.trans hc.2).le
  have hcI : c ∈ Icc lo hi := Ioo_subset_Icc_self hc
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : Space => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  -- paths on the whole line
  set γ' : Fin n → ℝ → Space := fun k => IccExtend hlh ((Icc lo hi).domRestrict (γ k))
  have hγ'c : ∀ k, Continuous (γ' k) := fun k =>
    continuous_IccExtend_iff.2 (continuousOn_iff_continuous_domRestrict.1 (hγ k))
  have hγ' : ∀ k, EqOn (γ' k) (γ k) (Icc lo hi) := fun k y hy' =>
    IccExtend_of_mem hlh _ hy'
  set x₀ : Fin n → ℝ := fun k => γ k c 0
  obtain ⟨δ₁, w₀, hδ₁, hw₀, hwin, hI₁, hsepx, hgap⟩ := exists_separation hc hγ
    (fun k => (hin k c hcI).1) (hmono c hcI)
  have hI₁' : Icc (c - δ₁) (c + δ₁) ⊆ Icc lo hi := hI₁.trans Ioo_subset_Icc_self
  have hfar : ∀ i j, i ≠ j → ∀ y ∈ Icc (c - δ₁) (c + δ₁), w₀ < |γ i y 0 - x₀ j| := by
    intro i j hij y hy'
    have h := abs_lt.1 (hsepx i y hy')
    rcases lt_or_gt_of_ne hij with h' | h' <;> have := hgap _ _ h'
    · rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  -- the functions at the points
  have hmemcol : ∀ k, ∀ y ∈ Icc lo hi, γ k y ∈ columnBox lo hi := fun k y hy' =>
    ⟨(hin k y hy').1.le, (hin k y hy').2.le, (hy k y hy').symm ▸ hy'⟩
  have hmemstr : ∀ k, ∀ y ∈ Icc lo hi, γ k y ∈ strandSet φ T := fun k y hy' =>
    (hcover.superset (mem_iUnion.2 ⟨k, y, hy', rfl⟩)).1
  have hnear : ∀ᶠ y in 𝓝 c, y ∈ Icc lo hi := Icc_mem_nhds hc.1 hc.2
  have huniq : ∀ k, ∀ᶠ z in 𝓝 (γ k c), z ∈ strandSet φ T → z = γ k (z 1) := fun k => by
    have h0 : γ k c 1 = c := hy k c hcI
    have hin1 : ∀ᶠ z in 𝓝 (γ k c), |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo (c - δ₁) (c + δ₁) ∧
        |z 0 - x₀ k| < w₀ := by
      refine ((hproj 0).continuous.abs.continuousAt.eventually_lt continuousAt_const
        (hin k c hcI).1).and
        (((hproj 2).continuous.abs.continuousAt.eventually_lt continuousAt_const
          (hin k c hcI).2).and ((((hproj 1).continuous.tendsto _).eventually
            (Ioo_mem_nhds (by rw [h0]; linarith) (by rw [h0]; linarith))).and ?_))
      exact ((hproj 0).continuous.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const (by simp [hw₀])
    filter_upwards [hin1] with z ⟨hz0, hz2, hz1, hzx⟩ hz
    obtain ⟨j, y, hy', rfl⟩ := mem_iUnion.1 (hcover.subset
      ⟨hz, hz0.le, hz2.le, hI₁' (Ioo_subset_Icc_self hz1)⟩)
    rw [hy j y hy'] at hz1 ⊢
    obtain rfl : j = k := by
      by_contra h
      linarith [hfar j k h y (Ioo_subset_Icc_self hz1)]
    rfl
  have hpt := fun k => exists_tilt_at hφ (T := T) (γ := γ k) (c := c) (x₀ := x₀ k) (e := e k) rfl
    (hnear.mono fun y hy' => ⟨hy k y hy', hmemstr k y hy'⟩) (huniq k)
    (fun h => disjoint_left.1 hcoupon h (hmemcol k c hcI))
    (hnear.mono fun y hy' d hd hde hne => hend d hd k y hy' hne hde)
    (fun d hd hde => hleft d hd (hde ▸ hmemcol k c hcI)) hδ₁ hw₀
  choose δ w hδ hδ₁' hw hw₀' v hv hvb hv0 hvmid hvmono hvend using hpt
  have hIk : ∀ k, Icc (c - δ k) (c + δ k) ⊆ Icc (c - δ₁) (c + δ₁) := fun k =>
    Icc_subset_Icc (by linarith [hδ₁' k]) (by linarith [hδ₁' k])
  let β : ∀ k, ContDiffBump c := fun k =>
    ⟨5 / 8 * δ k, 3 / 4 * δ k, by linarith [hδ k], by linarith [hδ k]⟩
  -- the new height along each path
  set a : Fin n → ℝ → ℝ := fun k y => β k y * v k (γ' k y 0)
  have ha_eq : ∀ k, ∀ y ∈ Icc (c - δ k) (c + δ k), a k y = v k (γ k y 0) := fun k y hy' => by
    simp only [a, hγ' k (hI₁' (hIk k hy'))]
    rcases le_or_gt |y - c| (δ k / 2) with h | h
    · rw [(β k).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]
        show |y - c| ≤ 5 / 8 * δ k
        linarith [hδ k]), one_mul]
    · rw [(hvmid k y hy' h).self_of_nhds, Pi.zero_apply, mul_zero]
  have ha0 : ∀ k y, 3 / 4 * δ k ≤ |y - c| → a k y = 0 := fun k y h => by
    simp only [a, (β k).zero_of_le_dist (x := y) (by rw [Real.dist_eq]; exact h), zero_mul]
  have habd : ∀ k y, |a k y| ≤ δ k / 4 := fun k y => by
    simp only [a, abs_mul, abs_of_nonneg (β k).nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (β k).le_one).trans (hvb k _)
  have hamov : ∀ k y, a k y ≠ 0 → y ∈ Icc (c - δ k) (c + δ k) := fun k y h => by
    have h' : |y - c| < 3 / 4 * δ k := not_le.1 fun h' => h (ha0 k y h')
    rw [abs_lt] at h'
    constructor <;> linarith [hδ k]
  set U : Fin n → ℝ → ℝ → ℝ := fun k s y => y + s * a k y
  have hU1 : ∀ k, StrictMono (U k 1) := fun k => by
    have hid : ∀ y, y ≤ c - δ k ∨ c + δ k ≤ y → U k 1 y = y := fun y h => by
      have : a k y = 0 := ha0 k y (by
        rcases h with h | h
        · exact le_trans (by linarith [hδ k]) (neg_le_abs _)
        · exact le_trans (by linarith [hδ k]) (le_abs_self _))
      simp [U, this]
    have h1 : StrictMonoOn (U k 1) (Iic (c - δ k)) := fun p hp q hq hpq => by
      rwa [hid p (.inl hp), hid q (.inl hq)]
    have h3 : StrictMonoOn (U k 1) (Ici (c + δ k)) := fun p hp q hq hpq => by
      rwa [hid p (.inr hp), hid q (.inr hq)]
    have h2 : StrictMonoOn (U k 1) (Icc (c - δ k) (c + δ k)) := fun p hp q hq hpq => by
      simp only [U, one_mul, ha_eq k p hp, ha_eq k q hq]
      exact hvmono k hp hq hpq
    have hle : c - δ k ≤ c + δ k := by linarith [hδ k]
    have h12 := StrictMonoOn.union h1 h2 isGreatest_Iic (isLeast_Icc hle)
    rw [Iic_union_Icc_eq_Iic hle] at h12
    exact h12.Iic_union_Ici h3
  have hUs : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, StrictMono (U k s) := fun k s hs =>
    strictMono_add_mul (by simpa [U] using hU1 k) hs
  have hUlo : ∀ k s, U k s lo = lo ∧ U k s hi = hi := fun k s => by
    have h : ∀ y, y ∉ Ioo lo hi → U k s y = y := fun y hy' => by
      have : a k y = 0 := by
        by_contra h
        exact hy' (hI₁ (hIk k (hamov k y h)))
      simp [U, this]
    exact ⟨h lo fun h => lt_irrefl _ h.1, h hi fun h => lt_irrefl _ h.2⟩
  have hUmem : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc lo hi, U k s y ∈ Icc lo hi := fun k s hs y hy' =>
    ⟨(hUlo k s).1 ▸ (hUs k s hs).monotone hy'.1, (hUlo k s).2 ▸ (hUs k s hs).monotone hy'.2⟩
  -- different paths at one new height keep their order
  have hsep : ∀ i j, i < j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc lo hi, ∀ y' ∈ Icc lo hi,
      U i s y = U j s y' → γ i y 0 < γ j y' 0 := by
    intro i j hij s hs y hy' y' hy'' he
    by_cases h : a i y = 0 ∧ a j y' = 0
    · obtain rfl : y = y' := by simpa [U, h.1, h.2] using he
      exact hmono y hy' hij
    have hin' : ∀ k l p p', a k p ≠ 0 → U k s p = U l s p' → p' ∈ Icc (c - δ₁) (c + δ₁) := by
      intro k l p p' hk he'
      rcases eq_or_ne (a l p') 0 with hl | hl
      · simp only [U, hl, mul_zero, add_zero] at he'
        have h1 : |p - c| < 3 / 4 * δ k := not_le.1 fun h' => hk (ha0 k p h')
        have h2 : |s * a k p| ≤ δ k / 4 := by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (habd k p)
        rw [abs_lt] at h1
        rw [abs_le] at h2
        constructor <;> linarith [hδ₁' k, hδ k]
      · exact hIk l (hamov l p' hl)
    have hboth : y ∈ Icc (c - δ₁) (c + δ₁) ∧ y' ∈ Icc (c - δ₁) (c + δ₁) := by
      rcases not_and_or.1 h with h' | h'
      · exact ⟨hIk i (hamov i y h'), hin' i j y y' h' he⟩
      · exact ⟨hin' j i y' y h' he.symm, hIk j (hamov j y' h')⟩
    linarith [(abs_lt.1 (hsepx i y hboth.1)).2, (abs_lt.1 (hsepx j y' hboth.2)).1, hgap i j hij]
  -- the cut-off in depth
  obtain ⟨Z', hZ'0, hZ'1, hZ⟩ := exists_depth hγ fun k y hy' => (hin k y hy').2
  set ρ : ℝ → ℝ := evenCutoff Z' 1
  -- the family
  set S : Space → ℝ := fun q => ρ (q 2) * ∑ k, β k (q 1) * v k (q 0)
  have hS : ContDiff ℝ ∞ S := ((contDiff_evenCutoff Z' 1).comp (hproj 2)).mul
    (ContDiff.sum fun k _ => (((β k).contDiff).comp (hproj 1)).mul ((hv k).comp (hproj 0)))
  set f : ℝ → Space → Space := fun s q => q + (s * S q) • upward
  have hf : ContDiff ℝ ∞ fun p : ℝ × Space => f p.1 p.2 :=
    contDiff_snd.add ((contDiff_fst.mul (hS.comp contDiff_snd)).smul contDiff_const)
  have hf0 : ∀ s q (i : Fin 3), i ≠ 1 → f s q i = q i := fun s q i hi' => by
    simp [f, upward, hi']
  have hS0 : ∀ q, q ∉ columnBox (c - δ₁) (c + δ₁) → S q = 0 := fun q hq => by
    by_cases h2 : |q 2| ≤ 1
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
      by_contra hne
      obtain ⟨hb, hb'⟩ := mul_ne_zero_iff.1 hne
      have h1 : |q 1 - c| < 3 / 4 * δ k := not_le.1 fun h =>
        hb ((β k).zero_of_le_dist (by rw [Real.dist_eq]; exact h))
      have h0 : |q 0 - x₀ k| ≤ w k := not_lt.1 fun h => hb' (hv0 k _ h).self_of_nhds
      rw [abs_lt] at h1
      refine hq ⟨?_, h2, by constructor <;> linarith [hδ₁' k, hδ k]⟩
      have := abs_sub_abs_le_abs_sub (q 0) (x₀ k)
      linarith [hw₀' k, hwin k]
    · exact mul_eq_zero_of_left (evenCutoff_of_le_abs hZ'0 hZ'1 (not_le.1 h2).le) _
  have hfC : ∀ s q, q ∉ columnBox (c - δ₁) (c + δ₁) → f s q = q := fun s q hq => by
    simp [f, hS0 q hq]
  -- near a path it is a shear
  have hloc : ∀ j, ∀ y ∈ Icc lo hi, ∃ W : ℝ → ℝ, ContDiff ℝ ∞ W ∧ W (γ j y 0) = a j y ∧
      (∀ s, f s =ᶠ[𝓝 (γ j y)] heightShear fun x => s * W x) ∧
      ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = γ j y → d.colour = (e j).1 ∧
        0 < (bif (e j).2 then (1 : ℝ) else -1) *
          (coord 1 d.direction + deriv W (γ j y 0) * coord 0 d.direction) := by
    intro j y hy'
    set q := γ j y
    have hq1 : q 1 = y := hy j y hy'
    have hρ1 : ∀ᶠ p in 𝓝 q, ρ (p 2) = 1 := by
      have h : |q 2| < Z' := hZ j y hy'
      filter_upwards [(hproj 2).continuous.abs.continuousAt.eventually_lt continuousAt_const h]
        with p hp
      exact evenCutoff_of_abs_le hZ'0 hZ'1 hp.le
    have hother : ∀ k, k ≠ j → ∀ᶠ p in 𝓝 q, β k (p 1) * v k (p 0) = 0 := fun k hk => by
      by_cases hky : |y - c| ≤ δ₁
      · have hy₁ : y ∈ Icc (c - δ₁) (c + δ₁) := by
          rw [abs_le] at hky
          constructor <;> linarith
        have := hv0 k _ ((hw₀' k).trans_lt (hfar j k (Ne.symm hk) y hy₁))
        filter_upwards [((hproj 0).continuous.tendsto q).eventually this] with p hp
        simp [hp]
      · have h : 3 / 4 * δ k < |q 1 - c| := by rw [hq1]; linarith [hδ₁' k, hδ k]
        filter_upwards [continuousAt_const.eventually_lt
          (((hproj 1).continuous.sub continuous_const).abs.continuousAt) h] with p hp
        rw [(β k).zero_of_le_dist (by rw [Real.dist_eq]; exact hp.le), zero_mul]
    by_cases hA : |y - c| ≤ δ j / 2
    · have hyI : y ∈ Icc (c - δ j) (c + δ j) := by
        rw [abs_le] at hA
        constructor <;> linarith [hδ j]
      refine ⟨v j, hv j, (ha_eq j y hyI).symm, fun s => ?_, fun d hd hde => hvend j y hyI d hd hde⟩
      have hβ : ∀ᶠ p in 𝓝 q, β j (p 1) = 1 := by
        have h : |q 1 - c| < 5 / 8 * δ j := by rw [hq1]; linarith [hδ j]
        filter_upwards [(((hproj 1).continuous.sub continuous_const).abs.continuousAt).eventually_lt
          continuousAt_const h] with p hp
        exact (β j).one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hp.le)
      filter_upwards [hρ1, hβ, eventually_all.2 fun k => eventually_imp_distrib_left.2 (hother k)]
        with p hp hp' hp''
      have : ∑ k, β k (p 1) * v k (p 0) = v j (p 0) := by
        rw [Finset.sum_eq_single j (fun k _ hk => hp'' k hk) (by simp), hp', one_mul]
      simp [f, S, heightShear, hp, this]
    · have ha' : a j y = 0 := by
        by_contra h
        have hyI := hamov j y h
        exact h ((ha_eq j y hyI).trans (hvmid j y hyI (not_le.1 hA)).self_of_nhds)
      refine ⟨0, contDiff_const, ha'.symm, fun s => ?_, fun d hd hde => ?_⟩
      · have hz : ∀ᶠ p in 𝓝 q, β j (p 1) * v j (p 0) = 0 := by
          by_cases hyI : y ∈ Icc (c - δ j) (c + δ j)
          · filter_upwards [((hproj 0).continuous.tendsto q).eventually
              (hvmid j y hyI (not_le.1 hA))] with p hp
            simp [hp]
          · have h : 3 / 4 * δ j < |q 1 - c| := by
              rw [hq1]
              by_contra h'
              have h'' := abs_le.1 (not_lt.1 h')
              exact hyI ⟨by linarith [hδ j], by linarith [hδ j]⟩
            filter_upwards [continuousAt_const.eventually_lt
              (((hproj 1).continuous.sub continuous_const).abs.continuousAt) h] with p hp
            rw [(β j).zero_of_le_dist (by rw [Real.dist_eq]; exact hp.le), zero_mul]
        filter_upwards [hz, eventually_all.2 fun k => eventually_imp_distrib_left.2 (hother k)]
          with p hp hp''
        have : ∑ k, β k (p 1) * v k (p 0) = 0 := Finset.sum_eq_zero fun k _ => by
          by_cases hk : k = j
          exacts [hk ▸ hp, hp'' k hk]
        simp [f, S, heightShear, this]
      · obtain ⟨h1, h2⟩ := isEnd_iff.1 (hend d hd j y hy'
          (fun h => hA (by simp [h, (half_pos (hδ j)).le])) hde)
        exact ⟨h1, by simpa using h2⟩
  have hfγ : ∀ s j, ∀ y ∈ Icc lo hi, f s (γ j y) 1 = U j s y := fun s j y hy' => by
    obtain ⟨W, -, hWa, hW, -⟩ := hloc j y hy'
    rw [(hW s).self_of_nhds]
    simp [heightShear, upward, U, hy j y hy', hWa]
  have hfbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ y ∈ Icc lo hi, f s (γ j y) ∈ columnBox lo hi :=
    fun s hs j y hy' => ⟨by rw [hf0 s _ 0 (by decide)]; exact (hin j y hy').1.le,
      by rw [hf0 s _ 2 (by decide)]; exact (hin j y hy').2.le, hfγ s j y hy' ▸ hUmem j s hs y hy'⟩
  have hsub : columnBox (c - δ₁) (c + δ₁) ⊆ columnBox lo hi :=
    Canon.Skein.columnBox_subset (hI₁' ⟨le_rfl, by linarith⟩).1 (hI₁' ⟨by linarith, le_rfl⟩).2
  have hcases : ∀ q ∈ strandSet φ T, q ∉ columnBox lo hi ∨ ∃ j, ∃ y ∈ Icc lo hi, q = γ j y :=
    fun q hq => by
      by_cases hb : q ∈ columnBox lo hi
      · obtain ⟨j, y, hy', he⟩ := mem_iUnion.1 (hcover.subset ⟨hq, hb⟩)
        exact .inr ⟨j, y, hy', he.symm⟩
      · exact .inl hb
  have hout : ∀ s q, q ∉ columnBox lo hi → f s q = q := fun s q hq => hfC s q fun h => hq (hsub h)
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) (strandSet φ T) := by
    intro s hs q hq q' hq' he
    rcases hcases q hq with hb | ⟨i, y, hy', rfl⟩ <;>
      rcases hcases q' hq' with hb' | ⟨j, y', hy'', rfl⟩
    · rwa [hout s q hb, hout s q' hb'] at he
    · rw [hout s q hb] at he
      exact absurd (he ▸ hfbox s hs j y' hy'') hb
    · rw [hout s q' hb'] at he
      exact absurd (he ▸ hfbox s hs i y hy') hb'
    · have h1 : U i s y = U j s y' := by rw [← hfγ s i y hy', ← hfγ s j y' hy'', he]
      have h0 : γ i y 0 = γ j y' 0 := by
        rw [← hf0 s (γ i y) 0 (by decide), ← hf0 s (γ j y') 0 (by decide), he]
      rcases lt_trichotomy i j with h | h | h
      · exact absurd h0 (hsep i j h s hs y hy' y' hy'' h1).ne
      · subst h
        rw [(hUs i s hs).injective h1]
      · exact absurd h0 (hsep j i h s hs y' hy'' y hy' h1.symm).ne'
  have himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ strandSet φ T, Injective (fderiv ℝ (f s) q) := by
    intro s _ q hq
    rcases hcases q hq with hb | ⟨j, y, hy', rfl⟩
    · have : f s =ᶠ[𝓝 q] id := by
        filter_upwards [(Canon.Skein.isCompact_columnBox lo hi).isClosed.isOpen_compl.mem_nhds hb]
          with p hp using hout s p hp
      rw [this.fderiv_eq, fderiv_id]
      exact fun _ _ h => h
    · obtain ⟨W, hW0, -, hW, -⟩ := hloc j y hy'
      rw [(hW s).fderiv_eq]
      exact injective_fderiv_heightShear (contDiff_const.mul hW0) _
  let m : SpaceMove φ T :=
    { strandFamily := f
      couponFamily := fun _ q => q
      supp := columnBox (c - δ₁) (c + δ₁)
      isCompact_supp := Canon.Skein.isCompact_columnBox _ _
      smooth_strandFamily := hf
      smooth_couponFamily := contDiff_snd
      strandFamily_zero := fun q => by simp [f]
      couponFamily_zero := fun _ => rfl
      strandFamily_of_notMem := hfC
      couponFamily_of_notMem := fun _ _ _ => rfl
      immersed_strand := himm
      immersed_coupon := fun _ _ q _ => by
        rw [show (fun q : Space => q) = id from rfl, fderiv_id]
        exact fun _ _ h => h
      injOn_strand := hinj
      injOn_coupon := fun _ _ _ _ _ _ h => h
      eq_of_eq := fun s hs q hq q' hq' h => by
        rcases hcases q hq with hb | ⟨j, y, hy', rfl⟩
        · rwa [hout s q hb] at h
        · exact absurd (h ▸ hfbox s hs j y hy') (disjoint_left.1 hcoupon hq')
      agree := fun s _ q c' p hpq => by
        have hb : q ∉ columnBox lo hi := disjoint_left.1 hcoupon
          (mem_iUnion.2 ⟨c', _, (T.1.label c').portPoint_mem p, hpq.symm⟩)
        have he : f s =ᶠ[𝓝 q] id := by
          filter_upwards [(Canon.Skein.isCompact_columnBox lo hi).isClosed.isOpen_compl.mem_nhds hb]
            with p hp using hout s p hp
        refine ⟨he.self_of_nhds, fun w _ => ⟨1, one_pos, ?_⟩⟩
        rw [he.fderiv_eq, one_smul]
        rfl }
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨T', hmv, hpic, -⟩ := m.exists_isMovedIn hφ (C := columnBox (c - δ₁) (c + δ₁)) subset_rfl
    (fun q hq hC => by
      obtain ⟨j, y, hy', rfl⟩ := (hcases q hq).resolve_left (not_not.2 (hsub hC))
      show f 1 (γ j y) ∈ _
      refine ⟨(hfbox 1 h01 j y hy').1, (hfbox 1 h01 j y hy').2.1, ?_⟩
      rw [hfγ 1 j y hy']
      rcases eq_or_ne (a j y) 0 with h | h
      · simpa [U, h, hy j y hy'] using hC.2.2
      · have h1 : |y - c| < 3 / 4 * δ j := not_le.1 fun h' => h (ha0 j y h')
        have h2 := abs_le.1 (habd j y)
        rw [abs_lt] at h1
        simp only [U, one_mul]
        constructor <;> linarith [hδ₁' j, hδ j])
    (fun c' ⟨p, hp, q, hq, he⟩ => absurd (hsub hq)
      (disjoint_left.1 hcoupon (mem_iUnion.2 ⟨c', p, hp, he.symm⟩)))
  -- the new paths
  have hiso : ∀ k, ∃ h : ℝ ≃o ℝ, ⇑h = U k 1 := fun k => by
    refine exists_orderIso_eq ?_ (hU1 k) (a := c - δ₁) (b := c + δ₁) (fun t ht => ?_) fun t ht => ?_
    · exact continuous_id.add (continuous_const.mul ((β k).continuous.mul
        ((hv k).continuous.comp ((hproj 0).continuous.comp (hγ'c k)))))
    all_goals
      have : a k t = 0 := ha0 k t (by
        rcases abs_cases (t - c) with h | h <;> linarith [hδ₁' k, hδ k, hδ₁])
      simp [U, this]
  choose h hh using hiso
  have hinv : ∀ k, ∀ y ∈ Icc lo hi, (h k).symm y ∈ Icc lo hi ∧ U k 1 ((h k).symm y) = y :=
    fun k y hy' => by
      have e : U k 1 ((h k).symm y) = y := hh k ▸ (h k).apply_symm_apply y
      refine ⟨⟨?_, ?_⟩, e⟩ <;> rw [← (hU1 k).le_iff_le, e]
      exacts [(hUlo k 1).1.trans_le hy'.1, hy'.2.trans_eq (hUlo k 1).2.symm]
  set η : Fin n → ℝ → Space := fun k y => f 1 (γ' k ((h k).symm y))
  have hη : ∀ k, ∀ y ∈ Icc lo hi, η k y = f 1 (γ k ((h k).symm y)) := fun k y hy' => by
    simp only [η, hγ' k (hinv k y hy').1]
  have hrib : ∀ d ∈ (spacePicture φ T').ribbons, d.framed.proj ∈ columnBox lo hi →
      ∃ d₀ ∈ (spacePicture φ T).ribbons, ∃ j, ∃ y ∈ Icc lo hi, d₀.framed.proj = γ j y ∧
        d = movePoint (f 1) d₀ := by
    rw [hpic]
    rintro _ ⟨d₀, hd₀, rfl⟩ hm
    rcases hcases _ ((ribbonSet_spacePicture hφ).subset ⟨d₀, hd₀, rfl⟩) with hb | ⟨j, y, hy', he⟩
    · change f 1 d₀.framed.proj ∈ columnBox lo hi at hm
      rw [hout 1 _ hb] at hm
      exact absurd hm hb
    · exact ⟨d₀, hd₀, j, y, hy', he, rfl⟩
  refine ⟨c - δ₁, c + δ₁, T', ?_, by linarith, ?_, hmv, fun d hd hm => ?_, ?_⟩
  · exact (hI₁ ⟨le_rfl, by linarith⟩).1
  · exact (hI₁ ⟨by linarith, le_rfl⟩).2
  · obtain ⟨d₀, hd₀, j, y, hy', he, rfl⟩ := hrib d hd hm
    obtain ⟨W, hW, -, hWe, -⟩ := hloc j y hy'
    rw [(movePoint_heightShear hW (direction_proj_of_mem_ribbons hφ.1.injective hd₀)
      (he ▸ (by simpa using hWe 1))).2]
    exact hleft d₀ hd₀ (he ▸ hmemcol j y hy')
  have hmono' : ∀ y ∈ Icc lo hi, StrictMono fun k => η k y 0 := fun y hy' i j hij => by
    show η i y 0 < η j y 0
    rw [hη i y hy', hη j y hy', hf0 1 _ 0 (by decide), hf0 1 _ 0 (by decide)]
    exact hsep i j hij 1 h01 _ (hinv i y hy').1 _ (hinv j y hy').1
      ((hinv i y hy').2.trans (hinv j y hy').2.symm)
  obtain ⟨g, hg, -⟩ := exists_graphRow_of_paths hφ (T := T') (γ := η) (e := e)
    (hc.1.trans hc.2)
    (fun k => ((hf.comp (contDiff_const.prodMk contDiff_id)).continuous.comp
      ((hγ'c k).comp (h k).symm.continuous)).continuousOn)
    (fun k y hy' => by rw [hη k y hy', hfγ 1 k _ (hinv k y hy').1, (hinv k y hy').2])
    hmono'
    (fun k y hy' => by
      rw [hη k y hy', hf0 1 _ 0 (by decide), hf0 1 _ 2 (by decide)]
      exact hin k _ (hinv k y hy').1)
    (by
      ext z
      constructor
      · rintro ⟨hz, hzc⟩
        obtain ⟨d, hd, rfl⟩ := (ribbonSet_spacePicture hφ).superset hz
        obtain ⟨d₀, -, j, y, hy', he, rfl⟩ := hrib d hd hzc
        refine mem_iUnion.2 ⟨j, U j 1 y, hUmem j 1 h01 y hy', ?_⟩
        show η j _ = f 1 d₀.framed.proj
        rw [he, hη j _ (hUmem j 1 h01 y hy'), ← hh j, (h j).symm_apply_apply]
      · intro hz
        obtain ⟨k, y, hy', rfl⟩ := mem_iUnion.1 hz
        have hy₁ := (hinv k y hy').1
        rw [hη k y hy']
        refine ⟨?_, hfbox 1 h01 k _ hy₁⟩
        obtain ⟨d₀, hd₀, he⟩ := (ribbonSet_spacePicture hφ).superset (hmemstr k _ hy₁)
        rw [← ribbonSet_spacePicture hφ, hpic]
        exact ⟨movePoint (f 1) d₀, mem_image_of_mem _ hd₀, congrArg (f 1) he⟩)
    (disjoint_couponSet_of_isMovedIn hcoupon hmv
      (by rw [hpic]; rintro _ ⟨c₀, hc₀, rfl⟩; exact hc₀))
    (fun d hd k y hy' he => by
      have hk := (hinv k y hy').1
      obtain ⟨d₀, hd₀, j, y₀, hy₀, he₀, rfl⟩ := hrib d hd (by
        rw [he, hη k y hy']; exact hfbox 1 h01 k _ hk)
      have hpe : γ k ((h k).symm y) = γ j y₀ := hinj 1 h01 (hmemstr k _ hk) (hmemstr j _ hy₀)
        ((hη k y hy').symm.trans (he.symm.trans (congrArg (f 1) he₀)))
      have hyy : (h k).symm y = y₀ := by rw [← hy k _ hk, hpe, hy j _ hy₀]
      subst hyy
      obtain rfl : j = k := (hmono _ hy₀).injective (congrArg (fun z : Space => z 0) hpe.symm)
      obtain ⟨W, hW, -, hWe, hWend⟩ := hloc j _ hy₀
      obtain ⟨h1, h2⟩ := hWend d₀ hd₀ he₀
      refine isEnd_iff.2 ⟨h1, ?_⟩
      rw [(movePoint_heightShear hW (direction_proj_of_mem_ribbons hφ.1.injective hd₀)
        (he₀ ▸ (by simpa using hWe 1))).1, show d₀.framed.proj 0 = γ j _ 0 from
        congrArg (fun z : Space => z 0) he₀]
      exact h2)
  exact ⟨g, hg⟩

end RibbonSkein.OtherBridge
