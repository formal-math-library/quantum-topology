/-
Topological curves on a surface crossing in given charts are smooth for some smooth structure.
-/
import Canon.Bridge.Proofs.Kuperberg.CurveStrips
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Smoothing curves that cross in charts

Finitely many simple closed curves in a compact surface, no tameness assumed, which meet in
finitely many points, in each of which two of them are the axes of a chart, are smooth curves
crossing transversely for some smooth structure of the surface; near each crossing the given chart
is smooth.

Route: strips about the curves are straightened to rectangles of the charts at the crossings and
made thin, so that their changes of coordinates are affine; this smooth family is then extended
over the surface.

## Main results

* `exists_thin`: thin strips meet only in the rectangles at the crossings;
* `exists_smoothing`: the smooth structure and the smooth curves.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- Curves crossing at marked points in charts: at the crossing `k` the curve `a k` at time `s k`
is the real axis, run to the right, and the curve `b k` at time `t k` is the imaginary axis, run
upwards if and only if `η k` is positive. -/
structure AxisCrossings (X : Type*) [TopologicalSpace X] (ι κ : Type*) where
  /-- The curves. -/
  curve : ι → ℝ → X
  continuous_curve : ∀ i, Continuous (curve i)
  periodic_curve : ∀ i, Periodic (curve i) 1
  curve_injective_mod : ∀ i x y, curve i x = curve i y → ∃ n : ℤ, y = x + n
  /-- The curve along the real axis. -/
  fst : κ → ι
  /-- The curve along the imaginary axis. -/
  snd : κ → ι
  /-- The time of the first curve. -/
  fstTime : κ → ℝ
  /-- The time of the second curve. -/
  sndTime : κ → ℝ
  /-- The direction of the second curve. -/
  sign : κ → ℝ
  sign_eq : ∀ k, sign k = 1 ∨ sign k = -1
  fst_ne_snd : ∀ k, fst k ≠ snd k
  /-- The charts. -/
  chart : κ → OpenPartialHomeomorph X ℂ
  mem_source : ∀ k, curve (fst k) (fstTime k) ∈ (chart k).source
  map_point : ∀ k, chart k (curve (fst k) (fstTime k)) = 0
  eq_point : ∀ k, curve (snd k) (sndTime k) = curve (fst k) (fstTime k)
  im_eq_zero_iff : ∀ k, ∀ z ∈ (chart k).source,
    (chart k z).im = 0 ↔ z ∈ range (curve (fst k))
  re_eq_zero_iff : ∀ k, ∀ z ∈ (chart k).source,
    (chart k z).re = 0 ↔ z ∈ range (curve (snd k))
  eventually_re_pos : ∀ k, ∀ᶠ u in 𝓝[>] (0 : ℝ),
    0 < (chart k (curve (fst k) (fstTime k + u))).re
  eventually_im_pos : ∀ k, ∀ᶠ u in 𝓝[>] (0 : ℝ),
    0 < sign k * (chart k (curve (snd k) (sndTime k + u))).im
  point_injective : Injective fun k => curve (fst k) (fstTime k)
  exists_crossing : ∀ i j, i ≠ j → ∀ x y, curve i x = curve j y →
    ∃ k, curve (fst k) (fstTime k) = curve i x ∧
      (fst k = i ∧ snd k = j ∨ fst k = j ∧ snd k = i)

namespace AxisCrossings

/-- The scaling of the two coordinates of the plane. -/
def planeScale (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ⟨p * z.re, q * z.im⟩
      invFun := fun z => ⟨p⁻¹ * z.re, q⁻¹ * z.im⟩
      map_add' := fun a b => Complex.ext (mul_add _ _ _) (mul_add _ _ _)
      map_smul' := fun c a => by apply Complex.ext <;> simp [mul_left_comm]
      left_inv := fun z => Complex.ext (by simp [hp]) (by simp [hq])
      right_inv := fun z => Complex.ext (by simp [hp]) (by simp [hq]) }

/-- The values of the scaling. -/
theorem planeScale_apply (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (z : ℂ) :
    planeScale p q hp hq z = ⟨p * z.re, q * z.im⟩ := rfl

/-- The scaling of the two coordinates of the plane, exchanged. -/
def planeSwap (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ⟨p * z.im, q * z.re⟩
      invFun := fun z => ⟨q⁻¹ * z.im, p⁻¹ * z.re⟩
      map_add' := fun a b => Complex.ext (mul_add _ _ _) (mul_add _ _ _)
      map_smul' := fun c a => by apply Complex.ext <;> simp [mul_left_comm]
      left_inv := fun z => Complex.ext (by simp [hq]) (by simp [hp])
      right_inv := fun z => Complex.ext (by simp [hp]) (by simp [hq]) }

/-- The values of the exchanged scaling. -/
theorem planeSwap_apply (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (z : ℂ) :
    planeSwap p q hp hq z = ⟨p * z.im, q * z.re⟩ := rfl


variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} (D : AxisCrossings X ι κ)

/-- Strips about the curves, keeping their images and crossing times, that are rectangles of the
charts near the crossings. -/
def IsStraight (Θ : ι → CurveStrip X) (ρ σ τ : κ → ℝ) : Prop :=
  (∀ i, range (Θ i).core = range (D.curve i)) ∧
  (∀ k, (Θ (D.fst k)).core (D.fstTime k) = D.curve (D.fst k) (D.fstTime k)) ∧
  (∀ k, (Θ (D.snd k)).core (D.sndTime k) = D.curve (D.fst k) (D.fstTime k)) ∧
  ∀ k, 0 < ρ k ∧ (σ k = 1 ∨ σ k = -1) ∧ (τ k = 1 ∨ τ k = -1) ∧
    ∀ u v : ℝ, |u| < ρ k → |v| < ρ k →
      (⟨u, σ k * v⟩ : ℂ) ∈ (D.chart k).target ∧
      (⟨-(D.sign k * τ k * v), D.sign k * u⟩ : ℂ) ∈ (D.chart k).target ∧
      (Θ (D.fst k)).toFun (D.fstTime k + u, v) = (D.chart k).symm ⟨u, σ k * v⟩ ∧
      (Θ (D.snd k)).toFun (D.sndTime k + u, v) =
        (D.chart k).symm ⟨-(D.sign k * τ k * v), D.sign k * u⟩

variable [T2Space X] [Finite ι] [Finite κ]

omit [Finite ι] in
/-- Straight strips exist. -/
theorem exists_isStraight (hX : HasPlaneCharts X) :
    ∃ (Θ : ι → CurveStrip X) (ρ σ τ : κ → ℝ), D.IsStraight Θ ρ σ τ := by
  classical
  choose ε hε Θ₀ hc hcore hper hinj using fun i => exists_curveStrip hX (D.continuous_curve i)
    (D.periodic_curve i) (D.curve_injective_mod i)
  let Θ₁ : ι → CurveStrip X := fun i => ⟨Θ₀ i, ε i, hε i, hc i, hper i, hinj i⟩
  have hΘ₁ : ∀ i, (Θ₁ i).core = D.curve i := fun i => funext (hcore i)
  set P : κ → X := fun k => D.curve (D.fst k) (D.fstTime k) with hPdef
  obtain ⟨U, hU, hUd⟩ := (finite_range P).t2_separation
  have hP : ∀ k, (D.chart k).symm 0 = P k := fun k => by
    rw [← D.map_point k, (D.chart k).left_inv (D.mem_source k)]
  have hR : ∀ k, ∃ R, 0 < R ∧ closedBall 0 R ⊆ (D.chart k).target ∧
      (D.chart k).symm '' closedBall 0 R ⊆ U (P k) := fun k => by
    have hV : (D.chart k).target ∩ (D.chart k).symm ⁻¹' U (P k) ∈ 𝓝 (0 : ℂ) :=
      ((D.chart k).isOpen_inter_preimage_symm (hU _).2).mem_nhds
        ⟨D.map_point k ▸ (D.chart k).map_source (D.mem_source k), by
          rw [mem_preimage, hP]; exact (hU _).1⟩
    obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hV
    exact ⟨R, hR, fun z hz => (hsub hz).1, image_subset_iff.2 fun z hz => (hsub hz).2⟩
  choose R hR hRt hRU using hR
  have hne : ∀ k, -((D.sign k : ℂ) * Complex.I) ≠ 0 := fun k => by
    rcases D.sign_eq k with e | e <;> simp [e]
  let rot : κ → OpenPartialHomeomorph X ℂ := fun k =>
    (D.chart k).trans (Homeomorph.mulLeft₀ _ (hne k)).toOpenPartialHomeomorph
  have hrot : ∀ k z, rot k z = -((D.sign k : ℂ) * Complex.I) * D.chart k z := fun k z => rfl
  have hrots : ∀ k, (rot k).source = (D.chart k).source := fun k => by simp [rot]
  have hinv : ∀ k (w : ℂ), (rot k).symm w =
      (D.chart k).symm (((D.sign k : ℂ) * Complex.I) * w) := fun k w => by
    show (D.chart k).symm ((Homeomorph.mulLeft₀ _ (hne k)).symm w) = _
    congr 1
    rw [Homeomorph.symm_apply_eq, Homeomorph.coe_mulLeft₀]
    rcases D.sign_eq k with e | e <;> simp [e, ← mul_assoc, ← mul_neg]
  have hrott : ∀ k (w : ℂ), w ∈ (rot k).target ↔
      ((D.sign k : ℂ) * Complex.I) * w ∈ (D.chart k).target := fun k w => by
    have : (Homeomorph.mulLeft₀ _ (hne k)).symm w = ((D.sign k : ℂ) * Complex.I) * w := by
      rw [Homeomorph.symm_apply_eq, Homeomorph.coe_mulLeft₀]
      rcases D.sign_eq k with e | e <;> simp [e, ← mul_assoc, ← mul_neg]
    show w ∈ (univ : Set ℂ) ∧ (Homeomorph.mulLeft₀ _ (hne k)).symm w ∈ (D.chart k).target ↔ _
    rw [this]
    simp
  have hre : ∀ k z, (rot k z).re = D.sign k * (D.chart k z).im ∧
      (rot k z).im = -(D.sign k * (D.chart k z).re) := fun k z => by
    constructor <;> simp [hrot]
  have hnz : ∀ k, D.sign k ≠ 0 := fun k => by rcases D.sign_eq k with e | e <;> simp [e]
  -- the marks of one curve
  have hm : ∀ i (k : {k // D.fst k = i ∨ D.snd k = i}), ∃ m : AxisMark (Θ₁ i).core,
      (D.fst k = i → m.time = D.fstTime k ∧ m.chart = D.chart k) ∧
      (D.snd k = i → m.time = D.sndTime k ∧ m.chart = rot k) := fun i ⟨k, hk⟩ => by
    rcases hk with hk | hk
    · refine ⟨⟨D.fstTime k, D.chart k, ?_, ?_, ?_, ?_⟩, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd (hk.trans h.symm) (D.fst_ne_snd k)⟩ <;> subst hk <;> rw [hΘ₁]
      exacts [D.mem_source k, D.map_point k, D.im_eq_zero_iff k, D.eventually_re_pos k]
    · refine ⟨⟨D.sndTime k, rot k, ?_, ?_, fun z hz => ?_, ?_⟩,
        fun h => absurd (h.trans hk.symm) (D.fst_ne_snd k), fun _ => ⟨rfl, rfl⟩⟩
      · subst hk; rw [hΘ₁, hrots, D.eq_point]; exact D.mem_source k
      · subst hk; rw [hΘ₁, hrot, D.eq_point, D.map_point, mul_zero]
      · subst hk
        rw [hΘ₁, (hre k z).2, neg_eq_zero, mul_eq_zero]
        simp only [hnz k, false_or]
        exact D.re_eq_zero_iff k z (hrots k ▸ hz)
      · subst hk; rw [hΘ₁]
        simpa only [(hre k _).1] using D.eventually_im_pos k
  choose m hmf hms using hm
  have hball : ∀ k (w : ℂ), ‖((D.sign k : ℂ) * Complex.I) * w‖ = ‖w‖ := fun k w => by
    rcases D.sign_eq k with e | e <;> simp [e]
  have hsub : ∀ i (k : {k // D.fst k = i ∨ D.snd k = i}),
      closedBall 0 (R k) ⊆ (m i k).chart.target ∧
      (m i k).chart.symm '' closedBall 0 (R k) ⊆ U (P k) := fun i k => by
    rcases k.2 with hk | hk
    · rw [(hmf i k hk).2]
      exact ⟨hRt _, hRU _⟩
    · rw [(hms i k hk).2]
      have hmem : ∀ w ∈ closedBall (0 : ℂ) (R k.1),
          ((D.sign k : ℂ) * Complex.I) * w ∈ closedBall (0 : ℂ) (R k.1) := fun w hw => by
        rw [mem_closedBall_zero_iff, hball]
        exact mem_closedBall_zero_iff.1 hw
      exact ⟨fun w hw => (hrott _ w).2 (hRt _ (hmem w hw)),
        image_subset_iff.2 fun w hw => by
          rw [mem_preimage, hinv]
          exact hRU _ (mem_image_of_mem _ (hmem w hw))⟩
  have hst : ∀ i, ∃ Θ : CurveStrip X, range Θ.core = range (Θ₁ i).core ∧
      (∀ k, Θ.core (m i k).time = (Θ₁ i).core (m i k).time) ∧
      ∀ k, ∃ ρ σ : ℝ, 0 < ρ ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ u v : ℝ, |u| < ρ → |v| < ρ → (⟨u, σ * v⟩ : ℂ) ∈ (m i k).chart.target ∧
          Θ.toFun ((m i k).time + u, v) = (m i k).chart.symm ⟨u, σ * v⟩ := fun i =>
    (Θ₁ i).exists_straight (m i) (R := fun k => R k) (fun k => hR k) (fun k => (hsub i k).1)
      fun k l hkl => (hUd (mem_range_self _) (mem_range_self _) fun h =>
        hkl (Subtype.ext (D.point_injective h))).mono (hsub i k).2 (hsub i l).2
  choose Θ hrange htime hloc using hst
  choose ρa σ hρa hσ hla using fun k => hloc (D.fst k) ⟨k, .inl rfl⟩
  choose ρb τ hρb hτ hlb using fun k => hloc (D.snd k) ⟨k, .inr rfl⟩
  refine ⟨Θ, fun k => min (ρa k) (ρb k), σ, τ, fun i => by rw [hrange, hΘ₁], fun k => ?_,
    fun k => ?_, fun k => ⟨lt_min (hρa k) (hρb k), hσ k, hτ k, fun u v hu hv => ?_⟩⟩
  · have := htime (D.fst k) ⟨k, .inl rfl⟩
    rwa [(hmf _ _ rfl).1, hΘ₁] at this
  · have := htime (D.snd k) ⟨k, .inr rfl⟩
    rwa [(hms _ _ rfl).1, hΘ₁, D.eq_point] at this
  · obtain ⟨h1, h2⟩ := hla k u v (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))
    obtain ⟨h3, h4⟩ := hlb k u v (hu.trans_le (min_le_right _ _)) (hv.trans_le (min_le_right _ _))
    rw [(hmf _ _ rfl).2] at h1 h2
    rw [(hmf _ _ rfl).1] at h2
    rw [(hms _ _ rfl).2] at h3 h4
    rw [(hms _ _ rfl).1] at h4
    rw [hrott] at h3
    rw [hinv] at h4
    have e : ((D.sign k : ℂ) * Complex.I) * ⟨u, τ k * v⟩ =
        ⟨-(D.sign k * τ k * v), D.sign k * u⟩ := by
      apply Complex.ext <;> simp [mul_assoc]
    rw [e] at h3 h4
    exact ⟨h1, h3, h2, h4⟩

/-- Thin straight strips meet only in the rectangles at the crossings. -/
theorem exists_thin {Θ : ι → CurveStrip X} {ρ σ τ : κ → ℝ} (h : D.IsStraight Θ ρ σ τ) :
    ∃ μ, 0 < μ ∧ μ ≤ 1 ∧ (∀ k, μ ≤ ρ k) ∧ ∀ i j, i ≠ j → ∀ p q : ℝ × ℝ, |p.2| < μ → |q.2| < μ →
      (Θ i).toFun p = (Θ j).toFun q → ∃ (k : κ) (n m : ℤ),
        (D.fst k = i ∧ D.snd k = j ∧ |p.1 - (D.fstTime k + n)| < ρ k ∧
          |q.1 - (D.sndTime k + m)| < ρ k) ∨
        (D.fst k = j ∧ D.snd k = i ∧ |q.1 - (D.fstTime k + n)| < ρ k ∧
          |p.1 - (D.sndTime k + m)| < ρ k) := by
  classical
  obtain ⟨hrange, hat, hbt, hloc⟩ := h
  let InBox : ι → ι → (ℝ × ℝ) × ℝ × ℝ → Prop := fun i j z => ∃ (k : κ) (n m : ℤ),
    (D.fst k = i ∧ D.snd k = j ∧ |z.1.1 - (D.fstTime k + n)| < ρ k ∧
      |z.2.1 - (D.sndTime k + m)| < ρ k) ∨
    (D.fst k = j ∧ D.snd k = i ∧ |z.2.1 - (D.fstTime k + n)| < ρ k ∧
      |z.1.1 - (D.sndTime k + m)| < ρ k)
  have hopen : ∀ i j, IsOpen {z | InBox i j z} := fun i j => by
    simp only [InBox, ofPred_exists, ofPred_or, ofPred_and]
    refine isOpen_iUnion fun k => isOpen_iUnion fun n => isOpen_iUnion fun m =>
      (isOpen_const.inter (isOpen_const.inter ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)))).union
      (isOpen_const.inter (isOpen_const.inter ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const))))
  have hpair : ∀ q : {q : ι × ι // q.1 ≠ q.2}, ∃ μ, 0 < μ ∧ ∀ p p' : ℝ × ℝ,
      p.1 ∈ Icc (0 : ℝ) 1 → p'.1 ∈ Icc (0 : ℝ) 1 → |p.2| < μ → |p'.2| < μ →
      (Θ q.1.1).toFun p = (Θ q.1.2).toFun p' → InBox q.1.1 q.1.2 (p, p') := by
    rintro ⟨⟨i, j⟩, hij⟩
    set S : Set ((ℝ × ℝ) × ℝ × ℝ) :=
      (Icc 0 1 ×ˢ Icc (-1) 1) ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1) ∩
        {z | (Θ i).toFun z.1 = (Θ j).toFun z.2} ∩ {z | InBox i j z}ᶜ
    have hS : IsCompact S := (((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)).inter_right (isClosed_eq
        ((Θ i).continuous_toFun.comp continuous_fst)
        ((Θ j).continuous_toFun.comp continuous_snd))).inter_right (hopen i j).isClosed_compl
    have hpos : ∀ z ∈ S, 0 < max |z.1.2| |z.2.2| := fun z hz => by
      refine lt_of_le_of_ne (le_max_of_le_left (abs_nonneg _)) fun h0 => hz.2 ?_
      have h1 : z.1.2 = 0 := abs_nonpos_iff.1 (h0 ▸ le_max_left _ _)
      have h2 : z.2.2 = 0 := abs_nonpos_iff.1 (h0 ▸ le_max_right _ _)
      have he : (Θ i).core z.1.1 = (Θ j).core z.2.1 := by
        show (Θ i).toFun (z.1.1, 0) = (Θ j).toFun (z.2.1, 0)
        calc (Θ i).toFun (z.1.1, 0) = (Θ i).toFun z.1 := by rw [← h1]
          _ = (Θ j).toFun z.2 := hz.1.2
          _ = (Θ j).toFun (z.2.1, 0) := by rw [← h2]
      obtain ⟨x, hx⟩ := hrange i ▸ mem_range_self (f := (Θ i).core) z.1.1
      obtain ⟨y, hy⟩ := hrange j ▸ mem_range_self (f := (Θ j).core) z.2.1
      obtain ⟨k, hk, hk'⟩ := D.exists_crossing i j hij x y (by rw [hx, hy, he])
      rw [hx] at hk
      rcases hk' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> subst ha hb
      · obtain ⟨n, hn⟩ := (Θ _).core_injective_mod _ _ ((hat k).trans hk)
        obtain ⟨m, hm⟩ := (Θ _).core_injective_mod _ _ ((hbt k).trans (hk.trans he))
        exact ⟨k, n, m, .inl ⟨rfl, rfl, by simp [hn, (hloc k).1], by simp [hm, (hloc k).1]⟩⟩
      · obtain ⟨m, hm⟩ := (Θ _).core_injective_mod _ _ ((hbt k).trans hk)
        obtain ⟨n, hn⟩ := (Θ _).core_injective_mod _ _ ((hat k).trans (hk.trans he))
        exact ⟨k, n, m, .inr ⟨rfl, rfl, by simp [hn, (hloc k).1], by simp [hm, (hloc k).1]⟩⟩
    obtain ⟨μ, hμ, hμS⟩ := hS.exists_forall_le' (f := fun z => max |z.1.2| |z.2.2|)
      (by fun_prop) hpos
    refine ⟨min μ 1, lt_min hμ one_pos, fun p p' hp hp' hv hv' he => ?_⟩
    by_contra hbox
    have := hμS (p, p') ⟨⟨⟨⟨hp, abs_le.1 (hv.le.trans (min_le_right _ _))⟩, hp',
      abs_le.1 (hv'.le.trans (min_le_right _ _))⟩, he⟩, hbox⟩
    exact absurd this (not_le.2 (max_lt (hv.trans_le (min_le_left _ _))
      (hv'.trans_le (min_le_left _ _))))
  choose μ hμ hμp using hpair
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨c, hc, hcμ, hcρ, hc1⟩ : ∃ c, 0 < c ∧ (∀ q, c ≤ μ q) ∧ (∀ k, c ≤ ρ k) ∧ c ≤ 1 := by
    obtain ⟨c, hc, hle⟩ := exists_between (show (0 : ℝ) <
      (insert 1 (Finset.univ.image μ ∪ Finset.univ.image ρ)).min' (Finset.insert_nonempty _ _) by
        rw [Finset.lt_min'_iff]
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and] at hy
        rcases hy with rfl | ⟨q, rfl⟩ | ⟨k, rfl⟩
        exacts [one_pos, hμ q, (hloc k).1])
    exact ⟨c, hc, fun q => hle.le.trans (Finset.min'_le _ _ (by simp)),
      fun k => hle.le.trans (Finset.min'_le _ _ (by simp)),
      hle.le.trans (Finset.min'_le _ _ (by simp))⟩
  refine ⟨c, hc, hc1, hcρ, fun i j hij p q hp hq he => ?_⟩
  have habs : ∀ l (n : ℤ) (y : ℝ), |(Θ l).twist ^ n * y| = |y| := fun l n y => by
    rcases (Θ l).twist_eq with e | e <;> simp [e, abs_zpow]
  have hred : ∀ l (r : ℝ × ℝ),
      (Θ l).toFun (Int.fract r.1, (Θ l).twist ^ ⌊r.1⌋ * r.2) = (Θ l).toFun r := fun l r => by
    rw [← (Θ l).map_add_int, Int.fract_add_floor]
  obtain ⟨k, n, m, hk⟩ := hμp ⟨(i, j), hij⟩ (Int.fract p.1, (Θ i).twist ^ ⌊p.1⌋ * p.2)
    (Int.fract q.1, (Θ j).twist ^ ⌊q.1⌋ * q.2) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    (by rw [habs]; exact hp.trans_le (hcμ _)) (by rw [habs]; exact hq.trans_le (hcμ _))
    (by rw [hred, hred]; exact he)
  have key : ∀ (x a : ℝ) (n : ℤ), Int.fract x - (a + n) = x - (a + (n + ⌊x⌋ : ℤ)) :=
    fun x a n => by rw [Int.fract]; push_cast; ring
  rcases hk with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨k, n + ⌊p.1⌋, m + ⌊q.1⌋, .inl ⟨h1, h2, key _ _ _ ▸ h3, key _ _ _ ▸ h4⟩⟩
  · exact ⟨k, n + ⌊q.1⌋, m + ⌊p.1⌋, .inr ⟨h1, h2, key _ _ _ ▸ h3, key _ _ _ ▸ h4⟩⟩

omit [T2Space X] [Finite ι] [Finite κ] in
/-- Where thin straight strips overlap they differ by an affine change of coordinates. -/
theorem exists_affine {Θ : ι → CurveStrip X} {ρ σ τ : κ → ℝ} (h : D.IsStraight Θ ρ σ τ) {μ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hμρ : ∀ k, μ ≤ ρ k)
    (hthin : ∀ i j, i ≠ j → ∀ p q : ℝ × ℝ, |p.2| < μ → |q.2| < μ →
      (Θ i).toFun p = (Θ j).toFun q → ∃ (k : κ) (n m : ℤ),
        (D.fst k = i ∧ D.snd k = j ∧ |p.1 - (D.fstTime k + n)| < ρ k ∧
          |q.1 - (D.sndTime k + m)| < ρ k) ∨
        (D.fst k = j ∧ D.snd k = i ∧ |q.1 - (D.fstTime k + n)| < ρ k ∧
          |p.1 - (D.sndTime k + m)| < ρ k))
    {i j : ι} {x₀ y₀ : ℝ} {z w : ℂ} (hz : |z.im| < 1) (hw : |w.im| < 1)
    (he : (Θ i).toFun (x₀ + z.re, μ * z.im) = (Θ j).toFun (y₀ + w.re, μ * w.im)) :
    ∃ (A : ℂ ≃L[ℝ] ℂ) (b : ℂ), A z + b = w ∧
      ∀ᶠ z' in 𝓝 z, (Θ i).toFun (x₀ + z'.re, μ * z'.im) =
        (Θ j).toFun (y₀ + (A z' + b).re, μ * (A z' + b).im) := by
  have hne : ∀ l (n : ℤ), (Θ l).twist ^ n ≠ 0 := fun l n =>
    zpow_ne_zero _ (by rcases (Θ l).twist_eq with e | e <;> simp [e])
  have hsq : ∀ l (n : ℤ), (Θ l).twist ^ n * (Θ l).twist ^ n = 1 := fun l n => by
    rw [← mul_zpow]
    rcases (Θ l).twist_eq with e | e <;> simp [e]
  have habs : ∀ l (n : ℤ) (y : ℝ), |(Θ l).twist ^ n * y| = |y| := fun l n y => by
    rcases (Θ l).twist_eq with e | e <;> simp [e, abs_zpow]
  have hsmall : ∀ z : ℂ, |z.im| < 1 → |μ * z.im| < μ := fun z hz => by
    rw [abs_mul, abs_of_pos hμ]
    exact mul_lt_of_lt_one_right hμ hz
  by_cases hij : i = j
  · subst hij
    obtain ⟨n, hn⟩ := (Θ i).injective_mod (x₀ + z.re, μ * z.im) (y₀ + w.re, μ * w.im)
      ((hsmall z hz).le.trans hμ1) ((hsmall w hw).le.trans hμ1) he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
    simp only at h1 h2
    refine ⟨planeScale 1 ((Θ i).twist ^ n) one_ne_zero (hne i n), ((x₀ + n - y₀ : ℝ) : ℂ),
      Complex.ext ?_ ?_, .of_forall fun z' => ?_⟩
    · simp [planeScale_apply]
      linarith
    · simp [planeScale_apply]
      refine mul_left_cancel₀ hμ.ne' ?_
      rw [h2]
      ring
    · simp only [planeScale_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, one_mul, add_zero]
      rw [show y₀ + (z'.re + (x₀ + n - y₀)) = x₀ + z'.re + n by ring, (Θ i).map_add_int,
        show (Θ i).twist ^ n * (μ * ((Θ i).twist ^ n * z'.im)) =
          (Θ i).twist ^ n * (Θ i).twist ^ n * (μ * z'.im) by ring, hsq, one_mul]
  obtain ⟨-, -, -, hloc⟩ := h
  -- the first curve against the second
  have main : ∀ (k : κ) (n m : ℤ) (x₀ y₀ : ℝ) (z w : ℂ), |z.im| < 1 → |w.im| < 1 →
      |x₀ + z.re - (D.fstTime k + n)| < ρ k → |y₀ + w.re - (D.sndTime k + m)| < ρ k →
      (Θ (D.fst k)).toFun (x₀ + z.re, μ * z.im) = (Θ (D.snd k)).toFun (y₀ + w.re, μ * w.im) →
      ∃ (A : ℂ ≃L[ℝ] ℂ) (b : ℂ), A z + b = w ∧
        ∀ᶠ z' in 𝓝 z, (Θ (D.fst k)).toFun (x₀ + z'.re, μ * z'.im) =
          (Θ (D.snd k)).toFun (y₀ + (A z' + b).re, μ * (A z' + b).im) := by
    intro k n m x₀ y₀ z w hz hw hzb hwb he
    obtain ⟨-, hσ, hτ, huv⟩ := hloc k
    set εa := (Θ (D.fst k)).twist ^ n
    set εb := (Θ (D.snd k)).twist ^ m
    have hηη : D.sign k * D.sign k = 1 := by rcases D.sign_eq k with e | e <;> simp [e]
    have hloca : ∀ z' : ℂ, |x₀ + z'.re - (D.fstTime k + n)| < ρ k → |z'.im| < 1 →
        (Θ (D.fst k)).toFun (x₀ + z'.re, μ * z'.im) =
            (D.chart k).symm ⟨x₀ + z'.re - (D.fstTime k + n), σ k * (εa * (μ * z'.im))⟩ ∧
          (⟨x₀ + z'.re - (D.fstTime k + n), σ k * (εa * (μ * z'.im))⟩ : ℂ) ∈
            (D.chart k).target := fun z' h1 h2 => by
      obtain ⟨ht, -, hv, -⟩ := huv (x₀ + z'.re - (D.fstTime k + n)) (εa * (μ * z'.im)) h1
        (by rw [habs]; exact (hsmall z' h2).trans_le (hμρ k))
      refine ⟨?_, ht⟩
      rw [← hv, ← (Θ (D.fst k)).map_add_int]
      congr 2
      ring
    have hlocb : ∀ w' : ℂ, |y₀ + w'.re - (D.sndTime k + m)| < ρ k → |w'.im| < 1 →
        (Θ (D.snd k)).toFun (y₀ + w'.re, μ * w'.im) =
            (D.chart k).symm ⟨-(D.sign k * τ k * (εb * (μ * w'.im))),
              D.sign k * (y₀ + w'.re - (D.sndTime k + m))⟩ ∧
          (⟨-(D.sign k * τ k * (εb * (μ * w'.im))),
              D.sign k * (y₀ + w'.re - (D.sndTime k + m))⟩ : ℂ) ∈ (D.chart k).target :=
      fun w' h1 h2 => by
      obtain ⟨-, ht, -, hv⟩ := huv (y₀ + w'.re - (D.sndTime k + m)) (εb * (μ * w'.im)) h1
        (by rw [habs]; exact (hsmall w' h2).trans_le (hμρ k))
      refine ⟨?_, ht⟩
      rw [← hv, ← (Θ (D.snd k)).map_add_int]
      congr 2
      ring
    set P := D.sign k * σ k * εa * μ
    set N := D.sign k * τ k * εb * μ
    have hN : N ≠ 0 := by
      rcases hτ with e | e <;> rcases D.sign_eq k with e' | e' <;> simp [N, e, e', εb, hne, hμ.ne']
    have hP : P ≠ 0 := by
      rcases hσ with e | e <;> rcases D.sign_eq k with e' | e' <;> simp [P, e, e', εa, hne, hμ.ne']
    set b : ℂ := ⟨D.sndTime k + m - y₀, -N⁻¹ * (x₀ - (D.fstTime k + n))⟩
    set A := planeSwap P (-N⁻¹) hP (neg_ne_zero.2 (inv_ne_zero hN))
    have hAz : A z + b = w := by
      obtain ⟨ea, hta⟩ := hloca z hzb hz
      obtain ⟨eb, htb⟩ := hlocb w hwb hw
      obtain ⟨e1, e2⟩ := Complex.ext_iff.1 ((D.chart k).symm.injOn hta htb
        (ea.symm.trans (he.trans eb)))
      simp only at e1 e2
      refine Complex.ext ?_ ?_ <;> simp [A, planeSwap_apply, b]
      · have : D.sign k * (σ k * (εa * (μ * z.im))) = y₀ + w.re - (D.sndTime k + m) := by
          rw [e2, ← mul_assoc, hηη, one_mul]
        simp only [P]
        linarith
      · have : -N⁻¹ * (x₀ + z.re - (D.fstTime k + n)) = w.im := by
          rw [e1, neg_mul_neg, show D.sign k * τ k * (εb * (μ * w.im)) = N * w.im by
            simp only [N]; ring, inv_mul_cancel_left₀ hN]
        linarith
    refine ⟨A, b, hAz, ?_⟩
    have hc : Continuous fun z' : ℂ => A z' + b := by fun_prop
    have hopen : IsOpen {w' : ℂ | |y₀ + w'.re - (D.sndTime k + m)| < ρ k ∧ |w'.im| < 1} := by
      rw [ofPred_and]
      exact (isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)
    have hopen' : IsOpen {z' : ℂ | |x₀ + z'.re - (D.fstTime k + n)| < ρ k ∧ |z'.im| < 1} := by
      rw [ofPred_and]
      exact (isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hopen.mem_nhds (hAz ▸ ⟨hwb, hw⟩)),
      hopen'.mem_nhds ⟨hzb, hz⟩] with z' hz'b hz'a
    rw [(hloca z' hz'a.1 hz'a.2).1, (hlocb _ hz'b.1 hz'b.2).1]
    congr 1
    simp only [A, planeSwap_apply, Complex.add_re, Complex.add_im, b]
    apply Complex.ext <;> simp only
    · rw [show D.sign k * τ k * (εb * (μ * (-N⁻¹ * z'.re + -N⁻¹ * (x₀ - (D.fstTime k + n))))) =
        N * (-N⁻¹) * (z'.re + (x₀ - (D.fstTime k + n))) by simp only [N]; ring,
        mul_neg, mul_inv_cancel₀ hN]
      ring
    · simp only [P]
      linear_combination -(σ k * (εa * (μ * z'.im))) * hηη
  obtain ⟨k, n, m, ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩⟩ := hthin i j hij (x₀ + z.re, μ * z.im)
    (y₀ + w.re, μ * w.im) (hsmall z hz) (hsmall w hw) he
  · exact main k n m x₀ y₀ z w hz hw h1 h2 he
  · obtain ⟨A, b, hAb, hev⟩ := main k n m y₀ x₀ w z hw hz h1 h2 he.symm
    refine ⟨A.symm, -(A.symm b), ?_, ?_⟩
    · rw [← sub_eq_add_neg, ← map_sub, ← hAb, add_sub_cancel_right, A.symm_apply_apply]
    · have hc : Continuous fun z' : ℂ => A.symm z' + -(A.symm b) := by fun_prop
      have hz0 : A.symm z + -(A.symm b) = w := by
        rw [← sub_eq_add_neg, ← map_sub, ← hAb, add_sub_cancel_right, A.symm_apply_apply]
      filter_upwards [(hc.continuousAt (x := z)).tendsto.eventually (hz0.symm ▸ hev)] with z' hz'
      rw [hz']
      have : A (A.symm z' + -(A.symm b)) + b = z' := by simp [map_add]
      rw [this]

variable [CompactSpace X]

/-- The curves are smooth and cross transversely for a smooth structure of the surface in which
the charts at the crossings are smooth. -/
theorem exists_smoothing (hX : HasPlaneCharts X) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (γ : ι → SimpleClosedCurve (𝓡 2) X),
      (∀ i, (γ i).range = range (D.curve i)) ∧
      ∀ k, γ (D.fst k) (D.fstTime k) = D.curve (D.fst k) (D.fstTime k) ∧
        γ (D.snd k) (D.sndTime k) = D.curve (D.fst k) (D.fstTime k) ∧
        (∀ᶠ y in 𝓝 (D.curve (D.fst k) (D.fstTime k)),
          ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (D.chart k) y) ∧
        Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (D.chart k) (D.curve (D.fst k) (D.fstTime k))) ∧
        (∀ᶠ u in 𝓝 (0 : ℝ), D.chart k (γ (D.fst k) (D.fstTime k + u)) = (u : ℂ)) ∧
        ∀ᶠ u in 𝓝 (0 : ℝ),
          D.chart k (γ (D.snd k) (D.sndTime k + u)) = ((D.sign k * u : ℝ) : ℂ) * Complex.I := by
  classical
  obtain ⟨Θ, ρ, σ, τ, h⟩ := D.exists_isStraight hX
  obtain ⟨μ, hμ, hμ1, hμρ, hthin⟩ := D.exists_thin h
  obtain ⟨hrange, hat, hbt, hloc⟩ := id h
  -- windows along the curves
  let F : ι → ℝ → ℂ → X := fun i x₀ z => (Θ i).toFun (x₀ + z.re, μ * z.im)
  have hFc : ∀ i x₀, Continuous (F i x₀) := fun i x₀ =>
    (Θ i).continuous_toFun.comp (by fun_prop)
  have hsm : ∀ z ∈ ball (0 : ℂ) (1 / 4), |z.re| < 1 / 4 ∧ |z.im| < 1 / 4 := fun z hz =>
    ⟨(Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz),
      (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)⟩
  have hFi : ∀ i x₀, InjOn (F i x₀) (ball 0 (1 / 4)) := fun i x₀ z hz w hw he => by
    have hb : ∀ v ∈ ball (0 : ℂ) (1 / 4), |μ * v.im| ≤ 1 := fun v hv => by
      rw [abs_mul, abs_of_pos hμ]
      exact mul_le_one₀ hμ1 (abs_nonneg _) (by linarith [(hsm v hv).2])
    obtain ⟨n, hn⟩ := (Θ i).injective_mod _ _ (hb z hz) (hb w hw) he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
    simp only at h1 h2
    have hlt : |(n : ℝ)| < 1 := by
      rw [show (n : ℝ) = w.re - z.re by linarith]
      exact abs_lt.2 ⟨by linarith [abs_lt.1 (hsm w hw).1, abs_lt.1 (hsm z hz).1],
        by linarith [abs_lt.1 (hsm w hw).1, abs_lt.1 (hsm z hz).1]⟩
    have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    subst this
    refine Complex.ext (by simpa using h1.symm) (mul_left_cancel₀ hμ.ne' ?_)
    simpa using h2.symm
  let Winv : ι × ℝ → OpenPartialHomeomorph ℂ X := fun p =>
    OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((hFi p.1 p.2).toPartialEquiv (F p.1 p.2) (ball 0 (1 / 4))) (hFc p.1 p.2).continuousOn
      (fun V hV => by
        have hV' : IsOpen (Subtype.val '' V) := isOpen_ball.isOpenMap_subtype_val V hV
        have hsub : Subtype.val '' V ⊆ ball (0 : ℂ) (1 / 4) := by
          rintro _ ⟨x, -, rfl⟩
          exact x.2
        have := isOpen_image_of_planeCharts hasPlaneCharts_plane hX hV'
          (hFc p.1 p.2).continuousOn ((hFi p.1 p.2).mono hsub)
        rwa [image_image] at this) isOpen_ball
  let W : ι × ℝ → OpenPartialHomeomorph X ℂ := fun p => (Winv p).symm
  have hWs : ∀ p z, z ∈ ball (0 : ℂ) (1 / 4) →
      F p.1 p.2 z ∈ (W p).source ∧ W p (F p.1 p.2 z) = z := fun p z hz =>
    ⟨(Winv p).map_source hz, (Winv p).left_inv hz⟩
  have hWt : ∀ p x, x ∈ (W p).source →
      W p x ∈ ball (0 : ℂ) (1 / 4) ∧ F p.1 p.2 (W p x) = x := fun p x hx =>
    ⟨(Winv p).map_target hx, (Winv p).right_inv hx⟩
  have hsmooth : IsSmoothFamily (range W) := by
    rintro _ ⟨q, rfl⟩ x hx _ ⟨p, rfl⟩ hxp
    obtain ⟨hz, hze⟩ := hWt p x hxp
    obtain ⟨hw, hwe⟩ := hWt q x hx
    obtain ⟨A, b, hAb, hev⟩ := D.exists_affine h hμ hμ1 hμρ hthin
      (i := p.1) (j := q.1) (x₀ := p.2) (y₀ := q.2)
      (lt_trans (hsm _ hz).2 (by norm_num)) (lt_trans (hsm _ hw).2 (by norm_num))
      (hze.trans hwe.symm)
    have hA : IsRegularAt (fun z => A z + b) (W p x) :=
      .of_hasFDerivAt (A.contDiff.contDiffAt.add contDiffAt_const)
        (A.hasFDerivAt.add_const b) A.bijective
    refine hA.congr_of_eventuallyEq ?_
    have hc : Continuous fun z => A z + b := by fun_prop
    filter_upwards [isOpen_ball.mem_nhds hz, hev,
      hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hAb.symm ▸ hw))] with z hz₁ hz₂ hz₃
    show W q ((W p).symm z) = A z + b
    rw [show (W p).symm z = F p.1 p.2 z from rfl]
    show W q (F p.1 p.2 z) = A z + b
    rw [show F p.1 p.2 z = F q.1 q.2 (A z + b) from hz₂, (hWs q _ hz₃).2]
  have hF0 : ∀ i (x u : ℝ), F i x (u : ℂ) = (Θ i).core (x + u) := fun i x u => by
    simp [F, CurveStrip.core]
  have hcentre : ∀ i x, (Θ i).core x ∈ (W (i, x)).source := fun i x => by
    have := (hWs (i, x) 0 (mem_ball_self (by norm_num))).1
    simpa [F, CurveStrip.core] using this
  have hK₀ : IsCompact (⋃ i, (Θ i).core '' Icc (0 : ℝ) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image (Θ i).continuous_core
  obtain ⟨𝒜, h𝒜, hcov, hkeep⟩ := exists_isSmoothFamily_extend hX hsmooth hK₀ (fun x hx => by
    obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, mem_range_self (i, t), hcentre i t⟩) (isCompact_univ (X := X))
  set r : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  choose χ hχ hxχ using fun x => hcov x (.inr (mem_univ x))
  let to2 : OpenPartialHomeomorph X ℂ → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)) :=
    fun e => e.trans r.toHomeomorph.toOpenPartialHomeomorph
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X :=
    { atlas := to2 '' 𝒜
      chartAt := fun x => to2 (χ x)
      mem_chart_source := fun x => by simp [to2, hxχ x]
      chart_mem_atlas := fun x => mem_image_of_mem _ (hχ x) }
  have hman : IsManifold (𝓡 2) ∞ X := by
    refine isManifold_of_contDiffOn (𝓡 2) ∞ X ?_
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    intro v hv
    simp [to2] at hv
    obtain ⟨hv1, hv2⟩ := hv
    refine ContDiffAt.contDiffWithinAt ?_
    have hreg := h𝒜 e' he' (e.symm (r.symm v)) hv2 e he (e.map_target hv1)
    rw [e.right_inv hv1] at hreg
    have hc := r.contDiff.contDiffAt.comp v
      (hreg.contDiffAt.comp v r.symm.contDiff.contDiffAt)
    simpa [to2, Function.comp_def] using hc
  -- a chart in which a given curve is the first axis
  have hflat : ∀ i x, ∃ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X, (Θ i).core x ∈ e.source ∧
      ∃ e' ∈ 𝒜, e = to2 e' ∧ e'.source ⊆ (W (i, x)).source ∧
        EqOn e' (W (i, x)) e'.source := fun i x => by
    have hmem : (Θ i).core x ∈ ⋃ i, (Θ i).core '' Icc (0 : ℝ) 1 := by
      refine mem_iUnion.2 ⟨i, Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
      have := (Θ i).periodic_core.sub_int_mul_eq (x := x) ⌊x⌋
      rwa [mul_one] at this
    obtain ⟨e', he', hxe, hsub, heq⟩ := hkeep _ hmem _ (mem_range_self (i, x)) (hcentre i x)
    exact ⟨_, IsManifold.subset_maximalAtlas (mem_image_of_mem to2 he'), by simp [to2, hxe],
      e', he', rfl, hsub, heq⟩
  have hline : ∀ i x, ∀ᶠ u in 𝓝 (0 : ℝ), W (i, x) ((Θ i).core (x + u)) = (u : ℂ) := fun i x => by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with u hu
    rw [← hF0]
    exact (hWs (i, x) _ (by simpa using hu)).2
  have hshift : ∀ x : ℝ, Tendsto (fun t : ℝ => t - x) (𝓝 x) (𝓝 0) := fun x => by
    simpa using ((continuous_sub_right x).tendsto x)
  -- the curves
  have hcore : ∀ i x, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (Θ i).core x ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Θ i).core x (1 : ℝ) ≠ 0 := fun i x => by
    obtain ⟨e, he, hxe, e', -, rfl, hsub, heq⟩ := hflat i x
    have hxe' : (Θ i).core x ∈ e'.source := by simpa [to2] using hxe
    have hev : (to2 e') ∘ (Θ i).core =ᶠ[𝓝 x] fun t => r ((t - x : ℝ) : ℂ) := by
      filter_upwards [(Θ i).continuous_core.continuousAt.preimage_mem_nhds
        (e'.open_source.mem_nhds hxe'), (hshift x).eventually (hline i x)] with t ht ht'
      show r (e' ((Θ i).core t)) = _
      rw [heq ht, ← ht', add_sub_cancel]
    have hlin : HasFDerivAt (fun t : ℝ => r ((t - x : ℝ) : ℂ))
        (r.toContinuousLinearEquiv.toContinuousLinearMap.comp Complex.ofRealCLM) x := by
      have h1 : HasFDerivAt (fun t : ℝ => t - x) (ContinuousLinearMap.id ℝ ℝ) x :=
        (hasFDerivAt_id x).sub_const x
      exact (r.toContinuousLinearEquiv.hasFDerivAt.comp x
        (Complex.ofRealCLM.hasFDerivAt.comp x h1))
    have hsmc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ ((to2 e') ∘ (Θ i).core) x :=
      ((r.contDiff.comp (Complex.ofRealCLM.contDiff.comp
        (contDiff_id.sub contDiff_const))).contMDiff.contMDiffAt).congr_of_eventuallyEq hev
    have hsm' : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (Θ i).core x := by
      refine (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        ((to2 e').open_target.mem_nhds ((to2 e').map_source hxe))).comp x hsmc
          ).congr_of_eventuallyEq ?_
      filter_upwards [(Θ i).continuous_core.continuousAt.preimage_mem_nhds
        ((to2 e').open_source.mem_nhds hxe)] with t ht
      exact ((to2 e').left_inv ht).symm
    refine ⟨hsm', fun h0 => ?_⟩
    have hd := (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      ((to2 e').open_source.mem_nhds hxe)
    have hcomp := (hd.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (hsm'.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (hlin.congr_of_eventuallyEq hev).hasMFDerivAt
    have : r (Complex.ofRealCLM (1 : ℝ)) = mfderiv (𝓡 2) (𝓡 2) (to2 e') ((Θ i).core x)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Θ i).core x (1 : ℝ)) :=
      DFunLike.congr_fun (hasMFDerivAt_unique h2 hcomp) (1 : ℝ)
    erw [h0, map_zero] at this
    simpa using (r.map_eq_zero_iff).1 this
  let γ : ι → SimpleClosedCurve (𝓡 2) X := fun i =>
    ⟨(Θ i).core, fun x => (hcore i x).1, (Θ i).periodic_core, (Θ i).core_injective_mod,
      fun x => (hcore i x).2⟩
  refine ⟨cs, hman, γ, hrange, fun k => ?_⟩
  obtain ⟨hρ, hσ, hτ, huv⟩ := hloc k
  -- the chart at the crossing in the chart of the first curve
  obtain ⟨e, he, hxe, e', -, rfl, hsub, heq⟩ := hflat (D.fst k) (D.fstTime k)
  rw [hat k] at hxe
  have hxe' : D.curve (D.fst k) (D.fstTime k) ∈ e'.source := by simpa [to2] using hxe
  have he0 : e' (D.curve (D.fst k) (D.fstTime k)) = 0 := by
    rw [heq hxe', ← hat k]
    simpa using (hline (D.fst k) (D.fstTime k)).self_of_nhds
  have hσμ : σ k * μ ≠ 0 := by rcases hσ with e | e <;> simp [e, hμ.ne']
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    ((planeScale 1 (σ k * μ) one_ne_zero hσμ).toContinuousLinearMap).comp
      r.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hev : D.chart k =ᶠ[𝓝 (D.curve (D.fst k) (D.fstTime k))] L ∘ to2 e' := by
    have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < min (ρ k) (1 / 4) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hρ (by norm_num : (0 : ℝ) < 1 / 4))]
        with z hz using mem_ball_zero_iff.1 hz
    filter_upwards [e'.open_source.mem_nhds hxe',
      (e'.continuousAt hxe').tendsto.eventually (he0.symm ▸ hnear)] with y hy hy'
    obtain ⟨-, hWy⟩ := hWt _ y (hsub hy)
    rw [← heq hy] at hWy
    have hre : |(e' y).re| < ρ k :=
      (Complex.abs_re_le_norm _).trans_lt (hy'.trans_le (min_le_left _ _))
    have him : |μ * (e' y).im| < ρ k := by
      rw [abs_mul, abs_of_pos hμ]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hμ1)
        ((Complex.abs_im_le_norm _).trans_lt (hy'.trans_le (min_le_left _ _)))
    obtain ⟨ht, -, hv, -⟩ := huv _ _ hre him
    show D.chart k y = L (r (e' y))
    conv_lhs => rw [← hWy]
    show D.chart k ((Θ (D.fst k)).toFun (D.fstTime k + (e' y).re, μ * (e' y).im)) = _
    rw [hv, (D.chart k).right_inv ht]
    simp [L, planeScale_apply, mul_assoc]
  have hd := (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
    ((to2 e').open_source.mem_nhds hxe)
  have hsmooth : ∀ᶠ y in 𝓝 (D.curve (D.fst k) (D.fstTime k)),
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (D.chart k) y := by
    filter_upwards [hev.eventuallyEq_nhds, (to2 e').open_source.mem_nhds hxe] with y hy hys
    exact (L.contMDiff.contMDiffAt.comp y ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      ((to2 e').open_source.mem_nhds hys))).congr_of_eventuallyEq hy
  refine ⟨hat k, hbt k, hsmooth, ?_, ?_, ?_⟩
  · rw [hev.mfderiv_eq, ((L.hasMFDerivAt).comp _
      (hd.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    exact ((planeScale 1 (σ k * μ) one_ne_zero hσμ).bijective.comp
      r.symm.toContinuousLinearEquiv.bijective).comp
        (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
          ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
            (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩ hxe)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with u hu
    obtain ⟨ht, -, hv, -⟩ := huv u 0 (by simpa using hu) (by simpa using hρ)
    show D.chart k ((Θ (D.fst k)).toFun (D.fstTime k + u, 0)) = _
    rw [hv, (D.chart k).right_inv ht]
    apply Complex.ext <;> simp
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with u hu
    obtain ⟨-, ht, -, hv⟩ := huv u 0 (by simpa using hu) (by simpa using hρ)
    show D.chart k ((Θ (D.snd k)).toFun (D.sndTime k + u, 0)) = _
    rw [hv, (D.chart k).right_inv ht]
    apply Complex.ext <;> simp

end AxisCrossings

end Canon
