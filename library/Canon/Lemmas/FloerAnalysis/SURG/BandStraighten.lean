/-
Band coordinates in which transverse circles are radii.
-/
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Canon.Lemmas.FloerAnalysis.SURG.RadiusGraph
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Straightening a band

Finitely many disjoint circles that cross the core of a band transversally are radii in a thinner
band with the same core: the band is deformed by `(s, t) ↦ (φ (s, t), η t)`, where `φ` moves each
crossing level along its circle.

## Main results

* `FloerAnalysis.Surgery.clampParam`: a bounded smooth function that is `t` for `|t| ≤ 1`.
* `FloerAnalysis.Isotopy.IsBand.exists_straighten`: the straightened band.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand bandDeriv)

/-- A smooth function bounded by `2` that is the identity on `[-1, 1]`. -/
def clampParam (t : ℝ) : ℝ :=
  t * (Real.smoothStep (-2) (-1) t * (1 - Real.smoothStep 1 2 t))

/-- The function is smooth. -/
theorem contDiff_clampParam : ContDiff ℝ ∞ clampParam :=
  contDiff_id.mul ((Real.contDiff_smoothStep _ _).mul
    (contDiff_const.sub (Real.contDiff_smoothStep _ _)))

/-- It is the identity on `[-1, 1]`. -/
theorem clampParam_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : clampParam t = t := by
  rw [abs_le] at ht
  rw [clampParam, Real.smoothStep_of_ge (by norm_num) ht.1,
    Real.smoothStep_of_le (by norm_num) ht.2]
  ring

/-- It is bounded by `2`. -/
theorem abs_clampParam_le (t : ℝ) : |clampParam t| ≤ 2 := by
  rcases le_or_gt t (-2) with h | h
  · simp [clampParam, Real.smoothStep_of_le (by norm_num : (-2 : ℝ) < -1) h]
  rcases le_or_gt 2 t with h' | h'
  · simp [clampParam, Real.smoothStep_of_ge (by norm_num : (1 : ℝ) < 2) h']
  have h1 : |Real.smoothStep (-2) (-1) t * (1 - Real.smoothStep 1 2 t)| ≤ 1 := by
    have a0 := Real.smoothTransition.nonneg ((t - -2) / (-1 - -2))
    have a1 := Real.smoothTransition.le_one ((t - -2) / (-1 - -2))
    have b0 := Real.smoothTransition.nonneg ((t - 1) / (2 - 1))
    have b1 := Real.smoothTransition.le_one ((t - 1) / (2 - 1))
    unfold Real.smoothStep
    rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  rw [clampParam, abs_mul]
  nlinarith [abs_lt.2 ⟨h, h'⟩, abs_nonneg t,
    abs_nonneg (Real.smoothStep (-2) (-1) t * (1 - Real.smoothStep 1 2 t))]

/-- A periodic bump about a level, zero at the points not near one of its translates. -/
def periodicBump (x ρ s : ℝ) : ℝ :=
  Real.smoothStep (Real.cos ρ) 1 (Real.cos (s - x))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Straightening a band.**  Finitely many circles with no common points on the core, each
transverse to it, are radii in band coordinates with the same core, a thinner strip, and, on it,
the height scaled by a constant. -/
theorem _root_.FloerAnalysis.Isotopy.IsBand.exists_straighten [CompactSpace S] {G : ℝ × ℝ → S} (hG : IsBand G) {ι : Type*}
    [Finite ι] {c : ι → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (huniq : ∀ i j s, G (s, 0) ∈ range (c i) → G (s, 0) ∈ range (c j) → i = j)
    (htr : ∀ i u s, c i u = G (s, 0) →
      ((starRingEnd ℂ) (velocity (c i) u) * bandDeriv G (s, 0) (1, 0)).im ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ G' : ℝ × ℝ → S, IsBand G' ∧ (∀ s, G' (s, 0) = G (s, 0)) ∧
      (∃ σ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s t, σ (s + 2 * π, t) = σ (s, t) + 2 * π) ∧
        (∀ s, σ (s, 0) = s) ∧ ∀ p : ℝ × ℝ, |p.2| < 1 → G' p = G (σ p, η * p.2)) ∧
      IsRadialFamily G' c fun i => {s | G (s, 0) ∈ range (c i)} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  -- the levels are discrete and periodic
  set L : ι → Set ℝ := fun i => {s | G (s, 0) ∈ range (c i)} with hL
  have hLper : ∀ i s (k : ℤ), s + k * (2 * π) ∈ L i ↔ s ∈ L i := fun i s k => by
    simp [hL, hG.periodic_int]
  have hgraph : ∀ i, ∀ x ∈ L i, ∃ η : ℝ, 0 < η ∧ ∃ σ : ℝ → ℝ,
      ContDiffOn ℝ ∞ σ (Ioo (-η) η) ∧ σ 0 = x ∧
      (∀ t ∈ Ioo (-η) η, G (σ t, t) ∈ range (c i)) ∧
      ∀ᶠ p in 𝓝 (x, (0 : ℝ)), G p ∈ range (c i) → p.1 = σ p.2 := by
    rintro i x ⟨u, hu⟩
    exact hG.exists_radiusGraph (hc i) hu (htr i u x hu)
  have hdisc : ∀ i, ∀ x ∈ L i, ∀ᶠ y in 𝓝 x, y ∈ L i → y = x := by
    intro i x hx
    obtain ⟨η, hη, σ, -, hσ0, -, hnear⟩ := hgraph i x hx
    have h1 := (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousAt.tendsto
      (x := x) |>.eventually hnear
    filter_upwards [h1] with y hy hyL
    rw [← hσ0]
    exact hy hyL
  set U : Set ℝ := {s | s ∈ Ico 0 (2 * π) ∧ ∃ i, s ∈ L i} with hU
  have hLc : ∀ i, IsClosed (L i) := fun i =>
    (isCompact_range (hc i).contMDiff.continuous).isClosed.preimage
      (hG.contMDiff.continuous.comp (by fun_prop))
  have hUfin : U.Finite := by
    have hfin : ∀ i, (Icc 0 (2 * π) ∩ L i).Finite := fun i => by
      refine (isCompact_Icc.inter_right (hLc i)).finite ?_
      rw [isDiscrete_iff_nhdsNE]
      intro x hx
      rw [← empty_mem_iff_bot]
      refine mem_inf_of_inter ?_ (mem_principal_self _) (t := Icc 0 (2 * π) ∩ L i) (s := {y | y ∈ L i → y = x} \ {x}) ?_
      · exact sdiff_mem_nhdsWithin_compl (hdisc i x hx.2) _
      · rintro y ⟨⟨h1, h2⟩, -, h3⟩
        exact h2 (h1 h3)
    refine (Set.finite_iUnion hfin).subset ?_
    rintro s ⟨hs, i, hi⟩
    exact mem_iUnion.2 ⟨i, Ico_subset_Icc_self hs, hi⟩
  have : Fintype U := hUfin.fintype
  choose η hη σ hσ hσ0 hσmem hσnear using fun x : U => hgraph x.2.2.choose x x.2.2.choose_spec
  set idx : U → ι := fun x => x.2.2.choose with hidx
  have hidxU : ∀ (x : U) i, (x : ℝ) ∈ L i → i = idx x := fun x i hi =>
    huniq i _ x hi x.2.2.choose_spec
  -- a bump at each level
  have hρ : ∀ x : U, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ π ∧ ∀ y : U, y ≠ x → periodicBump x ρ y = 0 := by
    intro x
    set T : Set ℝ := (fun y : U => Real.arccos (Real.cos ((y : ℝ) - x))) '' {y | y ≠ x}
    obtain ⟨ρ, hρ, hρT⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ a ∈ insert π T, ρ ≤ a := by
      have hpos : ∀ a ∈ insert π T, (0 : ℝ) < a := by
        rintro a (rfl | ⟨y, hy, rfl⟩)
        · exact Real.pi_pos
        · refine Real.arccos_pos.2 ((Real.cos_le_one _).lt_of_ne fun h => hy ?_)
          obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h
          have h1 := y.2.1
          have h2 := x.2.1
          have : (k : ℝ) * (2 * π) ∈ Ioo (-(2 * π)) (2 * π) :=
            hk ▸ ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          have ha : (-1 : ℝ) < k := by nlinarith [this.1, Real.pi_pos]
          have hb : (k : ℝ) < 1 := by nlinarith [this.2, Real.pi_pos]
          have : k = 0 := by
            have : (-1 : ℤ) < k := by exact_mod_cast ha
            have : k < 1 := by exact_mod_cast hb
            omega
          subst this
          exact Subtype.ext (by simpa [sub_eq_zero, eq_comm] using hk)
      have hTfin : (insert π T).Finite := (Set.toFinite T).insert π
      obtain ⟨m, hm, hle⟩ := hTfin.toFinset.exists_min_image id ⟨π, by simp⟩
      exact ⟨m, hpos m (hTfin.mem_toFinset.1 hm), fun a ha => hle a (hTfin.mem_toFinset.2 ha)⟩
    have hρπ : ρ ≤ π := hρT π (mem_insert _ _)
    have h1 : Real.cos ρ < 1 := Real.cos_zero ▸
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hρπ hρ
    refine ⟨ρ, hρ, hρπ, fun y hy => ?_⟩
    refine Real.smoothStep_of_le h1 ?_
    have := Real.cos_le_cos_of_nonneg_of_le_pi hρ.le (Real.arccos_le_pi _)
      (hρT _ (mem_insert_of_mem _ ⟨y, hy, rfl⟩))
    rwa [Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)] at this
  choose ρ hρ hρπ hρ0 using hρ
  have hρ1 : ∀ x : U, Real.cos (ρ x) < 1 := fun x => Real.cos_zero ▸
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hρπ x) (hρ x)
  have hbumpx : ∀ x : U, periodicBump x (ρ x) x = 1 := fun x =>
    Real.smoothStep_of_ge (hρ1 x) (by simp)
  have hbumpd : ∀ x : U, ContDiff ℝ ∞ (periodicBump x (ρ x)) := fun x =>
    (Real.contDiff_smoothStep _ _).comp ((contDiff_id.sub contDiff_const).cos)
  have hbumpper : ∀ (x : U) s (k : ℤ),
      periodicBump x (ρ x) (s + k * (2 * π)) = periodicBump x (ρ x) s := fun x s k => by
    simp only [periodicBump]
    rw [show s + k * (2 * π) - (x : ℝ) = s - x + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
  -- the deformation and a width on which it is regular
  set φ : ℝ × ℝ → ℝ := fun p =>
    p.1 + ∑ x : U, periodicBump x (ρ x) p.1 * (σ x p.2 - x) with hφ
  set φ' : ℝ × ℝ → ℝ := fun p =>
    1 + ∑ x : U, deriv (periodicBump x (ρ x)) p.1 * (σ x p.2 - x) with hφ'
  have hφd : ∀ t s, HasDerivAt (fun s => φ (s, t)) (φ' (s, t)) s := fun t s => by
    simp only [hφ, hφ']
    exact (hasDerivAt_id s).add (HasDerivAt.fun_sum fun x _ =>
      (((hbumpd x).differentiable (by simp)) s).hasDerivAt.mul_const _)
  have hφx : ∀ (x : U) (k : ℤ) t, φ ((x : ℝ) + k * (2 * π), t) = σ x t + k * (2 * π) := by
    intro x k t
    simp only [hφ, hbumpper]
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [hρ0 y x (Ne.symm hy), zero_mul])
      (by simp), hbumpx]
    ring
  have hφper : ∀ s t (k : ℤ), φ (s + k * (2 * π), t) = φ (s, t) + k * (2 * π) := fun s t k => by
    simp only [hφ, hbumpper]
    ring
  have hnear : ∀ s ∈ Icc (0 : ℝ) (2 * π), ∀ᶠ p in 𝓝 (s, (0 : ℝ)),
      (∀ i, G p ∈ range (c i) → ∃ (x : U) (k : ℤ), i = idx x ∧ p.1 = σ x p.2 + k * (2 * π)) := by
    intro s _
    rw [eventually_all]
    intro i
    by_cases hs : s ∈ L i
    · set k := toIcoDiv Real.two_pi_pos 0 s with hk
      have hr := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s
      rw [zsmul_eq_mul, ← hk] at hr
      have hrmem := toIcoMod_mem_Ico Real.two_pi_pos 0 s
      rw [zero_add] at hrmem
      have hrL : toIcoMod Real.two_pi_pos 0 s ∈ L i := (hLper i _ k).1 (by rwa [hr])
      set x : U := ⟨toIcoMod Real.two_pi_pos 0 s, hrmem, i, hrL⟩ with hx
      have hix : i = idx x := hidxU x i hrL
      have hsx : s - (k : ℝ) * (2 * π) = x := by simp only [hx]; linarith
      have h1 : ∀ᶠ p in 𝓝 (s, (0 : ℝ)), G (p.1 - k * (2 * π), p.2) ∈ range (c (idx x)) →
          p.1 - k * (2 * π) = σ x p.2 := by
        have hcont : Tendsto (fun p : ℝ × ℝ => (p.1 - k * (2 * π), p.2)) (𝓝 (s, 0))
            (𝓝 ((x : ℝ), 0)) := by
          have := ((continuous_fst.sub continuous_const).prodMk continuous_snd).tendsto
            (f := fun p : ℝ × ℝ => (p.1 - k * (2 * π), p.2)) (s, (0 : ℝ))
          simpa only [hsx] using this
        exact hcont.eventually (hσnear x)
      filter_upwards [h1] with p hp hpi
      refine ⟨x, k, hix, ?_⟩
      have := hp (by
        rw [hix] at hpi
        rw [← hG.periodic_int k (p.1 - k * (2 * π)) p.2, sub_add_cancel]
        exact hpi)
      linarith
    · filter_upwards [((isCompact_range (hc i).contMDiff.continuous).isClosed.isOpen_compl.preimage
        hG.contMDiff.continuous).mem_nhds (show (s, (0 : ℝ)) ∈ G ⁻¹' (range (c i))ᶜ from hs)]
        with p hp hpi using absurd hpi hp
  have hreg : ∀ s ∈ Icc (0 : ℝ) (2 * π), ∀ᶠ p in 𝓝 (s, (0 : ℝ)),
      (∀ i, G p ∈ range (c i) → ∃ (x : U) (k : ℤ), i = idx x ∧ p.1 = σ x p.2 + k * (2 * π)) ∧
        0 < φ' p ∧ ∀ x : U, p.2 ∈ Ioo (-η x) (η x) := by
    intro s hs
    refine (hnear s hs).and (Filter.Eventually.and ?_ ?_)
    · have hc' : ContinuousAt φ' (s, 0) := by
        refine continuousAt_const.add (tendsto_finsetSum _ fun x _ => ?_)
        refine (((hbumpd x).continuous_deriv (by simp)).continuousAt.comp continuousAt_fst).mul
          ((ContinuousAt.comp ?_ continuousAt_snd).sub continuousAt_const)
        exact (hσ x).continuousOn.continuousAt (Ioo_mem_nhds (by simp [hη x]) (hη x))
      exact continuousAt_const.eventually_lt hc' (by simp [hφ', hσ0])
    · rw [eventually_all]
      intro x
      exact continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds (by simp [hη x]) (hη x))
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior (show Icc (0 : ℝ) (2 * π) ×ˢ ({0} : Set ℝ) ⊆ interior _ by
      rintro ⟨s, t⟩ ⟨hs, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (hreg s hs))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have hgood : ∀ s t, |t| < ε → (∀ x : U, t ∈ Ioo (-η x) (η x)) ∧ 0 < φ' (s, t) ∧
      ∀ i, G (s, t) ∈ range (c i) → ∃ (x : U) (k : ℤ), i = idx x ∧ s = σ x t + k * (2 * π) := by
    intro s t ht
    set k := toIcoDiv Real.two_pi_pos 0 s with hk
    have hr := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s
    rw [zsmul_eq_mul, ← hk] at hr
    have hrmem := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    obtain ⟨h1, h2, h3⟩ := interior_subset (huv (show (toIcoMod Real.two_pi_pos 0 s, t) ∈ u ×ˢ v from
      ⟨hu ⟨hrmem.1, by linarith [hrmem.2]⟩, hball (by simpa [Real.dist_eq] using ht)⟩))
    refine ⟨h3, ?_, fun i hi => ?_⟩
    · have : φ' (s, t) = φ' (toIcoMod Real.two_pi_pos 0 s, t) := by
        simp only [hφ']
        refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
        have hp : Periodic (periodicBump x (ρ x)) (k * (2 * π)) := fun y => hbumpper x y k
        conv_lhs => rw [← hr]
        rw [show deriv (periodicBump x (ρ x)) (toIcoMod Real.two_pi_pos 0 s + k * (2 * π)) =
          deriv (fun y => periodicBump x (ρ x) (y + k * (2 * π))) (toIcoMod Real.two_pi_pos 0 s)
          from (deriv_comp_add_const _ _ _).symm, show (fun y => periodicBump x (ρ x)
          (y + k * (2 * π))) = periodicBump x (ρ x) from funext hp]
      exact this ▸ h2
    · obtain ⟨x, m, hix, he⟩ := h1 i (by rwa [← hG.periodic_int k _ t, hr])
      exact ⟨x, m + k, hix, by push_cast; simp only at he; linarith⟩
  -- the thin band
  set w : ℝ := min ε 1 / 4 with hw
  have hw0 : 0 < w := div_pos (lt_min hε one_pos) (by norm_num)
  have hwε : ∀ t : ℝ, |w * clampParam t| < ε ∧ |w * clampParam t| < 1 := fun t => by
    have := abs_clampParam_le t
    rw [abs_mul, abs_of_pos hw0]
    have := mul_le_mul_of_nonneg_left this hw0.le
    constructor <;> linarith [min_le_left ε 1, min_le_right ε 1, lt_min hε one_pos]
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p => (φ (p.1, w * clampParam p.2), w * clampParam p.2) with hΦ
  have hΦd : ContDiff ℝ ∞ Φ := by
    have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => w * clampParam p.2 :=
      contDiff_const.mul (contDiff_clampParam.comp contDiff_snd)
    refine ContDiff.prodMk (contDiff_fst.add (ContDiff.sum fun x _ => ?_)) ht
    exact ((hbumpd x).comp contDiff_fst).mul
      (((hσ x).comp_contDiff ht fun p => (hgood 0 _ (hwε p.2).1).1 x).sub contDiff_const)
  have hmono : ∀ t, |t| < ε → StrictMono fun s => φ (s, t) := fun t ht =>
    strictMono_of_hasDerivAt_pos (fun s => hφd t s) fun s => (hgood s t ht).2.1
  have hΦ1 : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → Φ p = (φ (p.1, w * p.2), w * p.2) := fun p hp => by
    simp [hΦ, clampParam_of_abs_le hp]
  refine ⟨w, hw0, by linarith [min_le_right ε 1], G ∘ Φ, ⟨hG.contMDiff.comp hΦd.contMDiff,
    fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩, fun s => ?_,
    ⟨fun p => (Φ p).1, contDiff_fst.comp hΦd, fun s t => ?_, fun s => ?_, fun p hp => ?_⟩,
    hc, fun i p hp => ?_, hdisc⟩
  · have := hφper s (w * clampParam t) 1
    simp only [Int.cast_one, one_mul] at this
    simp only [comp_apply, hΦ, this]
    exact hG.periodic _ _
  · -- a local diffeomorphism on the strip
    have hd : HasFDerivAt Φ (fderiv ℝ Φ p) p := (hΦd.differentiable (by simp) p).hasFDerivAt
    have h10 : (fderiv ℝ Φ p) (1, 0) = (φ' (p.1, w * clampParam p.2), 0) := by
      have h0 : HasDerivAt (fun u : ℝ => (u, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
      exact (hd.comp_hasDerivAt_of_eq p.1 h0 rfl).unique
        (HasDerivAt.prodMk (hφd (w * clampParam p.2) p.1)
          (hasDerivAt_const p.1 (w * clampParam p.2)))
    have h01 : ((fderiv ℝ Φ p) (0, 1)).2 = w := by
      have h0 : HasDerivAt (fun u : ℝ => (p.1, u)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
      have hq : HasDerivAt (fun t => Φ (p.1, t)) ((fderiv ℝ Φ p) (0, 1)) p.2 :=
        hd.comp_hasDerivAt_of_eq p.2 h0 rfl
      have h1 : HasDerivAt (fun t => (Φ (p.1, t)).2) ((fderiv ℝ Φ p) (0, 1)).2 p.2 :=
        HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => q.2) p.2 hasFDerivAt_snd hq
      refine h1.unique (((hasDerivAt_id p.2).const_mul w).congr_of_eventuallyEq ?_ |>.congr_deriv
        (mul_one w))
      filter_upwards [(continuous_abs.continuousAt).preimage_mem_nhds (Iio_mem_nhds hp)] with t ht
      simp [hΦ, clampParam_of_abs_le (le_of_lt ht)]
    have hbij : Bijective (fderiv ℝ Φ p) := by
      have hinj : Injective (fderiv ℝ Φ p) := by
        refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hab => ?_
        have e : (fderiv ℝ Φ p) (a, b) = a • (fderiv ℝ Φ p) (1, 0) + b • (fderiv ℝ Φ p) (0, 1) := by
          rw [← map_smul, ← map_smul, ← map_add]
          simp
        rw [e, h10] at hab
        have h2 : b = 0 := by simpa [h01, hw0.ne'] using congrArg Prod.snd hab
        subst h2
        have h1 := congrArg Prod.fst hab
        have hne := (hgood p.1 _ (hwε p.2).1).2.1.ne'
        simpa [hne] using h1
      exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ Φ p).toLinearMap)).1 hinj⟩
    have hGp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (Φ p) :=
      hG.isLocalDiffeomorphAt _ (hwε p.2).2
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => (hG.contMDiff.comp hΦd.contMDiff) y) ?_
    rw [mfderiv_comp p (hG.contMDiff.mdifferentiableAt (by simp)) hd.hasMFDerivAt.mdifferentiableAt,
      hd.hasMFDerivAt.mfderiv]
    have hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (Φ p)) := by
      rw [← hGp.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (hGp.mfderivToContinuousLinearEquiv (by simp)).bijective
    exact hb.comp hbij
  · simp only [comp_apply, hΦ1 p hp.le, hΦ1 q hq.le] at h
    have hwp : |w * p.2| < 1 := by have := (hwε p.2).2; rwa [clampParam_of_abs_le hp.le] at this
    have hwq : |w * q.2| < 1 := by have := (hwε q.2).2; rwa [clampParam_of_abs_le hq.le] at this
    obtain ⟨h2, k, hk⟩ := hG.injective _ _ hwp hwq h
    have h2' : p.2 = q.2 := mul_left_cancel₀ hw0.ne' h2
    refine ⟨h2', k, ?_⟩
    simp only [h2'] at hk
    have e := (hmono _ (by have := (hwε q.2).1; rwa [clampParam_of_abs_le hq.le] at this)).injective
      (a₁ := p.1) (a₂ := q.1 + k * (2 * π)) (by simp only [hφper]; linarith)
    linarith
  · simp [comp_apply, hΦ, clampParam, hφ, hσ0]
  · simpa [hΦ] using hφper s (w * clampParam t) 1
  · simp [hΦ, clampParam, hφ, hσ0]
  · simp only [comp_apply, hΦ1 p hp.le]
  · have hwp : |w * p.2| < ε := by have := (hwε p.2).1; rwa [clampParam_of_abs_le hp.le] at this
    simp only [comp_apply, hΦ1 p hp.le]
    constructor
    · intro hi
      obtain ⟨x, k, rfl, he⟩ := (hgood _ _ hwp).2.2 i hi
      rw [(hmono _ hwp).injective (a₁ := p.1) (a₂ := (x : ℝ) + k * (2 * π))
        (by simp only [hφx]; exact he)]
      exact (hLper _ _ k).2 x.2.2.choose_spec
    · intro hi
      set k := toIcoDiv Real.two_pi_pos 0 p.1 with hk
      have hr := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 p.1
      rw [zsmul_eq_mul, ← hk] at hr
      have hrmem := toIcoMod_mem_Ico Real.two_pi_pos 0 p.1
      rw [zero_add] at hrmem
      have hrL : toIcoMod Real.two_pi_pos 0 p.1 ∈ L i :=
        (hLper i _ k).1 (show _ + _ ∈ L i by rw [hr]; exact hi)
      set x : U := ⟨toIcoMod Real.two_pi_pos 0 p.1, hrmem, i, hrL⟩ with hx
      have e : φ (p.1, w * p.2) = σ x (w * p.2) + k * (2 * π) := by
        rw [← hφx x k, show (x : ℝ) + k * (2 * π) = p.1 from hr]
      rw [e, hG.periodic_int, hidxU x i hrL]
      exact hσmem x _ ((hgood 0 _ hwp).1 x)

end FloerAnalysis.Surgery
