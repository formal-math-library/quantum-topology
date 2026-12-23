/-
A Seifert fibration is a product over a pair of pants of regular points.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.RegularBand
import Canon.Bridge.Proofs.Manifold.OrientationLoop
import Canon.Manifold3.SeifertManifold
import Mathlib.Analysis.Convex.Gauge

/-!
# Products over pants

In an oriented 3-manifold a circle bundle over an annulus is trivial: the monodromy cannot be
inversion, which would give an orientation-reversing loop. The annulus with one hole is the union
of two such annuli, convex discs with holes, that meet in a segment, to which the plane retracts.

## Main results

* `Manifold3.exists_isTrivialPullback_annulus`: triviality over an embedded annulus.
* `Manifold3.SeifertFibration.exists_product_pants`: over an embedded pair of pants of regular
  points a Seifert fibration is a product.
-/

open Set Function Metric Topology
open scoped Manifold

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- Pulled back along an embedded annulus, a locally trivial map of an oriented 3-manifold with
fibre the circle is trivial. -/
theorem exists_isTrivialPullback_annulus (o : Manifold.Orientation (𝓡 3) M)
    {B : Type*} [TopologicalSpace B] {p : M → B} {f : ℂ → B}
    {γ : Circle × unitInterval → ℂ} (hγ : Continuous γ) (hγi : Injective γ)
    (hfi : InjOn f (range γ))
    (hloc : ∀ z ∈ range γ, ∃ A ∈ 𝓝 z, ∃ (Φ : M × ℂ → Circle) (Ψ : ℂ × Circle → M),
      IsTrivialPullback p f A Φ Ψ) :
    ∃ (Φ : M × ℂ → Circle) (Ψ : ℂ × Circle → M), IsTrivialPullback p f (range γ) Φ Ψ := by
  let w : ℝ × ℝ → ℂ := fun b =>
    γ (Circle.exp (2 * Real.pi * b.1), projIcc 0 1 zero_le_one b.2)
  have hw : Continuous w := hγ.comp ((by fun_prop : Continuous fun b : ℝ × ℝ =>
    Circle.exp (2 * Real.pi * b.1)).prodMk (continuous_projIcc.comp continuous_snd))
  have hper : ∀ s t, (f ∘ w) (s + 1, t) = (f ∘ w) (s, t) := fun s t => by
    simp [w, mul_add, Circle.exp_add]
  obtain ⟨J, P, hJ, hPc, hPp, hPJ, hPi, hPs⟩ := exists_twisted_param hper fun b => by
    obtain ⟨A, hA, Φ, Ψ, h⟩ := hloc (w b) (mem_range_self _)
    exact ⟨_, hw.continuousAt.preimage_mem_nhds hA, _, _, h.comp hw⟩
  rcases hJ with rfl | rfl
  · obtain ⟨e₀, he₀, hee⟩ := exists_descend_annulus hPc hPJ
    let j : (Circle × unitInterval) × Circle → M := fun q => e₀ ((q.1.1, (q.1.2 : ℝ)), q.2)
    have hjc : Continuous j := he₀.comp (((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
    have hlift : ∀ b : Circle × unitInterval, ∃ c : ℝ × ℝ,
        Circle.exp (2 * Real.pi * c.1) = b.1 ∧ c.2 = (b.2 : ℝ) ∧ w c = γ b := by
      rintro ⟨u, t⟩
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      refine ⟨(x / (2 * Real.pi), t), by field_simp, rfl, ?_⟩
      simp only [w, projIcc_val]
      congr 2
      field_simp
    have hjP : ∀ (b : Circle × unitInterval) (c : ℝ × ℝ),
        Circle.exp (2 * Real.pi * c.1) = b.1 → c.2 = (b.2 : ℝ) → ∀ v, j (b, v) = P (c, v) := by
      intro b c h1 h2 v
      simp only [j]
      rw [← h1, ← h2]
      exact hee c.1 c.2 v
    have hjp : ∀ q, p (j q) = f (γ q.1) := fun q => by
      obtain ⟨c, h1, h2, h3⟩ := hlift q.1
      rw [show q = (q.1, q.2) from rfl, hjP _ c h1 h2, hPp, Function.comp_apply, h3]
    let k : (Circle × unitInterval) × Circle → M × ℂ := fun q => (j q, γ q.1)
    have hk : IsClosedEmbedding k := by
      refine (hjc.prodMk (hγ.comp continuous_fst)).isClosedEmbedding ?_
      rintro ⟨b, v⟩ ⟨b', v'⟩ h
      obtain rfl : b = b' := hγi (congrArg Prod.snd h)
      obtain ⟨c, h1, h2, -⟩ := hlift b
      have h' := congrArg Prod.fst h
      simp only [hjP b c h1 h2] at h'
      rw [hPi c h']
    have hkr : range k = {x | x.2 ∈ range γ ∧ p x.1 = f x.2} := by
      ext ⟨x, z⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨q, hq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
        exact ⟨mem_range_self _, hjp q⟩
      · rintro ⟨⟨b, rfl⟩, hx⟩
        obtain ⟨c, h1, h2, h3⟩ := hlift b
        obtain ⟨v, hv⟩ := hPs c x (by rw [Function.comp_apply, h3]; exact hx)
        exact ⟨(b, v), Prod.ext ((hjP b c h1 h2 v).trans hv) rfl⟩
    have hkinv : ContinuousOn (invFun k) (range k) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hk.isEmbedding.toHomeomorph.symm.continuous).congr fun x => ?_
      obtain ⟨x, q, rfl⟩ := x
      rw [Set.domRestrict_apply, leftInverse_invFun hk.injective q]
      exact hk.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl
    have hγinv : ContinuousOn (invFun γ) (range γ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hγe := (hγ.isClosedEmbedding hγi).isEmbedding
      refine (hγe.toHomeomorph.symm.continuous).congr fun x => ?_
      obtain ⟨x, q, rfl⟩ := x
      rw [Set.domRestrict_apply, leftInverse_invFun hγi q]
      exact hγe.toHomeomorph.symm_apply_eq.2 rfl
    refine ⟨fun x => (invFun k x).2, fun q => j (invFun γ q.1, q.2), ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hkr]
      exact continuous_snd.comp_continuousOn hkinv
    · exact hjc.comp_continuousOn ((hγinv.comp continuousOn_fst fun q hq => hq.1).prodMk
        continuousOn_snd)
    · rintro _ ⟨b, rfl⟩ v
      simp only [leftInverse_invFun hγi b]
      exact hjp (b, v)
    · rintro _ ⟨b, rfl⟩ v
      simp only [leftInverse_invFun hγi b]
      exact congrArg Prod.snd (leftInverse_invFun hk.injective (b, v))
    · rintro x _ ⟨b, rfl⟩ hx
      obtain ⟨q, hq⟩ := hkr.symm.subset (show (x, γ b) ∈ _ from ⟨mem_range_self b, hx⟩)
      obtain rfl : q.1 = b := hγi (congrArg Prod.snd hq)
      simp only [← hq, leftInverse_invFun hk.injective q, leftInverse_invFun hγi q.1]
      exact congrArg Prod.fst hq
  · -- inversion would reverse the orientation along the annulus
    exfalso
    let τ : ℝ → ℝ := fun y => y / (4 * (1 + |y|))
    have hτi : ∀ y z, τ y = τ z → y = z := by
      intro y z h
      simp only [τ, div_eq_div_iff (show 4 * (1 + |y|) ≠ 0 by positivity)
        (show 4 * (1 + |z|) ≠ 0 by positivity)] at h
      rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz <;>
        simp only [abs_of_nonneg, abs_of_nonpos, hy, hz] at h <;> nlinarith
    have hτb : ∀ y, |τ y| < 1 / 4 := fun y => by
      simp only [τ, abs_div, abs_of_pos (show 0 < 4 * (1 + |y|) by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hτn : ∀ y, τ (-y) = -τ y := fun y => by simp [τ, neg_div]
    have hτc : Continuous τ := continuous_id.div (by fun_prop) fun y => by positivity
    have hτI : ∀ y, 1 / 2 + τ y ∈ Icc (0 : ℝ) 1 := fun y => by
      have := abs_lt.1 (hτb y)
      constructor <;> linarith
    let F : unitInterval × EuclideanSpace ℝ (Fin 3) → M := fun q =>
      P (((q.1 : ℝ) + τ (q.2 0), 1 / 2 + τ (q.2 1)), Circle.exp (τ (q.2 2)))
    refine o.false_of_reflected_loop F ?_ (fun u x x' h => ?_)
      (SphereDegree.coordReflection (2 : Fin 3)).toLinearIsometry.toContinuousLinearMap ?_ ?_
    · exact hPc.comp (by fun_prop)
    · have h0 := congrArg p h
      simp only [F] at h0 h
      rw [hPp, hPp] at h0
      have hcong := Prod.ext_iff.mp (hγi (hfi (mem_range_self _) (mem_range_self _) h0))
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hcong.1
      have hm' : τ (x 0) = τ (x' 0) + m := by
        refine mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_
        linarith
      have hb := abs_lt.1 (hτb (x 0))
      have hb' := abs_lt.1 (hτb (x' 0))
      have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
      have hm2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
      obtain rfl : m = 0 := by omega
      have e0 : x 0 = x' 0 := hτi _ _ (by simpa using hm')
      have e1 : x 1 = x' 1 := by
        have h2 := hcong.2
        simp only [projIcc_of_mem _ (hτI _), Subtype.mk.injEq, add_right_inj] at h2
        exact hτi _ _ h2
      simp only [e0, e1] at h
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hPi _ h)
      have hc := abs_lt.1 (hτb (x 2))
      have hc' := abs_lt.1 (hτb (x' 2))
      have hn1 : n < 1 := by
        exact_mod_cast (show (n : ℝ) < 1 by nlinarith [Real.two_le_pi])
      have hn2 : -1 < n := by
        exact_mod_cast (show (-1 : ℝ) < n by nlinarith [Real.two_le_pi])
      obtain rfl : n = 0 := by omega
      have e2 : x 2 = x' 2 := hτi _ _ (by simpa using hn)
      ext i
      fin_cases i <;> assumption
    · refine lt_of_eq_of_lt (SphereDegree.det_coordReflection (2 : Fin 3)) (by norm_num)
    · intro x
      simp only [F, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry,
        SphereDegree.coordReflection_apply, Set.Icc.coe_zero, Set.Icc.coe_one,
        if_neg (show ¬(0 : Fin 3) = 2 by decide), if_neg (show ¬(1 : Fin 3) = 2 by decide),
        if_true, zero_add, hτn, Circle.exp_neg]
      rw [add_comm (1 : ℝ), hPJ]

/-- A compact convex set of the plane without an open disc about a point whose closed disc lies
in the interior is an annulus. -/
theorem exists_annulus_of_convex {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K) {c : ℂ}
    {r : ℝ} (hr : 0 < r) (hball : closedBall c r ⊆ interior K) :
    ∃ γ : Circle × unitInterval → ℂ, Continuous γ ∧ Injective γ ∧ range γ = K \ ball c r := by
  set K' : Set ℂ := (Homeomorph.addLeft c) ⁻¹' K with hK'def
  have hK'0 : K' ∈ 𝓝 (0 : ℂ) := by
    refine (Homeomorph.addLeft c).continuous.continuousAt.preimage_mem_nhds ?_
    exact mem_interior_iff_mem_nhds.1 (by simpa using hball (mem_closedBall_self hr.le))
  have hK'c : Convex ℝ K' := hKc.translate_preimage_right c
  have hK'k : IsCompact K' := (Homeomorph.addLeft c).isCompact_preimage.2 hK
  have hg : Continuous (gauge K') := continuous_gauge hK'c hK'0
  have hgpos : ∀ u : Circle, 0 < gauge K' (u : ℂ) := fun u =>
    (gauge_pos (absorbent_nhds_zero hK'0)
      ((NormedSpace.isVonNBounded_iff ℝ).2 hK'k.isBounded)).2 (Circle.coe_ne_zero u)
  have hmem : ∀ (s : ℝ) (u : Circle), 0 ≤ s → (c + s • (u : ℂ) ∈ K ↔ s * gauge K' u ≤ 1) := by
    intro s u hs
    rw [← smul_eq_mul, ← gauge_smul_of_nonneg hs, gauge_le_one_iff_mem_closure hK'c hK'0,
      hK'k.isClosed.closure_eq]
    rfl
  have hlt : ∀ u : Circle, r < (gauge K' (u : ℂ))⁻¹ := fun u => by
    rw [lt_inv_comm₀ hr (hgpos u), ← one_div, lt_div_iff₀ hr, mul_comm, ← smul_eq_mul,
      ← gauge_smul_of_nonneg hr.le, gauge_lt_one_iff_mem_interior hK'c hK'0,
      ← Homeomorph.preimage_interior]
    refine hball ?_
    simp [dist_eq_norm, abs_of_pos hr, Circle.norm_coe]
  let s : Circle × unitInterval → ℝ := fun q =>
    r + (q.2 : ℝ) * ((gauge K' (q.1 : ℂ))⁻¹ - r)
  have hs : ∀ q, r ≤ s q := fun q =>
    le_add_of_nonneg_right (mul_nonneg q.2.2.1 (sub_nonneg.2 (hlt q.1).le))
  refine ⟨fun q => c + s q • (q.1 : ℂ), ?_, fun q q' h => ?_, ?_⟩
  · refine continuous_const.add (Continuous.smul (f := s) (g := fun q => (q.1 : ℂ)) ?_
      (continuous_subtype_val.comp continuous_fst))
    exact continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul
      (((hg.comp (continuous_subtype_val.comp continuous_fst)).inv₀
        fun q => (hgpos q.1).ne').sub continuous_const))
  · have h' := add_left_cancel h
    have hn := congrArg norm h'
    simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg
      (hr.le.trans (hs _))] at hn
    have hu : q.1 = q'.1 := by
      refine Subtype.ext ?_
      rw [hn] at h'
      exact smul_right_injective ℂ (hr.trans_le (hs q')).ne' h'
    refine Prod.ext hu (Subtype.ext ?_)
    simp only [s, hu] at hn
    exact mul_right_cancel₀ (sub_pos.2 (hlt q'.1)).ne' (add_left_cancel hn)
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(hmem _ _ (hr.le.trans (hs q))).2 ?_, ?_⟩
      · rw [← le_div_iff₀ (hgpos q.1), one_div]
        calc s q ≤ r + 1 * ((gauge K' (q.1 : ℂ))⁻¹ - r) := by
              simp only [s]
              gcongr
              · exact sub_nonneg.2 (hlt q.1).le
              · exact q.2.2.2
          _ = _ := by ring
      · simp [dist_eq_norm, abs_of_nonneg (hr.le.trans (hs q)), hs q, Circle.norm_coe]
    · rintro ⟨hzK, hzr⟩
      rw [mem_ball, dist_eq_norm, not_lt] at hzr
      have hn : 0 < ‖z - c‖ := hr.trans_le hzr
      let u : Circle := ⟨‖z - c‖⁻¹ • (z - c), by
        show ‖z - c‖⁻¹ • (z - c) ∈ sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
      have hz : c + ‖z - c‖ • (u : ℂ) = z := by
        show c + ‖z - c‖ • ‖z - c‖⁻¹ • (z - c) = z
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul, add_sub_cancel]
      have hle : ‖z - c‖ ≤ (gauge K' (u : ℂ))⁻¹ := by
        rw [← one_div, le_div_iff₀ (hgpos u), ← hmem _ _ hn.le, hz]
        exact hzK
      refine ⟨(u, ⟨(‖z - c‖ - r) / ((gauge K' (u : ℂ))⁻¹ - r),
        div_nonneg (sub_nonneg.2 hzr) (sub_pos.2 (hlt u)).le,
        (div_le_one (sub_pos.2 (hlt u))).2 (by linarith)⟩), ?_⟩
      have : s (u, ⟨(‖z - c‖ - r) / ((gauge K' (u : ℂ))⁻¹ - r),
          div_nonneg (sub_nonneg.2 hzr) (sub_pos.2 (hlt u)).le,
          (div_le_one (sub_pos.2 (hlt u))).2 (by linarith)⟩) = ‖z - c‖ := by
        simp only [s]
        rw [div_mul_cancel₀ _ (sub_pos.2 (hlt u)).ne', add_sub_cancel]
      simp only [this, hz]

/-- The centre of the hole of the annulus with one hole is `3/4`. -/
theorem holeCentre_one (j : Fin 1) : holeCentre 1 j = ((3 / 4 : ℝ) : ℂ) := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [holeCentre, show (1 / 2 : ℝ) + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2 = (3 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  simp

/-- The annulus with one hole, as a set of inequalities. -/
theorem mem_holedAnnulus_one {z : ℂ} :
    z ∈ holedAnnulus 1 ↔ ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - ((3 / 4 : ℝ) : ℂ)‖ := by
  simp [holedAnnulus, holeCentre_one, and_assoc, dist_eq_norm]

/-- The annulus with one hole is compact. -/
theorem isCompact_holedAnnulus_one : IsCompact (holedAnnulus 1) :=
  ((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball).diff
    (isOpen_iUnion fun _ => isOpen_ball)

/-- A locally trivial map of an oriented 3-manifold with fibre the circle is trivial over an
embedded annulus with one hole. -/
theorem exists_isTrivialPullback_pants (o : Manifold.Orientation (𝓡 3) M)
    {B : Type*} [TopologicalSpace B] {p : M → B} {f : ℂ → B} (hfi : InjOn f (holedAnnulus 1))
    (hloc : ∀ z ∈ holedAnnulus 1, ∃ A ∈ 𝓝 z, ∃ (Φ : M × ℂ → Circle) (Ψ : ℂ × Circle → M),
      IsTrivialPullback p f A Φ Ψ) :
    ∃ (Φ : M × ℂ → Circle) (Ψ : ℂ × Circle → M),
      IsTrivialPullback p f (holedAnnulus 1) Φ Ψ := by
  set c : ℂ := ((3 / 4 : ℝ) : ℂ) with hc
  let KL : Set ℂ := closedBall 0 2 ∩ {z | z.re ≤ 3 / 8}
  let KR : Set ℂ := closedBall 0 2 ∩ {z | 3 / 8 ≤ z.re}
  have hL : IsClosed {z : ℂ | z.re ≤ 3 / 8} := isClosed_le Complex.continuous_re continuous_const
  have hR : IsClosed {z : ℂ | 3 / 8 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have hb0 : closedBall (0 : ℂ) (1 / 4) ⊆ interior KL := fun z hz => by
    have hU : ball (0 : ℂ) 2 ∩ {w : ℂ | w.re < 3 / 8} ⊆ KL := fun w hw =>
      ⟨ball_subset_closedBall hw.1, le_of_lt (show w.re < 3 / 8 from hw.2)⟩
    refine interior_maximal hU
      (isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)) ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      linarith [mem_closedBall_zero_iff.1 hz]
    · show z.re < 3 / 8
      linarith [mem_closedBall_zero_iff.1 hz, Complex.re_le_norm z]
  have hbc : closedBall c (1 / 4) ⊆ interior KR := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hU : ball (0 : ℂ) 2 ∩ {w : ℂ | 3 / 8 < w.re} ⊆ KR := fun w hw =>
      ⟨ball_subset_closedBall hw.1, le_of_lt (show 3 / 8 < w.re from hw.2)⟩
    refine interior_maximal hU
      (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)) ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' z c
      have h34 : ‖c‖ = 3 / 4 := by simp [hc]
      linarith
    · show 3 / 8 < z.re
      have h : |z.re - 3 / 4| ≤ ‖z - c‖ := by
        simpa [hc] using Complex.abs_re_le_norm (z - c)
      linarith [(abs_le.1 (h.trans hz)).1]
  obtain ⟨γL, hLc, hLi, hLr⟩ := exists_annulus_of_convex
    ((isCompact_closedBall 0 2).inter_right hL)
    ((convex_closedBall 0 2).inter (convex_halfSpace_re_le _)) (by norm_num) hb0
  obtain ⟨γR, hRc, hRi, hRr⟩ := exists_annulus_of_convex
    ((isCompact_closedBall 0 2).inter_right hR)
    ((convex_closedBall 0 2).inter (convex_halfSpace_re_ge _)) (by norm_num) hbc
  have hfar : ∀ z : ℂ, z.re ≤ 3 / 8 → 1 / 4 ≤ ‖z - c‖ := fun z hz => by
    have h : |z.re - 3 / 4| ≤ ‖z - c‖ := by
      simpa [hc] using Complex.abs_re_le_norm (z - c)
    linarith [neg_le_abs (z.re - 3 / 4)]
  have hfar0 : ∀ z : ℂ, 3 / 8 ≤ z.re → 1 / 4 ≤ ‖z‖ := fun z hz => by
    linarith [Complex.re_le_norm z]
  have hAL : range γL = holedAnnulus 1 ∩ {z | z.re ≤ 3 / 8} := by
    rw [hLr]
    ext z
    simp only [mem_sdiff, mem_inter_iff, mem_closedBall_zero_iff, mem_ball_zero_iff,
      mem_ofPred_eq, not_lt, mem_holedAnnulus_one, ← hc]
    exact ⟨fun h => ⟨⟨h.1.1, h.2, hfar z h.1.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.1⟩⟩
  have hAR : range γR = holedAnnulus 1 ∩ {z | 3 / 8 ≤ z.re} := by
    rw [hRr]
    ext z
    simp only [mem_sdiff, mem_inter_iff, mem_closedBall_zero_iff, mem_ball, dist_eq_norm,
      mem_ofPred_eq, not_lt, mem_holedAnnulus_one, ← hc]
    exact ⟨fun h => ⟨⟨h.1.1, hfar0 z h.1.2, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.2⟩⟩
  have hsL : range γL ⊆ holedAnnulus 1 := hAL ▸ inter_subset_left
  have hsR : range γR ⊆ holedAnnulus 1 := hAR ▸ inter_subset_left
  obtain ⟨Φ₁, Ψ₁, h₁⟩ := exists_isTrivialPullback_annulus o hLc hLi (hfi.mono hsL)
    fun z hz => hloc z (hsL hz)
  obtain ⟨Φ₂, Ψ₂, h₂⟩ := exists_isTrivialPullback_annulus o hRc hRi (hfi.mono hsR)
    fun z hz => hloc z (hsR hz)
  set l : ℝ := √(4 - (3 / 8) ^ 2) with hl
  let ret : ℂ → ℂ := fun z => ⟨3 / 8, max (-l) (min l z.im)⟩
  have hretc : Continuous ret := by
    have h : ret = fun z => ((3 / 8 : ℝ) : ℂ) + ((max (-l) (min l z.im) : ℝ) : ℂ) * Complex.I := by
      funext z; apply Complex.ext <;> simp [ret]
    rw [h]
    fun_prop
  have hseg : ∀ z : ℂ, z ∈ range γL ∩ range γR ↔ z.re = 3 / 8 ∧ |z.im| ≤ l := by
    intro z
    have hn : z.re = 3 / 8 → (‖z‖ ≤ 2 ↔ |z.im| ≤ l) := fun hz => by
      rw [hl, Real.le_sqrt (abs_nonneg _) (by norm_num), sq_abs,
        ← pow_le_pow_iff_left₀ (norm_nonneg z) two_pos.le two_ne_zero, Complex.sq_norm,
        Complex.normSq_apply, hz]
      constructor <;> intro h <;> linarith
    rw [hAL, hAR]
    simp only [mem_inter_iff, mem_ofPred_eq, mem_holedAnnulus_one, ← hc]
    constructor
    · rintro ⟨⟨⟨h, -⟩, h1⟩, -, h2⟩
      exact ⟨le_antisymm h1 h2, (hn (le_antisymm h1 h2)).1 h⟩
    · rintro ⟨hz, hi⟩
      have h : ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - c‖ :=
        ⟨(hn hz).2 hi, hfar0 z hz.ge, hfar z hz.le⟩
      exact ⟨⟨h, hz.le⟩, h, hz.ge⟩
  obtain ⟨Φ, Ψ, hΦ, -, -⟩ := h₁.exists_glue h₂ (isCompact_range hLc).isClosed
    (isCompact_range hRc).isClosed hretc.continuousOn
    (fun z _ => (hseg _).2 ⟨rfl, abs_le.2 ⟨le_max_left _ _, max_le
      (by linarith [Real.sqrt_nonneg (4 - (3 / 8 : ℝ) ^ 2)]) (min_le_left _ _)⟩⟩)
    fun z hz => by
      obtain ⟨hz1, hz2⟩ := (hseg z).1 hz
      obtain ⟨hz3, hz4⟩ := abs_le.1 hz2
      exact Complex.ext hz1.symm (by simp [ret, min_eq_right hz4, max_eq_right hz3])
  refine ⟨Φ, Ψ, hΦ.mono fun z hz => ?_⟩
  rcases le_total z.re (3 / 8) with h | h
  · exact Or.inl (hAL.symm.subset ⟨hz, h⟩)
  · exact Or.inr (hAR.symm.subset ⟨hz, h⟩)

/-- **Over pants of regular points a Seifert fibration of an oriented 3-manifold is a product.** -/
theorem SeifertFibration.exists_product_pants (S : SeifertFibration M)
    (o : Manifold.Orientation (𝓡 3) M) {f : ℂ → Quotient S.fibres} (hf : Continuous f)
    (hfi : InjOn f (holedAnnulus 1)) (hreg : MapsTo f (holedAnnulus 1) S.regularPart) :
    ∃ j : holedAnnulus 1 × Circle → M, IsClosedEmbedding j ∧
      (∀ q, S.fibreMk (j q) = f q.1) ∧ range j = S.fibreMk ⁻¹' (f '' holedAnnulus 1) := by
  obtain ⟨Φ, Ψ, h⟩ := exists_isTrivialPullback_pants o (p := S.fibreMk) hfi fun z hz => by
    obtain ⟨A, hA, Φ, Ψ, h⟩ := S.exists_isTrivialPullback_nhds (hreg hz)
    exact ⟨_, hf.continuousAt.preimage_mem_nhds hA, _, _, h.comp hf⟩
  have : CompactSpace (holedAnnulus 1) :=
    isCompact_iff_compactSpace.1 isCompact_holedAnnulus_one
  let j : holedAnnulus 1 × Circle → M := fun q => Ψ ((q.1 : ℂ), q.2)
  have hjp : ∀ q, S.fibreMk (j q) = f q.1 := fun q => h.proj_param _ q.1.2 _
  have hjc : Continuous j := h.continuousOn_param.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun q => ⟨q.1.2, trivial⟩
  refine ⟨j, hjc.isClosedEmbedding fun q q' hqq => ?_, hjp, ?_⟩
  · have h1 : q.1 = q'.1 := Subtype.ext
      (hfi q.1.2 q'.1.2 (by rw [← hjp, ← hjp, hqq]))
    refine Prod.ext h1 ?_
    rw [← h.coord_param _ q.1.2 q.2, ← h.coord_param _ q'.1.2 q'.2]
    show Φ (j q, _) = Φ (j q', _)
    rw [hqq, h1]
  · ext x
    refine ⟨fun ⟨q, hq⟩ => ⟨q.1, q.1.2, by rw [← hjp, hq]⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    exact ⟨(⟨z, hz⟩, Φ (x, z)), h.param_coord x z hz hzx.symm⟩

end Manifold3
