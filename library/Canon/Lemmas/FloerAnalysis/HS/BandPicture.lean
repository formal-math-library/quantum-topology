/-
The two bigons of a circle and its small translate in a band.
-/
import Canon.Lemmas.FloerAnalysis.HS.LocalPicture
import Canon.Lemmas.FloerAnalysis.HS.RoundRegions
import Canon.Lemmas.FloerAnalysis.HS.StraighteningCoordinates
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc

/-!
# A thin pair in a band

Where the first family meets a band in its core and the second in the graph of a multiple of
the sine, the strip holds two bigons, one on each side of the core.  At one of the two crossings
they are the first and third quarters of a positive chart, at the other the second and fourth,
whatever the orientation of the band.

## Main result

* `FloerAnalysis.HS.exists_bandPicture`: the piece of a band.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.HS

/-- The bigon of the plane of band coordinates on one side of the core: the graph of `c sin`
between two consecutive zeros and the axis, the height being the real part. -/
theorem exists_bigon {c : ℝ} (hc : c ≠ 0) (side : Bool) :
    ∃ φ : ℝ, (φ = 0 ∨ φ = π) ∧
      (∀ s t : ℝ, (if side then 0 < t ∧ t < c * Real.sin s else t < 0 ∧ c * Real.sin s < t) →
        ∃ k : ℤ, φ < s - k * (2 * π) ∧ s - k * (2 * π) < φ + π) ∧
      (∀ s, φ < s → s < φ + π → if side then 0 < c * Real.sin s else c * Real.sin s < 0) ∧
      Nonempty ({z : ℂ | φ < z.im ∧ z.im < φ + π ∧
        if side then 0 < z.re ∧ z.re < c * Real.sin z.im
        else z.re < 0 ∧ c * Real.sin z.im < z.re} ≃ₜ ball (0 : ℂ) 1) := by
  set φ : ℝ := if (0 < c ↔ side = true) then 0 else π with hφ
  have hφcases : φ = 0 ∨ φ = π := by rw [hφ]; split_ifs <;> simp
  have hsign : ∀ s, φ < s → s < φ + π →
      if side then 0 < c * Real.sin s else c * Real.sin s < 0 := by
    intro s h1 h2
    have hpos : φ = 0 → 0 < Real.sin s := fun h =>
      Real.sin_pos_of_pos_of_lt_pi (h.ge.trans_lt h1)
          (h2.trans_le (add_le_of_nonpos_of_le h.le le_rfl))
    have hneg : φ = π → Real.sin s < 0 := fun h => by
      have := Real.sin_pos_of_pos_of_lt_pi (x := s - π) (sub_pos.2 (h.ge.trans_lt h1))
          ((sub_lt_iff_lt_add.2 h2).trans_eq h)
      rw [Real.sin_sub_pi] at this
      exact sub_pos.1 (sub_pos.1 (this.trans_le (le_sub_iff_add_le'.2 le_rfl)))
    by_cases hiff : (0 < c ↔ side = true)
    · have h := hpos (by simp only [hφ, if_pos hiff])
      cases side <;> simp at hiff ⊢
      · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne hiff hc) h
      · exact mul_pos hiff h
    · have h := hneg (by simp only [hφ, if_neg hiff])
      cases side <;> simp at hiff ⊢
      · exact mul_neg_of_pos_of_neg hiff h
      · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne hiff hc) h
  refine ⟨φ, hφcases, fun s t hst => ?_, hsign, ?_⟩
  · obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos s φ
    rw [zsmul_eq_mul] at hk
    refine ⟨k, lt_of_le_of_ne hk.1 fun he => ?_, lt_of_not_ge fun hge => ?_⟩
    · have h0 : Real.sin s = 0 := by
        rw [show s = φ + k * (2 * π) from le_antisymm (sub_le_iff_le_add.1 he.ge)
            (le_sub_iff_add_le.1 he.le), Real.sin_add_int_mul_two_pi]
        rcases hφcases with h | h <;> simp [h]
      cases side <;> simp [h0] at hst <;> exact hst.1.not_ge hst.2.le
    · set u := s - k * (2 * π) with hu
      have hsu : Real.sin s = Real.sin u := by
        rw [hu, Real.sin_sub_int_mul_two_pi]
      rw [hsu] at hst
      rcases hge.eq_or_lt with he | hlt'
      · have h0 : Real.sin u = 0 := by rw [← he]; rcases hφcases with h | h <;> simp [h]
        cases side <;> simp [h0] at hst <;> exact hst.1.not_ge hst.2.le
      · have h2 := hsign (u - π) (lt_sub_iff_add_lt.2 hlt') (by linarith [hk.2])
        rw [Real.sin_sub_pi] at h2
        cases side <;> simp at hst h2 <;> nlinarith
  · set clamp : ℝ → ℝ := fun y => max φ (min (φ + π) y)
    have hsin0 : Real.sin φ = 0 ∧ Real.sin (φ + π) = 0 := by
      rcases hφcases with h | h <;> simp [h]
    set R : Set ℂ := {z | φ < z.im ∧ z.im < φ + π ∧
      if side then 0 < z.re ∧ z.re < c * Real.sin z.im else z.re < 0 ∧ c * Real.sin z.im < z.re}
    have hclamp : ∀ y, φ < y → y < φ + π → clamp y = y := fun y h1 h2 => by
      simp only [clamp, min_eq_right h2.le, max_eq_right h1.le]
    have hend : ∀ y, ¬ (φ < y ∧ y < φ + π) → Real.sin (clamp y) = 0 := by
      intro y hy
      rcases le_or_gt y φ with h | h
      · rw [show clamp y = φ by simp only [clamp]; exact max_eq_left ((min_le_right _ _).trans h)]
        exact hsin0.1
      · have h' : φ + π ≤ y := not_lt.1 fun h' => hy ⟨h, h'⟩
        rw [show clamp y = φ + π by
          simp only [clamp, min_eq_left h']; exact max_eq_right (by linarith [Real.pi_pos])]
        exact hsin0.2
    set f : ℝ → ℝ := fun y => if side then 0 else c * Real.sin (clamp y)
    set g : ℝ → ℝ := fun y => if side then c * Real.sin (clamp y) else 0
    have hfc : Continuous f ∧ Continuous g := by
      cases side <;> simp only [f, g, ↓reduceIte, Bool.false_eq_true, clamp] <;>
        exact ⟨by fun_prop, by fun_prop⟩
    have hmem : ∀ z : ℂ, z ∈ R ↔ f z.im < z.re ∧ z.re < g z.im := by
      intro z
      by_cases hz : φ < z.im ∧ z.im < φ + π
      · cases side <;> simp [R, f, g, hclamp _ hz.1 hz.2, hz.1, hz.2, and_comm]
      · refine iff_of_false (fun h => hz ⟨h.1, h.2.1⟩) ?_
        cases side <;> simp [f, g, hend _ hz] <;> intros <;> linarith
    have hconn : IsPreconnected R := by
      have himage : R = (fun q : ℝ × ℝ =>
          (⟨q.2 * (c * Real.sin q.1), q.1⟩ : ℂ)) '' (Ioo φ (φ + π) ×ˢ Ioo (0 : ℝ) 1) := by
        ext z
        constructor
        · rintro ⟨h1, h2, h3⟩
          have h4 := hsign _ h1 h2
          refine ⟨(z.im, z.re / (c * Real.sin z.im)), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
          · cases side <;> simp at h3 h4
            · exact ⟨div_pos_of_neg_of_neg h3.1 h4, (div_lt_one_of_neg h4).2 h3.2⟩
            · exact ⟨div_pos h3.1 h4, (div_lt_one h4).2 h3.2⟩
          · have hne : c * Real.sin z.im ≠ 0 := by
              cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at h4
              exacts [h4.ne, h4.ne']
            exact Complex.ext (div_mul_cancel₀ _ hne) rfl
        · rintro ⟨⟨s, x⟩, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
          have h5 := hsign s h1 h2
          refine ⟨h1, h2, ?_⟩
          cases side <;> simp at h5 ⊢ <;> constructor <;> nlinarith
      rw [himage]
      refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ ?_
      exact (Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) continuous_fst)).continuousOn
    refine nonempty_homeomorph_between hfc.1 hfc.2 hmem ?_ hconn
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |c| + 2 * π)).subset ?_)
    · have h := hsign (φ + π / 2) (lt_add_of_pos_right _ (div_pos Real.pi_pos zero_lt_two))
        (add_lt_add_of_le_of_lt le_rfl (half_lt_self Real.pi_pos))
      refine ⟨⟨c * Real.sin (φ + π / 2) / 2, φ + π / 2⟩, by simp [Real.pi_pos],
        by simp; exact Real.pi_pos, ?_⟩
      cases side <;> simp at h ⊢ <;> (try constructor) <;> linarith
    · rintro z ⟨h1, h2, h3⟩
      rw [mem_closedBall_zero_iff]
      have hn := Complex.norm_le_abs_re_add_abs_im z
      have hre : |z.re| ≤ |c| := by
        have hb : |c * Real.sin z.im| ≤ |c| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        rw [abs_le] at hb ⊢
        cases side <;> simp at h3 <;> constructor <;> linarith
      have him : |z.im| ≤ 2 * π := by
        rw [abs_le]
        rcases hφcases with h | h <;> constructor <;> linarith [Real.pi_pos]
      exact hn.trans (add_le_add hre him)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {G : ℝ × ℝ → S} {c : ℝ} {d : ℕ} {a b : Fin d → Set S}

/-- **A band.**  Where the first family is the core and the second the graph of `c sin` there are
two bigons between them; `true` names that on the positive side, and the crossing at which both
are odd quarters is named `false`. -/
theorem exists_bandPicture (hG : Isotopy.IsBand G) (hc : c ≠ 0) (hc1 : |c| < 1)
    (ha : ∀ q : ℝ × ℝ, |q.2| < 1 → (G q ∈ curveUnion a ↔ q.2 = 0))
    (hb : ∀ q : ℝ × ℝ, |q.2| < 1 → (G q ∈ curveUnion b ↔ q.2 = c * Real.sin q.1)) :
    ∃ P : LocalPicture a b Bool Bool Bool,
      P.support = G '' {q | |q.2| < 1} ∧
      (∀ s, P.region s = G '' {q | if s then 0 < q.2 ∧ q.2 < c * Real.sin q.1
        else q.2 < 0 ∧ c * Real.sin q.1 < q.2}) ∧
      (∀ s j, P.quarter s j = if s then ![some true, none, some false, none] j
        else ![none, some true, none, some false] j) ∧
      ∀ s, ∃ q : ℝ × ℝ, q.2 = 0 ∧ Real.sin q.1 = 0 ∧ P.crossing s = G q := by
  classical
  set strip : Set (ℝ × ℝ) := {q | |q.2| < 1}
  have hstrip : IsOpen strip := isOpen_lt continuous_snd.abs continuous_const
  have hopen : ∀ U ⊆ strip, IsOpen U → IsOpen (G '' U) := fun U hU ho =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt ho fun q hq =>
      hG.isLocalDiffeomorphAt q (hU hq)
  have hsin : ∀ s, |c * Real.sin s| < 1 := fun s => by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hc1
  set reg : Bool → Set (ℝ × ℝ) := fun side =>
    {q | if side then 0 < q.2 ∧ q.2 < c * Real.sin q.1 else q.2 < 0 ∧ c * Real.sin q.1 < q.2}
  have hregstrip : ∀ side, reg side ⊆ strip := fun side q hq => by
    have hb' := abs_lt.1 (hsin q.1)
    show |q.2| < 1
    refine abs_lt.2 ?_
    cases side <;> simp [reg] at hq <;> constructor <;> linarith
  have hregopen : ∀ side, IsOpen (reg side) := fun side => by
    cases side <;> simp only [reg, ↓reduceIte, Bool.false_eq_true] <;>
      exact IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
        (isOpen_lt (by fun_prop) (by fun_prop))
  -- one representative of a point up to the period
  have hmemimage : ∀ {U : Set (ℝ × ℝ)}, U ⊆ strip →
      (∀ (s t : ℝ) (k : ℤ), (s, t) ∈ U → (s + k * (2 * π), t) ∈ U) →
      ∀ {q : ℝ × ℝ}, q ∈ strip → (G q ∈ G '' U ↔ q ∈ U) := by
    intro U hU hper q hq
    refine ⟨?_, mem_image_of_mem G⟩
    rintro ⟨p, hp, he⟩
    obtain ⟨h2, k, hk⟩ := hG.injective p q (hU hp) hq he
    have := hper p.1 p.2 (-k) (by simpa using hp)
    convert this using 1
    exact Prod.ext (by push_cast; linarith) h2.symm
  have hregper : ∀ side (s t : ℝ) (k : ℤ), (s, t) ∈ reg side →
      (s + k * (2 * π), t) ∈ reg side := fun side s t k hq => by
    cases side <;> simpa [reg, Real.sin_add_int_mul_two_pi] using hq
  have hoff : ∀ {q : ℝ × ℝ}, q ∈ strip →
      (G q ∈ offCurves a b ↔ q.2 ≠ 0 ∧ q.2 ≠ c * Real.sin q.1) := fun {q} hq => by
    show ¬ (G q ∈ curveUnion a ∨ G q ∈ curveUnion b) ↔ _
    rw [ha q hq, hb q hq]
    tauto
  -- the host of each side
  set zone : Bool → Set (ℝ × ℝ) := fun side =>
    {q | if side then 0 < q.2 ∧ q.2 < 1 else -1 < q.2 ∧ q.2 < 0}
  have hzone : ∀ side, zone side ⊆ strip := fun side q hq => by
    show |q.2| < 1
    refine abs_lt.2 ?_
    cases side <;> simp [zone] at hq <;> constructor <;> linarith
  set host : Bool → Set (ℝ × ℝ) := fun side =>
    {q | if side then max 0 (c * Real.sin q.1) < q.2 ∧ q.2 < 1
      else -1 < q.2 ∧ q.2 < min 0 (c * Real.sin q.1)}
  have hhostzone : ∀ side, host side ⊆ zone side := fun side q hq => by
    cases side <;> simp [host, zone] at hq ⊢ <;> obtain ⟨h1, h2⟩ := hq
    · exact ⟨h1, h2.1⟩
    · exact ⟨h1.1, h2⟩
  have hhost : ∀ side, IsPreconnected (host side) := by
    intro side
    set lo : ℝ → ℝ := fun s => if side then max 0 (c * Real.sin s) else -1
    set hi : ℝ → ℝ := fun s => if side then 1 else min 0 (c * Real.sin s)
    have hlohi : ∀ s, lo s < hi s := fun s => by
      have := abs_lt.1 (hsin s)
      cases side <;> simp [lo, hi] <;> linarith
    have himage : host side =
        (fun p : ℝ × ℝ => (p.1, lo p.1 + p.2 * (hi p.1 - lo p.1))) '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
      ext q
      have hpos := sub_pos.2 (hlohi q.1)
      constructor
      · intro hq
        refine ⟨(q.1, (q.2 - lo q.1) / (hi q.1 - lo q.1)), ⟨trivial, ?_⟩, ?_⟩
        · have hq' : lo q.1 < q.2 ∧ q.2 < hi q.1 := by cases side <;> exact hq
          refine ⟨div_pos (by linarith) hpos, ?_⟩
          rw [div_lt_one hpos]
          linarith
        · exact Prod.ext rfl (by simp only; rw [div_mul_cancel₀ _ hpos.ne']; ring)
      · rintro ⟨⟨s, x⟩, ⟨-, h0, h1⟩, rfl⟩
        simp only at hpos ⊢
        have : lo s < lo s + x * (hi s - lo s) ∧ lo s + x * (hi s - lo s) < hi s :=
          ⟨by nlinarith, by nlinarith⟩
        cases side <;> exact this
    rw [himage]
    refine (isPreconnected_univ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
    cases side <;> simp only [lo, hi, ↓reduceIte, Bool.false_eq_true] <;> fun_prop
  -- the orientation of the band is constant
  set ψ : ℂ → S := fun z => G (z.re, z.im)
  have hψs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ :=
    hG.contMDiff.comp Complex.equivRealProdCLM.contDiff.contMDiff
  set D : ℂ → ℝ := fun z => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z : ℂ →L[ℝ] ℂ).det
  set V : Set ℂ := {z | |z.im| < 1}
  have hV : IsOpen V := isOpen_lt Complex.continuous_im.abs continuous_const
  have hinjd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z) := by
    intro z hz
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (z.re, z.im)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) Complex.equivRealProdCLM z) :=
      mfderiv_comp z (hG.contMDiff.mdifferentiableAt (by simp))
        (Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt)
    rw [h1, mfderiv_eq_fderiv, Complex.equivRealProdCLM.fderiv]
    exact (hG.bandDeriv_injective (p := (z.re, z.im)) hz).comp Complex.equivRealProdCLM.injective
  have hD0 : ∀ z ∈ V, D z ≠ 0 := fun z hz h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 (hinjd z hz (hv.trans (map_zero _).symm))
  have hDsign : ∀ z ∈ V, (0 < D z ↔ 0 < D 0) := by
    have hVc : IsPreconnected V := by
      have : V = Complex.imLm ⁻¹' Ioo (-1 : ℝ) 1 := by ext z; simp [V, abs_lt]
      exact this ▸ ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.imLm).isPreconnected
    have hco : ContinuousOn (fun z => decide (0 < D z)) V := by
      intro z hz
      refine ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.congr (f := fun _ => decide (0 < D z)) ?_
      filter_upwards [eventually_det_sign hV hψs.contMDiffOn hinjd hz] with w hw
      exact decide_eq_decide.2 hw.symm
    exact fun z hz => decide_eq_decide.1 (hVc.constant hco hz (by simp [V]))
  -- the crossings
  set φ₁ : ℝ := if (0 < c ↔ 0 < D 0) then 0 else π
  set P : Bool → ℝ := fun s => if s then φ₁ else φ₁ + π
  set σ : Bool → ℝ := fun s => if s then -1 else 1
  have hPsin : ∀ s, Real.sin (P s) = 0 := fun s => by
    simp only [P, φ₁]; split_ifs <;> simp
  have hPcos : ∀ s, 0 < D 0 * (σ s * -(c * Real.cos (P s))) := fun s => by
    have hD := hD0 0 (by simp [V])
    simp only [P, φ₁, σ]
    by_cases hiff : (0 < c ↔ 0 < D 0)
    · have hpos : 0 < D 0 * c := by
        rcases hD.lt_or_gt with hl | hl
        · exact mul_pos_of_neg_of_neg hl
            (lt_of_le_of_ne (not_lt.1 fun h => (hiff.1 h).not_gt hl) hc)
        · exact mul_pos hl (hiff.2 hl)
      cases s <;> simp [if_pos hiff] <;> nlinarith
    · have hneg : D 0 * c < 0 := by
        rcases hD.lt_or_gt with hl | hl
        · exact mul_neg_of_neg_of_pos hl (lt_of_not_ge fun h => hiff
            ⟨fun h' => absurd h' h.not_gt, fun h' => absurd h' hl.not_gt⟩)
        · exact mul_neg_of_pos_of_neg hl
            (lt_of_le_of_ne (not_lt.1 fun h => hiff ⟨fun _ => hl, fun _ => h⟩) hc)
      cases s <;> simp [if_neg hiff] <;> nlinarith
  set O : Bool → Set ℂ := fun s => {z | |z.im| < 1 ∧ |z.re - P s| < 1}
  have hOopen : ∀ s, IsOpen (O s) := fun s => (hV.inter
    (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const))
  have hOinj : ∀ s, InjOn ψ (O s) := fun s z hz w hw he => by
    have := hG.eq_of_abs_lt (p := (z.re, z.im)) (q := (w.re, w.im)) hz.1 hw.1 he (by
      have := abs_lt.1 hz.2; have := abs_lt.1 hw.2
      rw [abs_lt]; constructor <;> simp only <;> linarith [Real.two_le_pi])
    exact Complex.ext (congrArg Prod.fst this) (congrArg Prod.snd this)
  set F : Bool → ℂ → ℂ := fun s z =>
    ((σ s * (z.im - c * Real.sin z.re) : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
  have hFd : ∀ s, ContDiff ℝ ∞ (F s) := fun s =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Complex.imCLM.contDiff.sub
      (contDiff_const.mul (Real.contDiff_sin.comp Complex.reCLM.contDiff))))).add
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)
  have hFdet : ∀ s, (fderiv ℝ (F s) (P s : ℂ)).det = σ s * -(c * Real.cos (P s)) := by
    intro s
    have h1 : HasFDerivAt (F s)
        (Complex.reCLM.smulRight ((σ s * -(c * Real.cos (P s)) : ℝ) : ℂ) +
          Complex.imCLM.smulRight ((σ s : ℂ) + Complex.I)) (P s : ℂ) := by
      have hu := ((Complex.imCLM.hasFDerivAt (x := (P s : ℂ))).sub
        (((Complex.reCLM.hasFDerivAt (x := (P s : ℂ))).sin).const_mul c)).const_mul (σ s)
      refine ((Complex.ofRealCLM.hasFDerivAt.comp _ hu).add
        ((Complex.ofRealCLM.hasFDerivAt.comp _ Complex.imCLM.hasFDerivAt).mul_const
          Complex.I)).congr_fderiv ?_
      ext v
      simp [Complex.real_smul]
      ring
    rw [h1.fderiv, det_reCLM_smulRight_add]
    simp [-Complex.ofReal_cos, -Complex.ofReal_mul, -Complex.ofReal_neg]
  have hchart : ∀ s, ∃ (Ψ : OpenPartialHomeomorph S ℂ) (r : ℝ), 0 < r ∧
      IsStraightening 1 (ψ (P s : ℂ)) Ψ ∧
      ∀ x ∈ Ψ.source, ∃ z ∈ O s, z ∈ O s ∧ ψ z = x ∧ Ψ x = (r⁻¹ : ℝ) • F s z := by
    intro s
    have hmem : (P s : ℂ) ∈ O s := by simp [O]
    refine exists_straightening_coordinates (hOopen s) hψs.contMDiffOn (hOinj s) hmem
      (hFd s) (Complex.ext (by simp [F, hPsin, Complex.sin_ofReal_re]) (by simp [F])) ?_
      ((hOopen s).mem_nhds hmem)
    rw [hFdet]
    have hsame := hDsign (P s : ℂ) hmem.1
    have hne := hD0 (P s : ℂ) hmem.1
    have hpos := hPcos s
    rcases hne.lt_or_gt with h1 | h1
    · have h2 : D 0 < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h => (hsame.2 h).not_gt h1) (hD0 0 (by simp [V]))
      exact mul_pos_of_neg_of_neg h1 (by nlinarith)
    · exact mul_pos h1 (by nlinarith [hsame.1 h1])
  choose Ψ r hr hΨ hsrc using hchart
  have hsrc' : ∀ s, ∀ x ∈ (Ψ s).source, ∃ q : ℝ × ℝ, q ∈ strip ∧ G q = x ∧
      (Ψ s x).re = (r s)⁻¹ * (σ s * (q.2 - c * Real.sin q.1)) ∧ (Ψ s x).im = (r s)⁻¹ * q.2 := by
    intro s x hx
    obtain ⟨z, hz, -, rfl, hval⟩ := hsrc s x hx
    exact ⟨(z.re, z.im), hz.1, rfl, by simp [hval, F, Complex.sin_ofReal_re], by simp [hval, F]⟩
  choose φ₀ hφ₀ hrep hsgn hhomeo using fun side => exists_bigon hc side
  refine ⟨{
    support := G '' strip
    region := fun side => G '' reg side
    region_mem := fun side => ?_
    region_injective := ?_
    disc := fun side => ?_
    zone := fun side => G '' zone side
    isOpen_zone := fun side => hopen _ (hzone side) ?_
    zone_subset := fun side => image_mono (hzone side)
    zone_eq := ?_
    region_subset := ?_
    exists_zone := ?_
    host := fun side => G '' host side
    isPreconnected_host := fun side => (hhost side).image _ hG.contMDiff.continuous.continuousOn
    host_subset := ?_
    mem_host := ?_
    crossing := fun s => ψ (P s : ℂ)
    crossing_injective := ?_
    crossing_mem := fun s => ?_
    exists_crossing := ?_
    chart := Ψ
    straightening := hΨ
    source_subset := fun s x hx => ?_
    axes := ?_
    quarter := fun s j => if s then ![some true, none, some false, none] j
      else ![none, some true, none, some false] j
    quarter_iff := ?_ }, rfl, fun s => rfl, fun s j => rfl,
    fun s => ⟨(P s, 0), rfl, hPsin s, rfl⟩⟩
  · set R₀ : Set ℂ := {z | φ₀ side < z.im ∧ z.im < φ₀ side + π ∧
      if side then 0 < z.re ∧ z.re < c * Real.sin z.im else z.re < 0 ∧ c * Real.sin z.im < z.re}
    set sw : ℂ → ℝ × ℝ := fun z => (z.im, z.re)
    have hswc : Continuous sw := Complex.continuous_im.prodMk Complex.continuous_re
    have heq : G '' reg side = (G ∘ sw) '' R₀ := by
      refine Subset.antisymm ?_ (image_subset_iff.2 fun z hz => ⟨sw z, hz.2.2, rfl⟩)
      rintro _ ⟨⟨s, t⟩, hq, rfl⟩
      obtain ⟨k, hk⟩ := hrep side s t hq
      have := hregper side s t (-k) hq
      refine ⟨⟨t, s - k * (2 * π)⟩, ⟨hk.1, hk.2, ?_⟩, ?_⟩
      · simpa [reg, Real.sin_sub_int_mul_two_pi] using hq
      · simpa [sw, sub_eq_add_neg] using hG.periodic_int (-k) s t
    obtain ⟨e⟩ := hhomeo side
    have : PreconnectedSpace R₀ := by
      have : PreconnectedSpace (ball (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
      exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
    have hR₀ : IsPreconnected R₀ := isPreconnected_iff_preconnectedSpace.2 this
    refine mem_regions_of_closure_subset (hopen _ (hregstrip side) (hregopen side))
      (heq ▸ hR₀.image _ (hG.contMDiff.continuous.comp hswc).continuousOn)
      (heq ▸ (Set.Nonempty.image _ ⟨_, (e.symm ⟨0, mem_ball_self one_pos⟩).2⟩)) ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      rw [hoff (hregstrip side hq)]
      cases side <;> simp [reg] at hq <;> constructor <;> intro h <;> linarith
    · set C₀ : Set (ℝ × ℝ) := Icc (φ₀ side) (φ₀ side + π) ×ˢ Icc (-|c|) |c| ∩
        {q | if side then 0 ≤ q.2 ∧ q.2 ≤ c * Real.sin q.1
          else q.2 ≤ 0 ∧ c * Real.sin q.1 ≤ q.2}
      have hC : IsCompact C₀ := (isCompact_Icc.prod isCompact_Icc).inter_right (by
        cases side <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          exact IsClosed.and (isClosed_le (by fun_prop) (by fun_prop))
            (isClosed_le (by fun_prop) (by fun_prop)))
      have hsub : sw '' R₀ ⊆ C₀ := by
        rintro _ ⟨z, ⟨h1, h2, h3⟩, rfl⟩
        have hb' : |c * Real.sin z.im| ≤ |c| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        rw [abs_le] at hb'
        refine ⟨⟨⟨h1.le, h2.le⟩, ?_⟩, ?_⟩
        · cases side <;> simp [sw] at h3 ⊢ <;> constructor <;> linarith
        · cases side <;> simp [sw] at h3 ⊢ <;> exact ⟨h3.1.le, h3.2.le⟩
      have hcl : closure (G '' reg side) ⊆ G '' C₀ := by
        rw [heq, image_comp]
        exact closure_minimal (image_mono hsub) (hC.image hG.contMDiff.continuous).isClosed
      intro x hx
      obtain ⟨q, hq, rfl⟩ := hcl hx
      have hqs : q ∈ strip :=
        show |q.2| < 1 from abs_lt.2 ⟨by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩
      by_cases hreg : q ∈ reg side
      · exact Or.inl (mem_image_of_mem G hreg)
      · refine Or.inr fun h => hreg ?_
        obtain ⟨h1, h2⟩ := (hoff hqs).1 h
        have h3 := hq.2
        cases side <;> simp [reg] at h3 ⊢
        · exact ⟨lt_of_le_of_ne h3.1 h1, lt_of_le_of_ne h3.2 h2.symm⟩
        · exact ⟨lt_of_le_of_ne h3.1 h1.symm, lt_of_le_of_ne h3.2 h2⟩
  · intro side side' he
    obtain ⟨e⟩ := hhomeo side
    obtain ⟨z, hz⟩ := e.symm ⟨0, mem_ball_self one_pos⟩
    have hq : ((z.im, z.re) : ℝ × ℝ) ∈ reg side := hz.2.2
    have hq' := (hmemimage (hregstrip side') (hregper side') (hregstrip side hq)).1
      ((Set.ext_iff.1 he _).1 (mem_image_of_mem G hq))
    cases side <;> cases side' <;> simp [reg] at hq hq' ⊢ <;> linarith
  · obtain ⟨e⟩ := hhomeo side
    set sw : ℂ → ℝ × ℝ := fun z => (z.im, z.re)
    set R₀ : Set ℂ := {z | φ₀ side < z.im ∧ z.im < φ₀ side + π ∧
      if side then 0 < z.re ∧ z.re < c * Real.sin z.im else z.re < 0 ∧ c * Real.sin z.im < z.re}
    have hswc : Continuous sw := Complex.continuous_im.prodMk Complex.continuous_re
    have hinj : InjOn (G ∘ sw) R₀ := fun z hz w hw he => by
      have := hG.eq_of_abs_lt (p := sw z) (q := sw w) (hregstrip side hz.2.2)
        (hregstrip side hw.2.2) he (by
          rw [abs_lt]
          constructor <;> simp only [sw] <;>
            linarith [hz.1, hz.2.1, hw.1, hw.2.1, Real.pi_pos])
      exact Complex.ext (congrArg Prod.snd this) (congrArg Prod.fst this)
    have heq : (G ∘ sw) '' R₀ = G '' reg side := by
      refine Subset.antisymm (image_subset_iff.2 fun z hz => ⟨sw z, hz.2.2, rfl⟩) ?_
      rintro _ ⟨⟨s, t⟩, hq, rfl⟩
      obtain ⟨k, hk⟩ := hrep side s t hq
      refine ⟨⟨t, s - k * (2 * π)⟩, ⟨hk.1, hk.2, ?_⟩, ?_⟩
      · simpa [reg, Real.sin_sub_int_mul_two_pi] using hq
      · simpa [sw, sub_eq_add_neg] using hG.periodic_int (-k) s t
    refine ⟨(((Equiv.Set.imageOfInjOn _ R₀ hinj).toHomeomorphOfContinuousOpen ?_ ?_).trans
      (Homeomorph.setCongr heq)).symm.trans e⟩
    · exact ((hG.contMDiff.continuous.comp hswc).comp continuous_subtype_val).subtype_mk _
    · intro U hU
      obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hU
      have hR₀ : IsOpen R₀ := by
        cases side <;> simp only [R₀, ↓reduceIte, Bool.false_eq_true] <;>
          exact IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
            (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
              (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
                (isOpen_lt (by fun_prop) (by fun_prop))))
      have hsw : IsOpen (sw '' (t ∩ R₀)) :=
        (Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ)).isOpenMap _
          (ht.inter hR₀)
      refine isOpen_induced_iff.2 ⟨G '' (sw '' (t ∩ R₀)), hopen _ ?_ hsw, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact hregstrip side hz.2.2.2
      · ext ⟨y, hy⟩
        constructor
        · rintro ⟨_, ⟨z, ⟨hz, hzR⟩, rfl⟩, hzy⟩
          exact ⟨⟨z, hzR⟩, hz, Subtype.ext hzy⟩
        · rintro ⟨⟨z, hzR⟩, hz, he⟩
          exact ⟨sw z, ⟨z, ⟨hz, hzR⟩, rfl⟩, congrArg Subtype.val he⟩
  · cases side <;> simp only [zone, ↓reduceIte, Bool.false_eq_true] <;>
      exact IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
        (isOpen_lt (by fun_prop) (by fun_prop))
  · rintro side side' _ ⟨q, hq, rfl⟩ hp
    have hper : ∀ (s t : ℝ) (k : ℤ), (s, t) ∈ zone side' → (s + k * (2 * π), t) ∈ zone side' :=
      fun s t k h => by cases side' <;> simpa [zone] using h
    have hq' := (hmemimage (hzone side') hper (hzone side hq)).1 hp
    cases side <;> cases side' <;> simp [zone] at hq hq' ⊢ <;> linarith
  · rintro side _ ⟨q, hq, rfl⟩
    refine ⟨side, mem_image_of_mem G ?_⟩
    have := abs_lt.1 (show |q.2| < 1 from hregstrip side hq)
    cases side <;> simp [reg, zone] at hq ⊢
    exacts [⟨this.1, hq.1⟩, ⟨hq.1, this.2⟩]
  · rintro _ ⟨q, hq, rfl⟩ - hqa
    rw [ha q hq] at hqa
    have := abs_lt.1 (show |q.2| < 1 from hq)
    rcases Ne.lt_or_gt hqa with h | h
    · exact ⟨false, mem_image_of_mem G ⟨this.1, h⟩⟩
    · exact ⟨true, mem_image_of_mem G ⟨h, this.2⟩⟩
  · rintro side _ ⟨q, hq, rfl⟩
    rw [hoff (hzone side (hhostzone side hq))]
    cases side <;> simp [host] at hq <;> obtain ⟨h1, h2⟩ := hq
    · exact ⟨h2.1.ne, h2.2.ne⟩
    · exact ⟨h1.1.ne', h1.2.ne'⟩
  · rintro side _ ⟨q, hq, rfl⟩ hqo hn
    refine mem_image_of_mem G ?_
    obtain ⟨-, h2⟩ := (hoff (hzone side hq)).1 hqo
    have hn' : q ∉ reg side := fun h => hn side (mem_image_of_mem G h)
    cases side <;> simp [reg, zone, host] at hq hn' ⊢
    · exact ⟨hq.1, hq.2, lt_of_le_of_ne (hn' hq.2) h2⟩
    · exact ⟨⟨hq.1, lt_of_le_of_ne (hn' hq.1) h2.symm⟩, hq.2⟩
  · intro s s' he
    have := hG.eq_of_abs_lt (p := ((P s : ℂ).re, (P s : ℂ).im))
      (q := ((P s' : ℂ).re, (P s' : ℂ).im)) (by simp) (by simp) he (by
        have := Real.pi_pos
        cases s <;> cases s' <;> simp [P, abs_lt] <;> (repeat' constructor) <;> linarith)
    cases s <;> cases s' <;> simp [P, Real.pi_ne_zero] at this ⊢
  · have hs : ((P s : ℂ).re, (P s : ℂ).im) ∈ strip := by simp [strip]
    exact ⟨mem_image_of_mem G hs, (ha _ hs).2 (by simp), (hb _ hs).2 (by simp [hPsin])⟩
  · rintro _ ⟨q, hq, rfl⟩ ⟨hqa, hqb⟩
    have h1 := (ha q hq).1 hqa
    have h2 := (hb q hq).1 hqb
    rw [h1, eq_comm, mul_eq_zero, or_iff_right hc, Real.sin_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    obtain ⟨m, hm⟩ : ∃ m : ℤ, φ₁ = m * π := by
      simp only [φ₁]; split_ifs
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    rcases Int.even_or_odd' (n - m) with ⟨l, hl | hl⟩
    · refine ⟨true, ?_⟩
      have hnl : (n : ℝ) = m + 2 * l := by exact_mod_cast (by omega : n = m + 2 * l)
      have hq1 : q.1 = φ₁ + l * (2 * π) := by rw [← hn, hm, hnl]; ring
      have hqq : q = (φ₁ + l * (2 * π), 0) := Prod.ext hq1 h1
      rw [hqq, hG.periodic_int]
      simp [ψ, P]
    · refine ⟨false, ?_⟩
      have hnl : (n : ℝ) = m + 2 * l + 1 := by exact_mod_cast (by omega : n = m + 2 * l + 1)
      have hq1 : q.1 = φ₁ + π + l * (2 * π) := by rw [← hn, hm, hnl]; ring
      have hqq : q = (φ₁ + π + l * (2 * π), 0) := Prod.ext hq1 h1
      rw [hqq, hG.periodic_int]
      simp [ψ, P]
  · obtain ⟨q, hq, rfl, -⟩ := hsrc' s x hx
    exact mem_image_of_mem G hq
  · intro s x hx
    obtain ⟨q, hq, rfl, hre, him⟩ := hsrc' s x hx
    rw [ha q hq, hb q hq, hre, him]
    have hr0 : (r s)⁻¹ ≠ 0 := inv_ne_zero (hr s).ne'
    have hσ : σ s ≠ 0 := by cases s <;> simp [σ]
    simp [hr0, hσ, sub_eq_zero]
  · intro s j n
    set w : ℂ := (1 + Complex.I) / 2 * Complex.I ^ j.val
    have h1 : (1 : ZMod 4).val = 1 := rfl
    have h2 : (2 : ZMod 4).val = 2 := rfl
    have h3 : (3 : ZMod 4).val = 3 := rfl
    have hw : w ∈ (Ψ s).target := by
      rw [(hΨ s).target_eq, mem_ball_zero_iff]
      refine (abs_lt_of_sq_lt_sq' ?_ zero_le_one).2
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        rw [Complex.sq_norm, Complex.normSq_apply] <;>
        simp [w, h1, h2, h3, pow_succ, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> norm_num
    obtain ⟨q, hq, hx, hre, him⟩ := hsrc' s _ ((Ψ s).map_target hw)
    rw [(Ψ s).right_inv hw] at hre him
    show (Ψ s).symm w ∈ G '' reg n ↔ _
    rw [← hx, hmemimage (hregstrip n) (hregper n) hq]
    have hri := inv_pos.2 (hr s)
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;> cases s <;> cases n <;>
      simp [w, h1, h2, h3, pow_succ, Complex.div_ofNat_re, Complex.div_ofNat_im, σ] at hre him <;>
      simp [reg] <;> first | (constructor <;> nlinarith) | (intros; nlinarith)

end FloerAnalysis.HS

end
