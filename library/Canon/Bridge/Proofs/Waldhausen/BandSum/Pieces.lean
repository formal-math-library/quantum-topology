/-
The pieces of a rounded loop.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Corner

/-!
# The pieces of a rounded loop

Velocities of parallels of a core, the rounded corner carried to the surface, and homotopies of
periodic maps.

## Main definitions

* `WaldhausenSphere.PeriodicHomotopic S F G`: periodic maps homotopic within a set.

## Main results

* `WaldhausenSphere.Band.curveVelocity_strip_ne_zero`: parallels are regular curves.
* `WaldhausenSphere.Band.Tube.exists_corner`: the corner on the surface.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N]

/-- Periodic maps of the line homotopic through periodic maps into a set. -/
def PeriodicHomotopic (S : Set N) (F G : ℝ → N) : Prop :=
  ∃ H : ℝ × ℝ → N, Continuous H ∧ (∀ s t, H (s, t + 1) = H (s, t)) ∧ (∀ p, H p ∈ S) ∧
    (∀ t, H (0, t) = F t) ∧ ∀ t, H (1, t) = G t

/-- Periodic homotopy within a set is transitive. -/
theorem PeriodicHomotopic.trans {S : Set N} {F G K : ℝ → N} (h₁ : PeriodicHomotopic S F G)
    (h₂ : PeriodicHomotopic S G K) : PeriodicHomotopic S F K := by
  obtain ⟨H, hH, hHp, hHS, hH0, hH1⟩ := h₁
  obtain ⟨L, hL, hLp, hLS, hL0, hL1⟩ := h₂
  refine ⟨fun p => if p.1 ≤ 1 / 2 then H (min 1 (2 * p.1), p.2) else L (max 0 (2 * p.1 - 1), p.2),
    ?_, fun s t => ?_, fun p => ?_, fun t => ?_, fun t => ?_⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const ?_
    rintro ⟨s, t⟩ (rfl : s = 1 / 2)
    norm_num [hH1, hL0]
  · simp only [hHp, hLp]
  · dsimp only
    split_ifs
    · exact hHS _
    · exact hLS _
  · norm_num [hH0]
  · norm_num [hL1]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

namespace Band

/-- A parallel of a core is smooth in any smooth parameter. -/
theorem contMDiffAt_strip_line (a : Band h) {ε t : ℝ} (hε : |ε| < Real.log 2) {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ ∞ g t) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun u : ℝ => a.strip (ε, g u)) t :=
  ContMDiffAt.comp (g := a.strip) (f := fun u : ℝ => ((ε, g u) : ℝ × ℝ)) t
    (a.contMDiffAt_strip (p := (ε, g t)) hε) (contDiffAt_const.prodMk hg).contMDiffAt

/-- The radius along a parallel is smooth. -/
theorem Tube.contDiffAt_radial_strip {c a : Band h} (T : c.Tube) {ε t : ℝ}
    (hε : |ε| < Real.log 2) {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g t)
    (hd : a.strip (ε, g t) ∈ T.dom) :
    ContDiffAt ℝ ∞ (fun u : ℝ => T.radial (a.strip (ε, g u))) t :=
  contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := T.radial)
    (f := fun u : ℝ => a.strip (ε, g u)) t (T.contMDiffAt_radial hd)
    (a.contMDiffAt_strip_line hε hg))

/-- A parallel of a core is a regular curve. -/
theorem curveVelocity_strip_ne_zero (a : Band h) {p : ℝ × ℝ} (hp : |p.1| < Real.log 2) :
    curveVelocity (fun u : ℝ => a.strip (p.1, u)) p.2 ≠ 0 := by
  intro h0
  obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse _ (exp_stripCoord_mem hp)
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun u : ℝ => a.strip (p.1, u)) p.2 :=
    a.contMDiffAt_strip_line hp contDiffAt_id
  have hline : HasDerivAt (fun u : ℝ => stripCoord (p.1, u)) (((2 * π : ℝ) : ℂ) * Complex.I)
      p.2 := by
    have h2 := ((((hasDerivAt_id' p.2).const_mul (2 * π)).ofReal_comp).mul_const
      Complex.I).const_add
      (p.1 : ℂ)
    simpa [stripCoord] using h2
  have hexp := hline.cexp
  have hev : P ∘ (fun u : ℝ => a.strip (p.1, u)) =ᶠ[𝓝 p.2]
      fun u => Complex.exp (stripCoord (p.1, u)) :=
    hexp.continuousAt.eventually hPa
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℂ)) p.2
    (show MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) P (a.strip (p.1, p.2)) from
      hP.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv, hexp.hasFDerivAt.fderiv] at hcomp
  have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
  have h2 : Complex.exp (stripCoord (p.1, p.2)) * (((2 * π : ℝ) : ℂ) * Complex.I) = 0 :=
    (one_smul ℝ _).symm.trans <| h1.trans ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) P (a.strip (p.1,
        p.2))) h0).trans
      (map_zero _))
  simp [Complex.exp_ne_zero, Real.pi_ne_zero, Complex.I_ne_zero] at h2

namespace Tube

variable {a b : Band h}

/-- **The corner on the surface.**  Where parallels at `ε` of two crossing cores meet, the one
falling in the radius of the other and the other rising faster in that of the first, for all
short enough times a regular embedded corner runs from the one to the other between them, in a
given open convex set of the two radii. -/
theorem exists_corner (Ta : a.Tube) (Tb : b.Tube) {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hΦ : ∀ p ∈ Φ.source, |p.1| < Ta.width ∧ a.strip p ∈ Tb.dom ∧
      Φ p = (p.1, Tb.radial (a.strip p)))
    (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target) {B : Set (ℝ × ℝ)} (hB : IsOpen B) (hBc : Convex ℝ B)
    (hBt : B ⊆ Φ.target) {ε y w sA sB : ℝ} (hε : 0 < ε) (hy : (ε, y) ∈ Φ.source)
    (hyv : Φ (ε, y) = (ε, ε)) (hεB : (ε, ε) ∈ B)
    (hwd : b.strip (ε, w) ∈ Ta.dom) (hwv : Ta.radial (b.strip (ε, w)) = ε)
    (hwb : |ε| < Tb.width)
    (hwΦ : ∀ᶠ u in 𝓝 w, a.strip (Φ.symm (Ta.radial (b.strip (ε, u)), ε)) = b.strip (ε, u))
    (hA : deriv (fun u => Tb.radial (a.strip (ε, u))) y * sA < 0)
    (hB' : 0 < deriv (fun u => Ta.radial (b.strip (ε, u))) w * sB)
    (hsum : 0 < deriv (fun u => Ta.radial (b.strip (ε, u))) w * sB +
      deriv (fun u => Tb.radial (a.strip (ε, u))) y * sA) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ C : ℝ → N, ∃ K : ℝ × ℝ → N,
      (∀ t ∈ Icc 0 η, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ C t ∧ curveVelocity C t ≠ 0) ∧
      InjOn C (Icc 0 η) ∧
      (∀ t ∈ Ioo 0 η, ε < Ta.radial (C t) ∧ Tb.radial (C t) < ε) ∧
      (∀ t ∈ Icc 0 η, C t ∈ Ta.dom ∧ C t ∈ Tb.dom ∧ ε ≤ Ta.radial (C t) ∧ 0 < Tb.radial (C t) ∧
        C t ∈ (fun q => a.strip (Φ.symm q)) '' B) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → C t = a.strip (ε, y + t * sA)) ∧
      (∀ᶠ t in 𝓝 η, η ≤ t → C t = b.strip (ε, w + t * sB)) ∧
      (ContinuousOn K (Icc 0 1 ×ˢ Icc 0 η) ∧
        MapsTo K (Icc 0 1 ×ˢ Icc 0 η) ((fun q => a.strip (Φ.symm q)) '' B) ∧
        (∀ t ∈ Icc 0 η, K (0, t) = C t ∧ K (1, t) = b.strip (ε, w + t * sB)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) = a.strip (ε, y) ∧ K (s, η) = b.strip (ε, w + η * sB)) := by
  set X : ℝ → ℝ := fun t => Ta.radial (b.strip (ε, w + t * sB)) - ε
  set U : ℝ → ℝ := fun t => Tb.radial (a.strip (ε, y + t * sA)) - ε
  set R : ℝ × ℝ → N := fun q => a.strip (Φ.symm q)
  have hεa : |ε| < Ta.width := (hΦ _ hy).1
  have hR : ∀ q ∈ Φ.target, R q ∈ Ta.dom ∧ R q ∈ Tb.dom ∧ Ta.radial (R q) = q.1 ∧
      Tb.radial (R q) = q.2 := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hΦ _ (Φ.map_target hq)
    rw [Φ.right_inv hq] at h3
    obtain ⟨h4, h5⟩ := Ta.strip_mem h1
    exact ⟨h4, h2, h5.trans (congrArg Prod.fst h3).symm, (congrArg Prod.snd h3).symm⟩
  have hRs : ∀ q ∈ Φ.target, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ R q := fun q hq =>
    (a.contMDiffAt_strip (Ta.abs_lt_log (hΦ _ (Φ.map_target hq)).1)).comp q
      (hΦs.contDiffAt (Φ.open_target.mem_nhds hq)).contMDiffAt
  -- the branches
  have hyA : HasDerivAt (fun t : ℝ => y + t * sA) sA 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const sA).const_add y
  have hwB : HasDerivAt (fun t : ℝ => w + t * sB) sB 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const sB).const_add w
  have hUat : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ U t ∧ (ε, y + t * sA) ∈ Φ.source := by
    have hc : Continuous fun t : ℝ => ((ε, y + t * sA) : ℝ × ℝ) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_mem
      (Φ.open_source.mem_nhds (show (ε, y + 0 * sA) ∈ Φ.source by simpa using hy))] with t ht
    exact ⟨(Tb.contDiffAt_radial_strip (Ta.abs_lt_log hεa) (g := fun u => y + u * sA) (by fun_prop)
      (hΦ _ ht).2.1).sub contDiffAt_const, ht⟩
  have hbcont : Continuous fun t : ℝ => b.strip (ε, w + t * sB) :=
    continuous_iff_continuousAt.2 fun t =>
      (b.contMDiffAt_strip_line (Tb.abs_lt_log hwb) (g := fun u => w + u * sB)
        (by fun_prop)).continuousAt
  have hXat : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ X t ∧ b.strip (ε, w + t * sB) ∈ Ta.dom := by
    filter_upwards [hbcont.continuousAt.eventually_mem
      (Ta.isOpen_dom.mem_nhds (show b.strip (ε, w + 0 * sB) ∈ Ta.dom by simpa using hwd))] with t ht
    exact ⟨(Ta.contDiffAt_radial_strip (Tb.abs_lt_log hwb) (g := fun u => w + u * sB) (by fun_prop)
      ht).sub contDiffAt_const, ht⟩
  have hX0 : X 0 = 0 := by simp [X, hwv]
  have hU0 : U 0 = 0 := by
    have := congrArg Prod.snd ((hΦ _ hy).2.2.symm.trans hyv)
    dsimp only at this
    simp [U, this]
  have hdiffB : DifferentiableAt ℝ (fun u => Ta.radial (b.strip (ε, u))) w :=
    (Ta.contDiffAt_radial_strip (Tb.abs_lt_log hwb) contDiffAt_id hwd).differentiableAt (by simp)
  have hdiffA : DifferentiableAt ℝ (fun u => Tb.radial (a.strip (ε, u))) y :=
    (Tb.contDiffAt_radial_strip (Ta.abs_lt_log hεa) contDiffAt_id (hΦ _ hy).2.1).differentiableAt
      (by simp)
  have hXd : deriv X 0 = deriv (fun u => Ta.radial (b.strip (ε, u))) w * sB :=
    ((hdiffB.hasDerivAt.comp_of_eq (0 : ℝ) hwB (by simp)).sub_const ε).deriv
  have hUd : deriv U 0 = deriv (fun u => Tb.radial (a.strip (ε, u))) y * sA :=
    ((hdiffA.hasDerivAt.comp_of_eq (0 : ℝ) hyA (by simp)).sub_const ε).deriv
  have hXc : ContinuousAt (deriv X) 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hXat
    exact ((show ContDiffOn ℝ ∞ X (ball 0 r) from fun t ht => (hball t ht).1.contDiffWithinAt)
      |>.continuousOn_deriv_of_isOpen isOpen_ball (by simp)).continuousAt (ball_mem_nhds 0 hr)
  have hUc : ContinuousAt (deriv U) 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hUat
    exact ((show ContDiffOn ℝ ∞ U (ball 0 r) from fun t ht => (hball t ht).1.contDiffWithinAt)
      |>.continuousOn_deriv_of_isOpen isOpen_ball (by simp)).continuousAt (ball_mem_nhds 0 hr)
  have hwB' : Tendsto (fun t : ℝ => w + t * sB) (𝓝 0) (𝓝 w) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have hgood : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ X t ∧ ContDiffAt ℝ ∞ U t ∧
      (ε, y + t * sA) ∈ Φ.source ∧ 0 < deriv X t ∧ deriv U t < 0 ∧ 0 < deriv X t + deriv U t ∧
      R (ε + X t, ε) = b.strip (ε, w + t * sB) := by
    filter_upwards [hXat, hUat, hXc.tendsto.eventually_const_lt (hXd ▸ hB'),
      hUc.tendsto.eventually_lt_const (hUd ▸ hA),
      (hXc.add hUc).tendsto.eventually_const_lt (show (0 : ℝ) < deriv X 0 + deriv U 0 by
        rw [hXd, hUd]; exact hsum), hwB'.eventually hwΦ]
      with t h1 h2 h3 h4 h5 h6
    refine ⟨h1.1, h2.1, h2.2, h3, h4, h5, ?_⟩
    simpa [R, X] using h6
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  -- small times stay in the box
  obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 hB _ hεB
  have hXt : Tendsto X (𝓝 0) (𝓝 0) := by
    simpa [hX0] using hXat.self_of_nhds.1.continuousAt.tendsto
  have hUt : Tendsto U (𝓝 0) (𝓝 0) := by
    simpa [hU0] using hUat.self_of_nhds.1.continuousAt.tendsto
  filter_upwards [self_mem_nhdsWithin,
    ((tendsto_id (α := ℝ)).eventually_lt_const hr).filter_mono nhdsWithin_le_nhds,
    (hXt.eventually_lt_const hρ).filter_mono nhdsWithin_le_nhds,
    (hUt.eventually_const_lt (show -min ρ ε < 0 by simp [hρ, hε])).filter_mono nhdsWithin_le_nhds]
    with η (hη : 0 < η) hηr hXη hUη
  have hI : ∀ t ∈ Icc 0 η, t ∈ ball (0 : ℝ) r := fun t ht => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 hηr
  obtain ⟨hreg, hinj, hbetween, hrange⟩ := cornerPath_spec (ε := ε) hη
    (fun t ht => (hball t (hI t ht)).1) (fun t ht => (hball t (hI t ht)).2.1) hX0 hU0
    fun t ht => ⟨(hball t (hI t ht)).2.2.2.1, (hball t (hI t ht)).2.2.2.2.1,
      (hball t (hI t ht)).2.2.2.2.2.1⟩
  set f := cornerPath ε η X U
  obtain ⟨hU1, hU2⟩ : -ρ < U η ∧ -ε < U η :=
    ⟨by linarith [min_le_left ρ ε], by linarith [min_le_right ρ ε]⟩
  have hbox : ∀ x₁ x₂ : ℝ, x₁ ∈ Icc ε (ε + X η) → x₂ ∈ Icc (ε + U η) ε → (x₁, x₂) ∈ B :=
    fun x₁ x₂ h1 h2 => hρB (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩)
  have hfB : ∀ t ∈ Icc 0 η, f t ∈ B := fun t ht =>
    hbox _ _ (hrange t ht).1 (hrange t ht).2
  have hfs : ∀ t ∈ Icc 0 η, ContDiffAt ℝ ∞ f t := fun t ht =>
    contDiffAt_cornerPath ε η (hball t (hI t ht)).1 (hball t (hI t ht)).2.1
  have hend : (ε + X η, ε) ∈ B := by
    have := hfB η (right_mem_Icc.2 hη.le)
    rwa [show f η = _ from cornerPath_of_le hη X U le_rfl] at this
  have hf0 : f 0 = (ε, ε) := by
    rw [show f 0 = _ from cornerPath_of_nonpos hη X U le_rfl, hU0, add_zero]
  refine ⟨fun t => R (f t), fun p => R ((1 - p.1) • f p.2 + p.1 • (ε + X p.2, ε)),
    fun t ht => ?_, fun s hs t ht hst => ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_,
    ?_, ?_, fun t ht => ?_, fun s hs => ?_⟩
  · have hq := hBt (hfB t ht)
    have hC : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => R (f t)) t :=
      (hRs _ hq).comp t (hfs t ht).contMDiffAt
    refine ⟨hC, fun hv => ?_⟩
    -- the two radii read the corner back
    obtain ⟨hda, hdb, -, -⟩ := hR _ hq
    have hcont := hC.continuousAt
    have key : ∀ (c : Band h) (T : c.Tube), R (f t) ∈ T.dom →
        deriv (fun u => T.radial (R (f u))) t = 0 := fun c T hd => by
      have h1 := ((T.contMDiffAt_radial hd).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        (hC.mdifferentiableAt (n := (∞ : WithTop ℕ∞)) (by simp)).hasMFDerivAt
      have h2 := h1.mfderiv
      rw [mfderiv_eq_fderiv] at h2
      refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
      exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) T.radial (R (f t))) hv).trans (map_zero _)
    have hfd : HasDerivAt f (deriv f t) t := ((hfs t ht).differentiableAt (by simp)).hasDerivAt
    have hin : ∀ᶠ u in 𝓝 t, f u ∈ Φ.target :=
      (hfs t ht).continuousAt.eventually_mem (Φ.open_target.mem_nhds hq)
    have e1 : (deriv f t).1 = 0 := by
      rw [← key a Ta hda]
      exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        hfd).congr_of_eventuallyEq
        (hin.mono fun u hu => (hR _ hu).2.2.1)).deriv.symm
    have e2 : (deriv f t).2 = 0 := by
      rw [← key b Tb hdb]
      exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        hfd).congr_of_eventuallyEq
        (hin.mono fun u hu => (hR _ hu).2.2.2)).deriv.symm
    exact hreg t ht (Prod.ext e1 e2)
  · refine hinj hs ht (Prod.ext ?_ ?_)
    · have := congrArg Ta.radial hst
      rwa [(hR _ (hBt (hfB s hs))).2.2.1, (hR _ (hBt (hfB t ht))).2.2.1] at this
    · have := congrArg Tb.radial hst
      rwa [(hR _ (hBt (hfB s hs))).2.2.2, (hR _ (hBt (hfB t ht))).2.2.2] at this
  · obtain ⟨-, -, h3, h4⟩ := hR _ (hBt (hfB t (Ioo_subset_Icc_self ht)))
    rw [h3, h4]
    exact hbetween t ht
  · obtain ⟨h1, h2, h3, h4⟩ := hR _ (hBt (hfB t ht))
    refine ⟨h1, h2, h3 ▸ (hrange t ht).1.1, ?_, mem_image_of_mem _ (hfB t ht)⟩
    rw [h4]
    linarith [(hrange t ht).2.1]
  · filter_upwards [(ball_mem_nhds (0 : ℝ) hr)] with t ht ht0
    obtain ⟨-, -, hsrc, -⟩ := hball t ht
    show R (f t) = _
    rw [show f t = _ from cornerPath_of_nonpos hη X U ht0]
    have hval : Φ (ε, y + t * sA) = (ε, ε + U t) := by
      rw [(hΦ _ hsrc).2.2]
      simp [U]
    simp only [R, ← hval, Φ.left_inv hsrc]
  · filter_upwards [(isOpen_ball.mem_nhds (hI η (right_mem_Icc.2 hη.le)))] with t ht ht'
    show R (f t) = _
    rw [show f t = _ from cornerPath_of_le hη X U ht']
    exact (hball t ht).2.2.2.2.2.2
  · have hin : MapsTo (fun p : ℝ × ℝ => (1 - p.1) • f p.2 + p.1 • (ε + X p.2, ε))
        (Icc 0 1 ×ˢ Icc 0 η) B := fun p hp => hBc (hfB _ hp.2)
      (hbox _ _ ⟨by
        have := (strictMonoOn_of_deriv_pos (convex_Icc 0 η)
          (fun u hu => (hball u (hI u hu)).1.continuousAt.continuousWithinAt)
          fun u hu => (hball u (hI u (interior_subset hu))).2.2.2.1).monotoneOn
            (left_mem_Icc.2 hη.le) hp.2 hp.2.1
        linarith [hX0 ▸ this], by
        have := (strictMonoOn_of_deriv_pos (convex_Icc 0 η)
          (fun u hu => (hball u (hI u hu)).1.continuousAt.continuousWithinAt)
          fun u hu => (hball u (hI u (interior_subset hu))).2.2.2.1).monotoneOn
            hp.2 (right_mem_Icc.2 hη.le) hp.2.2
        linarith⟩ ⟨by linarith [(hrange η (right_mem_Icc.2 hη.le)).2.1,
          (hrange η (right_mem_Icc.2 hη.le)).2.2], le_rfl⟩)
      (by linarith [hp.1.2]) hp.1.1 (by ring)
    refine ContinuousOn.comp (g := R) (t := Φ.target)
      (fun q hq => (hRs q hq).continuousAt.continuousWithinAt) ?_ fun p hp => hBt (hin hp)
    have hfc : ContinuousOn f (Icc 0 η) := fun u hu => (hfs u hu).continuousAt.continuousWithinAt
    have hXc' : ContinuousOn X (Icc 0 η) := fun u hu =>
      (hball u (hI u hu)).1.continuousAt.continuousWithinAt
    exact (((continuousOn_const.sub continuousOn_fst).smul
      (hfc.comp continuousOn_snd fun p hp => hp.2)).add (continuousOn_fst.smul
        ((continuousOn_const.add (hXc'.comp continuousOn_snd fun p hp => hp.2)).prodMk
          continuousOn_const)))
  · intro p hp
    refine ⟨_, hBc (hfB _ hp.2) ?_ (by linarith [hp.1.2]) hp.1.1 (by ring), rfl⟩
    have hXm := (strictMonoOn_of_deriv_pos (convex_Icc 0 η)
      (fun u hu => (hball u (hI u hu)).1.continuousAt.continuousWithinAt)
      fun u hu => (hball u (hI u (interior_subset hu))).2.2.2.1).monotoneOn
    exact hbox _ _ ⟨by linarith [hX0 ▸ hXm (left_mem_Icc.2 hη.le) hp.2 hp.2.1],
      by linarith [hXm hp.2 (right_mem_Icc.2 hη.le) hp.2.2]⟩
      ⟨by linarith [(hrange η (right_mem_Icc.2 hη.le)).2.1,
        (hrange η (right_mem_Icc.2 hη.le)).2.2], le_rfl⟩
  · refine ⟨?_, ?_⟩
    · simp
    · simp only [sub_self, zero_smul, one_smul, zero_add]
      exact (hball t (hI t ht)).2.2.2.2.2.2
  · constructor
    · simp only [hf0, hX0, add_zero]
      rw [← add_smul, sub_add_cancel, one_smul]
      simp only [R, ← hyv, Φ.left_inv hy]
    · show R ((1 - s) • f η + s • (ε + X η, ε)) = _
      rw [show f η = _ from cornerPath_of_le hη X U le_rfl, ← add_smul, sub_add_cancel, one_smul]
      exact (hball η (hI η (right_mem_Icc.2 hη.le))).2.2.2.2.2.2

end Tube

end Band

end WaldhausenSphere
