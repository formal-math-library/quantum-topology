/-
One period of the product of a sheet with the circle.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceSide
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceTop

/-!
# One period

The product structure of the band outside the tube of radius one, extended by the rotation
between the radii `3 / 4` and `1` and by the turning near the sheet, sweeps the complement of the
sheet outside the closed tube of radius `3 / 4` once.  After a motion its first return is smooth.

## Main result

* `FarFloer.FibredDetection.IsSheetTurning.exists_period`
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function

noncomputable section

namespace FarFloer.FibredDetection.IsSheetTurning

variable {σ : Circle × ℂ → Canon.SphereThree} {φ : Canon.SphereThree → ℂ}
  {Θ : ℝ → Canon.SphereThree → Canon.SphereThree} {ε : ℝ} {g : Canon.SphereThree → ℝ}

/-- In the shell between the radii `3 / 4` and `3 / 2` the rotation turns the sheet by any
angle. -/
theorem map_flow_shell (h : IsSheetTurning σ φ Θ ε) {y : Canon.SphereThree}
    (hy : y ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)))
    (hy' : y ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2))) (t : ℝ) :
    φ (Θ t y) = Complex.exp (t * Complex.I) * φ y := by
  obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hy'
  have hw' : 3 / 4 ≤ ‖w‖ := not_lt.1 fun hlt =>
    hy ⟨(z, w), ⟨trivial, mem_ball_zero_iff.2 hlt⟩, rfl⟩
  have hw2 : ‖w‖ ≤ 3 / 2 := mem_closedBall_zero_iff.1 hw
  have hn : ‖Complex.exp (t * Complex.I) * w‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [h.rotate t z w hw2, h.angle z _ (by rw [hn]; linarith) (by rw [hn]; linarith), hn,
    h.angle z w (by linarith) (by linarith), mul_div_assoc]

/-- A whole turn fixes the tube of radius `3 / 2`. -/
theorem flow_two_pi (h : IsSheetTurning σ φ Θ ε) {y : Canon.SphereThree}
    (hy : y ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2))) : Θ (2 * π) y = y := by
  obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hy
  rw [h.rotate _ z w (mem_closedBall_zero_iff.1 hw)]
  simp [Complex.exp_two_pi_mul_I]

/-- **One period.**  A product of the band outside the tube of radius one that is the rotation on
the boundary torus gives a map of the sheet times the interval that is the turning at both ends
and the rotation in the shell, sweeps the complement of the sheet once, and whose first return
is, with its inverse, smooth where the sheet is swept. -/
theorem exists_period (h : IsSheetTurning σ φ Θ ε) (hg : Canon.Chartwise.IsCompactSide g)
    (hgside : ∀ x, 0 ≤ g x ↔ x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)))
    (hgzero : ∀ x, g x = 0 ↔ x ∈ σ '' (univ ×ˢ sphere (0 : ℂ) (3 / 4)))
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 4) (hδε : 2 * π * δ ≤ ε)
    (H : C(↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧ φ x = 1} × unitInterval, Canon.SphereThree))
    (hHinj : Injective H)
    (hHrange : range H = {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧ ∃ t ∈ Icc δ (1 - δ),
      φ x = Complex.exp ((2 * π * t : ℝ) * Complex.I)})
    (hH0 : ∀ y, H (y, 0) = Θ (2 * π * δ) y)
    (hHside : ∀ (y : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧ φ x = 1}) (u : unitInterval),
      (y : Canon.SphereThree) ∈ σ '' (univ ×ˢ sphere (0 : ℂ) 1) →
        H (y, u) = Θ (2 * π * (δ + u * (1 - 2 * δ))) y)
    (hH1 : range (fun y => H (y, 1)) = {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧
      φ x = Complex.exp ((-(2 * π * δ) : ℝ) * Complex.I)}) :
    ∃ (Γ : C(↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1} × unitInterval,
        Canon.SphereThree)) (p q : Canon.SphereThree → Canon.SphereThree),
      (∀ y (t : unitInterval), (t : ℝ) ≤ δ → Γ (y, t) = Θ (2 * π * t) y) ∧
      (∀ y, Γ (y, 1) ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ (Γ (y, 1)) = 1) ∧
      (∀ y (t : unitInterval), 1 - δ ≤ (t : ℝ) →
        Γ (y, t) = Θ (2 * π * ((t : ℝ) - 1)) (Γ (y, 1))) ∧
      (∀ (y : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1}) (t : unitInterval),
        (y : Canon.SphereThree) ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (15 / 16)) →
          Γ (y, t) = Θ (2 * π * t) y) ∧
      BijOn Γ {r | (r.1 : Canon.SphereThree) ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
          0 < (r.2 : ℝ) ∧ (r.2 : ℝ) < 1}
        {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧ φ x ≠ 1} ∧
      (∀ r, Γ r ∈ {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧ φ x ≠ 1} →
        (r.1 : Canon.SphereThree) ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
          0 < (r.2 : ℝ) ∧ (r.2 : ℝ) < 1) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ p {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
        0 < (φ x).re ∧ |(φ x).im| < Real.sin ε} ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ q {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
        0 < (φ x).re ∧ |(φ x).im| < Real.sin ε} ∧
      ∀ (y : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1}) (θ : ℝ),
        (y : Canon.SphereThree) ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) → |θ| < ε →
        p (Θ θ y) = Γ (y, 1) ∧ (∀ y', Γ (y', 1) = y → q (Θ θ y) = y') ∧
          ∃ y', Γ (y', 1) = y := by
  classical
  have hπ := Real.pi_pos
  have hL : 0 < 1 - 2 * δ := by linarith
  have hδc : |2 * π * δ| ≤ ε := by rwa [abs_of_pos (by positivity)]
  let Out : Set Canon.SphereThree := (σ '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ
  have hOut : IsClosed Out :=
    (h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
  have hIn : IsClosed (σ '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image h.isOpenEmbedding.continuous).isClosed
  have hb1 : ∀ {x}, x ∈ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) → x ∈ σ '' (univ ×ˢ ball (0 : ℂ) 1) :=
    fun hx => image_mono (prod_mono subset_rfl (ball_subset_ball (by norm_num))) hx
  have hb32 : ∀ {x}, x ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) 1) →
      x ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2)) :=
    fun hx => image_mono (prod_mono subset_rfl (closedBall_subset_closedBall (by norm_num))) hx
  have hball1 : ∀ {x}, x ∈ σ '' (univ ×ˢ ball (0 : ℂ) 1) →
      x ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) 1) :=
    fun hx => image_mono (prod_mono subset_rfl ball_subset_closedBall) hx
  have hsph : ∀ {x}, x ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) 1) → x ∈ Out →
      x ∈ σ '' (univ ×ˢ sphere (0 : ℂ) 1) := by
    rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ hx
    refine ⟨(z, w), ⟨trivial, mem_sphere_zero_iff_norm.2 (le_antisymm
      (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun hlt => hx ⟨(z, w),
        ⟨trivial, mem_ball_zero_iff.2 hlt⟩, rfl⟩))⟩, rfl⟩
  let P := ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1}
  let pos : P → Canon.SphereThree := Subtype.val
  have : CompactSpace P := isCompact_iff_compactSpace.1
    ((h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.inter
      (isClosed_singleton.preimage h.contMDiff_map.continuous)).isCompact
  have hout34 : ∀ {x}, x ∈ Out → x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) :=
    fun hx hx' => hx (hb1 hx')
  have hturn : ∀ (y : P) (t : ℝ), |t| ≤ ε → φ (Θ t y) = Complex.exp (t * Complex.I) :=
    fun y t ht => by
      rw [h.map_flow y.2.1 (θ := 0) (by simpa using y.2.2) (by simp [h.pos.le]) ht, add_zero]
  -- the band extended by the shell
  let H₀ : P × unitInterval → Canon.SphereThree := fun r =>
    if hr : pos r.1 ∈ Out then H (⟨pos r.1, hr, r.1.2.2⟩, r.2)
    else Θ (2 * π * (δ + r.2 * (1 - 2 * δ))) (pos r.1)
  have hH₀out : ∀ (r : P × unitInterval) (hr : pos r.1 ∈ Out),
      H₀ r = H (⟨pos r.1, hr, r.1.2.2⟩, r.2) := fun r hr => dif_pos hr
  have hH₀in : ∀ r : P × unitInterval, pos r.1 ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) 1) →
      H₀ r = Θ (2 * π * (δ + r.2 * (1 - 2 * δ))) (pos r.1) := fun r hr => by
    by_cases hr' : pos r.1 ∈ Out
    · exact (dif_pos hr').trans (hHside _ _ (hsph hr hr'))
    · exact dif_neg hr'
  have hH₀ : Continuous H₀ := by
    have hpc : Continuous fun r : P × unitInterval => pos r.1 :=
      continuous_subtype_val.comp continuous_fst
    have hrot : Continuous fun r : P × unitInterval =>
        Θ (2 * π * (δ + r.2 * (1 - 2 * δ))) (pos r.1) :=
      h.continuous_flow.comp ((continuous_const.mul (continuous_const.add
        ((continuous_subtype_val.comp continuous_snd).mul continuous_const))).prodMk hpc)
    have h1 : ContinuousOn H₀ ((fun r : P × unitInterval => pos r.1) ⁻¹' Out) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (H.continuous.comp (Continuous.prodMk
        (Continuous.subtype_mk (hpc.comp continuous_subtype_val)
          fun r => ⟨r.2, r.1.1.2.2⟩) (continuous_snd.comp continuous_subtype_val))) fun r => ?_
      exact (hH₀out r.1 r.2).symm
    have h2 : ContinuousOn H₀ ((fun r : P × unitInterval => pos r.1) ⁻¹'
        (σ '' (univ ×ˢ closedBall (0 : ℂ) 1))) :=
      hrot.continuousOn.congr fun r hr => hH₀in r hr
    refine continuousOn_univ.1 ((h1.union_of_isClosed h2 (hOut.preimage hpc)
      (hIn.preimage hpc)).mono fun r _ => ?_)
    by_cases hr : pos r.1 ∈ Out
    · exact .inl hr
    · exact .inr (hball1 (not_not.1 hr))
  have hH₀shell : ∀ r : P × unitInterval, pos r.1 ∉ Out →
      φ (H₀ r) = Complex.exp ((2 * π * (δ + r.2 * (1 - 2 * δ)) : ℝ) * Complex.I) := fun r hr => by
    rw [hH₀in r (hball1 (not_not.1 hr)),
      h.map_flow_shell r.1.2.1 (hb32 (hball1 (not_not.1 hr)))]
    show _ * φ r.1.1 = _
    rw [r.1.2.2, mul_one]
  have hH₀mem : ∀ r : P × unitInterval, H₀ r ∈ Out ↔ pos r.1 ∈ Out := fun r => by
    by_cases hr : pos r.1 ∈ Out
    · refine iff_of_true ?_ hr
      rw [show H₀ r = _ from dif_pos hr]
      exact (hHrange.subset (mem_range_self _)).1
    · rw [show H₀ r = _ from dif_neg hr]
      exact not_congr (h.flow_mem_ball_iff (by norm_num) _ _)
  -- the first return
  have htop : ∀ y : P, Θ (2 * π * δ) (H₀ (y, 1)) ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧
      φ (Θ (2 * π * δ) (H₀ (y, 1))) = 1 ∧ (pos y ∉ Out → Θ (2 * π * δ) (H₀ (y, 1)) = y) := by
    intro y
    by_cases hy : pos y ∈ Out
    · have hb : H₀ (y, 1) ∈ {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧
          φ x = Complex.exp ((-(2 * π * δ) : ℝ) * Complex.I)} := hH1.subset
        ⟨⟨pos y, hy, y.2.2⟩, (hH₀out (y, 1) hy).symm⟩
      refine ⟨fun h' => hout34 hb.1 ((h.flow_mem_ball_iff (by norm_num) _ _).1 h'), ?_,
        fun h' => absurd hy h'⟩
      rw [h.map_flow (hout34 hb.1) hb.2 (by rwa [abs_neg]) hδc, add_neg_cancel]
      simp
    · have hy1 := hball1 (not_not.1 hy)
      have he : Θ (2 * π * δ) (H₀ (y, 1)) = y := by
        rw [hH₀in (y, 1) hy1, ← h.flow_add,
          show 2 * π * δ + 2 * π * (δ + ((1 : unitInterval) : ℝ) * (1 - 2 * δ)) = 2 * π by
            rw [Icc.coe_one]; ring]
        exact h.flow_two_pi (hb32 hy1)
      exact ⟨by rw [he]; exact y.2.1, by rw [he]; exact y.2.2, fun _ => he⟩
  let e₀ : P → P := fun y => ⟨Θ (2 * π * δ) (H₀ (y, 1)), (htop y).1, (htop y).2.1⟩
  have he₀out : ∀ y, pos (e₀ y) ∈ Out ↔ pos y ∈ Out := fun y => by
    rw [← hH₀mem (y, 1)]
    exact not_congr (h.flow_mem_ball_iff (by norm_num) _ _)
  have he₀ : Bijective e₀ := by
    refine ⟨fun y y' hyy => ?_, fun y => ?_⟩
    · by_cases hy : pos y ∈ Out
      · have hy' : pos y' ∈ Out := (he₀out y').1 (hyy ▸ (he₀out y).2 hy)
        have h1 : Θ (2 * π * δ) (H₀ (y, 1)) = Θ (2 * π * δ) (H₀ (y', 1)) :=
          congrArg Subtype.val hyy
        have h2 := congrArg (Θ (-(2 * π * δ))) h1
        rw [h.flow_neg_apply, h.flow_neg_apply, show H₀ (y, 1) = _ from dif_pos hy,
          show H₀ (y', 1) = _ from dif_pos hy'] at h2
        exact Subtype.ext (congrArg Subtype.val (congrArg Prod.fst (hHinj h2)) :)
      · have hy' : pos y' ∉ Out := fun h' => hy ((he₀out y).1 (hyy ▸ (he₀out y').2 h'))
        exact Subtype.ext (((htop y).2.2 hy).symm.trans
          ((congrArg Subtype.val hyy).trans ((htop y').2.2 hy')))
    · by_cases hy : pos y ∈ Out
      · obtain ⟨a, ha⟩ := hH1.superset (show Θ (-(2 * π * δ)) y ∈ _ from
          ⟨fun h' => hy ((h.flow_mem_ball_iff (by norm_num) _ _).1 h'),
            hturn y _ (by rwa [abs_neg])⟩)
        let y' : P := ⟨a.1, hout34 a.2.1, a.2.2⟩
        refine ⟨y', Subtype.ext ?_⟩
        show Θ (2 * π * δ) (H₀ (y', 1)) = _
        rw [show H₀ (y', 1) = H (a, 1) from dif_pos (c := pos y' ∈ Out) a.2.1,
          show H (a, 1) = _ from ha, h.flow_apply_neg]
      · exact ⟨y, Subtype.ext ((htop y).2.2 hy)⟩
  let e : P ≃ₜ P := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ he₀)
    ((h.continuous_flow.comp (continuous_const.prodMk
      (hH₀.comp (continuous_id.prodMk continuous_const)))).subtype_mk _)
  obtain ⟨T, p, q, hTc, hTb, hT0, hTfix, hp, hq, hpq⟩ := h.exists_smooth_top hg hgside hgzero e
    fun y hy => Subtype.ext ((htop y).2.2 fun h' => h' hy)
  let Hc : P × unitInterval → Canon.SphereThree := fun r => H₀ (T r.2 r.1, r.2)
  have hHc : Continuous Hc :=
    hH₀.comp ((hTc.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd)
  let par : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one ((t - δ) / (1 - 2 * δ))
  have hpar : ∀ t ∈ Icc δ (1 - δ), ((par t : unitInterval) : ℝ) = (t - δ) / (1 - 2 * δ) :=
    fun t ht => congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨div_nonneg (by linarith [ht.1]) hL.le, (div_le_one hL).2 (by linarith [ht.2])⟩)
  have hparc : Continuous par :=
    continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)
  have hparδ : par δ = 0 := Subtype.ext (by rw [hpar δ ⟨le_rfl, by linarith⟩]; simp)
  have hpar1 : par (1 - δ) = 1 := Subtype.ext (by
    rw [hpar _ ⟨by linarith, le_rfl⟩, Icc.coe_one, div_eq_one_iff_eq hL.ne']; ring)
  have htime : ∀ t ∈ Icc δ (1 - δ),
      2 * π * (δ + (par t : ℝ) * (1 - 2 * δ)) = 2 * π * t := fun t ht => by
    rw [hpar t ht, div_mul_cancel₀ _ hL.ne']
    ring
  let Γ₀ : P × unitInterval → Canon.SphereThree := fun r =>
    if (r.2 : ℝ) ≤ δ then Θ (2 * π * r.2) (pos r.1)
    else if (r.2 : ℝ) ≤ 1 - δ then Hc (r.1, par r.2)
    else Θ (2 * π * ((r.2 : ℝ) - 1)) (pos (e (T 1 r.1)))
  have hHc0 : ∀ y, Hc (y, 0) = Θ (2 * π * δ) (pos y) := fun y => by
    show H₀ (T 0 y, 0) = _
    rw [hT0]
    by_cases hy : pos y ∈ Out
    · rw [show H₀ (y, 0) = _ from dif_pos (c := pos y ∈ Out) hy, hH0]
    · rw [show H₀ (y, 0) = _ from dif_neg (c := pos y ∈ Out) hy]
      simp
  have hHc1 : ∀ y, Hc (y, 1) = Θ (-(2 * π * δ)) (pos (e (T 1 y))) := fun y =>
    (h.flow_neg_apply _ _).symm
  have hΓc : Continuous Γ₀ := by
    have ht : Continuous fun r : P × unitInterval => (r.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le (h.continuous_flow.comp ((continuous_const.mul ht).prodMk
      (continuous_subtype_val.comp continuous_fst))) (Continuous.if_le
        (hHc.comp (continuous_fst.prodMk (hparc.comp ht)))
        (h.continuous_flow.comp ((continuous_const.mul (ht.sub continuous_const)).prodMk
          (continuous_subtype_val.comp (e.continuous.comp
            (hTc.comp (continuous_const.prodMk continuous_fst))))))
        ht continuous_const fun r hr => ?_) ht continuous_const fun r hr => ?_
    · show Hc (r.1, par r.2) = Θ _ _
      rw [hr, hpar1, hHc1]
      congr 1
      ring
    · show Θ _ _ = if _ then _ else _
      rw [if_pos (by rw [hr]; linarith), hr, hparδ, hHc0]
  have hlow : ∀ (y : P) (t : unitInterval), (t : ℝ) ≤ δ → Γ₀ (y, t) = Θ (2 * π * t) (pos y) :=
    fun y t ht => if_pos ht
  have hmid : ∀ (y : P) (t : unitInterval), (t : ℝ) ∈ Icc δ (1 - δ) →
      Γ₀ (y, t) = Hc (y, par t) := fun y t ht => by
    by_cases h' : (t : ℝ) ≤ δ
    · have he : (t : ℝ) = δ := le_antisymm h' ht.1
      rw [hlow y t h', he, hparδ, hHc0]
    · exact (if_neg h').trans (if_pos ht.2)
  have hhigh : ∀ (y : P) (t : unitInterval), 1 - δ ≤ (t : ℝ) →
      Γ₀ (y, t) = Θ (2 * π * ((t : ℝ) - 1)) (pos (e (T 1 y))) := fun y t ht => by
    by_cases h' : (t : ℝ) ≤ 1 - δ
    · have he : (t : ℝ) = 1 - δ := le_antisymm h' ht
      rw [hmid y t ⟨by linarith, h'⟩, he, hpar1, hHc1]
      congr 1
      ring
    · exact (if_neg fun h'' => h' (by linarith)).trans (if_neg h')
  have hone : ∀ y : P, Γ₀ (y, 1) = pos (e (T 1 y)) := fun y => by
    rw [hhigh y 1 (by rw [Icc.coe_one]; linarith), Icc.coe_one, sub_self, mul_zero, h.flow_zero]
  have hshell : ∀ (y : P) (t : unitInterval),
      pos y ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (15 / 16)) →
        Γ₀ (y, t) = Θ (2 * π * t) (pos y) := fun y t hy => by
    have hy1 : pos y ∈ σ '' (univ ×ˢ ball (0 : ℂ) 1) :=
      image_mono (prod_mono subset_rfl (closedBall_subset_ball (by norm_num))) hy
    rcases le_total (t : ℝ) δ with ht | ht
    · exact hlow y t ht
    rcases le_total (t : ℝ) (1 - δ) with ht' | ht'
    · rw [hmid y t ⟨ht, ht'⟩]
      show H₀ (T _ y, _) = _
      rw [hTfix _ y hy, hH₀in _ (hball1 hy1), htime _ ⟨ht, ht'⟩]
    · rw [hhigh y t ht']
      show Θ _ (e₀ (T 1 y)).1 = _
      rw [hTfix _ y hy, show ((e₀ y : P) : Canon.SphereThree) = pos y from
        (htop y).2.2 fun h' => h' hy1]
      conv_rhs => rw [show 2 * π * (t : ℝ) = 2 * π * ((t : ℝ) - 1) + 2 * π by ring, h.flow_add,
        h.flow_two_pi (hb32 (hball1 hy1))]
  -- the phase of a point of the period
  have hphase : ∀ r : P × unitInterval, ∃ s : ℝ,
      φ (Γ₀ r) = Complex.exp ((2 * π * s : ℝ) * Complex.I) ∧ ((r.2 : ℝ) ≤ δ → s = r.2) ∧
      (1 - δ ≤ (r.2 : ℝ) → s = r.2) ∧
      ((r.2 : ℝ) ∈ Icc δ (1 - δ) → s ∈ Icc δ (1 - δ)) := by
    rintro ⟨y, t⟩
    rcases le_total (t : ℝ) δ with ht | ht
    · refine ⟨t, ?_, fun _ => rfl, fun _ => rfl, id⟩
      rw [hlow y t ht, hturn y _ (by
        rw [abs_of_nonneg (mul_nonneg (by positivity) t.2.1)]
        exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans hδε)]
    rcases le_total (1 - δ) (t : ℝ) with ht' | ht'
    · refine ⟨t, ?_, fun _ => rfl, fun _ => rfl, id⟩
      rw [hhigh y t ht', hturn _ _ (by
          rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [t.2.2]))]
          nlinarith),
        show 2 * π * (t : ℝ) = 2 * π * ((t : ℝ) - 1) + 2 * π by ring]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hmid y t ⟨ht, ht'⟩]
    by_cases hy : pos (T (par t) y) ∈ Out
    · obtain ⟨-, s, hs, hsφ⟩ := hHrange.subset (mem_range_self
        ((⟨pos (T (par t) y), hy, (T (par t) y).2.2⟩, par t) :
          ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧ φ x = 1} × unitInterval))
      by_cases ht1 : (t : ℝ) = δ
      · refine ⟨t, ?_, fun _ => rfl, fun _ => rfl, id⟩
        rw [ht1, hparδ, hHc0, hturn y _ hδc]
      by_cases ht2 : (t : ℝ) = 1 - δ
      · refine ⟨t, ?_, fun _ => rfl, fun _ => rfl, id⟩
        rw [ht2, hpar1, hHc1, hturn _ _ (by rwa [abs_neg]),
          show 2 * π * (1 - δ) = -(2 * π * δ) + 2 * π by ring]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      refine ⟨s, ?_, fun h' => absurd (le_antisymm h' ht) ht1,
        fun h' => absurd (le_antisymm ht' h') ht2, fun _ => hs⟩
      show φ (H₀ (T (par t) y, par t)) = _
      rw [show H₀ (T (par t) y, par t) = _ from dif_pos (c := pos (T (par t) y) ∈ Out) hy]
      exact hsφ
    · refine ⟨t, ?_, fun _ => rfl, fun _ => rfl, id⟩
      show φ (H₀ (T (par t) y, par t)) = _
      rw [hH₀shell _ hy, htime _ ⟨ht, ht'⟩]
  have hmem : ∀ r : P × unitInterval, Γ₀ r ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ↔
      pos r.1 ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) := by
    rintro ⟨y, t⟩
    have hin : ∀ {x}, x ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) →
        x ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (15 / 16)) :=
      fun hx => image_mono (prod_mono subset_rfl (closedBall_subset_closedBall (by norm_num))) hx
    refine ⟨fun hx => ?_, fun hy => ?_⟩
    · by_contra hy
      rcases le_total (t : ℝ) δ with ht | ht
      · rw [hlow y t ht] at hx
        exact hy ((h.flow_mem_closedBall_iff (by norm_num) _ _).1 hx)
      rcases le_total (t : ℝ) (1 - δ) with ht' | ht'
      · rw [hmid y t ⟨ht, ht'⟩] at hx
        have hx1 : H₀ (T (par t) y, par t) ∉ Out := fun h' => h' (image_mono
          (prod_mono subset_rfl (closedBall_subset_ball (by norm_num))) hx)
        have hy1 := hball1 (not_not.1 (mt (hH₀mem _).2 hx1))
        change H₀ (T (par t) y, par t) ∈ _ at hx
        rw [hH₀in _ hy1, h.flow_mem_closedBall_iff (by norm_num)] at hx
        exact hy ((hTb _).1 ((hTfix (par t) _ (hin hx)).symm ▸ rfl : T (par t) (T (par t) y) =
          T (par t) y) ▸ hx)
      · rw [hhigh y t ht', h.flow_mem_closedBall_iff (by norm_num)] at hx
        have hfix : e (e (T 1 y)) = e (T 1 y) := Subtype.ext ((htop _).2.2 fun h' => h'
          (image_mono (prod_mono subset_rfl (closedBall_subset_ball (by norm_num))) hx))
        have h2 : pos (T 1 y) ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) := by
          rw [← e.injective hfix]
          exact hx
        exact hy ((hTb _).1 (hTfix 1 _ (hin h2)) ▸ h2)
    · rw [hshell y t (hin hy)]
      exact (h.flow_mem_closedBall_iff (by norm_num) _ _).2 hy
  refine ⟨⟨Γ₀, hΓc⟩, p, q, hlow, fun y => ?_, fun y t ht => ?_, hshell, ⟨?_, ?_, ?_⟩, ?_, hp, hq,
    fun y θ hy hθ => ⟨?_, fun y' hy' => ?_, ?_⟩⟩
  · show Γ₀ (y, 1) ∉ _ ∧ φ (Γ₀ (y, 1)) = 1
    rw [hone]
    exact (e (T 1 y)).2
  · show Γ₀ (y, t) = Θ _ (Γ₀ (y, 1))
    rw [hone, hhigh y t ht]
  · rintro ⟨y, t⟩ ⟨hy, h0, h1⟩
    refine ⟨fun h' => hy ((hmem _).1 h'), fun hφ => ?_⟩
    obtain ⟨s, hs, hs0, hs1, hsm⟩ := hphase (y, t)
    have hs01 : 0 < s ∧ s < 1 := by
      rcases le_total (t : ℝ) δ with ht | ht
      · rw [hs0 ht]; exact ⟨h0, h1⟩
      rcases le_total (t : ℝ) (1 - δ) with ht' | ht'
      · exact ⟨by linarith [(hsm ⟨ht, ht'⟩).1], by linarith [(hsm ⟨ht, ht'⟩).2]⟩
      · rw [hs1 ht']; exact ⟨h0, h1⟩
    have := eq_of_exp_two_pi_eq (s := s) (t := 0) (Circle.ext (by
      rw [Circle.coe_exp, ← hs, show φ (Γ₀ (y, t)) = 1 from hφ]
      simp)) (by rw [sub_zero, abs_of_pos hs01.1]; exact hs01.2)
    linarith
  · rintro ⟨y, t⟩ ⟨hy, h0, h1⟩ ⟨y', t'⟩ ⟨hy', h0', h1'⟩ hyy
    obtain ⟨s, hs, hs0, hs1, hsm⟩ := hphase (y, t)
    obtain ⟨s', hs', hs0', hs1', hsm'⟩ := hphase (y', t')
    change Γ₀ (y, t) = Γ₀ (y', t') at hyy
    have hb : ∀ {u : unitInterval} {s : ℝ}, ((u : ℝ) ≤ δ → s = u) → (1 - δ ≤ (u : ℝ) → s = u) →
        ((u : ℝ) ∈ Icc δ (1 - δ) → s ∈ Icc δ (1 - δ)) → 0 < (u : ℝ) → (u : ℝ) < 1 →
        0 < s ∧ s < 1 ∧ (s < δ → (u : ℝ) = s) ∧ (1 - δ < s → (u : ℝ) = s) ∧
          (s ∈ Icc δ (1 - δ) → (u : ℝ) ∈ Icc δ (1 - δ)) := by
      intro u s a b c u0 u1
      rcases le_total (u : ℝ) δ with hu | hu
      · rw [a hu]; exact ⟨u0, u1, fun _ => rfl, fun _ => rfl, id⟩
      rcases le_total (u : ℝ) (1 - δ) with hu' | hu'
      · obtain ⟨c1, c2⟩ := c ⟨hu, hu'⟩
        exact ⟨by linarith, by linarith, fun h' => absurd c1 (not_le.2 h'),
          fun h' => absurd c2 (not_le.2 h'), fun _ => ⟨hu, hu'⟩⟩
      · rw [b hu']; exact ⟨u0, u1, fun _ => rfl, fun _ => rfl, id⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hb hs0 hs1 hsm h0 h1
    obtain ⟨b1, b2, b3, b4, b5⟩ := hb hs0' hs1' hsm' h0' h1'
    have hss : s = s' := eq_of_exp_two_pi_eq (Circle.ext (by
      rw [Circle.coe_exp, Circle.coe_exp, ← hs, ← hs', hyy]))
      (by rw [abs_lt]; constructor <;> linarith)
    rcases lt_or_ge s δ with hlt | hge
    · have htt : t = t' := Subtype.ext (by rw [a3 hlt, b3 (hss ▸ hlt), hss])
      subst htt
      rw [hlow y t (by rw [a3 hlt]; exact hlt.le), hlow y' t (by rw [a3 hlt]; exact hlt.le)] at hyy
      refine Prod.ext (Subtype.ext ?_) rfl
      simpa only [h.flow_neg_apply] using congrArg (Θ (-(2 * π * (t : ℝ)))) hyy
    rcases lt_or_ge (1 - δ) s with hgt | hle
    · have htt : t = t' := Subtype.ext (by rw [a4 hgt, b4 (hss ▸ hgt), hss])
      subst htt
      rw [hhigh y t (by rw [a4 hgt]; exact hgt.le), hhigh y' t (by rw [a4 hgt]; exact hgt.le)]
        at hyy
      have := congrArg (Θ (-(2 * π * ((t : ℝ) - 1)))) hyy
      rw [h.flow_neg_apply, h.flow_neg_apply] at this
      exact Prod.ext ((hTb 1).1 (e.injective (Subtype.ext this))) rfl
    · have ht := a5 ⟨hge, hle⟩
      have ht' := b5 (hss ▸ ⟨hge, hle⟩)
      rw [hmid y t ht, hmid y' t' ht'] at hyy
      have hinjH : ∀ r r' : P × unitInterval, H₀ r = H₀ r' → r = r' := fun r r' hr => by
        by_cases hO : pos r.1 ∈ Out
        · have hO' : pos r'.1 ∈ Out := (hH₀mem r').1 (hr ▸ (hH₀mem r).2 hO)
          rw [show H₀ r = _ from dif_pos hO, show H₀ r' = _ from dif_pos hO'] at hr
          have hh := Prod.ext_iff.1 (hHinj hr)
          exact Prod.ext (Subtype.ext (congrArg Subtype.val hh.1 :)) hh.2
        · have hO' : pos r'.1 ∉ Out := fun h' => hO ((hH₀mem r).1 (hr ▸ (hH₀mem r').2 h'))
          have hs2 := eq_of_exp_two_pi_eq (s := δ + r.2 * (1 - 2 * δ))
            (t := δ + r'.2 * (1 - 2 * δ)) (Circle.ext (by
              rw [Circle.coe_exp, Circle.coe_exp, ← hH₀shell r hO, ← hH₀shell r' hO', hr]))
            (by rw [abs_lt]; constructor <;> nlinarith [r.2.2.1, r.2.2.2, r'.2.2.1, r'.2.2.2])
          have hu : r.2 = r'.2 := Subtype.ext (mul_right_cancel₀ hL.ne' (by linarith))
          rw [hH₀in r (hball1 (not_not.1 hO)), hH₀in r' (hball1 (not_not.1 hO')), hu] at hr
          refine Prod.ext (Subtype.ext ?_) hu
          simpa only [h.flow_neg_apply] using
            congrArg (Θ (-(2 * π * (δ + (r'.2 : ℝ) * (1 - 2 * δ))))) hr
      have hh := Prod.ext_iff.1 (hinjH (T (par t) y, par t) (T (par t') y', par t') hyy)
      have hp2 : par t = par t' := hh.2
      have htt : t = t' := Subtype.ext (by
        have h3 := (congrArg Subtype.val hp2).symm.trans (hpar _ ht)
        rw [hpar _ ht'] at h3
        have h4 := mul_right_cancel₀ (inv_ne_zero hL.ne')
          (by simpa [div_eq_mul_inv] using h3.symm : ((t : ℝ) - δ) * (1 - 2 * δ)⁻¹ =
            ((t' : ℝ) - δ) * (1 - 2 * δ)⁻¹)
        linarith)
      subst htt
      exact Prod.ext ((hTb _).1 hh.1) rfl
  · rintro x ⟨hx, hx1⟩
    have hx34 : x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) :=
      fun h' => hx (image_mono (prod_mono subset_rfl ball_subset_closedBall) h')
    have hn : ‖φ x‖ = 1 := h.norm_eq_one x fun h' =>
      hx (image_mono (prod_mono subset_rfl (closedBall_subset_closedBall (by norm_num))) h')
    obtain ⟨s, hs, hsφ⟩ : ∃ s ∈ Ioo (0 : ℝ) 1,
        φ x = Complex.exp ((2 * π * s : ℝ) * Complex.I) := by
      refine ⟨Int.fract ((φ x).arg / (2 * π)), ⟨lt_of_le_of_ne (Int.fract_nonneg _) ?_,
        Int.fract_lt_one _⟩, ?_⟩
      · intro h0
        refine hx1 ?_
        have h1 := Complex.norm_mul_exp_arg_mul_I (φ x)
        obtain ⟨n, hn'⟩ := Int.fract_eq_zero_iff.1 h0.symm
        rw [hn, Complex.ofReal_one, one_mul,
          show (φ x).arg = (n : ℝ) * (2 * π) by rw [hn', div_mul_cancel₀ _ (by positivity)]] at h1
        rw [← h1]
        push_cast
        rw [mul_assoc]
        exact Complex.exp_int_mul_two_pi_mul_I n
      · have h1 := Complex.norm_mul_exp_arg_mul_I (φ x)
        rw [hn, Complex.ofReal_one, one_mul] at h1
        conv_lhs => rw [← h1]
        rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity)]
        push_cast
        rw [sub_mul, Complex.exp_sub,
          show (2 : ℂ) * π * (⌊(φ x).arg / (2 * π)⌋ : ℂ) * Complex.I =
            (⌊(φ x).arg / (2 * π)⌋ : ℂ) * (2 * π * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, div_one]
    have hclean : ∀ r : P × unitInterval, Γ₀ r = x →
        pos r.1 ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) :=
      fun r hr h' => hx (hr ▸ (hmem r).2 h')
    rcases lt_or_ge s δ with hlt | hge
    · have hab : |2 * π * s| ≤ ε := by
        rw [abs_of_pos (mul_pos (by positivity) hs.1)]
        exact (mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans hδε
      let y : P := ⟨Θ (-(2 * π * s)) x, fun h' => hx34
        ((h.flow_mem_ball_iff (by norm_num) _ _).1 h'), by
          rw [h.map_flow hx34 hsφ hab (by rwa [abs_neg]), neg_add_cancel]; simp⟩
      have hy : Γ₀ (y, ⟨s, hs.1.le, hs.2.le⟩) = x := by
        rw [hlow y ⟨s, hs.1.le, hs.2.le⟩ hlt.le]
        exact h.flow_apply_neg _ _
      exact ⟨(y, ⟨s, hs.1.le, hs.2.le⟩), ⟨hclean _ hy, hs⟩, hy⟩
    rcases lt_or_ge (1 - δ) s with hgt | hle
    · have hab : |2 * π * (s - 1)| ≤ ε := by
        rw [abs_of_neg (mul_neg_of_pos_of_neg (by positivity) (by linarith [hs.2]))]
        nlinarith
      have hsφ' : φ x = Complex.exp ((2 * π * (s - 1) : ℝ) * Complex.I) := by
        rw [hsφ, show 2 * π * s = 2 * π * (s - 1) + 2 * π by ring]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      let y' : P := ⟨Θ (-(2 * π * (s - 1))) x, fun h' => hx34
        ((h.flow_mem_ball_iff (by norm_num) _ _).1 h'), by
          rw [h.map_flow hx34 hsφ' hab (by rwa [abs_neg]), neg_add_cancel]; simp⟩
      obtain ⟨y, hy⟩ := (hTb 1).2 (e.symm y')
      have hyx : Γ₀ (y, ⟨s, hs.1.le, hs.2.le⟩) = x := by
        rw [hhigh y ⟨s, hs.1.le, hs.2.le⟩ hgt.le, hy, e.apply_symm_apply]
        exact h.flow_apply_neg _ _
      exact ⟨(y, ⟨s, hs.1.le, hs.2.le⟩), ⟨hclean _ hyx, hs⟩, hyx⟩
    · obtain ⟨u, y₁, hyu⟩ : ∃ (u : unitInterval) (y₁ : P), H₀ (y₁, u) = x := by
        by_cases hO : x ∈ Out
        · obtain ⟨⟨a, u⟩, hau⟩ := hHrange.superset (show x ∈ _ from ⟨hO, s, ⟨hge, hle⟩, hsφ⟩)
          exact ⟨u, ⟨a.1, hout34 a.2.1, a.2.2⟩, (dif_pos a.2.1).trans hau⟩
        · have hx32 := hb32 (hball1 (not_not.1 hO))
          let y₁ : P := ⟨Θ (-(2 * π * s)) x, fun h' => hx34
            ((h.flow_mem_ball_iff (by norm_num) _ _).1 h'), by
              rw [h.map_flow_shell hx34 hx32, hsφ, ← Complex.exp_add, ← add_mul,
                ← Complex.ofReal_add, neg_add_cancel]
              simp⟩
          refine ⟨par s, y₁, ?_⟩
          rw [hH₀in _ ((h.flow_mem_closedBall_iff (by norm_num) _ x).2 (hball1 (not_not.1 hO))),
            htime s ⟨hge, hle⟩]
          exact h.flow_apply_neg _ _
      obtain ⟨y, hy⟩ := (hTb u).2 y₁
      have hu0 := u.2.1
      have hu1 := u.2.2
      let t : unitInterval := ⟨δ + u * (1 - 2 * δ), by nlinarith, by nlinarith⟩
      have htI : (t : ℝ) ∈ Icc δ (1 - δ) :=
        ⟨by show δ ≤ δ + u * (1 - 2 * δ); nlinarith,
          by show δ + u * (1 - 2 * δ) ≤ 1 - δ; nlinarith⟩
      have hpt : par t = u := Subtype.ext (by
        rw [hpar _ htI]
        show (δ + u * (1 - 2 * δ) - δ) / (1 - 2 * δ) = u
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hL.ne'])
      have hyx : Γ₀ (y, t) = x := by
        rw [hmid y t htI, hpt]
        show H₀ (T u y, u) = x
        rw [hy, hyu]
      exact ⟨(y, t), ⟨hclean _ hyx, by linarith [htI.1], by linarith [htI.2]⟩, hyx⟩
  · rintro ⟨y, t⟩ ⟨hx, hx1⟩
    refine ⟨fun h' => hx ((hmem _).2 h'), lt_of_le_of_ne t.2.1 fun h0 => hx1 ?_,
      lt_of_le_of_ne t.2.2 fun h1 => hx1 ?_⟩
    · show φ (Γ₀ (y, t)) = 1
      rw [hlow y t (h0 ▸ hδ.le), ← h0, mul_zero, h.flow_zero]
      exact y.2.2
    · show φ (Γ₀ (y, t)) = 1
      rw [show t = 1 from Subtype.ext h1, hone]
      exact (e (T 1 y)).2.2
  · show _ = Γ₀ (y, 1)
    rw [hone, (hpq y θ hy hθ).1]
  · refine (hpq y θ hy hθ).2 y' (Subtype.ext ?_)
    exact (hone y').symm.trans hy'
  · obtain ⟨y', hy'⟩ := (hTb 1).2 (e.symm y)
    exact ⟨y', (hone y').trans (by rw [hy', e.apply_symm_apply])⟩

end FarFloer.FibredDetection.IsSheetTurning
