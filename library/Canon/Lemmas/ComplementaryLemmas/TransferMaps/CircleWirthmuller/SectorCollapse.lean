import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UnitInterval

/-!
# Opening a sector of the plane

The sector of the nonzero complex numbers with argument between `-1` and `1` is homeomorphic to the
plane, so the sphere collapses onto the one-point compactification of the sector, which is again a
sphere. This map of the sphere is homotopic to the identity.

## Main definitions

* `ComplementaryLemmas.TransferMaps.sectorCollapse`: the homotopy.
-/

open Complex Filter Set Topology unitInterval

noncomputable section

namespace ComplementaryLemmas.TransferMaps

section General

variable {K S T X Y Z : Type*} [TopologicalSpace K] [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A function `s ↦ F (κ s, s)` is continuous if `F` is continuous and, where `κ` is not, does not
depend on the variable in the compact space `K`. -/
theorem continuous_of_constant [CompactSpace K] {F : K × S → Z} (hF : Continuous F) {κ : S → K}
    (h : ∀ s, ContinuousAt κ s ∨ ∀ k k', F (k, s) = F (k', s)) :
    Continuous fun s => F (κ s, s) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  obtain h | h := h s
  · exact hF.continuousAt.comp (h.prodMk continuousAt_id)
  · intro N hN
    have key : ∀ᶠ s' in 𝓝 s, ∀ k ∈ (univ : Set K), F (k, s') ∈ N :=
      isCompact_univ.eventually_forall_of_forall_eventually fun k _ =>
        (hF.comp continuous_swap).continuousAt.eventually
          (show N ∈ 𝓝 (F (k, s)) from h (κ s) k ▸ hN)
    exact key.mono fun s' hs' => hs' _ trivial

/-- The collapses onto the images of a family of embeddings `ψ t` form a continuous family if they
are continuous over the images. -/
theorem continuous_collapse_family [CompactSpace T] [T2Space T] [T2Space Y] [LocallyCompactSpace Y]
    {ψ : T × X → Y} (hψ : Continuous ψ) {κ : T × OnePoint Y → OnePoint X}
    (h₁ : ∀ t x, κ (t, ψ (t, x)) = x) (h₂ : ∀ t v x, κ (t, v) = .some x → v = ψ (t, x))
    (h : ∀ t x, ContinuousAt κ (t, ψ (t, x))) : Continuous κ := by
  refine continuous_iff_continuousAt.2 fun ⟨t, v⟩ => ?_
  induction e : κ (t, v) using OnePoint.rec with
  | coe x => exact h₂ t v x e ▸ h t x
  | infty =>
    show Tendsto κ _ (𝓝 (κ (t, v)))
    rw [e, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨-, hC⟩
    have hc : IsCompact ((fun p : T × X => (p.1, (ψ p : OnePoint Y))) '' univ ×ˢ C) :=
      (isCompact_univ.prod hC).image (continuous_fst.prodMk (OnePoint.continuous_coe.comp hψ))
    have hn : (t, v) ∉ (fun p : T × X => (p.1, (ψ p : OnePoint Y))) '' univ ×ˢ C := by
      rintro ⟨⟨t', x⟩, -, hx⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact OnePoint.coe_ne_infty x ((h₁ t' x).symm.trans e)
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with ⟨t', v'⟩ hv'
    induction e' : κ (t', v') using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x => exact Or.inl ⟨x, fun hx => hv' ⟨(t', x), ⟨trivial, hx⟩,
        Prod.ext rfl (h₂ t' v' x e').symm⟩, rfl⟩

end General

/-- The quotient `(exp (t w) - 1) / t`, which is `w` for `t = 0`. -/
def expDiv (t : ℝ) (w : ℂ) : ℂ := w * dslope exp 0 (t * w)

/-- The quotient `log (1 + t v) / t`, which is `v` for `t = 0`. -/
def logDiv (t : ℝ) (v : ℂ) : ℂ := v * dslope log 1 (1 + t * v)

theorem mul_expDiv (t : ℝ) (w : ℂ) : t * expDiv t w = exp (t * w) - 1 := by
  have h := sub_smul_dslope exp 0 (t * w)
  rwa [sub_zero, exp_zero, smul_eq_mul, mul_assoc] at h

theorem mul_logDiv (t : ℝ) (v : ℂ) : t * logDiv t v = log (1 + t * v) := by
  have h := sub_smul_dslope log 1 (1 + t * v)
  rwa [add_sub_cancel_left, log_one, sub_zero, smul_eq_mul, mul_assoc] at h

theorem expDiv_zero (w : ℂ) : expDiv 0 w = w := by
  rw [expDiv, ofReal_zero, zero_mul, dslope_same, Complex.deriv_exp, exp_zero, mul_one]

theorem logDiv_zero (v : ℂ) : logDiv 0 v = v := by
  rw [logDiv, ofReal_zero, zero_mul, add_zero, dslope_same,
    (hasDerivAt_log one_mem_slitPlane).deriv, inv_one, mul_one]

theorem continuous_expDiv : Continuous fun p : ℝ × ℂ => expDiv p.1 p.2 := by
  have h : Continuous (dslope exp 0) := continuousOn_univ.1
    ((continuousOn_dslope univ_mem).2 ⟨continuous_exp.continuousOn, differentiableAt_exp⟩)
  unfold expDiv
  fun_prop

theorem continuousAt_logDiv {t : ℝ} {v : ℂ} (h : 1 + t * v ∈ slitPlane) :
    ContinuousAt (fun p : ℝ × ℂ => logDiv p.1 p.2) (t, v) := by
  have h' : ContinuousOn (dslope log 1) slitPlane :=
    (continuousOn_dslope (isOpen_slitPlane.mem_nhds one_mem_slitPlane)).2
      ⟨fun z hz => (continuousAt_clog hz).continuousWithinAt,
        (hasDerivAt_log one_mem_slitPlane).differentiableAt⟩
  refine continuousAt_snd.mul (ContinuousAt.comp (f := fun p : ℝ × ℂ => 1 + (p.1 : ℂ) * p.2)
    (h'.continuousAt (isOpen_slitPlane.mem_nhds h)) ?_)
  fun_prop

theorem one_add_mul_expDiv (t : ℝ) (w : ℂ) : 1 + t * expDiv t w = exp (t * w) := by
  rw [mul_expDiv, add_sub_cancel]

theorem logDiv_expDiv {t : ℝ} {w : ℂ} (h : |t * w.im| < Real.pi) : logDiv t (expDiv t w) = w := by
  obtain rfl | ht := eq_or_ne t 0
  · rw [expDiv_zero, logDiv_zero]
  · refine mul_left_cancel₀ (ofReal_ne_zero.2 ht) ?_
    rw [mul_logDiv, one_add_mul_expDiv, log_exp] <;> rw [im_ofReal_mul]
    · exact (abs_lt.1 h).1
    · exact (abs_lt.1 h).2.le

theorem expDiv_logDiv {t : ℝ} {v : ℂ} (h : 1 + t * v ∈ slitPlane) :
    expDiv t (logDiv t v) = v := by
  obtain rfl | ht := eq_or_ne t 0
  · rw [expDiv_zero, logDiv_zero]
  · refine mul_left_cancel₀ (ofReal_ne_zero.2 ht) ?_
    rw [mul_expDiv, mul_logDiv, exp_log (slitPlane_ne_zero h), add_sub_cancel_left]

/-- The map `u ↦ u / (1 + t |u|)` of the line to an interval. -/
def squeeze (t u : ℝ) : ℝ := u / (1 + t * |u|)

/-- The inverse `y ↦ y / (1 - t |y|)`. -/
def unsqueeze (t y : ℝ) : ℝ := y / (1 - t * |y|)

theorem one_add_mul_abs_pos {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : 0 < 1 + t * |u| := by positivity

theorem abs_mul_squeeze_lt {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : |t * squeeze t u| < 1 := by
  rw [squeeze, ← mul_div_assoc, abs_div, abs_mul, abs_of_nonneg ht,
    abs_of_pos (one_add_mul_abs_pos ht u), div_lt_one (one_add_mul_abs_pos ht u)]
  exact lt_one_add _

theorem unsqueeze_squeeze {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : unsqueeze t (squeeze t u) = u := by
  have h := one_add_mul_abs_pos ht u
  rw [unsqueeze, squeeze, abs_div, abs_of_pos h]
  have e : 1 - t * (|u| / (1 + t * |u|)) = 1 / (1 + t * |u|) := by field_simp; ring
  rw [e, div_div_div_cancel_right₀ h.ne', div_one]

theorem squeeze_unsqueeze {t y : ℝ} (h : t * |y| < 1) : squeeze t (unsqueeze t y) = y := by
  have h := sub_pos.2 h
  rw [squeeze, unsqueeze, abs_div, abs_of_pos h]
  have e : 1 + t * (|y| / (1 - t * |y|)) = 1 / (1 - t * |y|) := by field_simp; ring
  rw [e, div_div_div_cancel_right₀ h.ne', div_one]

/-- The embeddings of the plane whose first member is the identity and whose last member is the
homeomorphism `x + i u ↦ exp (x + i u / (1 + |u|))` onto the sector. -/
def sectorMap (p : I × ℂ) : ℂ :=
  expDiv p.1 (p.2.re + squeeze p.1 p.2.im * Complex.I) + (p.1 : ℝ)

theorem continuous_sectorMap : Continuous sectorMap := by
  have h : Continuous fun p : I × ℂ => squeeze p.1 p.2.im :=
    (continuous_im.comp continuous_snd).div (by fun_prop)
      fun p => (one_add_mul_abs_pos p.1.2.1 _).ne'
  exact (continuous_expDiv.comp (g := fun p : ℝ × ℂ => expDiv p.1 p.2)
    (f := fun p : I × ℂ => ((p.1 : ℝ), (p.2.re + squeeze p.1 p.2.im * Complex.I : ℂ)))
      (by fun_prop)).add (by fun_prop)

/-- The image of the embedding `t`. -/
def sectorSet : Set (I × ℂ) :=
  {p | 1 + ((p.1 : ℝ) : ℂ) * (p.2 - (p.1 : ℝ)) ∈ slitPlane ∧
    (p.1 : ℝ) * |(logDiv p.1 (p.2 - (p.1 : ℝ))).im| < 1}

/-- The inverse of the embedding `t` on its image. -/
def sectorInv (p : I × ℂ) : ℂ :=
  (logDiv p.1 (p.2 - (p.1 : ℝ))).re +
    unsqueeze p.1 (logDiv p.1 (p.2 - (p.1 : ℝ))).im * Complex.I

theorem exp_mem_slitPlane_of_abs_lt {w : ℂ} (h : |w.im| < Real.pi) : exp w ∈ slitPlane := by
  refine mem_slitPlane_iff_arg.2 ⟨?_, exp_ne_zero w⟩
  rw [← log_im, log_exp (abs_lt.1 h).1 (abs_lt.1 h).2.le]
  exact (abs_lt.1 h).2.ne

theorem sectorMap_mem (t : I) (z : ℂ) : (t, sectorMap (t, z)) ∈ sectorSet ∧
    sectorInv (t, sectorMap (t, z)) = z := by
  let w : ℂ := z.re + squeeze t z.im * Complex.I
  have hre : w.re = z.re := by simp [w]
  have him : w.im = squeeze t z.im := by simp [w]
  have h : |(t : ℝ) * w.im| < 1 := him ▸ abs_mul_squeeze_lt t.2.1 z.im
  have hpi := h.trans (one_lt_two.trans_le Real.two_le_pi)
  have e : sectorMap (t, z) - (t : ℝ) = expDiv t w := add_sub_cancel_right _ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show 1 + ((t : ℝ) : ℂ) * (sectorMap (t, z) - (t : ℝ)) ∈ slitPlane
    rw [e, one_add_mul_expDiv]
    exact exp_mem_slitPlane_of_abs_lt (by rwa [im_ofReal_mul])
  · show (t : ℝ) * |(logDiv t (sectorMap (t, z) - (t : ℝ))).im| < 1
    rwa [e, logDiv_expDiv hpi, ← abs_of_nonneg t.2.1, ← abs_mul]
  · show ((logDiv t (sectorMap (t, z) - (t : ℝ))).re : ℂ) +
      unsqueeze t (logDiv t (sectorMap (t, z) - (t : ℝ))).im * Complex.I = z
    rw [e, logDiv_expDiv hpi, hre, him, unsqueeze_squeeze t.2.1, re_add_im]

theorem sectorMap_sectorInv {p : I × ℂ} (h : p ∈ sectorSet) :
    sectorMap (p.1, sectorInv p) = p.2 := by
  have hre : (sectorInv p).re = (logDiv p.1 (p.2 - (p.1 : ℝ))).re := by simp [sectorInv]
  have him : (sectorInv p).im = unsqueeze p.1 (logDiv p.1 (p.2 - (p.1 : ℝ))).im := by
    simp [sectorInv]
  rw [sectorMap, hre, him, squeeze_unsqueeze h.2, re_add_im, expDiv_logDiv h.1, sub_add_cancel]

theorem continuousAt_logDiv_sub {p : I × ℂ} (hp : p ∈ sectorSet) :
    ContinuousAt (fun p : I × ℂ => logDiv p.1 (p.2 - (p.1 : ℝ))) p :=
  (continuousAt_logDiv hp.1).comp (f := fun p : I × ℂ => ((p.1 : ℝ), p.2 - ((p.1 : ℝ) : ℂ)))
    (by fun_prop)

theorem sectorSet_mem_nhds {p : I × ℂ} (hp : p ∈ sectorSet) : sectorSet ∈ 𝓝 p := by
  have h₁ : ContinuousAt (fun p : I × ℂ => (p.1 : ℝ) * |(logDiv p.1 (p.2 - (p.1 : ℝ))).im|) p :=
    ContinuousAt.mul (by fun_prop)
      (continuous_im.continuousAt.comp (continuousAt_logDiv_sub hp)).abs
  have h₂ : ContinuousAt (fun p : I × ℂ => 1 + ((p.1 : ℝ) : ℂ) * (p.2 - (p.1 : ℝ))) p := by
    fun_prop
  exact inter_mem (h₂ (isOpen_slitPlane.mem_nhds hp.1)) (h₁ (isOpen_Iio.mem_nhds hp.2))

theorem continuousAt_sectorInv {p : I × ℂ} (hp : p ∈ sectorSet) : ContinuousAt sectorInv p := by
  have h := continuousAt_logDiv_sub hp
  have h₁ : ContinuousAt (fun p : I × ℂ => (logDiv p.1 (p.2 - (p.1 : ℝ))).re) p :=
    continuous_re.continuousAt.comp h
  have h₂ : ContinuousAt (fun p : I × ℂ => (logDiv p.1 (p.2 - (p.1 : ℝ))).im) p :=
    continuous_im.continuousAt.comp h
  have h₃ : ContinuousAt (fun p : I × ℂ => unsqueeze p.1 (logDiv p.1 (p.2 - (p.1 : ℝ))).im) p :=
    h₂.div (continuousAt_const.sub (ContinuousAt.mul (by fun_prop) h₂.abs)) (sub_pos.2 hp.2).ne'
  exact (continuous_ofReal.continuousAt.comp h₁).add
    ((continuous_ofReal.continuousAt.comp h₃).mul continuousAt_const)

open Classical in
/-- The collapse of the sphere onto the one-point compactification of the image of the embedding
`t`. It is a homotopy from the identity to the collapse onto the sector. -/
def sectorCollapse : C(I × OnePoint ℂ, OnePoint ℂ) where
  toFun p := p.2.elim .infty fun v =>
    if (p.1, v) ∈ sectorSet then .some (sectorInv (p.1, v)) else .infty
  continuous_toFun := by
    refine continuous_collapse_family continuous_sectorMap (fun t z => ?_) (fun t v z h => ?_)
      fun t z => ?_
    · exact (if_pos (sectorMap_mem t z).1).trans (congrArg OnePoint.some (sectorMap_mem t z).2)
    · induction v using OnePoint.rec with
      | infty => exact (OnePoint.infty_ne_coe z h).elim
      | coe v =>
        by_cases hv : (t, v) ∈ sectorSet
        · obtain rfl := OnePoint.coe_injective ((if_pos hv).symm.trans h)
          exact congrArg OnePoint.some (sectorMap_sectorInv hv).symm
        · exact (OnePoint.infty_ne_coe z ((if_neg hv).symm.trans h)).elim
    · have ho : IsOpenEmbedding fun p : I × ℂ => (p.1, (p.2 : OnePoint ℂ)) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      have hp := (sectorMap_mem t z).1
      refine (ho.continuousAt_iff (x := (t, sectorMap (t, z)))).1 ?_
      refine ((OnePoint.continuous_coe.continuousAt.comp
        (continuousAt_sectorInv hp)).congr_of_eventuallyEq ?_)
      filter_upwards [sectorSet_mem_nhds hp] with q hq
      exact if_pos hq

theorem sectorCollapse_sectorMap (t : I) (z : ℂ) :
    sectorCollapse (t, .some (sectorMap (t, z))) = .some z :=
  (if_pos (sectorMap_mem t z).1).trans (congrArg OnePoint.some (sectorMap_mem t z).2)

/-- The homotopy begins with the identity. -/
theorem sectorCollapse_zero (v : OnePoint ℂ) : sectorCollapse (0, v) = v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v =>
    have e : sectorMap (0, v) = v := by
      simp [sectorMap, expDiv_zero, squeeze]
    exact (congrArg (fun w : ℂ => sectorCollapse (0, w)) e.symm).trans
      (sectorCollapse_sectorMap 0 v)

/-- The points that the collapse does not send to infinity lie in the image of the embedding. -/
theorem eq_sectorMap_of_sectorCollapse {t : I} {v : OnePoint ℂ} {z : ℂ}
    (h : sectorCollapse (t, v) = .some z) : v = .some (sectorMap (t, z)) := by
  induction v using OnePoint.rec with
  | infty => exact (OnePoint.infty_ne_coe z h).elim
  | coe v =>
    by_cases hv : (t, v) ∈ sectorSet
    · obtain rfl := OnePoint.coe_injective ((if_pos hv).symm.trans h)
      exact congrArg OnePoint.some (sectorMap_sectorInv hv).symm
    · exact (OnePoint.infty_ne_coe z ((if_neg hv).symm.trans h)).elim

/-- The last embedding maps the plane to the sector. -/
theorem sectorMap_one (z : ℂ) :
    sectorMap (1, z) = exp (z.re + squeeze 1 z.im * Complex.I) := by
  have h := one_add_mul_expDiv 1 (z.re + squeeze 1 z.im * Complex.I)
  rw [ofReal_one, one_mul, one_mul] at h
  rw [← h, add_comm]
  simp [sectorMap]

end ComplementaryLemmas.TransferMaps
