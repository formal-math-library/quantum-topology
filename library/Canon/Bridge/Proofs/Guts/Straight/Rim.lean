/-
The rim step of straightening.
-/
import Canon.Bridge.Proofs.Guts.Straight.RimLevel
import Canon.Bridge.Proofs.Guts.Straight.RimShear
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.RimCoords
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The rim step

A set with collar coordinates, meeting the curves that bound `P` in finitely many points, becomes
straight at the rims of a disc system by a motion that keeps `P` and moves the points of the slabs
near the middle discs only. The cylinder over a rim is read in the punctured plane; there a small
motion makes some level transversal, a shear makes the crossings vertical near it and a slide of
the heights makes it the middle one.

## Main results

* `SkeinStructure.Guts.exists_keepsSet_isRimStraight`: the rim step.
-/

open Set Filter Topology Metric Function
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- The point of the cylinder over the rim at a point of the punctured plane. -/
private def polarPoint (u : ℂ) : SlabModel :=
  (⟨u / (‖u‖ : ℂ), mem_closedBall_zero_iff.2 (by
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self_le_one _)⟩, Real.log ‖u‖)

private theorem norm_polarPoint {u : ℂ} (hu : u ≠ 0) : ‖((polarPoint u).1 : ℂ)‖ = 1 := by
  show ‖u / (‖u‖ : ℂ)‖ = 1
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hu)]

private theorem continuousAt_polarPoint {u : ℂ} (hu : u ≠ 0) : ContinuousAt polarPoint u := by
  refine ContinuousAt.prodMk ?_ (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hu))
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
  exact continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (by simpa using hu)

private theorem polarPoint_mul_exp {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) (t : ℝ) :
    polarPoint ((z : ℂ) * Real.exp t) = (z, t) := by
  have hn : ‖(z : ℂ) * (Real.exp t : ℂ)‖ = Real.exp t := by
    rw [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
  refine Prod.ext (Subtype.ext ?_) (show Real.log _ = t by rw [hn, Real.log_exp])
  show (z : ℂ) * (Real.exp t : ℂ) / (‖(z : ℂ) * (Real.exp t : ℂ)‖ : ℂ) = z
  rw [hn, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')]

private theorem mul_exp_ne_zero {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) : z * (Real.exp t : ℂ) ≠ 0 :=
  mul_ne_zero (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))
    (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')

/-- The cylinder over the rim with the depth under it, as the half-space. -/
private def collarChart : OpenPartialHomeomorph SlabModel UpperSpace where
  toFun p := ((p.1 : ℂ) / (‖(p.1 : ℂ)‖ : ℂ) * Real.exp p.2,
    ⟨1 - ‖(p.1 : ℂ)‖, mem_Ici.2 (sub_nonneg.2 (mem_closedBall_zero_iff.1 p.1.2))⟩)
  invFun q := (⟨(max 0 (1 - (q.2 : ℝ)) : ℝ) * (q.1 / (‖q.1‖ : ℂ)), mem_closedBall_zero_iff.2 (by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
      Real.norm_of_nonneg (le_max_left _ _)]
    exact mul_le_one₀ (max_le zero_le_one (by linarith [q.2.2.out])) (by positivity)
      (div_self_le_one _))⟩, Real.log ‖q.1‖)
  source := {p | (p.1 : ℂ) ≠ 0}
  target := {q | q.1 ≠ 0 ∧ (q.2 : ℝ) < 1}
  map_source' p hp := ⟨mul_ne_zero (div_ne_zero hp (by simpa using hp))
    (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'),
    show 1 - ‖(p.1 : ℂ)‖ < 1 by linarith [norm_pos_iff.2 hp]⟩
  map_target' q hq := by
    show ((max 0 (1 - (q.2 : ℝ)) : ℝ) : ℂ) * (q.1 / (‖q.1‖ : ℂ)) ≠ 0
    rw [max_eq_right (by linarith [hq.2])]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [hq.2]))
      (div_ne_zero hq.1 (by simpa using hq.1))
  left_inv' p hp := by
    have hn : ‖(p.1 : ℂ) / (‖(p.1 : ℂ)‖ : ℂ) * (Real.exp p.2 : ℂ)‖ = Real.exp p.2 := by
      rw [norm_mul, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hp),
        one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Prod.ext (Subtype.ext ?_) (show Real.log _ = p.2 by rw [hn, Real.log_exp])
    show ((max 0 (1 - (1 - ‖(p.1 : ℂ)‖)) : ℝ) : ℂ) * (_ / (‖_‖ : ℂ)) = _
    rw [hn, sub_sub_cancel, max_eq_right (norm_nonneg _),
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'),
      mul_div_cancel₀ _ (by simpa using hp)]
  right_inv' q hq := by
    have hn : ‖((max 0 (1 - (q.2 : ℝ)) : ℝ) : ℂ) * (q.1 / (‖q.1‖ : ℂ))‖ = 1 - (q.2 : ℝ) := by
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
        Real.norm_of_nonneg (le_max_left _ _), max_eq_right (by linarith [hq.2]),
        div_self (norm_ne_zero_iff.2 hq.1), mul_one]
    refine Prod.ext ?_ (Subtype.ext (show 1 - ‖_‖ = (q.2 : ℝ) by rw [hn, sub_sub_cancel]))
    show ((max 0 (1 - (q.2 : ℝ)) : ℝ) : ℂ) * _ / (‖_‖ : ℂ) * (Real.exp (Real.log ‖q.1‖) : ℂ) = _
    rw [hn, max_eq_right (by linarith [hq.2]),
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith [hq.2])),
      Real.exp_log (norm_pos_iff.2 hq.1), div_mul_cancel₀ _ (by simpa using hq.1)]
  open_source := isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)
  open_target := (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  continuousOn_toFun := by
    refine ContinuousOn.prodMk ?_ (Continuous.continuousOn (Continuous.subtype_mk (by fun_prop) _))
    refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
      (by fun_prop)
    simpa using hp
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ (continuous_fst.norm.continuousOn.log fun q hq =>
      norm_ne_zero_iff.2 hq.1)
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_)
    simpa using hq.1

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ}

omit [T2Space X] in
/-- Over an end of an edge the cylinder lies on the curves bounding `P`. -/
private theorem slab_mem_curves {D : DiscSystem P m} {i : Fin m} (hk : D.sides i ≠ 0)
    {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edgeEnds i) (t : ℝ) :
    D.slab i (z, t) ∈ P ∩ parabolic P := by
  obtain ⟨hz1, him⟩ := hz
  refine ⟨(D.slab_mem_iff i _).2 ⟨hz1, him.ge⟩, (DiscSystem.slab_mem_parabolic_iff i (z, t)).2
    (DiscSystem.rimGaps_eq (D := D) i ▸ ?_)⟩
  set c := ((z : ℂ) ^ D.sides i).re with hc
  have hzk : (z : ℂ) ^ D.sides i = (c : ℂ) := Complex.ext (by simp [c]) (by simp [him])
  have hc1 : |c| = 1 := by
    have := congrArg norm hzk
    rw [norm_pow, hz1, one_pow, Complex.norm_real, Real.norm_eq_abs] at this
    exact this.symm
  have hk0 : (0 : ℝ) < D.sides i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  let γ : ℝ → closedBall (0 : ℂ) 1 := fun s =>
    ⟨(z : ℂ) * Complex.exp ((-c * s : ℝ) * Complex.I), mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hz1])⟩
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ 0 z (by simp [γ]))
    exact Continuous.subtype_mk (by fun_prop) _
  refine mem_closure_of_tendsto hγ ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos Real.pi_pos hk0))] with s hs hs'
  refine ⟨by show ‖(z : ℂ) * _‖ = 1; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hz1],
    ?_⟩
  show (((z : ℂ) * Complex.exp ((-c * s : ℝ) * Complex.I)) ^ D.sides i).im < 0
  rw [mul_pow, hzk, ← Complex.exp_nat_mul, Complex.im_ofReal_mul,
    show (D.sides i : ℂ) * (((-c * s : ℝ) : ℂ) * Complex.I) =
      ((D.sides i * (-c * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]
  have hsin : 0 < Real.sin (D.sides i * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk0 hs)
    (by rwa [mem_Iio, lt_div_iff₀ hk0, mul_comm] at hs')
  rcases eq_or_eq_neg_of_abs_eq hc1 with h | h <;> simp [h, hsin]

omit [T2Space X] in
/-- A disc with edges has finitely many ends of edges. -/
private theorem finite_edgeEnds {D : DiscSystem P m} {i : Fin m} (hk : D.sides i ≠ 0) :
    (D.edgeEnds i).Finite := by
  refine Set.Finite.of_finite_image (f := Subtype.val)
    ((Polynomial.nthRoots (D.sides i * 2) (1 : ℂ)).toFinset.finite_toSet.subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨z, ⟨hz1, him⟩, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega), pow_mul]
  set w := (z : ℂ) ^ D.sides i
  have hw : w.re ^ 2 = 1 := by
    have : ‖w‖ ^ 2 = 1 := by simp [w, norm_pow, hz1]
    rw [Complex.sq_norm, Complex.normSq_apply, him] at this
    linarith
  rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [him]), ← Complex.ofReal_pow, hw,
    Complex.ofReal_one]

/-- A motion of the punctured plane with compact support off the ends of the edges and near the
level zero moves the cylinder over the rim of a slab by a motion that keeps `P`. -/
private theorem exists_keepsSet_rim (hPc : IsClosed P) (hsub : P ⊆ TopManifold.boundary 3 X)
    (D : DiscSystem P m) (i : Fin m) {d : ℝ} {W : Set ℂ} {τ : I → ℂ → ℂ}
    (hτ : Canon.IsPlaneMotion W τ) (hW0 : ∀ u ∈ W, u ≠ 0)
    (hWE : ∀ u ∈ W, (polarPoint u).1 ∉ D.edgeEnds i)
    (hWd : ∀ u ∈ W, |Real.log ‖u‖| < d) :
    ∃ H : I → X ≃ₜ X, KeepsSet P H ∧
      (∀ t, ∀ x ∉ D.slab i '' {p | |p.2| < d}, H t x = x) ∧
      ∀ u ≠ 0, ∀ S : Set X,
        D.slab i (polarPoint u) ∈ H 1 '' S ↔ D.slab i (polarPoint (τ 1 u)) ∈ S := by
  obtain ⟨k, hkc, hk0, hkτ, C, hCW, hC, hkout⟩ := exists_homeomorph_undoing hτ
  obtain ⟨g, s, hgc, hg0, hgform, hs, hgout⟩ :=
    exists_damped_isotopy hkc hk0 hC hkout (δ := 1 / 2) (by norm_num)
  set C' : Set UpperSpace := C ×ˢ ((fun b : Ici (0 : ℝ) => (b : ℝ)) ⁻¹' Icc 0 (1 / 2)) with hC'd
  have hC' : IsCompact C' := hC.prod
    (isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc)
  have hC't : C' ⊆ collarChart.target := fun q hq =>
    ⟨hW0 _ (hCW hq.1), by linarith [(mem_preimage.1 hq.2).2]⟩
  obtain ⟨h, hhc, hh0, hhΦ, hhout⟩ := exists_chart_isotopy collarChart hgc hg0 hC' hC't hgout
  have hK : IsCompact (collarChart.symm '' C') :=
    hC'.image_of_continuousOn (collarChart.continuousOn_symm.mono hC't)
  obtain ⟨H, hH, hHslab, hHout⟩ := DiscSystem.exists_keepsSet_slab hPc hsub i hhc hh0 hK hhout
    fun t p hp => by
      rw [hhout t p ?_]
      rintro ⟨⟨u, b⟩, ⟨hu, hb⟩, rfl⟩
      have hnorm := hp.1
      change ‖((max 0 (1 - (b : ℝ)) : ℝ) : ℂ) * (u / (‖u‖ : ℂ))‖ = 1 at hnorm
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (hW0 u (hCW hu))), mul_one,
        Real.norm_of_nonneg (le_max_left _ _),
        max_eq_right (by linarith [(mem_preimage.1 hb).2] : (0 : ℝ) ≤ 1 - (b : ℝ))] at hnorm
      refine hWE u (hCW hu) ?_
      convert hp using 1
      refine Subtype.ext ?_
      show u / (‖u‖ : ℂ) = ((max 0 (1 - (b : ℝ)) : ℝ) : ℂ) * (u / (‖u‖ : ℂ))
      rw [hnorm, max_eq_right zero_le_one, Complex.ofReal_one, one_mul]
  refine ⟨H, hH, fun t x hx => hHout t x ?_, fun u hu S => ?_⟩
  · rintro ⟨-, ⟨⟨u, b⟩, hu, rfl⟩, rfl⟩
    exact hx ⟨_, hWd u (hCW hu.1), rfl⟩
  · have hv : τ 1 u ≠ 0 := by
      by_cases h : u ∈ W
      · exact hW0 _ (hτ.mapsTo 1 h)
      · rwa [hτ.apply_of_notMem 1 h]
    have hmove : h 1 (polarPoint (τ 1 u)) = polarPoint u := by
      have hsrc : ∀ v ≠ 0, polarPoint v ∈ collarChart.source := fun v hv =>
        norm_ne_zero_iff.1 (by rw [norm_polarPoint hv]; exact one_ne_zero)
      obtain ⟨h1, h2⟩ := hhΦ 1 _ (hsrc _ hv)
      refine collarChart.injOn h1 (hsrc u hu) (h2.trans ?_)
      have hval : ∀ v ≠ 0, collarChart (polarPoint v) = (v, ⟨0, mem_Ici.2 le_rfl⟩) := fun v hv => by
        refine Prod.ext ?_ (Subtype.ext (show 1 - ‖((polarPoint v).1 : ℂ)‖ = 0 by
          rw [norm_polarPoint hv, sub_self]))
        show ((polarPoint v).1 : ℂ) / (‖((polarPoint v).1 : ℂ)‖ : ℂ) * _ = v
        rw [norm_polarPoint hv, Complex.ofReal_one, div_one]
        show v / (‖v‖ : ℂ) * (Real.exp (Real.log ‖v‖) : ℂ) = v
        rw [Real.exp_log (norm_pos_iff.2 hv), div_mul_cancel₀ _ (by simpa using hv)]
      rw [hval _ hv, hval _ hu, hgform]
      simp only [hs, hkτ]
    rw [← hmove, ← hHslab]
    exact (H 1).injective.mem_set_image

/-- The slide of the heights that makes a level near the middle disc the middle one. -/
private theorem exists_keepsSet_shift (hPc : IsClosed P) (hsub : P ⊆ TopManifold.boundary 3 X)
    (D : DiscSystem P m) (i : Fin m) {d a : ℝ} (hd : 0 < d) (ha : |a| ≤ d / 8) :
    ∃ H : I → X ≃ₜ X, KeepsSet P H ∧
      (∀ t, ∀ x ∉ D.slab i '' {p | |p.2| < d}, H t x = x) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), |t| ≤ d / 8 → ∀ S : Set X,
        D.slab i (z, t) ∈ H 1 '' S ↔ D.slab i (z, t + a) ∈ S := by
  set μ : ℝ → ℝ := fun t => max 0 (min 1 ((3 * d / 4 - |t|) * (4 / d))) with hμd
  have hμc : Continuous μ := by fun_prop
  have hμ0 : ∀ t, 3 * d / 4 ≤ |t| → μ t = 0 := fun t ht => max_eq_left
    (min_le_of_right_le (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  have hμ1 : ∀ t, |t| ≤ d / 2 → μ t = 1 := fun t ht => by
    simp only [hμd]
    rw [min_eq_left, max_eq_right zero_le_one]
    rw [← mul_div_assoc, le_div_iff₀ hd]
    linarith
  have hμL : ∀ s t, |μ s - μ t| ≤ 4 / d * |s - t| := fun s t => by
    refine ((abs_max_sub_max_le_max _ _ _ _).trans ((max_le (by simp) le_rfl))).trans ?_
    refine ((abs_min_sub_min_le_max _ _ _ _).trans ((max_le (by simp) le_rfl))).trans ?_
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / d), mul_comm,
      sub_sub_sub_cancel_left,
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left
      ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq rfl) (by positivity)
  set φ : I → ℝ → ℝ := fun u t => t - (u : ℝ) * a * μ t with hφd
  have hmono : ∀ u, StrictMono (φ u) := fun u s t hst => by
    have h1 : |(u : ℝ) * a * (μ t - μ s)| ≤ 1 / 2 * |t - s| := by
      rw [abs_mul, abs_mul, abs_of_nonneg u.2.1]
      calc (u : ℝ) * |a| * |μ t - μ s| ≤ 1 * (d / 8) * (4 / d * |t - s|) := by
            gcongr
            exacts [u.2.2, hμL t s]
        _ = 1 / 2 * |t - s| := by field_simp; ring
    rw [abs_of_pos (sub_pos.2 hst), mul_sub] at h1
    have := abs_le.1 h1
    show s - _ < t - _
    linarith
  have hfix : ∀ u t, 3 * d / 4 ≤ |t| → φ u t = t := fun u t ht => by simp [hφd, hμ0 t ht]
  have hsurj : ∀ u, Function.Surjective (φ u) := fun u => by
    refine (by fun_prop : Continuous (φ u)).surjective (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
    · filter_upwards [eventually_ge_atTop (3 * d / 4)] with t ht
      exact (hfix u t (ht.trans (le_abs_self t))).symm
    · filter_upwards [eventually_le_atBot (-(3 * d / 4))] with t ht
      exact (hfix u t ((le_neg.1 ht).trans (neg_le_abs t))).symm
  let e : I → ℝ ≃ₜ ℝ := fun u =>
    (StrictMono.orderIsoOfSurjective _ (hmono u) (hsurj u)).toHomeomorph
  let h : I → SlabModel ≃ₜ SlabModel := fun u => (Homeomorph.refl _).prodCongr (e u)
  have hh : ∀ u p, h u p = (p.1, φ u p.2) := fun u p => rfl
  have hK : IsCompact ((univ : Set (closedBall (0 : ℂ) 1)) ×ˢ Icc (-(3 * d / 4)) (3 * d / 4)) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨H, hH, hHslab, hHout⟩ := DiscSystem.exists_keepsSet_slab (D := D) hPc hsub i (h := h)
    (by simp only [hh]; fun_prop)
    (Homeomorph.ext fun p => Prod.ext rfl (show φ 0 p.2 = p.2 by simp [hφd])) hK
    (fun u p hp => by
      rw [hh, hfix]
      by_contra hlt
      exact hp ⟨mem_univ _, abs_le.1 (not_le.1 hlt).le⟩)
    fun u p _ => rfl
  refine ⟨H, hH, fun t x hx => hHout t x ?_, fun z t ht S => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact hx ⟨p, (abs_le.2 hp.2).trans_lt (by linarith), rfl⟩
  · have : h 1 (z, t + a) = (z, t) := by
      rw [hh]
      simp only [hφd]
      rw [hμ1 _ ((abs_add_le t a).trans (by linarith))]
      simp
    rw [← this, ← hHslab]
    exact (H 1).injective.mem_set_image

/-- The rim step in one slab. -/
private theorem exists_keepsSet_rim_straight (hX : IsPared P) (D : DiscSystem P m) (i : Fin m)
    (hk : D.sides i ≠ 0) {T : Set X} {base : Set ℂ} {c : ↥base × ℝ → X}
    (hc : IsBandChart P T base c) (hfin : (T ∩ (P ∩ parabolic P)).Finite) {d : ℝ} (hd : 0 < d) :
    ∃ H : I → X ≃ₜ X, KeepsSet P H ∧
      (∀ t, ∀ x ∉ D.slab i '' {p | |p.2| < d}, H t x = x) ∧
      ∃ Z : Set (closedBall (0 : ℂ) 1), Z.Finite ∧ Disjoint Z (D.edgeEnds i) ∧ ∃ ε > (0 : ℝ),
        ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ ε →
          (D.slab i (z, t) ∈ H 1 '' T ↔ z ∈ Z) := by
  have hPc := hX.isClosed
  have hsub := hX.subset_boundary
  have hd8 : (0 : ℝ) < d / 8 := by positivity
  -- a level near the middle one free of the ends of edges
  set F : Set ℝ := Prod.snd '' (D.slab i ⁻¹' (T ∩ (P ∩ parabolic P)))
  have hF : F.Finite := (hfin.preimage (D.isOpenEmbedding_slab i).injective.injOn).image _
  obtain ⟨t₁, ht₁, ht₁F⟩ :=
    ((Ioo_infinite (show -(d / 8) < d / 8 by linarith)).sdiff hF).nonempty
  obtain ⟨δ, hδ, hδF⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl t₁ ht₁F
  set b := min δ (d / 8) / 4 with hbd
  have hb : 0 < b := by positivity
  have hbδ : 2 * b < δ := by linarith [min_le_left δ (d / 8)]
  have hb8 : 2 * b < d / 8 := by linarith [min_le_right δ (d / 8)]
  obtain ⟨A, hA, hAout, hAT⟩ :=
    exists_keepsSet_shift hPc hsub D i hd (abs_le.2 ⟨ht₁.1.le, ht₁.2.le⟩)
  set T₁ := A 1 '' T with hT₁d
  have hc₁ : IsBandChart P T₁ base (A 1 ∘ c) :=
    hc.map (A 1) (mem_curves_iff_of_image_eq (A 1) (hA.2.2 1))
  set c₁ := A 1 ∘ c
  have hclean : ∀ z ∈ D.edgeEnds i, ∀ t : ℝ, |t| ≤ 2 * b → D.slab i (z, t) ∉ T₁ := by
    intro z hz t ht hT
    rw [hT₁d, hAT z t (ht.trans hb8.le)] at hT
    have hball : t + t₁ ∈ ball t₁ δ := by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_right]
      exact ht.trans_lt hbδ
    refine hδF hball
      ⟨(z, t + t₁), ⟨hT, slab_mem_curves hk hz _⟩, rfl⟩
  -- the plane of the cylinder
  set Z : Set ℂ := {u | D.slab i (polarPoint u) ∈ T₁}
  set V : Set ℂ :=
    {u | u ≠ 0 ∧ (polarPoint u).1 ∉ D.edgeEnds i ∧ D.slab i (polarPoint u) ∈ range c₁}
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun u ⟨hu, huE, huc⟩ => by
    filter_upwards [isOpen_ne.eventually_mem hu,
      (continuous_fst.continuousAt.comp (continuousAt_polarPoint hu)).eventually_mem
        ((finite_edgeEnds hk).isClosed.isOpen_compl.mem_nhds huE),
      ((D.isOpenEmbedding_slab i).continuous.continuousAt.comp
        (continuousAt_polarPoint hu)).eventually_mem
        (hc₁.isOpenEmbedding.isOpen_range.mem_nhds huc)] with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ξ, n, a, r, hξc, hξi, hr, hξ⟩ := hc₁.exists_circles
  obtain ⟨g, hgc, hgi, hgZ⟩ : ∃ g : ℂ → ℂ, ContinuousOn g V ∧ InjOn g V ∧
      ∀ u ∈ V, u ∈ Z ↔ ∃ k, ‖g u - a k‖ = r k := by
    rcases isEmpty_or_nonempty (↥base × ℝ) with he | hne
    · refine ⟨id, continuousOn_id, injOn_id V, fun u hu => ?_⟩
      obtain ⟨p, -⟩ := hu.2.2
      exact he.elim p
    set inv : X → ↥base × ℝ := Function.invFun c₁
    have hinv : ∀ u ∈ V, c₁ (inv (D.slab i (polarPoint u))) = D.slab i (polarPoint u) :=
      fun u hu => Function.invFun_eq hu.2.2
    have hfr : ∀ u ∈ V, (((inv (D.slab i (polarPoint u))).1 : ℂ),
        (inv (D.slab i (polarPoint u))).2) ∈ frontier base ×ˢ (univ : Set ℝ) := fun u hu => by
      refine ⟨mem_frontier_of_mem_boundary hc₁.isOpenEmbedding
        (v := (inv (D.slab i (polarPoint u))).2) ?_, mem_univ _⟩
      rw [Prod.mk.eta, hinv u hu, D.slab_mem_boundary_iff]
      exact norm_polarPoint hu.1
    refine ⟨fun u => ξ (((inv (D.slab i (polarPoint u))).1 : ℂ),
      (inv (D.slab i (polarPoint u))).2), ?_, ?_, fun u hu => ?_⟩
    · refine hξc.comp ?_ hfr
      have hcont : ContinuousOn (fun u => inv (D.slab i (polarPoint u))) V := by
        intro u hu
        refine ContinuousAt.continuousWithinAt ?_
        rw [hc₁.isOpenEmbedding.isInducing.continuousAt_iff]
        refine ((D.isOpenEmbedding_slab i).continuous.continuousAt.comp
          (continuousAt_polarPoint hu.1)).congr ?_
        filter_upwards [hV.mem_nhds hu] with v hv
        exact (hinv v hv).symm
      exact ((continuous_subtype_val.comp continuous_fst).comp_continuousOn hcont).prodMk
        (continuous_snd.comp_continuousOn hcont)
    · intro u hu v hv h
      have h' := hξi (hfr u hu) (hfr v hv) h
      simp only [Prod.mk.injEq] at h'
      have := (D.isOpenEmbedding_slab i).injective ((hinv u hu).symm.trans
        ((congrArg c₁ (Prod.ext (Subtype.ext h'.1) h'.2)).trans (hinv v hv)))
      have h1 := congrArg (fun p : SlabModel => (p.1 : ℂ)) this
      have h2 := congrArg Prod.snd this
      simp only [polarPoint] at h1 h2
      rw [Real.log_injOn_pos.eq_iff (norm_pos_iff.2 hu.1) (norm_pos_iff.2 hv.1)] at h2
      rw [h2] at h1
      exact (div_left_inj' (by simpa using hv.1)).1 h1
    · have hkey := hξ _ (hfr u hu).1 (inv (D.slab i (polarPoint u))).2
      refine Iff.trans ?_ hkey.symm
      have hu' := hinv u hu
      constructor
      · intro hT
        obtain ⟨y, hy⟩ := hc₁.range_zero.ge hT
        rw [← hu'] at hy
        exact (congrArg Prod.snd (hc₁.isOpenEmbedding.injective hy)).symm
      · intro h0
        show D.slab i (polarPoint u) ∈ T₁
        rw [← hu', ← hc₁.range_zero]
        exact ⟨_, congrArg c₁ (Prod.ext rfl h0.symm)⟩
  have hband : IsCompact (Z ∩ {u | u ≠ 0 ∧ |Real.log ‖u‖| ≤ 2 * b}) := by
    have hT₁ : IsClosed T₁ := by
      have := isCompact_iff_compactSpace.1 hc₁.isCompact
      rw [← hc₁.range_zero]
      exact (isCompact_range (hc₁.isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
    rw [inter_comm]
    refine (isCompact_band (2 * b)).of_isClosed_subset ?_ inter_subset_left
    exact ContinuousOn.preimage_isClosed_of_isClosed
      ((D.isOpenEmbedding_slab i).continuous.comp_continuousOn fun u hu =>
        (continuousAt_polarPoint hu.1).continuousWithinAt) (isCompact_band (2 * b)).isClosed hT₁
  have hZV : Z ∩ {u | u ≠ 0 ∧ |Real.log ‖u‖| ≤ 2 * b} ⊆ V := by
    rintro u ⟨huZ, hu, hub⟩
    exact ⟨hu, fun hE => hclean _ hE _ hub huZ,
      (range_comp_subset_range (fun y : base => (y, (0 : ℝ))) c₁) (hc₁.range_zero.ge huZ)⟩
  obtain ⟨τ, hτ, t₀, S, φ, ht₀, hφ, hcross⟩ :=
    exists_motion_crossings hV (fun u hu => hu.1) hgc hgi hr hgZ hb hband hZV
  obtain ⟨B, hB, hBout, hBT⟩ := exists_keepsSet_rim hPc hsub D i (d := d) hτ
    (fun u hu => hu.1.1) (fun u hu => hu.1.2.1)
    fun u hu => hu.2.trans (by linarith : 2 * b < d)
  set T₂ := B 1 '' T₁
  obtain ⟨C, hC, hCout, hCT⟩ :=
    exists_keepsSet_shift hPc hsub D i hd (ht₀.le.trans (by linarith : b ≤ d / 8))
  set T₃ := C 1 '' T₂
  set E : Set ℂ := Subtype.val '' D.edgeEnds i
  have hSE : ∀ p ∈ S, p ∉ E := by
    rintro p hp ⟨z, hz, rfl⟩
    have hτZ := (hcross.self_of_nhds z hz.1).2 ⟨z, hp, (hφ z hp).1⟩
    rw [add_zero] at hτZ
    have hnot : (z : ℂ) * (Real.exp t₀ : ℂ) ∉ V ∩ {u | |Real.log ‖u‖| < 2 * b} := fun h =>
      h.1.2.1 (by rw [polarPoint_mul_exp hz.1]; exact hz)
    rw [hτ.apply_of_notMem 1 hnot] at hτZ
    have h : D.slab i (z, t₀) ∈ T₁ := by
      rw [← polarPoint_mul_exp hz.1 t₀]
      exact hτZ
    exact hclean z hz t₀ (by linarith [ht₀.le]) h
  obtain ⟨ν, hν, hνn, hνS⟩ := exists_motion_shear hφ ((finite_edgeEnds hk).image _) hSE hd8
  obtain ⟨G, hG, hGout, hGT⟩ := exists_keepsSet_rim hPc hsub D i (d := d) hν (fun u hu => hu.1)
    (fun u hu hE => hu.2.1 ⟨_, hE, rfl⟩) fun u hu => hu.2.2.trans (by linarith)
  refine ⟨_, ((hA.trans hB).trans hC).trans hG, fun t x hx => ?_,
    {z | (z : ℂ) ∈ S}, S.finite_toSet.preimage Subtype.val_injective.injOn,
    disjoint_left.2 fun z hz hE => hSE _ hz ⟨z, hE, rfl⟩, ?_⟩
  · simp only [Homeomorph.trans_apply, hAout t x hx, hBout t x hx, hCout t x hx, hGout t x hx]
  obtain ⟨δ', hδ', hev⟩ := Metric.eventually_nhds_iff.1
    (hνS.and (hcross.and ((eventually_all_finset S).2 fun p hp => (hφ p hp).2)))
  refine ⟨min (δ' / 2) (d / 8), lt_min (half_pos hδ') hd8, fun z t hz ht => ?_⟩
  obtain ⟨hνt, hct, hφt⟩ := hev (show dist t 0 < δ' by
    rw [Real.dist_eq, sub_zero]
    linarith [min_le_left (δ' / 2) (d / 8)])
  have himg : (((A 1).trans (B 1)).trans (C 1)).trans (G 1) '' T = G 1 '' T₃ := by
    simp only [T₃, T₂, hT₁d, ← image_comp]
    rfl
  have hu : (z : ℂ) * (Real.exp t : ℂ) ≠ 0 := mul_exp_ne_zero hz t
  have hmid : ∀ w : ℂ, ‖w‖ = 1 → (D.slab i (polarPoint (w * Real.exp t)) ∈ T₃ ↔
      ∃ p ∈ S, φ p t = w) := fun w hw => by
    have hw' : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
    rw [show w * (Real.exp t : ℂ) = ((⟨w, hw'⟩ : closedBall (0 : ℂ) 1) : ℂ) * Real.exp t from rfl,
      polarPoint_mul_exp (z := ⟨w, hw'⟩) hw, hCT _ _ (ht.trans (min_le_right _ _)),
      add_comm, ← polarPoint_mul_exp (z := ⟨w, hw'⟩) hw, hBT _ (mul_exp_ne_zero hw _)]
    exact hct w hw
  rw [himg, ← polarPoint_mul_exp hz t, hGT _ hu]
  constructor
  · intro hmem
    set w := ν 1 ((z : ℂ) * Real.exp t) / (Real.exp t : ℂ)
    have hw : ‖w‖ = 1 := by
      rw [norm_div, hνn, norm_mul, hz, one_mul, div_self
        (norm_ne_zero_iff.2 (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'))]
    have hwv : w * (Real.exp t : ℂ) = ν 1 ((z : ℂ) * Real.exp t) :=
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')
    rw [← hwv] at hmem
    obtain ⟨p, hp, hpw⟩ := (hmid w hw).1 hmem
    rw [← hpw, ← hνt p hp] at hwv
    show (z : ℂ) ∈ S
    rwa [← mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')
      ((hν.bijective 1).1 hwv)]
  · intro hzS
    have hw : ‖φ z t‖ = 1 := (hφt z hzS).2
    rw [hνt z hzS, hmid _ hw]
    exact ⟨z, hzS, rfl⟩

/-- **The rim step.** A set with collar coordinates meeting the curves that bound `P` finitely
often becomes straight at the rims by a motion near the middle discs. -/
theorem exists_keepsSet_isRimStraight (hX : IsPared P) (D : DiscSystem P m)
    (hk : ∀ i, D.sides i ≠ 0) {T : Set X} {base : Set ℂ} {c : ↥base × ℝ → X}
    (hc : IsBandChart P T base c) (hfin : (T ∩ (P ∩ parabolic P)).Finite) {d : ℝ} (hd : 0 < d) :
    ∃ h, KeepsSet P h ∧ (∀ t x, (∀ i, x ∉ D.slab i '' {p | |p.2| < d}) → h t x = x) ∧
      D.IsRimStraight (h 1 '' T) := by
  choose H hH hHout Z hZ hZE ε hε hHT using fun i =>
    exists_keepsSet_rim_straight hX D i (hk i) hc hfin hd
  have hother : ∀ i j, i ≠ j → ∀ t p, H j t (D.slab i p) = D.slab i p := fun i j hij t p =>
    hHout j t _ fun h =>
      DiscSystem.slab_notMem_range (D := D) (i := j) (j := i) hij p (image_subset_range _ _ h)
  have hpre : ∀ i j, i ≠ j → ∀ (S : Set X) p, D.slab i p ∈ H j 1 '' S ↔ D.slab i p ∈ S :=
    fun i j hij S p => by
      conv_lhs => rw [← hother i j hij 1 p]
      exact (H j 1).injective.mem_set_image
  suffices h : ∀ J : Finset (Fin m), ∃ h, KeepsSet P h ∧
      (∀ t x, (∀ i, x ∉ D.slab i '' {p | |p.2| < d}) → h t x = x) ∧
      (∀ i ∉ J, ∀ t p, h t (D.slab i p) = D.slab i p) ∧
      ∀ i ∈ J, ∀ p, D.slab i p ∈ h 1 '' T ↔ D.slab i p ∈ H i 1 '' T by
    obtain ⟨h, hh, hfix, -, heq⟩ := h Finset.univ
    have hmem : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ ε i →
        (D.slab i (z, t) ∈ h 1 '' T ↔ z ∈ Z i) :=
      fun i z t hz ht => (heq i (Finset.mem_univ i) _).trans (hHT i z t hz ht)
    have h0 : ∀ i, |(0 : ℝ)| ≤ ε i := fun i => by simpa using (hε i).le
    refine ⟨h, hh, hfix, (finite_iUnion fun i => (hZ i).image fun z => D.slab i (z, 0)).subset ?_,
      fun i z hz him hT => disjoint_left.1 (hZE i) ((hmem i z 0 hz (h0 i)).1 hT) ⟨hz, him⟩, ?_⟩
    · rintro x ⟨⟨hT, hM⟩, hB⟩
      obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hM
      obtain rfl : t = 0 := ht
      exact mem_iUnion.2 ⟨i, z, (hmem i z 0 ((D.slab_mem_boundary_iff i _).1 hB) (h0 i)).1 hT, rfl⟩
    · obtain ⟨η, hη, hηε⟩ : ∃ η > 0, ∀ i, η ≤ ε i := by
        obtain ⟨η, hηε, hη⟩ := ((eventually_all.2 fun i =>
          eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hε i))).and
            (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
        exact ⟨η, hη, hηε⟩
      exact ⟨η, hη, fun i z t hz ht => (hmem i z t hz (ht.trans (hηε i))).trans
        (hmem i z 0 hz (h0 i)).symm⟩
  intro J
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Homeomorph.refl X, ⟨continuous_snd, rfl, fun _ => image_id P⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl, by simp⟩
  | insert j J hj ih =>
    obtain ⟨h, hh, hfix, hoff, heq⟩ := ih
    refine ⟨_, hh.trans (hH j), fun t x hx => ?_, fun i hi t p => ?_, fun i hi p => ?_⟩
    · rw [Homeomorph.trans_apply, hfix t x hx, hHout j t x (hx j)]
    · rw [Finset.mem_insert, not_or] at hi
      rw [Homeomorph.trans_apply, hoff i hi.2 t p, hother i j hi.1 t p]
    · show D.slab i p ∈ (H j 1 ∘ h 1) '' T ↔ _
      rw [image_comp]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · refine ⟨fun ⟨x, hx, hxp⟩ => ⟨x, ?_, hxp⟩, fun ⟨x, hx, hxp⟩ => ⟨x, ?_, hxp⟩⟩
        all_goals
          obtain ⟨q, rfl⟩ : x ∈ range (D.slab i) := by
            by_contra hxr
            rw [hHout i 1 x fun h => hxr (image_subset_range _ _ h)] at hxp
            exact hxr (hxp ▸ mem_range_self p)
        · obtain ⟨y, hy, hyq⟩ := hx
          rw [← hoff i hj 1 q] at hyq
          exact (h 1).injective hyq ▸ hy
        · exact ⟨_, hx, hoff i hj 1 q⟩
      · rw [hpre i j (fun h => hj (h ▸ hi)), heq i hi p]

end SkeinStructure.Guts

end
