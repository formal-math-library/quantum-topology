/-
Discs with any number of nodes.
-/
import Canon.Geometry.SkeinCount.Witnesses.FamilyScheme
import Canon.Lemmas.SkeinCount.ClosedDisc
import Canon.Lemmas.SkeinCount.ConstantDisc
import Canon.Lemmas.SkeinCount.Cylinder.Series

/-!
# Discs with any number of nodes

The map `z ↦ ((2|z|² - 1) z, 0, 0)` has the boundary of the disc `z ↦ (z, 0, 0)` and sends a whole
circle to zero.  Opposite points of that circle can be identified to nodes, as many as one likes.

## Main definitions and results

* `SkeinsOnBranes.Cylinder.noded`: the map with `n + 1` nodes.
* `SkeinsOnBranes.Cylinder.allNoded`: the family of all these maps.
* `SkeinsOnBranes.Cylinder.isSkeinCount_allNoded`: the sum over it, which is an infinite series.
-/

noncomputable section

open Set Metric AlgebraicTopology Skein
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

/-- The function `(2|z|² - 1) z`. -/
def fold (z : ℂ) : ℂ := (2 * ‖z‖ ^ 2 - 1) • z

theorem contMDiff_fold :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun p : Surface => firstAxis (fold (val p)) :=
  (firstAxis.contDiff.comp (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).smul
    contDiff_id)).contMDiff.comp Disc.contMDiff_val

/-- Points on the circle `|z|² = 1/2`, one for each number. -/
def spot (k : ℕ) : ℂ := ⟨√(1 / 2 - (1 / (k + 2)) ^ 2), 1 / (k + 2)⟩

theorem norm_spot (k : ℕ) : ‖spot k‖ ^ 2 = 1 / 2 := by
  have h : (1 / (k + 2 : ℝ)) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  refine (congrArg (· + 1 / (k + 2 : ℝ) * (1 / (k + 2)))
    (Real.mul_self_sqrt (sub_nonneg.2 h))).trans ?_
  ring

theorem norm_spot_lt (k : ℕ) : ‖spot k‖ < 1 := by
  nlinarith [norm_spot k, norm_nonneg (spot k)]

theorem val_spot (k : ℕ) : val (Disc.ofBall (spot k)) = spot k ∧
    val (Disc.ofBall (-spot k)) = -spot k :=
  ⟨Disc.val_ofBall (mem_closedBall_zero_iff.2 (norm_spot_lt k).le),
    Disc.val_ofBall (mem_closedBall_zero_iff.2 ((norm_neg _).trans_le (norm_spot_lt k).le))⟩

/-- The pairs of these points with the opposite ones. -/
def pair : ℕ ↪ Sym2 Surface :=
  ⟨fun k => s(Disc.ofBall (spot k), Disc.ofBall (-spot k)), fun k l h => by
    have h0 (k : ℕ) : 0 < (spot k).im := by
      show (0 : ℝ) < 1 / (k + 2)
      positivity
    rcases Sym2.eq_iff.1 h with h | h
    · have h1 := congrArg (fun p => (val p).im) h.1
      simp only [(val_spot _).1] at h1
      have h2 : (1 : ℝ) / (k + 2) = 1 / (l + 2) := h1
      field_simp at h2
      exact_mod_cast (add_right_cancel h2).symm
    · have h1 := congrArg (fun p => (val p).im) h.1
      simp only [(val_spot _).1, (val_spot _).2, Complex.neg_im] at h1
      linarith [h0 k, h0 l]⟩

theorem mem_pair {k : ℕ} {p q : Surface} (h : s(p, q) = pair k) :
    2 * ‖val p‖ ^ 2 = 1 ∧ val q = -val p ∧ p ≠ q := by
  have hk := norm_spot k
  have h0 : spot k ≠ 0 := fun h => by norm_num [h] at hk
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_, fun h => ?_⟩
    · rw [(val_spot k).1, hk]
      norm_num
    · rw [(val_spot k).1, (val_spot k).2]
    · have := congrArg val h
      rw [(val_spot k).1, (val_spot k).2] at this
      exact h0 (self_eq_neg.1 this)
  · refine ⟨?_, ?_, fun h => ?_⟩
    · rw [(val_spot k).2, norm_neg, hk]
      norm_num
    · rw [(val_spot k).1, (val_spot k).2, neg_neg]
    · have := congrArg val h
      rw [(val_spot k).1, (val_spot k).2] at this
      exact h0 (self_eq_neg.1 this.symm)

theorem mem_interior_of_norm {p : Surface} (h : 2 * ‖val p‖ ^ 2 = 1) :
    p ∈ (𝓡∂ 2).interior Surface := by
  rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, mem_boundary_iff]
  show ¬ ‖val p‖ = 1
  intro h'
  norm_num [h'] at h

/-- The disc `z ↦ ((2|z|² - 1) z, 0, 0)` with `n + 1` nodes. -/
def noded (n : ℕ) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  { discCurve with
    toFun := fun p => firstAxis (fold (val p))
    contMDiff_toFun := contMDiff_fold
    nodes := (Finset.range (n + 1)).map pair
    isNodeSet := fun p q h => by
      obtain ⟨k, -, h⟩ := Finset.mem_map.1 h
      obtain ⟨h1, h2, h3⟩ := mem_pair h.symm
      have h4 : 2 * ‖val q‖ ^ 2 = 1 := by rw [h2, norm_neg, h1]
      refine ⟨?_, iff_of_true (mem_interior_of_norm h1) (mem_interior_of_norm h4),
        fun h => absurd h h3, fun q' h' => val_injective ?_⟩
      · show firstAxis ((2 * ‖val p‖ ^ 2 - 1) • val p) = firstAxis ((2 * ‖val q‖ ^ 2 - 1) • val q)
        rw [h1, h4, sub_self, zero_smul, zero_smul]
      · obtain ⟨k', -, h'⟩ := Finset.mem_map.1 h'
        exact (mem_pair h'.symm).2.1.trans h2.symm }

theorem smoothedEuler_noded (n : ℕ) : (noded n).smoothedEuler = -(2 * n + 1) := by
  classical
  have h : eulerCharacteristic (noded n).carrier = 1 := Disc.eulerCharacteristic_surface
  have h2 : (noded n).smoothedEuler = 1 - ∑ k ∈ Finset.range (n + 1), 2 := by
    unfold NodalMap.smoothedEuler
    refine congrArg₂ (· - ·) h ((Finset.sum_map _ pair _).trans (Finset.sum_congr rfl fun k _ =>
      if_pos ⟨fun hk => ?_, fun p hp => ?_⟩))
    · exact (mem_pair (k := k) rfl).2.2 (Sym2.mk_isDiag_iff.1 hk)
    · obtain ⟨q, hq⟩ := Sym2.mem_iff_exists.1 hp
      exact mem_interior_of_norm (mem_pair hq.symm).1
  rw [h2, Finset.sum_const, Finset.card_range]
  ring

/-- The interior of the disc goes into that of the disc `z ↦ (z, 0, 0)`. -/
theorem exists_discAt (n : ℕ) {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) :
    ∃ q ∈ (𝓡∂ 2).interior Surface, (noded n).toFun p = (discAt 0).toFun q := by
  have h1 := norm_lt hp
  have h2 : ‖fold (val p)‖ < 1 := by
    rw [fold, norm_smul, Real.norm_eq_abs]
    have h3 : |2 * ‖val p‖ ^ 2 - 1| ≤ 1 := abs_le.2 ⟨by nlinarith [norm_nonneg (val p)],
      by nlinarith [norm_nonneg (val p)]⟩
    nlinarith [norm_nonneg (val p), abs_nonneg (2 * ‖val p‖ ^ 2 - 1)]
  have h4 := Disc.val_ofBall (mem_closedBall_zero_iff.2 h2.le)
  refine ⟨Disc.ofBall (fold (val p)), ?_, ?_⟩
  · rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, mem_boundary_iff]
    show ¬ ‖val _‖ = 1
    rw [h4]
    exact h2.ne
  · rw [discAt_apply, h4]
    exact firstAxis_apply _

/-- On the boundary the map is that disc. -/
theorem noded_boundary (n : ℕ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    (noded n).toFun p = (discAt 0).toFun p := by
  have h : ‖val p‖ = 1 := (mem_boundary_iff p).1 hp
  rw [discAt_apply]
  refine (firstAxis_apply _).trans ?_
  rw [fold, h]
  norm_num

/-- A function that vanishes at time zero, and whose derivative in time does not vanish at a point,
has no zeros near that point at small positive times. -/
theorem eventually_ne_zero_of_deriv {g : ℝ × Surface → ℝ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) 1 g) (h0 : ∀ p, g (0, p) = 0) {p : Surface}
    (h : deriv (fun t => g (t, p)) 0 ≠ 0) :
    ∀ᶠ x in nhds ((0 : ℝ), p), 0 < x.1 → g x ≠ 0 := by
  have h1 : ContinuousAt (fun x : ℝ × Surface => deriv (fun t => g (t, x.2)) x.1) (0, p) := by
    have h2 := ContMDiffAt.mfderiv (x₀ := ((0 : ℝ), p)) (m := 0) (n := 1)
      (fun (x : ℝ × Surface) (t : ℝ) => g (t, x.2)) Prod.fst
      (hg.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))).contMDiffAt
      contMDiffAt_fst (zero_add 1).le
    simp only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] at h2
    exact h2.continuousAt.clm_apply continuousAt_const
  have h3 := h1.eventually_ne h
  rw [nhds_prod_eq] at h3 ⊢
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.1 h3
  obtain ⟨ε, hε, hu⟩ := Metric.mem_nhds_iff.1 hu
  refine Filter.mem_of_superset (Filter.prod_mem_prod (Metric.ball_mem_nhds 0 hε) hv) ?_
  rintro ⟨t, q⟩ ⟨ht, hq⟩ (hpos : 0 < t) hzero
  have hc : Continuous fun s : ℝ => g (s, q) :=
    hg.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨s, hs, hs'⟩ := exists_deriv_eq_zero hpos hc.continuousOn ((h0 q).trans hzero.symm)
  have ht' : |t| < ε := by simpa [Real.dist_eq] using ht
  have hsu : s ∈ u := hu (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2.trans ((le_abs_self t).trans_lt ht'))
  exact huv (mk_mem_prod hsu hq) hs'

/-- The chain lies over the unit circle, and is real in the middle direction. -/
theorem chainMap_standing (c : standing.Chain) :
    ‖standing.chainMap 0 c 0‖ = 1 ∧ (standing.chainMap 0 c 1).im = 0 := by
  rcases c with v | v
  · have hv : planar (base v.1.1) ≠ 0 := by
      first
      | exact v.2
      | exact v.2.1
      | simpa [halfDomain, space] using v.2
    show ‖flapFun 1 1 v.1.1 0‖ = 1 ∧ (flapFun 1 1 v.1.1 1).im = 0
    refine ⟨?_, ?_⟩ <;> simp [flapFun, cylinderFun, Flat.mulI, Flat.real, Flat.field,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  · have hv : planar (base v.1.1) ≠ 0 := by
      first
      | exact v.2
      | exact v.2.1
      | simpa [halfDomain, space] using v.2
    show ‖flapFun 1 (-1) v.1.1 0‖ = 1 ∧ (flapFun 1 (-1) v.1.1 1).im = 0
    refine ⟨?_, ?_⟩ <;> simp [flapFun, cylinderFun, Flat.mulI, Flat.real, Flat.field,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- Maps that leave the brane in the middle imaginary direction miss the chain at small times. -/
theorem eventually_ne_chainMap (n : ℕ) {Φ : ℝ × Surface → Fin 3 → ℂ}
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ)
    (hz : ∀ p, Φ (0, p) = (noded n).toFun p)
    (hd : ∀ p ∈ (𝓡∂ 2).boundary Surface, (deriv (fun t => Φ (t, p)) 0 1).im ≠ 0) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ∀ p : Surface, ∀ c, Φ (t, p) ≠ standing.chainMap 0 c := by
  have key : ∀ᶠ t in nhds (0 : ℝ), ∀ p ∈ (univ : Set Surface),
      0 < t → ∀ c, Φ (t, p) ≠ standing.chainMap 0 c := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    by_cases hp : p ∈ (𝓡∂ 2).boundary Surface
    · let L : (Fin 3 → ℂ) →L[ℝ] ℝ :=
        Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 1)
      have hs1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, Fin 3 → ℂ) 1 Φ :=
        hs.of_le (by exact_mod_cast le_top)
      have hdiff : DifferentiableAt ℝ (fun t : ℝ => Φ (t, p)) 0 :=
        (contMDiff_iff_contDiff.1 (hs1.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
          (by simp) 0
      have hL : deriv (fun t => L (Φ (t, p))) 0 = (deriv (fun t => Φ (t, p)) 0 1).im :=
        (L.hasFDerivAt.comp_hasDerivAt 0 hdiff.hasDerivAt).deriv
      have h0 (q : Surface) : L (Φ (0, q)) = 0 := by
        rw [hz]
        show (firstAxis (fold (val q)) 1).im = 0
        simp [firstAxis_apply]
      refine (eventually_ne_zero_of_deriv (g := fun x => L (Φ x)) (L.contMDiff.comp hs1) h0
        (hL.trans_ne (hd p hp))).mono fun x hx ht c h => hx ht ?_
      show (Φ x 1).im = 0
      rw [show Φ x = standing.chainMap 0 c from h]
      exact (chainMap_standing c).2
    · have hp' : p ∈ (𝓡∂ 2).interior Surface := by
        rw [← (𝓡∂ 2).compl_boundary]
        exact hp
      obtain ⟨q, hq, h⟩ := exists_discAt n hp'
      have h1 : ‖Φ (0, p) 0‖ < 1 := by
        rw [hz, h, discAt_apply]
        simpa using norm_lt hq
      have hc : Continuous fun x => ‖Φ x 0‖ := ((continuous_apply 0).comp hs.continuous).norm
      refine (hc.continuousAt.eventually_lt continuousAt_const h1).mono fun x hx _ c h => ?_
      rw [show Φ x = standing.chainMap 0 c from h] at hx
      exact hx.ne (chainMap_standing c).1
  filter_upwards [nhdsWithin_le_nhds key, self_mem_nhdsWithin] with t h ht p
  exact h p (mem_univ p) ht

/-- The derivative of the brane's map, in the coordinates of space. -/
theorem hasFDerivAt_cylinderFun {m : space}
    (hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) m) :
    HasFDerivAt (cylinderFun 1) (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) m)
      (m : EuclideanSpace ℝ (Fin 3)) := by
  have h1 : HasFDerivAt (writtenInExtChartAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) m (cylinderMap 1))
      (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) m) (extChartAt (𝓡 3) m m) := by
    have h2 := hd.hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ] at h2
    exact hasFDerivWithinAt_univ.1 h2
  refine HasFDerivAt.congr_of_eventuallyEq h1 ?_
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 3)) m).open_target.mem_nhds
    (mem_chart_target _ m)] with x hx
  exact (congrArg (cylinderFun 1) ((chartAt (EuclideanSpace ℝ (Fin 3)) m).right_inv hx)).symm

/-- The directions in which the brane's map goes. -/
theorem mfderiv_cylinderMap_directions {m : space}
    (hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) m)
    (u : EuclideanSpace ℝ (Fin 3)) {a : Fin 3 → ℂ}
    (ha : a = mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) m u) :
    (a 1).im = 0 ∧ a 2 = u 2 ∧ (a 1 = 0 → m.1 0 * u 0 + m.1 1 * u 1 = 0) ∧
      (m.1 0 * u 1 = m.1 1 * u 0 → a 0 = 0) := by
  have hm : planar m.1 ≠ 0 := by
    first
    | exact m.2
    | exact m.2.1
    | simpa [space] using m.2
  have h' : HasDerivAt (fun s : ℝ => cylinderFun 1 (m.1 + s • u)) a 0 :=
    HasDerivAt.congr_deriv ((hasFDerivAt_cylinderFun hd).hasLineDerivAt u) ha.symm
  have h (k : Fin 3) : HasDerivAt (fun s : ℝ => cylinderFun 1 (m.1 + s • u) k) (a k) 0 :=
    hasDerivAt_pi.1 h' k
  have hre (x : EuclideanSpace ℝ (Fin 3)) : (planar x).re = x 0 := by simp [planar]
  have him (x : EuclideanSpace ℝ (Fin 3)) : (planar x).im = x 1 := by simp [planar]
  have hn (x : EuclideanSpace ℝ (Fin 3)) : x 0 * x 0 + x 1 * x 1 = ‖planar x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hl (i : Fin 3) : HasDerivAt (fun s : ℝ => m.1 i + s * u i) (u i) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (m.1 i)
    exact h1.congr_deriv (one_mul _)
  refine ⟨?_, ?_, fun h0 => ?_, fun h0 => ?_⟩
  · have him1 (x : EuclideanSpace ℝ (Fin 3)) : (cylinderFun 1 x 1).im = 0 := by
      simp [cylinderFun]
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h 1)
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => him1 (m.1 + s • u)))
  · refine (h 2).unique ((hl 2).ofReal_comp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_))
    simp [cylinderFun]
  · -- the distance from the axis is a smooth function of the middle coordinate
    obtain ⟨ψ, hψ, hψ'⟩ : ∃ ψ : ℝ → ℝ, Differentiable ℝ ψ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),
        planar x ≠ 0 → ‖planar x‖ ^ 2 = ψ (cylinderFun 1 x 1).re := by
      first
      | (refine ⟨fun t => (t + 1) ^ 2, by fun_prop, fun x hx => ?_⟩
         simp [cylinderFun]
         done)
      | (refine ⟨fun t => (1 - t) ^ 2, by fun_prop, fun x hx => ?_⟩
         simp [cylinderFun]
         done)
      | (refine ⟨fun t => t ^ 2, by fun_prop, fun x hx => ?_⟩
         simp [cylinderFun]
         done)
      | (refine ⟨fun t => t + 1, by fun_prop, fun x hx => ?_⟩
         simp [cylinderFun]
         done)
      | (refine ⟨fun t => Real.exp t ^ 2, by fun_prop, fun x hx => ?_⟩
         simp [cylinderFun, Real.exp_log (norm_pos_iff.2 hx)]
         done)
    have hq : HasDerivAt (fun s : ℝ => (m.1 0 + s * u 0) * (m.1 0 + s * u 0) +
        (m.1 1 + s * u 1) * (m.1 1 + s * u 1)) (2 * (m.1 0 * u 0 + m.1 1 * u 1)) 0 := by
      have h1 := ((hl 0).mul (hl 0)).add ((hl 1).mul (hl 1))
      refine h1.congr_deriv ?_
      try dsimp only
      ring
    have hqx (s : ℝ) : (m.1 0 + s * u 0) * (m.1 0 + s * u 0) +
        (m.1 1 + s * u 1) * (m.1 1 + s * u 1) = ‖planar (m.1 + s • u)‖ ^ 2 := by
      rw [← hn]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hne : ∀ᶠ s in nhds (0 : ℝ), planar (m.1 + s • u) ≠ 0 := by
      have h3 : ‖planar (m.1 + (0 : ℝ) • u)‖ ^ 2 ≠ 0 := by simpa using hm
      exact (hq.continuousAt.eventually_ne ((hqx 0).trans_ne h3)).mono fun s hs h =>
        hs ((hqx s).trans (by simp [h]))
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h 1)
    have h2 := (hψ _).hasDerivAt.comp (0 : ℝ) h1
    have h3 := h2.unique (hq.congr_of_eventuallyEq
      (hne.mono fun s hs => ((hqx s).trans (hψ' _ hs)).symm))
    rw [h0, map_zero, mul_zero] at h3
    linarith
  · have hN : m.1 0 * m.1 0 + m.1 1 * m.1 1 ≠ 0 := by
      rw [hn]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hm)
    obtain ⟨c, hc0, hc1⟩ : ∃ c : ℝ, u 0 = c * m.1 0 ∧ u 1 = c * m.1 1 := by
      refine ⟨(m.1 0 * u 0 + m.1 1 * u 1) / (m.1 0 * m.1 0 + m.1 1 * m.1 1), ?_, ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff hN]
        linear_combination (-(m.1 1)) * h0
      · rw [div_mul_eq_mul_div, eq_div_iff hN]
        linear_combination (m.1 0) * h0
    have hp (s : ℝ) : planar (m.1 + s • u) = ((1 + s * c : ℝ) : ℂ) * planar m.1 := by
      refine Complex.ext ?_ ?_
      · simp only [Complex.re_ofReal_mul, hre, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0]
        ring
      · simp only [Complex.im_ofReal_mul, him, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc1]
        ring
    have hcyl (x : EuclideanSpace ℝ (Fin 3)) :
        cylinderFun 1 x 0 = ((‖planar x‖ : ℝ) : ℂ)⁻¹ * planar x := by
      simp [cylinderFun]
    have hcont : Continuous fun s : ℝ => 1 + s * c := by fun_prop
    have hpos : ∀ᶠ s in nhds (0 : ℝ), 0 < 1 + s * c :=
      continuousAt_const.eventually_lt hcont.continuousAt (by simp)
    refine (h 0).unique ((hasDerivAt_const (0 : ℝ) (cylinderFun 1 m.1 0)).congr_of_eventuallyEq
      (hpos.mono fun s hs => ?_))
    show cylinderFun 1 (m.1 + s • u) 0 = cylinderFun 1 m.1 0
    have h1 : ((1 + s * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [hcyl, hcyl, hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Complex.ofReal_mul, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ h1, one_mul]

/-- Two vectors orthogonal to a third one in a plane are parallel. -/
theorem parallel_of_orthogonal {m τ ν : EuclideanSpace ℝ (Fin 3)} (h0 : τ ≠ 0) (h2 : τ 2 = 0)
    (hm : m 0 * τ 0 + m 1 * τ 1 = 0) (hν : τ 0 * ν 0 + τ 1 * ν 1 = 0) :
    m 0 * ν 1 = m 1 * ν 0 := by
  have h : (m 0 * ν 1 - m 1 * ν 0) * (τ 0 ^ 2 + τ 1 ^ 2) = 0 := by
    linear_combination (τ 0 * ν 1 - τ 1 * ν 0) * hm + (m 0 * τ 1 - m 1 * τ 0) * hν
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · have h3 : τ 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (τ 0), sq_nonneg (τ 1)])
    have h4 : τ 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (τ 0), sq_nonneg (τ 1)])
    refine absurd (PiLp.ext fun k => ?_) h0
    match k with
    | 0 => exact h3
    | 1 => exact h4
    | 2 => exact h2

/-- The symplectic form vanishes on vectors that are real where both are nonzero. -/
theorem form_eq_zero {a b : Fin 3 → ℂ} (h0 : a 0 = 0) (h1 : (a 1).im = 0) (h2 : a 2 = 0)
    (hb : (b 1).im = 0) : Flat.form ![a, b] = 0 := by
  have : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  have hv (v : Fin 2 → ℂ) :
      Complex.orientation.volumeForm v = ((starRingEnd ℂ) (v 0) * v 1).im := by
    rw [← Complex.areaForm, Orientation.areaForm_to_volumeForm Complex.orientation]
    refine congrArg _ (funext fun j => ?_)
    fin_cases j <;> rfl
  simp [Flat.form, Manifold.FlatKahlerPlane.area, Fin.sum_univ_three, hv, h0, h1, h2, hb]

/-- The boundary of the disc runs in the first direction. -/
theorem partialDeriv_noded (n : ℕ) (p : Surface) :
    (noded n).partialDeriv p 1 1 = 0 ∧ (noded n).partialDeriv p 1 2 = 0 := by
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p : Surface => fold (val p) :=
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).smul
      contDiff_id).contMDiff.comp Disc.contMDiff_val
  have h := (firstAxis.hasMFDerivAt.comp p (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h1 : (noded n).partialDeriv p 1 =
      firstAxis (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p : Surface => fold (val p)) p
        (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) :=
    DFunLike.congr_fun h (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
  have h2 (z : ℂ) : firstAxis z 1 = 0 ∧ firstAxis z 2 = 0 := by simp [firstAxis_apply]
  exact ⟨(congrFun h1 1).trans (h2 _).1, (congrFun h1 2).trans (h2 _).2⟩

theorem linkingNumber_noded (n : ℕ) : (noded n).linkingNumber standing 0 = 0 := by
  classical
  have hcount (f : (noded n).carrier → Fin 3 → ℂ)
      (hf : ∀ p ∈ (𝓡∂ 2).interior (noded n).carrier, ∀ c, f p ≠ standing.chainMap 0 c) :
      (noded n).chainCount standing.toBraneFamily 0 standing.chainComponent f = 0 := by
    unfold NodalMap.chainCount
    refine finsum_eq_zero_of_forall_eq_zero fun r => ?_
    split_ifs with hr
    · rw [Manifold.intersectionSign_of_ne, mul_zero, Finsupp.single_zero]
      exact hf _ hr r.2
    · rfl
  have h0 : (noded n).chainCount standing.toBraneFamily 0 standing.chainComponent
      (noded n).toFun = 0 := by
    refine hcount _ fun p hp c h' => ?_
    obtain ⟨q, hq, h⟩ := exists_discAt n hp
    exact chainMap_ne_discAt 0 0 hq c (h.symm.trans h')
  have zero : (noded n).IsShiftNumber standing.toBraneFamily 0 standing.chainComponent 0 := by
    unfold NodalMap.IsShiftNumber
    refine ⟨univ, Filter.univ_mem, fun Φ hΦ => ?_⟩
    obtain ⟨hs, hz, -, hb⟩ := hΦ
    have hne := eventually_ne_chainMap n (Φ := Φ) hs hz fun p hp h => by
      obtain ⟨m, τ, ν, h1, h2, ⟨h6, h7, h8, hc, e, -, h9⟩, h4⟩ := hb p hp
      have hg (a b : EuclideanSpace ℝ (Fin 3)) :
          Flat.metric.inner (m : EuclideanSpace ℝ (Fin 3)) a b =
            a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
        show inner ℝ a b = _
        simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
        ring
      have hτ : τ ≠ 0 := fun h => e.ne_zero _ ((h9 0).trans h)
      have key (τ ν : EuclideanSpace ℝ (Fin 3)) (hτ : τ ≠ 0)
          (h2 : (noded n).partialDeriv p 1 =
            mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) m τ)
          (h6 : τ 0 * ν 0 + τ 1 * ν 1 + τ 2 * ν 2 = 0)
          (h7 : Flat.field 0 * ν 0 + Flat.field 1 * ν 1 + Flat.field 2 * ν 2 = 0) :
          ∃ a : Fin 3 → ℂ, a = mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) m ν ∧
            a 0 = 0 ∧ (a 1).im = 0 ∧ a 2 = 0 := by
        have hν : ν 2 = 0 := by simpa [Flat.field] using h7
        obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℂ,
            a = mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) m ν := ⟨_, rfl⟩
        by_cases hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) m
        · obtain ⟨-, k2, k3, -⟩ := mfderiv_cylinderMap_directions hd τ h2
          obtain ⟨l1, l2, -, l4⟩ := mfderiv_cylinderMap_directions hd ν ha
          have hτ2 : τ 2 = 0 :=
            Complex.ofReal_eq_zero.1 (k2.symm.trans (partialDeriv_noded n p).2)
          rw [hν, mul_zero, add_zero] at h6
          exact ⟨a, ha, l4 (parallel_of_orthogonal hτ hτ2 (k3 (partialDeriv_noded n p).1) h6),
            l1, l2.trans (Complex.ofReal_eq_zero.2 hν)⟩
        · have ha0 : a = 0 :=
            ha.trans (DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt hd) ν)
          exact ⟨a, ha, by simp [ha0], by simp [ha0], by simp [ha0]⟩
      obtain ⟨a, ha, a0, a1, a2⟩ := key τ ν hτ h2.symm ((hg τ ν).symm.trans h6)
        ((hg Flat.field ν).symm.trans h7)
      have h10 := form_eq_zero (b := deriv (fun t => Φ (t, p)) 0) a0 a1 a2 h
      have h5 := h4 ν
      try first
        | rw [mfderiv_eq_fderiv] at h5
        | erw [mfderiv_eq_fderiv] at h5
      rw [ha] at h10
      exact one_ne_zero (h8.symm.trans (h5.symm.trans h10))
    exact hne.mono fun t ht _ => hcount _ fun p _ => ht p
  unfold NodalMap.linkingNumber NodalMap.shiftNumber
  by_cases h : ∃! N, (noded n).IsShiftNumber standing.toBraneFamily 0 standing.chainComponent N
  · refine (dif_pos h).trans ?_
    exact h.unique (Exists.choose_spec h).1 zero
  · exact (dif_neg h).trans h0

theorem isBoundaryBand_noded (n : ℕ) : (noded n).IsBoundaryBand standing.toBraneFamily 0
    (bandAt 0) := by
  obtain ⟨hb, γ, h1, h2, h3⟩ := isBoundaryBand_bandAt 0 0
  exact ⟨hb, γ, h1, h2, fun k θ => ⟨(h3 k θ).1.trans (noded_boundary n ((h1 k).2 θ).2.1).symm,
    (h3 k θ).2⟩⟩

theorem isCurveAt_noded (n : ℕ) : (noded n).IsCurveAt standing.toBraneFamily (flatDiscClass 0)
    0 := by
  have hL : MapsTo (noded n).toFun ((𝓡∂ 2).boundary Surface) (range (standing.map 0)) :=
    fun p hp => by
      rw [noded_boundary n hp]
      exact mem_standing_discAt 0 0 hp
  refine ⟨⟨{ noded n with
    mapsTo_boundary := hL
    mapsTo_elliptic := fun p h => ?_
    isStable := fun p _ => ?_ }, rfl⟩, Disc.fundamentalClass, fun p hp => hL hp,
      fun ψ h₀ hc hi hm hh => Disc.fundamentalClass_restrict ψ h₀ hc hi hm hh, ?_⟩
  · obtain ⟨k, -, h⟩ := Finset.mem_map.1 h
    exact absurd rfl (mem_pair h.symm).2.2
  · have hmem (q : Surface) : q ∈ connectedComponent p :=
      PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ q
    have h1 : eulerCharacteristic (connectedComponent p) = 1 :=
      Disc.eulerCharacteristic_connectedComponent_surface p
    have h2 := mem_pair (k := 0) rfl
    have h3 : 2 * ‖val (Disc.ofBall (-spot 0))‖ ^ 2 = 1 := by rw [h2.2.1, norm_neg, h2.1]
    have h0 : pair 0 ∈ (noded n).nodes := Finset.mem_map_of_mem _ (Finset.mem_range.2 n.succ_pos)
    have h4 : 1 < ((noded n).specialPoints p ∩ (𝓡∂ 2).interior Surface).ncard :=
      (one_lt_ncard (((Finset.finite_toSet _).biUnion fun q _ => q.ind fun a b =>
        ((finite_singleton b).insert a).subset fun x hx => Sym2.mem_iff.1 hx).subset
          fun x hx => mem_biUnion hx.1.2.choose_spec.1 hx.1.2.choose_spec.2)).2
        ⟨_, ⟨⟨hmem _, _, h0, Sym2.mem_mk_left _ _⟩, mem_interior_of_norm h2.1⟩, _,
          ⟨⟨hmem _, _, h0, Sym2.mem_mk_right _ _⟩, mem_interior_of_norm h3⟩, h2.2.2⟩
    show 2 * eulerCharacteristic (connectedComponent p) < _
    rw [h1]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by exact_mod_cast h4) two_pos)
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · refine (SkeinCount.map_discClass _ _ Disc.retract.continuous.continuousOn
      Disc.mapsTo_retract_sphere).trans ?_
    refine Disc.discClass_eq_of_homotopy
      (fun a z => (firstAxis ((2 * (1 - a) * (‖z‖ ^ 2 - 1) + 1) • z), 0)) ?_ ?_ ?_ ?_
    · exact ((firstAxis.continuous.comp (by fun_prop)).prodMk continuous_const).continuousOn
    · intro z hz
      show _ = (firstAxis (fold (val (Disc.retract z))), (0 : ℝ))
      rw [Disc.val_retract, max_eq_left (mem_closedBall_zero_iff.1 hz), inv_one, one_smul, fold]
      ring_nf
    · intro z _
      simp [flatDisc, firstAxis_apply]
    · intro a _ z hz
      simpa [flatDisc, firstAxis_apply, mem_sphere_zero_iff_norm.1 hz] using mapsTo_flatDisc 0 hz

/-- The family of all these maps. -/
abbrev allNoded : CurveFamily standing (flatDiscClass 0) where
  Label := ℕ
  curve := noded
  eq_of_isomorphic n m h := by
    have h := h.smoothedEuler_eq
    rw [smoothedEuler_noded, smoothedEuler_noded] at h
    omega
  hasCurveTopology := hasCurveTopology_of_discreteTopology _
  Param := Unit
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli _ := univ
  isCurveAt n := ⟨0, isCurveAt_noded n⟩
  isCurveAt_time _ n _ := isCurveAt_noded n

open Classical in
/-- The series `z + z³ + z⁵ + ⋯` times the boundary of the discs. -/
def oddSeries : SeriesSpace (𝓡 3) space :=
  show seriesSubgroup (𝓡 3) space from
    ⟨fun n => if ∃ m : ℕ, n = 2 * m + 1 then .single core 1 else 0, 0,
      fun n hn => if_neg fun ⟨m, hm⟩ => by omega⟩

/-- **An infinite series as a sum over curves**: the maps with one node, with two nodes, and so on.
The maps are not embedded, so the sum is written out and not stated with `IsSkeinCount`. -/
theorem isSkeinCount_allNoded :
    (∀ n : ℤ, {c ∈ allNoded.scheme.moduli () |
      (allNoded.scheme.curve c).smoothedEuler = n}.Finite) ∧
    (∀ c ∈ allNoded.scheme.moduli (),
      (allNoded.scheme.curve c).IsBoundaryBand standing.toBraneFamily 0 (bandAt 0)) ∧
    ∀ n : ℤ, oddSeries.coeff n = ∑ᶠ c ∈ {c ∈ allNoded.scheme.moduli () |
      (allNoded.scheme.curve c).smoothedEuler = -n}, Finsupp.single core
        (.single ((allNoded.scheme.curve c).linkingNumber standing 0) 1 : FramingRing space) := by
  have hpt (m : ℕ) : allNoded.scheme.curve (allNoded.point m) = noded m := allNoded.map_point m
  have hset (n : ℤ) : {c ∈ allNoded.scheme.moduli () |
      (allNoded.scheme.curve c).smoothedEuler = -n} =
        allNoded.point '' {m : ℕ | n = 2 * m + 1} := by
    refine Set.ext fun c => ⟨?_, ?_⟩
    · rintro ⟨⟨m, -, rfl⟩, h⟩
      rw [hpt, smoothedEuler_noded] at h
      exact mem_image_of_mem _ (neg_injective h).symm
    · rintro ⟨m, rfl, rfl⟩
      exact ⟨mem_image_of_mem _ (mem_univ m), by rw [hpt, smoothedEuler_noded]⟩
  have hs (n : ℤ) : {m : ℕ | n = 2 * m + 1}.Subsingleton := fun m hm m' hm' => by
    have h1 : n = 2 * m + 1 := hm
    have h2 : n = 2 * m' + 1 := hm'
    omega
  refine ⟨fun n => ?_, ?_, fun n => ?_⟩
  · have := hset (-n)
    rw [neg_neg] at this
    rw [this]
    exact (hs _).finite.image _
  · rintro _ ⟨m, -, rfl⟩
    rw [hpt]
    exact isBoundaryBand_noded m
  · rw [hset, finsum_mem_image allNoded.point_injective.injOn]
    by_cases h : ∃ m : ℕ, n = 2 * m + 1
    · refine (if_pos h).trans ?_
      obtain ⟨m, h⟩ := h
      rw [(hs n).eq_singleton_of_mem h, finsum_mem_singleton, hpt, linkingNumber_noded]
      rfl
    · exact (if_neg h).trans
        (finsum_mem_eq_zero_of_forall_eq_zero fun m hm => absurd ⟨m, hm⟩ h).symm

end SkeinsOnBranes.Cylinder
