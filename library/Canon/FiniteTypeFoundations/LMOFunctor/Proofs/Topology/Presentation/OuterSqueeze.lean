/-
Squeezing the outside of the cube into a ball around infinity.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.InfinityChart
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.RadialSqueeze
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezing the outside of the cube

A diffeomorphism of the three-sphere, supported in any open set that contains the outside of the
cube, squeezes the outside into a small ball around infinity.  It moves points towards infinity
only, so the standard arcs stay in an open set that contains them and the segments from their end
points to infinity.

## Main results

* `FiniteTypeFoundations.exists_outerSqueeze`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The inversion `-x / |x|²`, with `0` sent to `0`. -/
private def inversion (x : Space) : Space :=
  -((‖x‖ ^ 2)⁻¹ • x)

private theorem norm_inversion (x : Space) : ‖inversion x‖ = ‖x‖⁻¹ := by
  rw [inversion, norm_neg, norm_smul, norm_inv, norm_pow, norm_norm]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · field_simp

private theorem inversion_smul (c : ℝ) (x : Space) : inversion (c • x) = c⁻¹ • inversion x := by
  rw [inversion, inversion, norm_smul, smul_neg, smul_smul, smul_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · congr 2
    field_simp

private theorem inversion_inversion (x : Space) : inversion (inversion x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [inversion]
  · show -((‖inversion x‖ ^ 2)⁻¹ • inversion x) = x
    have h : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx)
    rw [norm_inversion, inv_pow, inv_inv]
    show -((‖x‖ ^ 2) • -((‖x‖ ^ 2)⁻¹ • x)) = x
    rw [smul_neg, neg_neg, smul_inv_smul₀ h]

private theorem inversion_ne_zero {x : Space} (hx : x ≠ 0) : inversion x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_inversion]
  exact inv_ne_zero (norm_ne_zero_iff.2 hx)

private theorem contDiffAt_inversion {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ inversion x :=
  (((contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero _ (norm_ne_zero_iff.2 hx))).smul
    contDiffAt_id).neg

/-- The sum of the `2(m+1)`-st powers of the coordinates: at least `1` outside the open cube and,
for large `m`, small on a given compact part of it. -/
private def cubeNorm (m : ℕ) (x : Space) : ℝ :=
  ∑ i, (x i ^ 2) ^ (m + 1)

private theorem one_le_cubeNorm (m : ℕ) {x : Space} {i : Fin 3} (h : 1 ≤ |x i|) :
    1 ≤ cubeNorm m x := by
  refine le_trans (one_le_pow₀ ?_) (Finset.single_le_sum
    (f := fun i => (x i ^ 2) ^ (m + 1)) (fun i _ => by positivity) (Finset.mem_univ i))
  rw [← sq_abs]
  exact one_le_pow₀ h

private theorem exists_one_le_abs_of_notMem {x : Space} (hx : x ∉ openCube) :
    ∃ i, 1 ≤ |x i| := by
  by_contra! h
  exact hx ⟨h 0, h 1, h 2⟩

private theorem cubeNorm_le {m : ℕ} {x : Space} {r : ℝ} (h : ∀ i, x i ^ 2 ≤ r) :
    cubeNorm m x ≤ 3 * r ^ (m + 1) := by
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    pow_le_pow_left₀ (sq_nonneg (x i)) (h i) (m + 1)
  simpa [cubeNorm] using this

/-- The factor by which points are moved towards infinity. -/
private def outerFactor (m : ℕ) (ε : ℝ) (y : Space) : ℝ :=
  if y = 0 then ε else ε + (1 - ε) * Real.smoothTransition (2 - 2 * cubeNorm m (inversion y))

private theorem outerFactor_eq (m : ℕ) (ε : ℝ) {y : Space}
    (h : y = 0 ∨ 1 ≤ cubeNorm m (inversion y)) : outerFactor m ε y = ε := by
  unfold outerFactor
  split_ifs with hy
  · rfl
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith [h.resolve_left hy]), mul_zero, add_zero]

private theorem outerFactor_eq_one (m : ℕ) (ε : ℝ) {y : Space} (hy : y ≠ 0)
    (h : cubeNorm m (inversion y) ≤ 1 / 2) : outerFactor m ε y = 1 := by
  rw [outerFactor, if_neg hy, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem outerFactor_mem (m : ℕ) {ε : ℝ} (hε1 : ε ≤ 1) (y : Space) :
    outerFactor m ε y ∈ Icc ε 1 := by
  unfold outerFactor
  split_ifs
  · exact ⟨le_rfl, hε1⟩
  · have h0 := Real.smoothTransition.nonneg (2 - 2 * cubeNorm m (inversion y))
    have h1 := Real.smoothTransition.le_one (2 - 2 * cubeNorm m (inversion y))
    constructor <;> nlinarith

private theorem contDiff_outerFactor (m : ℕ) (ε : ℝ) : ContDiff ℝ ∞ (outerFactor m ε) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · refine contDiffAt_const (c := ε) |>.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : Space) (ε := 1 / 2) (by norm_num)] with z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact outerFactor_eq m ε (Or.inl rfl)
    · refine outerFactor_eq m ε (Or.inr ?_)
      rw [mem_ball_zero_iff] at hz
      by_contra! hlt
      have hi : ∀ i, inversion z i ^ 2 < 1 := fun i => by
        by_contra! h
        exact hlt.not_ge (one_le_cubeNorm m (i := i) ((one_le_sq_iff_one_le_abs _).1 h))
      have h4 : ‖inversion z‖ ^ 2 < 3 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [hi 0, hi 1, hi 2]
      rw [norm_inversion] at h4
      have h5 : 2 < ‖z‖⁻¹ := (lt_inv_comm₀ two_pos (norm_pos_iff.2 hz0)).2 (by
        rwa [← one_div (2 : ℝ)])
      nlinarith
  · have hq : ContDiff ℝ ∞ (cubeNorm m) :=
      ContDiff.sum fun i _ => ((contDiff_euclidean.1 contDiff_id i).pow 2).pow (m + 1)
    refine ((contDiffAt_const (c := ε)).add (contDiffAt_const (c := 1 - ε) |>.mul
      (Real.smoothTransition.contDiff.contDiffAt.comp y ((contDiffAt_const (c := (2 : ℝ))).sub
        (contDiffAt_const (c := (2 : ℝ)) |>.mul (hq.contDiffAt.comp y
          (contDiffAt_inversion hy))))))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact if_neg hz

private theorem monotoneOn_outerFactor (m : ℕ) {ε : ℝ} (hε1 : ε ≤ 1) (y : Space) :
    MonotoneOn (fun s : ℝ => outerFactor m ε (s • y)) (Ioi 0) := by
  intro s (hs : 0 < s) t (ht : 0 < t) hst
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  simp only [outerFactor, smul_eq_zero, hy, hs.ne', ht.ne', or_self, if_false]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_)
    (by linarith))
  have e : ∀ (c : ℝ) (x : Space), cubeNorm m (c • x) = (c ^ 2) ^ (m + 1) * cubeNorm m x :=
    fun c x => by simp [cubeNorm, mul_pow, Finset.mul_sum]
  rw [inversion_smul, inversion_smul, e, e]
  have h : (t⁻¹ ^ 2) ^ (m + 1) ≤ (s⁻¹ ^ 2) ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (inv_nonneg.2 ht.le) (inv_anti₀ hs hst) 2) _
  have hn : 0 ≤ cubeNorm m (inversion y) := Finset.sum_nonneg fun i _ => by positivity
  nlinarith [mul_le_mul_of_nonneg_right h hn]

/-- The chart at infinity at a point other than the origin. -/
private theorem neg_toSphereThree_eq {y : Space} (hy : y ≠ 0) :
    -Canon.toSphereThree y = Canon.toSphereThree (inversion y) := by
  have h := neg_toSphereThree_inversion (inversion_ne_zero hy)
  rwa [show -((‖inversion y‖ ^ 2)⁻¹ • inversion y) = y from inversion_inversion y] at h

/-- Points of the arcs near their ends keep, in `U`, their segments to infinity. -/
private theorem eventually_segment_mem {U : Set Canon.SphereThree} (hU : IsOpen U)
    {p : ℝ → Space} {t : ℝ} (hp : ContinuousAt p t) (hpt : p t ≠ 0)
    (h : ∀ μ ∈ Icc (0 : ℝ) 1, -Canon.toSphereThree (μ • inversion (p t)) ∈ U) :
    ∀ᶠ s in 𝓝 t, ∀ μ ∈ Icc (0 : ℝ) 1, -Canon.toSphereThree (μ • inversion (p s)) ∈ U := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun μ hμ => ?_
  have hi : ContinuousAt (fun z : ℝ × ℝ => inversion (p z.1)) (t, μ) :=
    ContinuousAt.comp (g := fun s => inversion (p s)) (f := Prod.fst)
      ((contDiffAt_inversion hpt).continuousAt.comp hp) continuousAt_fst
  have hc : ContinuousAt (fun z : ℝ × ℝ => -Canon.toSphereThree (z.2 • inversion (p z.1))) (t, μ) :=
    isLocalDiffeomorph_neg_toSphereThree.contMDiff.continuous.continuousAt.comp
      (continuousAt_snd.smul hi)
  exact hc.eventually_mem (hU.mem_nhds (h μ hμ))

/-- For a large exponent the compact part of the cube where nothing may move has small norm. -/
private theorem exists_exponent {Z : Set Space} (hZ : IsCompact Z) (hZc : Z ⊆ openCube) :
    ∃ m : ℕ, ∀ x ∈ Z, cubeNorm m x < 1 / 2 := by
  obtain ⟨d, hd, hdle⟩ := hZ.exists_forall_le'
    (f := fun x : Space => 1 - max (x 0 ^ 2) (max (x 1 ^ 2) (x 2 ^ 2))) (a := 0) (by fun_prop)
    fun x hx => by
      obtain ⟨h0, h1, h2⟩ := hZc hx
      rw [sub_pos, max_lt_iff, max_lt_iff, sq_lt_one_iff_abs_lt_one, sq_lt_one_iff_abs_lt_one,
        sq_lt_one_iff_abs_lt_one]
      exact ⟨h0, h1, h2⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 6 by norm_num)
    (show max 0 (1 - d) < 1 from max_lt one_pos (by linarith))
  refine ⟨m, fun x hx => ?_⟩
  have hle : ∀ i, x i ^ 2 ≤ max 0 (1 - d) := fun i => by
    refine le_max_of_le_right ?_
    have h := hdle x hx
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [le_max_left (x 0 ^ 2) (max (x 1 ^ 2) (x 2 ^ 2)),
        le_max_right (x 0 ^ 2) (max (x 1 ^ 2) (x 2 ^ 2)), le_max_left (x 1 ^ 2) (x 2 ^ 2),
        le_max_right (x 1 ^ 2) (x 2 ^ 2)]
  have h1 : (max 0 (1 - d)) ^ (m + 1) ≤ (max 0 (1 - d)) ^ m :=
    pow_le_pow_of_le_one (le_max_left _ _) (max_le zero_le_one (by linarith)) (by omega)
  linarith [cubeNorm_le (m := m) hle]

/-- A squeeze towards infinity with exponent `m`. -/
private theorem exists_outerSqueeze_aux (m : ℕ) {P : Set Canon.SphereThree}
    (hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ P)
    (hm : ∀ x, Canon.toSphereThree x ∉ P → cubeNorm m x < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (s : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree) (C : Set Canon.SphereThree),
      IsCompact C ∧ C ⊆ P ∧ (∀ q ∉ C, s q = q) ∧
      (∀ o : Manifold.Orientation (𝓡 3) Canon.SphereThree, o.Preserves o s) ∧
      MapsTo s (Canon.toSphereThree '' openCube)ᶜ
        ((fun y => -Canon.toSphereThree y) '' closedBall 0 ε) ∧
      (∀ x, cubeNorm m x < 1 / 2 → s (Canon.toSphereThree x) = Canon.toSphereThree x) ∧
      ∀ x, x ≠ 0 → ∃ μ ∈ Icc (0 : ℝ) 1,
        s (Canon.toSphereThree x) = -Canon.toSphereThree (μ • inversion x) := by
  set C : Set Space := closure {y | outerFactor m ε y ≠ 1} with hCd
  have hCb : C ⊆ closedBall 0 3 := closure_minimal (fun y hy => by
    rw [mem_closedBall_zero_iff]
    by_contra! h3
    have hy0 : y ≠ 0 := fun e => by rw [e, norm_zero] at h3; linarith
    refine hy (outerFactor_eq_one m ε hy0 ?_)
    have hr : ∀ i, inversion y i ^ 2 ≤ 1 / 9 := fun i => by
      have h1 := PiLp.norm_apply_le (inversion y) i
      rw [norm_inversion, Real.norm_eq_abs] at h1
      have h2 : ‖y‖⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h3.le
      nlinarith [abs_nonneg (inversion y i), sq_abs (inversion y i)]
    refine (cubeNorm_le hr).trans ?_
    have : (1 / 9 : ℝ) ^ (m + 1) ≤ 1 / 9 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
    linarith) isClosed_closedBall
  have hC : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hCb
  have hCbig : ∀ y ∈ C, y ≠ 0 → 1 / 2 ≤ cubeNorm m (inversion y) := fun y hy hy0 => by
    by_contra! hlt
    have hev : ∀ᶠ z in 𝓝 y, outerFactor m ε z = 1 := by
      have hc : ContinuousAt (fun z => cubeNorm m (inversion z)) y :=
        (by unfold cubeNorm; fun_prop : Continuous (cubeNorm m)).continuousAt.comp
          (contDiffAt_inversion hy0).continuousAt
      filter_upwards [hc.eventually (gt_mem_nhds hlt), isOpen_compl_singleton.mem_nhds hy0]
        with z hz hz0
      exact outerFactor_eq_one m ε hz0 hz.le
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_frequently.1 hy |>.and_eventually hev |>.exists
    exact hz hz'
  obtain ⟨h, hh⟩ := exists_diffeomorph_radial (ContinuousLinearMap.id ℝ Space) (fun _ => rfl)
    (contDiff_outerFactor m ε) (fun y => hε.trans_le (outerFactor_mem m hε1 y).1) hC
    (fun y hy => not_not.1 fun h => hy (subset_closure h)) (fun y => by
      simpa [sub_smul] using monotoneOn_outerFactor m hε1 y)
  have hμ : ∀ y, h y = outerFactor m ε y • y := fun y => by
    rw [hh, ContinuousLinearMap.id_apply, sub_smul, one_smul, add_sub_cancel]
  obtain ⟨s, hso, hsι, hsfix⟩ := Manifold.exists_diffeomorph_extend_ball
    isLocalDiffeomorph_neg_toSphereThree injective_neg_toSphereThree h hC fun v hv => by
      rw [hμ, not_not.1 fun h => hv (subset_closure h), one_smul]
  have hx : ∀ x : Space, x ≠ 0 → s (Canon.toSphereThree x) =
      -Canon.toSphereThree (outerFactor m ε (inversion x) • inversion x) := fun x hx => by
    have e : -Canon.toSphereThree (inversion x) = Canon.toSphereThree x :=
      neg_toSphereThree_inversion hx
    rw [← e, hsι, hμ]
  refine ⟨s, (fun y => -Canon.toSphereThree y) '' C,
    hC.image isLocalDiffeomorph_neg_toSphereThree.contMDiff.continuous, ?_, hsfix, hso,
    fun q hq => ?_, fun x hxm => ?_, fun x hx0 => ⟨_, ?_, hx x hx0⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    show -Canon.toSphereThree y ∈ P
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [neg_toSphereThree_zero]
      exact hout fun ⟨z, _, e⟩ => Canon.toSphereThree_ne_northPole z e
    · rw [neg_toSphereThree_eq hy0]
      by_contra hn
      linarith [hCbig y hy hy0, hm _ hn]
  · rcases eq_or_ne q Canon.SphereThree.northPole with rfl | hqN
    · refine ⟨0, mem_closedBall_self hε.le, ?_⟩
      rw [← neg_toSphereThree_zero, hsι, hμ, smul_zero]
    · obtain ⟨x, rfl⟩ := Canon.range_toSphereThree.symm.subset hqN
      obtain ⟨i, hi⟩ := exists_one_le_abs_of_notMem (x := x) fun h => hq ⟨x, h, rfl⟩
      have hx0 : x ≠ 0 := fun e => by rw [e] at hi; simp at hi; linarith
      refine ⟨_, ?_, (hx x hx0).symm⟩
      rw [mem_closedBall_zero_iff, norm_smul, outerFactor_eq m ε (Or.inr (by
        rw [inversion_inversion]; exact one_le_cubeNorm m hi)), Real.norm_of_nonneg hε.le,
        norm_inversion]
      have h1 : 1 ≤ ‖x‖ := hi.trans (by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
      exact mul_le_of_le_one_right hε.le (inv_le_one_of_one_le₀ h1)
  · rcases eq_or_ne x 0 with rfl | hx0
    · refine hsfix _ ?_
      rintro ⟨y, -, hy⟩
      rcases eq_or_ne y 0 with rfl | hy0
      · exact Canon.toSphereThree_ne_northPole _ (hy.symm.trans neg_toSphereThree_zero)
      · exact inversion_ne_zero hy0
          (Canon.toSphereThree_injective ((neg_toSphereThree_eq hy0).symm.trans hy))
    · rw [hx x hx0, outerFactor_eq_one m ε (inversion_ne_zero hx0)
        (by rw [inversion_inversion]; exact hxm.le), one_smul]
      exact neg_toSphereThree_inversion hx0
  · exact ⟨hε.le.trans (outerFactor_mem m hε1 _).1, (outerFactor_mem m hε1 _).2⟩

/-- **Squeezing the outside.** A diffeomorphism supported in `P` takes the outside of the cube
into the ball of radius `ε` around infinity and keeps the standard arcs in `U`, when `U` contains
them and the segments from their ends to infinity. -/
theorem exists_outerSqueeze {P U : Set Canon.SphereThree} (hP : IsOpen P) (hU : IsOpen U)
    (hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ P)
    (hcore : ∀ (i : ArcIndex g f), ∀ t ∈ Icc (0 : ℝ) 1,
      Canon.toSphereThree (standardArc i (t, 0)) ∈ U)
    (hspine : ∀ (i : ArcIndex g f) (b : Bool), ∀ μ ∈ Icc (0 : ℝ) 1,
      -Canon.toSphereThree (μ • -((‖(endPoint i b 0 : Space)‖ ^ 2)⁻¹ • (endPoint i b 0 : Space)))
        ∈ U)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (s : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree) (C : Set Canon.SphereThree),
      IsCompact C ∧ C ⊆ P ∧ (∀ q ∉ C, s q = q) ∧
      (∀ o : Manifold.Orientation (𝓡 3) Canon.SphereThree, o.Preserves o s) ∧
      MapsTo s (Canon.toSphereThree '' openCube)ᶜ
        ((fun y => -Canon.toSphereThree y) '' closedBall 0 ε) ∧
      ∀ (i : ArcIndex g f), ∀ t ∈ Icc (0 : ℝ) 1,
        s (Canon.toSphereThree (standardArc i (t, 0))) ∈ U := by
  have hp : ∀ i : ArcIndex g f, Continuous fun t : ℝ => standardArc i (t, 0) := fun i =>
    (contDiff_standardArc i).continuous.comp (continuous_id.prodMk continuous_const)
  let near : ArcIndex g f → Set ℝ := fun i => interior {t | ∀ μ ∈ Icc (0 : ℝ) 1,
    -Canon.toSphereThree (μ • inversion (standardArc i (t, 0))) ∈ U}
  have hends : ∀ i (b : Bool), (if b then (1 : ℝ) else 0) ∈ near i := fun i b => by
    have he : standardArc i ((if b then (1 : ℝ) else 0), 0) = (endPoint i b 0 : Space) := by
      cases b
      · exact standardArc_zero (norm_zero.trans_le zero_le_two)
      · exact standardArc_one (norm_zero.trans_le zero_le_two)
    refine mem_interior_iff_mem_nhds.2 (eventually_segment_mem hU (hp i).continuousAt ?_ ?_)
    · rw [he]
      intro e
      refine (mem_modelSurface_zero.1 (endPoint i b 0).2).2 ?_
      rw [e]
      simp
    · rw [he]
      exact hspine i b
  let Z : Set Space := Canon.toSphereThree ⁻¹' Pᶜ ∪
    ⋃ i : ArcIndex g f, (fun t : ℝ => standardArc i (t, 0)) '' (Icc 0 1 \ near i)
  have hsub : Canon.toSphereThree ⁻¹' Pᶜ ⊆ openCube := fun x hx => by
    by_contra h
    exact hx (hout fun ⟨z, hz, e⟩ => h (Canon.toSphereThree_injective e ▸ hz))
  have hZc : Z ⊆ openCube := union_subset hsub (iUnion_subset fun i => by
    rintro _ ⟨t, ⟨ht, hn⟩, rfl⟩
    refine standardArc_mem_openCube ⟨ht.1.lt_of_ne fun e => hn ?_, ht.2.lt_of_ne fun e => hn ?_⟩
      (norm_zero.trans_le zero_le_two)
    · exact e ▸ hends i false
    · exact e.symm ▸ hends i true)
  have hZ : IsCompact Z := by
    refine IsCompact.union ?_ (isCompact_iUnion fun i =>
      (isCompact_Icc.diff isOpen_interior).image (hp i))
    exact (isCompact_iff_compactSpace.2 cubeCobordism.compactSpace :
      IsCompact standardCube).of_isClosed_subset
        (hP.isClosed_compl.preimage Canon.continuous_toSphereThree)
        fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.1.le, (hsub hx).2.2.le⟩
  obtain ⟨m, hm⟩ := exists_exponent hZ hZc
  obtain ⟨s, C, hC, hCP, hfix, hso, hOut, hsmall, hmove⟩ :=
    exists_outerSqueeze_aux m hout (fun x hx => hm x (Or.inl hx)) hε hε1
  refine ⟨s, C, hC, hCP, hfix, hso, hOut, fun i t ht => ?_⟩
  by_cases hn : t ∈ near i
  · rcases eq_or_ne (standardArc i (t, 0)) 0 with h0 | h0
    · rw [h0, hsmall 0 (by simp [cubeNorm]), ← h0]
      exact hcore i t ht
    · obtain ⟨μ, hμ, e⟩ := hmove _ h0
      rw [e]
      exact interior_subset hn μ hμ
  · rw [hsmall _ (hm _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨ht, hn⟩⟩)))]
    exact hcore i t ht

end FiniteTypeFoundations

end
