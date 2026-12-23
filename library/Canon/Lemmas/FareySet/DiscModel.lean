/-
The open unit disc with a cusp at every point of the boundary circle.
-/
import Canon.Manifold.Orientation
import Canon.Topology.OrientationPreserving
import Canon.Lemmas.FareySet.AngleOrder
import Canon.Lemmas.FareySet.DiscCusp
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Topology.PlanarSign
import Canon.Lemmas.Topology.LocalDegree
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Topology.ExtendFrom

/-!
# The disc with all its boundary points as cusps

The open unit disc is its own universal cover, and every point of the circle is given as a cusp,
by the trace on the disc of its neighbourhoods.  A drawing of the disc in itself that runs into
the circle in the counterclockwise order extends to the closed disc and has degree one on the
circle, so it preserves orientation at the centre.

## Main results

* `FareySet.DiscModel.disc`, `orientation`, `cusp`, `rotate`: the model.
* `FareySet.DiscModel.not_isOrientationPreservingAt_conj_drawing`: the degree of such a drawing.
-/

noncomputable section

namespace FareySet.DiscModel

open Filter Topology Metric
open scoped Manifold ComplexConjugate

/-- The open unit disc. -/
def disc : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩

/-- The standard orientation of the plane. -/
def plane : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (_root_.Orientation.reindex ℝ ℂ
    (finCongr Complex.finrank_real_complex.symm) Complex.orientation)

/-- The disc oriented as the plane. -/
def orientation : Manifold.Orientation 𝓘(ℝ, ℂ) disc :=
  plane.restrictOpens disc

/-- The cusp at the point `e ^ (i c)` of the circle. -/
def cusp (c : Real.Angle) : Filter disc :=
  comap Subtype.val (𝓝 (c.toCircle : ℂ))

/-- A number as a point of the disc, with the value `0` outside. -/
def toDisc (z : ℂ) : disc :=
  open Classical in if h : z ∈ disc then ⟨z, h⟩ else ⟨0, mem_ball_self one_pos⟩

/-- A point of the disc is sent to itself. -/
theorem toDisc_of_mem {z : ℂ} (h : z ∈ disc) : toDisc z = ⟨z, h⟩ :=
  dif_pos h

/-- Points of the disc have norm less than one. -/
theorem norm_lt_one (e : disc) : ‖(e : ℂ)‖ < 1 :=
  mem_ball_zero_iff.1 e.2

/-- Near a point of the disc the projection is the identity. -/
theorem eventually_coe_toDisc (e : disc) : ∀ᶠ z in 𝓝 (e : ℂ), (toDisc z : ℂ) = z := by
  filter_upwards [disc.2.mem_nhds e.2] with z hz
  rw [toDisc_of_mem hz]

/-- The projection is continuous on the disc. -/
theorem continuousAt_toDisc (e : disc) : ContinuousAt toDisc (e : ℂ) :=
  (IsEmbedding.subtypeVal.continuousAt_iff).2
    (continuousAt_id.congr ((eventually_coe_toDisc e).mono fun _ h => h.symm))

/-- The circle is in the closure of the disc. -/
theorem toCircle_mem_closure (c : Real.Angle) : (c.toCircle : ℂ) ∈ closure (ball 0 1) := by
  rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
  exact (Circle.norm_coe _).le

/-- Every cusp is a proper filter. -/
theorem cusp_neBot (c : Real.Angle) : (cusp c).NeBot := comap_neBot_iff.2 fun t ht => by
  obtain ⟨z, hzt, hz⟩ := mem_closure_iff_nhds.1 (toCircle_mem_closure c) t ht
  exact ⟨⟨z, hz⟩, hzt⟩

/-- Different points of the circle give different cusps. -/
theorem cusp_injective : Function.Injective cusp := fun a b h => by
  refine toCircle_coe_injective ?_
  have := cusp_neBot a
  have h1 : Tendsto (Subtype.val : disc → ℂ) (cusp a) (𝓝 (a.toCircle : ℂ)) := tendsto_comap
  have h2 : Tendsto (Subtype.val : disc → ℂ) (cusp a) (𝓝 (b.toCircle : ℂ)) := h ▸ tendsto_comap
  exact tendsto_nhds_unique h1 h2

/-- The differential of a parametrisation of the disc, read in the plane. -/
theorem hasFDerivAt_val_comp {σ : ℂ → disc} {a : ℂ}
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) disc} (h : plane.PreservesAt o σ a) :
    ∃ A : ℂ ≃ₗ[ℝ] ℂ, HasFDerivAt (fun z => (σ z : ℂ))
        (A.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) a ∧
      _root_.Orientation.map _ A (plane.toFun a) = o.toFun (σ a) := by
  obtain ⟨A, hA, ho⟩ := h
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ a := by
    by_contra hd
    have := hA (1 : ℂ)
    rw [mfderiv_zero_of_not_mdifferentiableAt hd] at this
    exact one_ne_zero (α := ℂ) (A.map_eq_zero_iff.1 this)
  have hv : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : disc → ℂ) (σ a)
      (ContinuousLinearMap.id ℝ ℂ) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : disc → ℂ) (σ a) :=
      (contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero
    have h2 := h1.hasMFDerivAt
    rwa [Manifold.mfderiv_opens_subtype_val] at h2
  refine ⟨A, ?_, (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans ho⟩
  refine (hasMFDerivAt_iff_hasFDerivAt.1 (hv.comp a hd.hasMFDerivAt)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v => (hA v).symm

/-- The parametrisation of the disc by itself preserves orientation. -/
theorem preservesAt_toDisc (e : disc) : plane.PreservesAt orientation toDisc (e : ℂ) := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) toDisc (e : ℂ) (ContinuousLinearMap.id ℝ ℂ) := by
    refine ⟨continuousAt_toDisc e, ?_⟩
    refine HasFDerivWithinAt.congr_of_eventuallyEq
      ((hasFDerivAt_id (e : ℂ)).hasFDerivWithinAt) ?_ ?_
    · exact eventually_nhdsWithin_of_eventually_nhds
        ((eventually_coe_toDisc e).mono fun z hz => hz)
    · exact (eventually_coe_toDisc e).self_of_nhds
  refine ⟨LinearEquiv.refl ℝ ℂ, fun v => by rw [hd.mfderiv]; rfl, ?_⟩
  refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
  exact Manifold.Orientation.map_refl_apply (V := ℂ) _

/-- Conjugation keeps the disc. -/
theorem conj_mem (e : disc) : conj (e : ℂ) ∈ disc := by
  show conj (e : ℂ) ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, RCLike.norm_conj]
  exact norm_lt_one e

/-- Conjugating twice gives the point back. -/
theorem toDisc_conj_conj (e : disc) : toDisc (conj (conj (e : ℂ))) = e := by
  rw [Complex.conj_conj, toDisc_of_mem e.2]

/-- Near a conjugate point the conjugated projection is the identity. -/
theorem eventually_conj_toDisc_conj (e : disc) :
    ∀ᶠ z in 𝓝 (conj (e : ℂ)), conj (toDisc (conj z) : ℂ) = z := by
  filter_upwards [disc.2.mem_nhds (conj_mem e)] with z hz
  rw [toDisc_of_mem (conj_mem ⟨z, hz⟩), Complex.conj_conj]

/-- Near a conjugate point the conjugated projection is continuous. -/
theorem eventually_continuousAt_toDisc_conj (e : disc) :
    ∀ᶠ z in 𝓝 (conj (e : ℂ)), ContinuousAt (fun w => toDisc (conj w)) z := by
  filter_upwards [disc.2.mem_nhds (conj_mem e)] with z hz
  exact ContinuousAt.comp (g := toDisc) (f := fun w => conj w)
    (continuousAt_toDisc ⟨conj z, conj_mem ⟨z, hz⟩⟩) Complex.continuous_conj.continuousAt

/-- Conjugation has determinant minus one. -/
theorem det_conj_equiv : LinearMap.det (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 :=
  Complex.det_conjLIE

/-- The parametrisation of the disc by the conjugation reverses orientation. -/
theorem preservesAt_toDisc_conj (e : disc) :
    plane.PreservesAt (-orientation) (fun z => toDisc (conj z)) (conj (e : ℂ)) := by
  have he : ∀ᶠ z in 𝓝 (conj (e : ℂ)), (toDisc (conj z) : ℂ) = conj z :=
    (eventually_conj_toDisc_conj e).mono fun z hz => by
      rw [← Complex.conj_conj (toDisc (conj z) : ℂ), hz]
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => toDisc (conj z)) (conj (e : ℂ))
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    refine ⟨(IsEmbedding.subtypeVal.continuousAt_iff).2
      (Complex.continuous_conj.continuousAt.congr (he.mono fun _ h => h.symm)), ?_⟩
    refine HasFDerivWithinAt.congr_of_eventuallyEq
      (Complex.conjCLE.hasFDerivAt.hasFDerivWithinAt) ?_ ?_
    · exact eventually_nhdsWithin_of_eventually_nhds (he.mono fun z hz => hz)
    · exact he.self_of_nhds
  refine ⟨Complex.conjLIE.toLinearEquiv, fun v => by rw [hd.mfderiv]; rfl, ?_⟩
  refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
  exact (_root_.Orientation.map_eq_neg_iff_det_neg (M := ℂ) _ Complex.conjLIE.toLinearEquiv
    (by simp)).2 (by rw [det_conj_equiv]; norm_num)

/-- Conjugation sends the cusp of an angle to that of its negative. -/
theorem tendsto_conj_cusp (c : Real.Angle) :
    Tendsto (fun e : disc => conj (e : ℂ)) (cusp c) (𝓝 ((-c).toCircle : ℂ)) := by
  rw [Real.Angle.toCircle_neg, Circle.coe_inv_eq_conj]
  exact (Complex.continuous_conj.tendsto _).comp (tendsto_comap (f := (Subtype.val : disc → ℂ)))

/-- A map of the angles that keeps their cyclic order is injective. -/
theorem injective_of_sbtw_iff {θ : Real.Angle → Real.Angle}
    (hθ : ∀ a b c : Real.Angle, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)) : Function.Injective θ :=
  angle_injective_of_sbtw_iff hθ
    ⟨((0 : ℝ) : Real.Angle), ((1 : ℝ) : Real.Angle), ((2 : ℝ) : Real.Angle), by
      have hπ := Real.pi_gt_three
      refine ⟨?_, ?_, ?_⟩ <;>
      · intro h
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
        rcases lt_trichotomy k 0 with hk0 | rfl | hk0
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hk0)
          nlinarith
        · norm_num at hk
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
          nlinarith⟩

/-- A map of the circle that keeps the cyclic order of its angles does not have degree `-1`. -/
theorem degree_ne_neg_one {θ : Real.Angle → Real.Angle}
    (hθ : ∀ a b c : Real.Angle, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)) (f : C(Circle, Circle))
    (hf : ∀ t : ℝ, f (Circle.exp t) = (θ (t : Real.Angle)).toCircle) :
    Circle.degree f ≠ -1 := by
  intro hd
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  have hθF : ∀ t : ℝ, θ (t : Real.Angle) = (F t : Real.Angle) := fun t => by
    refine toCircle_coe_injective (congrArg Subtype.val ?_)
    rw [← hf, ← hF, Real.Angle.toCircle_coe]
  have hπ := Real.pi_gt_three
  have hper : ∀ t : ℝ, ∀ k : ℤ, F (t + k * (2 * Real.pi)) = F t - k * (2 * Real.pi) := fun t k => by
    rw [Circle.lift_add_int_mul F.continuous hF t k, hd]
    push_cast
    ring
  have hinj : Function.Injective θ := injective_of_sbtw_iff hθ
  have hFinj : Function.Injective F := fun s t h => by
    have h1 : (s : Real.Angle) = (t : Real.Angle) := hinj (by rw [hθF, hθF, h])
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
    have h2 := hper t k
    rw [show t + k * (2 * Real.pi) = s by linarith, h] at h2
    have h3 : (k : ℝ) * (2 * Real.pi) = 0 := by linarith
    linarith
  have h2π := hper 0 1
  rw [zero_add, Int.cast_one, one_mul] at h2π
  have hanti : StrictAnti F := by
    rcases F.continuous.strictMono_of_inj hFinj with h | h
    · linarith [h Real.two_pi_pos]
    · exact h
  have l1 : F 2 < F 0 := hanti two_pos
  have l2 : F 4 < F 2 := hanti (by norm_num)
  have l3 : F (2 * Real.pi) < F 4 := hanti (by linarith)
  have hs := (hθ ((0 : ℝ) : Real.Angle) ((2 : ℝ) : Real.Angle) ((4 : ℝ) : Real.Angle)).1
    ((sbtw_coe_angle_iff_of_abs_sub_lt (by rw [abs_lt]; constructor <;> linarith)
      (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)).2
      (Or.inl ⟨two_pos, by norm_num⟩))
  rw [hθF, hθF, hθF, sbtw_coe_angle_iff_of_abs_sub_lt (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)] at hs
  rcases hs with h | h | h <;> linarith [h.1, h.2]

/-- The direction of a non-zero family of vectors. -/
def direction {X : Type*} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) : C(X, Circle) :=
  ⟨fun x => ⟨f x / (‖f x‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 x))])⟩,
    Continuous.subtype_mk (hf.div (Complex.continuous_ofReal.comp hf.norm) fun x =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))) _⟩

/-- The direction of a non-vanishing function is its normalisation. -/
theorem coe_direction {X : Type*} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) (x : X) : (direction f hf h0 x : ℂ) = f x / (‖f x‖ : ℂ) :=
  rfl

/-- Every unit complex number has an angle. -/
theorem exists_toCircle_eq (z : ℂ) (h : ‖z‖ = 1) : ∃ c : Real.Angle, (c.toCircle : ℂ) = z := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨z, mem_sphere_zero_iff_norm.2 h⟩
  exact ⟨t, by rw [Real.Angle.toCircle_coe, ht]⟩

/-- A map of the closed disc into it that is injective at the centre, takes the circle to itself
and preserves orientation at the centre has degree one on the circle. -/
theorem degree_boundary_eq_one {K : ℂ → ℂ} (hK : ContinuousOn K (closedBall 0 1))
    (h0 : ‖K 0‖ < 1) (h1 : ∀ u : Circle, ‖K u‖ = 1)
    (hne : ∀ z ∈ ball (0 : ℂ) 1, K z = K 0 → z = 0) (hop : IsOrientationPreservingAt K 0)
    (f₂ : C(Circle, Circle)) (hf₂ : ∀ u : Circle, (f₂ u : ℂ) = K u) : Circle.degree f₂ = 1 := by
  obtain ⟨ε, hε, hr⟩ := hop.exists_homotopic_id_circle
  set r := min ε 1 / 2 with hrdef
  have hr0 : 0 < r := half_pos (lt_min hε one_pos)
  have hrε : r < ε := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_left _ _)
  have hr1 : r < 1 := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_right _ _)
  obtain ⟨-, f, hf, hhom⟩ := hr r hr0 hrε
  have hKu : Continuous fun u : Circle => K (u : ℂ) :=
    hK.comp_continuous continuous_subtype_val fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  -- first the radius grows to `1`, then the centre moves to `0`
  let R : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * r + s
  have hR0 : ∀ s, 0 < R s := fun s => by
    rcases s.2.1.eq_or_lt with h | h
    · simp only [R, ← h]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 s.2.2) hr0.le]
  have hR1 : ∀ s, R s ≤ 1 := fun s => by
    nlinarith [mul_le_mul_of_nonneg_left hr1.le (sub_nonneg.2 s.2.2)]
  have hnorm : ∀ (s : unitInterval) (u : Circle), ‖(R s : ℂ) * u‖ = R s := fun s u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hR0 s).le]
  have hmem : ∀ q : unitInterval × Circle, (R q.1 : ℂ) * q.2 ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, hnorm]
    exact hR1 _
  have hne₁ : ∀ q : unitInterval × Circle, K ((R q.1 : ℂ) * q.2) - K 0 ≠ 0 := by
    rintro ⟨s, u⟩ he
    rw [sub_eq_zero] at he
    rcases (hR1 s).lt_or_eq with h | h
    · have := congrArg norm (hne _ (mem_ball_zero_iff.2 ((hnorm s u).trans_lt h)) he)
      rw [hnorm, norm_zero] at this
      exact (hR0 s).ne' this
    · rw [h, Complex.ofReal_one, one_mul] at he
      linarith [he ▸ h1 u]
  have hne₂ : ∀ q : unitInterval × Circle, K (q.2 : ℂ) - ((1 - (q.1 : ℝ) : ℝ) : ℂ) * K 0 ≠ 0 := by
    rintro ⟨s, u⟩ he
    rw [sub_eq_zero] at he
    have h := congrArg norm he
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)] at h
    nlinarith [norm_nonneg (K 0), s.2.1]
  have hc₁ : Continuous fun q : unitInterval × Circle => K ((R q.1 : ℂ) * q.2) - K 0 :=
    (hK.comp_continuous (by fun_prop) hmem).sub continuous_const
  have hc₂ : Continuous fun q : unitInterval × Circle =>
      K (q.2 : ℂ) - ((1 - (q.1 : ℝ) : ℝ) : ℂ) * K 0 :=
    (hKu.comp continuous_snd).sub (by fun_prop)
  let H₁ := direction _ hc₁ hne₁
  let H₂ := direction _ hc₂ hne₂
  let f₁ : C(Circle, Circle) := H₁.comp ⟨fun u => (1, u), by fun_prop⟩
  have hff₁ : f.Homotopic f₁ := by
    refine ⟨⟨H₁, fun u => Circle.ext ?_, fun u => rfl⟩⟩
    have hfu := hf u
    rw [zero_add] at hfu
    have he : (R 0 : ℂ) = (r : ℂ) := by simp [R]
    have hne' := hne₁ (0, u)
    simp only [he] at hne'
    show (K ((R 0 : ℂ) * u) - K 0) / (‖K ((R 0 : ℂ) * u) - K 0‖ : ℂ) = f u
    rw [he]
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne'))]
    exact hfu.trans (mul_comm _ _)
  have hf₁₂ : f₁.Homotopic f₂ := by
    refine ⟨⟨H₂, fun u => Circle.ext ?_, fun u => Circle.ext ?_⟩⟩
    · simp [f₁, H₁, H₂, R, coe_direction]
    · simp [H₂, coe_direction, h1, hf₂]
  rw [← Circle.degree_eq_of_homotopic hf₁₂, ← Circle.degree_eq_of_homotopic hff₁,
    Circle.degree_eq_of_homotopic hhom, Circle.degree_id]

/-- A drawing of the disc in the disc that runs into the circle in the counterclockwise order
does not, followed by the conjugation, preserve orientation at the centre. -/
theorem not_isOrientationPreservingAt_conj_drawing {g : ℂ → ℂ}
    (hc : ContinuousOn g (ball 0 1)) (hi : Set.InjOn g (ball 0 1))
    (hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ < 1) {θ : Real.Angle → Real.Angle}
    (hθ : ∀ a b c : Real.Angle, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c))
    (hlim : ∀ c : Real.Angle, Tendsto g (𝓝[ball 0 1] (c.toCircle : ℂ)) (𝓝 ((θ c).toCircle : ℂ))) :
    ¬ IsOrientationPreservingAt (fun z => conj (g z)) 0 := by
  intro hop
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set K := extendFrom (ball (0 : ℂ) 1) fun z => conj (g z)
  have hKin : ∀ z ∈ ball (0 : ℂ) 1, K z = conj (g z) := fun z hz =>
    extendFrom_eq (subset_closure hz) ((Complex.continuous_conj.comp_continuousOn hc) z hz)
  have hKout : ∀ c : Real.Angle, K (c.toCircle : ℂ) = conj ((θ c).toCircle : ℂ) := fun c =>
    extendFrom_eq (toCircle_mem_closure c) ((Complex.continuous_conj.tendsto _).comp (hlim c))
  have hKc : ContinuousOn K (closedBall 0 1) := by
    refine continuousOn_extendFrom (closure_ball _ one_ne_zero).ge fun x hx => ?_
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · exact ⟨_, (Complex.continuous_conj.comp_continuousOn hc) x (mem_ball_zero_iff.2 h)⟩
    · obtain ⟨c, rfl⟩ := exists_toCircle_eq x h
      exact ⟨_, (Complex.continuous_conj.tendsto _).comp (hlim c)⟩
  have h1 : ∀ u : Circle, ‖K u‖ = 1 := fun u => by
    obtain ⟨c, hc'⟩ := exists_toCircle_eq u (Circle.norm_coe u)
    rw [← hc', hKout, RCLike.norm_conj, Circle.norm_coe]
  have hne : ∀ z ∈ ball (0 : ℂ) 1, K z = K 0 → z = 0 := fun z hz he => by
    rw [hKin z hz, hKin 0 h00] at he
    exact hi hz h00 ((starRingEnd ℂ).injective he)
  have hop' : IsOrientationPreservingAt K 0 := hop.congr (by
    filter_upwards [isOpen_ball.mem_nhds h00] with z hz
    exact (hKin z hz).symm)
  let f₂ : C(Circle, Circle) :=
    ⟨fun u => ⟨K u, mem_sphere_zero_iff_norm.2 (h1 u)⟩,
      Continuous.subtype_mk
        (hKc.comp_continuous continuous_subtype_val
          fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe u).le) _⟩
  have hdeg : Circle.degree f₂ = 1 :=
    degree_boundary_eq_one hKc (by rw [hKin 0 h00, RCLike.norm_conj]; exact hlt 0 h00) h1 hne hop'
      f₂ fun u => rfl
  refine degree_ne_neg_one hθ (Circle.invMap.comp f₂) (fun t => Circle.ext ?_)
    (by rw [Circle.degree_invMap_comp, hdeg])
  show (((f₂ (Circle.exp t))⁻¹ : Circle) : ℂ) = ((θ (t : Real.Angle)).toCircle : ℂ)
  rw [Circle.coe_inv_eq_conj, ← Real.Angle.toCircle_coe]
  show conj (K _) = _
  rw [hKout, Complex.conj_conj]

/-- An injective map of the circle into itself does not extend to the closed disc without taking
the value zero, so no drawing of the disc outside it runs into the circle in the cyclic order. -/
theorem false_of_one_lt_norm {g : ℂ → ℂ} (hc : ContinuousOn g (ball 0 1))
    (hgt : ∀ z ∈ ball (0 : ℂ) 1, 1 < ‖g z‖) {θ : Real.Angle → Real.Angle}
    (hθ : Function.Injective θ)
    (hlim : ∀ c : Real.Angle, Tendsto g (𝓝[ball 0 1] (c.toCircle : ℂ)) (𝓝 ((θ c).toCircle : ℂ))) :
    False := by
  set K := extendFrom (ball (0 : ℂ) 1) g
  have hKout : ∀ c : Real.Angle, K (c.toCircle : ℂ) = ((θ c).toCircle : ℂ) := fun c =>
    extendFrom_eq (toCircle_mem_closure c) (hlim c)
  have hKc : ContinuousOn K (closedBall 0 1) := by
    refine continuousOn_extendFrom (closure_ball _ one_ne_zero).ge fun x hx => ?_
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · exact ⟨_, hc x (mem_ball_zero_iff.2 h)⟩
    · obtain ⟨c, rfl⟩ := exists_toCircle_eq x h
      exact ⟨_, hlim c⟩
  have hmem : ∀ q : unitInterval × Circle, ((q.1 : ℝ) : ℂ) * q.2 ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg q.1.2.1]
    exact q.1.2.2
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, K z ≠ 0 := fun z hz h0 => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · have hb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h
      have hKz : K z = g z := extendFrom_eq (subset_closure hb) (hc z hb)
      rw [hKz] at h0
      have := hgt z hb
      rw [h0, norm_zero] at this
      linarith
    · obtain ⟨c, rfl⟩ := exists_toCircle_eq z h
      rw [hKout] at h0
      exact Circle.coe_ne_zero _ h0
  let H := direction (fun q : unitInterval × Circle => K (((q.1 : ℝ) : ℂ) * q.2))
    (hKc.comp_continuous (by fun_prop) hmem) fun q => hne _ (hmem q)
  let f : C(Circle, Circle) := H.comp ⟨fun u => (1, u), by fun_prop⟩
  have hf : ∀ t : ℝ, f (Circle.exp t) = (θ (t : Real.Angle)).toCircle := fun t => Circle.ext (by
    show K _ / (‖K _‖ : ℂ) = _
    simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul, ContinuousMap.coe_mk]
    rw [← Real.Angle.toCircle_coe, hKout]
    simp [Circle.norm_coe])
  have hnull : (ContinuousMap.const Circle (H (0, 1))).Homotopic f :=
    ⟨⟨H, fun u => Circle.ext (by simp [H, coe_direction]), fun u => rfl⟩⟩
  have hd : Circle.degree f = 0 := by
    rw [← Circle.degree_eq_of_homotopic hnull, Circle.degree_const]
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  have hθF : ∀ t : ℝ, θ (t : Real.Angle) = (F t : Real.Angle) := fun t => by
    refine toCircle_coe_injective (congrArg Subtype.val ?_)
    rw [← hf, ← hF, Real.Angle.toCircle_coe]
  have hper : F (Real.pi + Real.pi) = F 0 := by
    have := Circle.lift_add_int_mul F.continuous hF 0 1
    rw [hd] at this
    simpa [two_mul] using this
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc
    (f := fun t => F (t + Real.pi) - F t) (a := 0) (b := Real.pi) (by fun_prop)
    (show (0 : ℝ) ∈ Set.uIcc (F (0 + Real.pi) - F 0) (F (Real.pi + Real.pi) - F Real.pi) by
      rw [hper, zero_add, ← neg_sub (F Real.pi) (F 0)]
      rcases le_total 0 (F Real.pi - F 0) with h | h
      · exact Set.mem_uIcc.2 (Or.inr ⟨neg_nonpos.2 h, h⟩)
      · exact Set.mem_uIcc.2 (Or.inl ⟨h, neg_nonneg.2 h⟩))
  have h : ((t + Real.pi : ℝ) : Real.Angle) = (t : Real.Angle) :=
    hθ (by rw [hθF, hθF, sub_eq_zero.1 ht])
  exact Real.Angle.pi_ne_zero (by simpa using h)

/-- The rotation of the disc by the angle `φ`. -/
def rotate (φ : Real.Angle) : disc ≃ₜ disc :=
  ((Homeomorph.mulLeft₀ (φ.toCircle : ℂ) (Circle.coe_ne_zero _)).subtype fun z => by
    show z ∈ ball (0 : ℂ) 1 ↔ (φ.toCircle : ℂ) * z ∈ ball (0 : ℂ) 1
    simp [Circle.norm_coe])

/-- The rotation carries the cusp at `c` to the cusp at `φ + c`. -/
theorem map_rotate_cusp (φ c : Real.Angle) : map (rotate φ) (cusp c) = cusp (φ + c) := by
  set μ := Homeomorph.mulLeft₀ (φ.toCircle : ℂ) (Circle.coe_ne_zero _) with hμ
  have hcomap : comap (rotate φ) (cusp (φ + c)) = cusp c := by
    rw [cusp, comap_comap, show (Subtype.val : disc → ℂ) ∘ (rotate φ) = μ ∘ Subtype.val from rfl,
      ← comap_comap, Homeomorph.comap_nhds_eq, cusp]
    congr 2
    rw [μ.symm_apply_eq]
    simp [μ, Real.Angle.toCircle_add]
  rw [← hcomap, map_comap_of_surjective (rotate φ).surjective]

end FareySet.DiscModel
