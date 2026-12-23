/-
Knots cut out by a complex function, and coordinates along them.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.DefiningFunction
import Canon.Lemmas.Topology.BranchedCover.BranchingCylinder

/-!
# Knots cut out by a complex function

* `Knot.CutOut K`: the data of `Knot.Link.exists_definingFunction`, which exist for every knot
  (`Knot.CutOut.nonempty`).
* `Knot.CutOut.baseChart`: smooth coordinates `(4 g, t - t₀)` with values in the branching
  cylinder around the point of parameter `t₀` of the knot, in which the knot is the axis.
* `Knot.CutOut.exists_fderiv_eq`: along the knot the differential of `g` is onto on the vectors
  tangent to the sphere.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Knot

/-- A smooth function on `ℝ⁴` that cuts out the knot `K` on the sphere, in standard form
`w e^{ikt}` in an oriented tube, with phase of winding number one along the meridians. -/
structure CutOut (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) where
  /-- The function. -/
  g : EuclideanSpace ℝ (Fin 4) → ℂ
  /-- The tube. -/
  T : Tube K
  /-- The twist of the function along the tube. -/
  k : ℤ
  /-- The phase. -/
  u : C(↥K.complement, Circle)
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- On the sphere it vanishes exactly on the knot. -/
  zero_iff : ∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), g x = 0 ↔ x ∈ K.carrier
  /-- The tube preserves orientation. -/
  preserves : T.PreservesOrientation (Manifold.sphereOrientation 3)
  /-- The standard form near the core. -/
  near_core : ∀ t w, ‖w‖ < 1 / 2 →
    g (T 0 (t, w) : EuclideanSpace ℝ (Fin 4)) = w * Complex.exp (k * t * Complex.I)
  /-- The phase is the direction of the function. -/
  phase : ∀ x : K.complement, (u x : ℂ) = g (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      / ‖g (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))‖
  /-- The phase winds once along the meridians. -/
  winding : ∀ (x : K.complement) (γ : FundamentalGroup K.complement x), K.IsMeridian 0 γ →
    Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x γ) = Multiplicative.ofAdd 1

namespace CutOut

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every knot is cut out by a function. -/
theorem nonempty (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Nonempty (CutOut K) :=
  let ⟨g, T, k, u, h1, h2, h3, h4, h5, h6⟩ := K.exists_definingFunction
  ⟨⟨g, T, k, u, h1, h2, h3, h4, h5, h6⟩⟩

variable (C : CutOut K)

/-- The points of the tube on the knot are those of the core. -/
theorem apply_mem_carrier_iff (t : ℝ) (w : ℂ) : C.T 0 (t, w) ∈ K.carrier ↔ w = 0 := by
  constructor
  · intro h
    by_contra hw
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact (K.mem_complement _).1 (C.T.mem_complement 0 t hw) i s hs
  · rintro rfl
    exact mem_iUnion.2 ⟨0, t, (C.T.core 0 t).symm⟩

/-- Every point of the knot lies on the core of the tube. -/
theorem exists_eq_core {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hx : x ∈ K.carrier) : ∃ t,
    C.T 0 (t, 0) = x := by
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact ⟨s, (C.T.core 0 s).trans hs⟩

/-- Along the knot the differential of `g` is onto on the vectors tangent to the sphere. -/
theorem exists_fderiv_eq {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hx : x ∈ K.carrier) (z :
    ℂ) :
    ∃ v : EuclideanSpace ℝ (Fin 4),
      inner ℝ (x : EuclideanSpace ℝ (Fin 4)) v = 0 ∧ fderiv ℝ C.g x v = z := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨t, rfl⟩ := C.exists_eq_core hx
  set γ : ℂ → EuclideanSpace ℝ (Fin 4) := fun w => (C.T 0 (t, w) : EuclideanSpace ℝ (Fin 4))
  have hγ : ContDiff ℝ ∞ γ :=
    (contMDiff_coe_sphere.comp ((C.T.contMDiff_self 0).comp
      (contDiff_const.prodMk contDiff_id).contMDiff)).contDiff
  have hγd : HasFDerivAt γ (fderiv ℝ γ 0) 0 :=
    ((hγ.differentiable (by simp)) 0).hasFDerivAt
  set e : ℂ := Complex.exp (C.k * t * Complex.I)
  refine ⟨fderiv ℝ γ 0 (z / e), ?_, ?_⟩
  · have h1 := hγd.norm_sq
    have h2 : (fun w => ‖γ w‖ ^ 2) = fun _ => (1 : ℝ) := funext fun w => by
      rw [show ‖γ w‖ = 1 from mem_sphere_zero_iff_norm.1 (C.T 0 (t, w)).2, one_pow]
    rw [h2] at h1
    have h3 := congrArg (fun L : ℂ →L[ℝ] ℝ => L (z / e))
      (h1.unique (hasFDerivAt_const (1 : ℝ) (0 : ℂ)))
    simpa [γ] using h3
  · have h1 : (fun w => C.g (γ w)) =ᶠ[𝓝 0] fun w => w * e := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
      exact C.near_core t w (mem_ball_zero_iff.1 hw)
    have h2 : HasFDerivAt (fun w : ℂ => w * e)
        ((ContinuousLinearMap.mul ℝ ℂ).flip e) 0 :=
      ((ContinuousLinearMap.mul ℝ ℂ).flip e).hasFDerivAt
    have h3 := ((((C.contDiff.differentiable (by simp)) (γ 0)).hasFDerivAt).comp 0 hγd).unique
      (h2.congr_of_eventuallyEq h1)
    have h4 := congrArg (fun L : ℂ →L[ℝ] ℂ => L (z / e)) h3
    have he : e * (z / e) = z := mul_div_cancel₀ z (Complex.exp_ne_zero _)
    simp [γ] at h4
    exact h4.trans he

/-- The parameters of the chart around the parameter `t₀` of the knot. -/
def box (t₀ : ℝ) : Set (ℝ × ℂ) := Ioo (t₀ - 1) (t₀ + 1) ×ˢ ball (0 : ℂ) (1 / 4)

/-- The parameters of a chart are mapped injectively by the tube. -/
theorem injOn_box (t₀ : ℝ) : InjOn (C.T 0) (box t₀) := by
  rintro ⟨s, w⟩ ⟨hs, -⟩ ⟨t, w'⟩ ⟨ht, -⟩ h
  obtain ⟨-, hw, m, hm⟩ := C.T.injective h
  have hlt : |s - t| < 2 := abs_sub_lt_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    nlinarith [Real.pi_gt_three]
  rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hm
  exact Prod.ext hm hw

open Classical in
/-- Coordinates `(4 g, t - t₀)` around the point of parameter `t₀` of the knot, with values in the
branching cylinder. -/
def baseChart (t₀ : ℝ) :
    PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ) ∞ where
  toFun y := (4 * C.g y, (Function.invFunOn (C.T 0) (box t₀) y).1 - t₀)
  invFun q := C.T 0 (t₀ + q.2, q.1 / 4 * Complex.exp (-(C.k * (t₀ + q.2 : ℝ) * Complex.I)))
  source := C.T 0 '' box t₀
  target := branchingCylinder
  map_source' := by
    rintro _ ⟨⟨t, w⟩, hq, rfl⟩
    rw [(C.injOn_box t₀).leftInvOn_invFunOn hq, C.near_core t w (by
      linarith [mem_ball_zero_iff.1 hq.2]), mem_branchingCylinder]
    refine ⟨?_, abs_sub_lt_iff.2 ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩⟩
    simp only [norm_mul, Complex.norm_exp, Complex.norm_ofNat]
    simp
    linarith [mem_ball_zero_iff.1 hq.2]
  map_target' q hq := by
    rw [mem_branchingCylinder, abs_lt] at hq
    refine mem_image_of_mem _ ⟨⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, ?_⟩
    rw [mem_ball_zero_iff]
    simp [Complex.norm_exp]
    linarith [hq.1]
  left_inv' := by
    rintro _ ⟨⟨t, w⟩, hq, rfl⟩
    rw [(C.injOn_box t₀).leftInvOn_invFunOn hq, C.near_core t w (by
      linarith [mem_ball_zero_iff.1 hq.2])]
    congr 1
    refine Prod.ext (by simp) ?_
    simp only [add_sub_cancel, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  right_inv' q hq := by
    rw [mem_branchingCylinder, abs_lt] at hq
    have hn : ‖q.1 / 4 * Complex.exp (-(C.k * (t₀ + q.2 : ℝ) * Complex.I))‖ < 1 / 4 := by
      simp [Complex.norm_exp]
      linarith [hq.1]
    rw [(C.injOn_box t₀).leftInvOn_invFunOn
      ⟨⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, mem_ball_zero_iff.2 hn⟩,
      C.near_core _ _ (by linarith)]
    refine Prod.ext ?_ (by simp)
    simp only [mul_assoc, ← Complex.exp_add]
    rw [neg_add_cancel, Complex.exp_zero]
    ring
  open_source := C.T.isOpenMap 0 _ (isOpen_Ioo.prod isOpen_ball)
  open_target := isOpen_branchingCylinder
  contMDiffOn_toFun := by
    rintro _ ⟨q, hq, rfl⟩
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (Function.invFunOn (C.T 0) (box t₀))
        (C.T 0 q) :=
      Manifold.contMDiffAt_of_comp_eventuallyEq (f' := id) (by simp) ((C.T.contMDiff_self 0) q)
        (C.T.mfderiv_self_bijective 0 q) contMDiffAt_id (by
          filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds hq] with z hz
          exact (C.injOn_box t₀).leftInvOn_invFunOn hz)
    have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
        4 * C.g y) (C.T 0 q) :=
      (contDiff_const.mul C.contDiff).contMDiff.contMDiffAt.comp _
        contMDiff_coe_sphere.contMDiffAt
    exact (h2.prodMk_space (((contDiff_fst.sub contDiff_const).contMDiff.contMDiffAt).comp _
      h1)).contMDiffWithinAt
  contMDiffOn_invFun := by
    refine ((C.T.contMDiff_self 0).comp (ContDiff.contMDiff ?_)).contMDiffOn
    have hs : ContDiff ℝ ∞ fun q : ℂ × ℝ => t₀ + q.2 := contDiff_const.add contDiff_snd
    exact hs.prodMk ((contDiff_fst.div_const 4).mul
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hs)).mul contDiff_const).neg.cexp)

/-- The knot is the axis of the chart. -/
theorem mem_carrier_iff_baseChart {t₀ : ℝ} {y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    y ∈ K.carrier ↔ (C.baseChart t₀ y).1 = 0 := by
  show _ ↔ 4 * C.g y = 0
  rw [← C.zero_iff]
  simp

/-- The first coordinate of the chart is `4 g`. -/
theorem baseChart_fst (t₀ : ℝ) (y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (C.baseChart t₀ y).1 = 4 * C.g y := rfl

/-- The point of parameter `t₀` is the origin of the chart. -/
theorem core_mem_baseChart_source (t₀ : ℝ) :
    C.T 0 (t₀, 0) ∈ (C.baseChart t₀).source ∧ C.baseChart t₀ (C.T 0 (t₀, 0)) = (0, 0) := by
  have hq : ((t₀, 0) : ℝ × ℂ) ∈ box t₀ :=
    ⟨⟨by linarith, by linarith⟩, mem_ball_self (by norm_num)⟩
  refine ⟨mem_image_of_mem _ hq, Prod.ext ?_ ?_⟩
  · rw [C.baseChart_fst, C.near_core t₀ 0 (by simp)]
    simp
  · show (Function.invFunOn (C.T 0) (box t₀) (C.T 0 (t₀, 0))).1 - t₀ = 0
    rw [(C.injOn_box t₀).leftInvOn_invFunOn hq]
    simp

end CutOut

end Knot
