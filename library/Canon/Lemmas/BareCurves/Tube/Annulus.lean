import Canon.Lemmas.BareCurves.Ring.Degree
import Canon.Lemmas.BareCurves.Ring.Isomorphic
import Canon.Lemmas.BareCurves.Ring.Surface
import Canon.Lemmas.BareCurves.Tube.BoundaryFunctions
import Canon.Lemmas.BareCurves.Tube.FibreEquation

/-!
# The annulus in the tube

For equal scales the product structure of the tube is multiplication by `i`, and a holomorphic curve
lies on the axis. We show that it is a covering of the annulus `1 ≤ |w| ≤ 2`, that the number of
sheets is its area divided by the area of the annulus, and that the curve with one sheet exists, is
unique and is rigid.
-/

open AlgebraicTopology Complex Manifold MeasureTheory Set SkeinCount Topology
open ConifoldTransition.ResolvedConifoldTest (antisymm antisymm_apply)
open FurtherProofs.OoguriVafa
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The integral of `1 / |w|²` over a ring. -/
theorem integral_ring_norm_sq {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∫ w in {w : ℂ | ‖w‖ ∈ Icc r R}, (‖w‖ ^ 2)⁻¹ = 2 * Real.pi * Real.log (R / r) := by
  have h1 : (∫ w in {w : ℂ | ‖w‖ ∈ Icc r R}, (‖w‖ ^ 2)⁻¹) =
      ∫ w : ℂ, (Icc r R).indicator (fun x => (x ^ 2)⁻¹) ‖w‖ :=
    (integral_indicator (isClosed_Icc.preimage continuous_norm).measurableSet).symm
  rw [h1, integral_fun_norm_addHaar volume]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) •
      (Icc r R).indicator (fun x => (x ^ 2)⁻¹) y = ∫ y in r..R, y⁻¹ := by
    rw [intervalIntegral.integral_of_le hrR, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ Icc r R
    · have h0 := hr.trans_le hy.1
      simp [hy, h0, Complex.finrank_real_complex]
      field_simp
    · simp [hy]
  rw [h2, integral_inv_of_pos hr (hr.trans_le hrR), Complex.finrank_real_complex, Measure.real,
    Complex.volume_ball]
  simp
  ring

/-- The form `dp ∧ dθ` for `w = exp (p + i θ)` of length at least one, as a form on the plane. -/
theorem exists_angularArea : ∃ τ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ τ ∧
    ∀ w : ℂ, 1 ≤ ‖w‖ → ∀ a b, τ w ![a, b] = (conj a * b).im / ‖w‖ ^ 2 := by
  let ψ (w : ℂ) : ℝ := Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) * (‖w‖ ^ 2)⁻¹
  have hn : ContDiff ℝ ∞ fun w : ℂ => ‖w‖ ^ 2 := contDiff_norm_sq ℝ
  have hψ : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · have h1 : ∀ᶠ w : ℂ in 𝓝 0, 2 * ‖w‖ ^ 2 - 1 < 0 :=
        ((continuous_const.mul hn.continuous).sub continuous_const).continuousAt.eventually_lt_const
          (by norm_num)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <| by
        filter_upwards [h1] with w hw
        show Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) * (‖w‖ ^ 2)⁻¹ = 0
        rw [Real.smoothTransition.zero_of_nonpos hw.le, zero_mul]
    · exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul hn).sub contDiff_const)).contDiffAt.mul
          (hn.contDiffAt.inv (by simpa using hw))
  let β : ℂ [⋀^Fin 2]→L[ℝ] ℝ := antisymm ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp reCLM imCLM)
  refine ⟨fun w => ψ w • β, hψ.smul contDiff_const, fun w hw a b => ?_⟩
  have h1 : Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith)
  have h2 : β ![a, b] = (conj a * b).im := by
    rw [show β = _ from rfl, antisymm_apply]
    simp [mul_im]
    ring
  show Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) * (‖w‖ ^ 2)⁻¹ * β ![a, b] = _
  rw [h2, h1, one_mul, div_eq_inv_mul]

variable {c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} {u v : BareMap (range tubeBrane)}

/-- The first coordinate of a holomorphic curve in the tube is a holomorphic function. -/
theorem isHolomorphicFunction_tube (hu : u.IsHolomorphic fun _ => productStructure 1 1) :
    IsHolomorphicFunction fun p => (u.toFun p).1 0 := by
  refine ⟨(contDiff_apply ℝ ℂ 0).contMDiff.comp (contMDiff_subtype_val.comp hu.1), fun p => ?_⟩
  simpa [radialPower] using partialDeriv_radialPower (hu.1.mdifferentiableAt (by simp)) (hu.2 p)
    one_ne_zero (tube_apply_zero_ne_zero (u.toFun p))

/-- **The sheets of a curve in the tube**: a holomorphic curve covers the annulus with a number `d`
of sheets, which is its winding number. -/
theorem exists_sheets_tube (hσ : IsProductForm c c' σ)
    (hu : u.IsHolomorphic fun _ => productStructure 1 1) :
    ∃ d : ℕ, area u σ = d * (2 * Real.pi * Real.log 2 * c) ∧ (d = 0 → IsEmpty u.carrier) ∧
      (Function.Injective u.toFun → d ≤ 1) ∧
      (d = 1 → Function.Injective (fun p => (u.toFun p).1 0) ∧
        range (fun p => (u.toFun p).1 0) = {w | ‖w‖ ∈ Icc 1 2} ∧
        ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => (u.toFun p).1 0) p)) := by
  have h0 (p) := eq_zero_of_isHolomorphic one_pos hu p
  have hf := isHolomorphicFunction_tube hu
  have hi {p q} (h : (u.toFun p).1 0 = (u.toFun q).1 0) : u.toFun p = u.toFun q := by
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · exact h
    · exact (h0 p).1.trans (h0 q).1.symm
    · exact (h0 p).2.1.trans (h0 q).2.1.symm
  obtain ⟨d, h1, h2, h3, h4⟩ := exists_degree hf zero_le_one one_lt_two (fun p hp => by
    rcases mem_range_tubeBrane.1 (u.mapsTo_boundary hp) with h | h
    · exact .inr ⟨one_pos, h.1⟩
    · exact .inl h.1) (fun p _ => tube_apply_zero_ne_zero _) fun p => (u.isBare p).imp fun q hq =>
        ⟨hq.1, fun h => hq.2 (hi h)⟩
  refine ⟨d, ?_, h2, fun h => h3 fun p q hpq => h (hi hpq), h4⟩
  obtain ⟨τ, hτ, hτ'⟩ := exists_angularArea
  have hcτ : ContDiff ℝ ∞ fun w => c • τ w := hτ.const_smul c
  have h5 := h1 _ hcτ
  have h6 : ∫ w in {w : ℂ | ‖w‖ ∈ Icc 1 2}, (c • τ w) ![1, I] = 2 * Real.pi * Real.log 2 * c := by
    refine (setIntegral_congr_fun (g := fun w => c * (‖w‖ ^ 2)⁻¹)
      (isClosed_Icc.preimage continuous_norm).measurableSet fun w hw => ?_).trans ?_
    · show c * τ w ![1, I] = _
      rw [hτ' w hw.1]
      simp [div_eq_mul_inv]
    · refine (integral_const_mul _ _).trans ((congrArg (c * ·)
        (integral_ring_norm_sq one_pos one_le_two)).trans ?_)
      rw [div_one, mul_comm]
  rw [← h6, ← h5]
  refine integral_congr_density ?_ ?_ fun p => ?_
  · exact ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero
      σ).1.pullback hu.1).continuousInCharts
  · exact (((isSmoothForm_self_iff _).2 hcτ).pullback hf.1).continuousInCharts
  · have h7 (i : Fin 3) (j : Fin 2) : partialDeriv (fun p => (u.toFun p).1 i) j p =
        (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p
          (EuclideanSpace.single j (1 : ℝ))) i := by
      rw [partialDeriv_comp_val (A := fun z => z i) (differentiableAt_apply i _)
        (hu.1.mdifferentiableAt (by simp)), (hasFDerivAt_apply (𝕜 := ℝ) i (u.toFun p).1).fderiv]
      rfl
    have h8 (i : Fin 3) (hi : ∀ p, (u.toFun p).1 i = 0) (j : Fin 2) :
        (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p
          (EuclideanSpace.single j (1 : ℝ))) i = 0 := by
      rw [← h7, funext hi]
      exact DFunLike.congr_fun mfderiv_const _
    let v (j : Fin 2) : Fin 3 → ℂ :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p (EuclideanSpace.single j (1 : ℝ))
    have h9 : density (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun σ.toFun) p =
        σ.toFun (u.toFun p) ![v 1, v 0] :=
      congrArg (σ.toFun (u.toFun p)) (funext fun i => by fin_cases i <;> rfl)
    have h10 : density (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => (u.toFun p).1 0)
        fun w => c • τ w) p = c * τ ((u.toFun p).1 0) ![v 1 0, v 0 0] :=
      congrArg (fun a => c * τ ((u.toFun p).1 0) a) (funext fun i => by
        fin_cases i
        · exact h7 0 1
        · exact h7 0 0)
    have h11 (i : Fin 3) (hi : ∀ p, (u.toFun p).1 i = 0) : v 0 i = 0 := h8 i hi 0
    rw [h9, h10, hσ.2.2, hτ' _ (h0 p).2.2.1, h11 1 fun p => (h0 p).1, h11 2 fun p => (h0 p).2.1]
    simp

/-- For equal scales the product structure is multiplication by `i`. -/
theorem productStructure_one_apply (z : tube) (v : Fin 3 → ℂ) :
    (productStructure 1 1 z v : Fin 3 → ℂ) = I • v := by
  have h1 (w : ℂ) : stretch 1 w = I * w := by apply Complex.ext <;> simp [stretch_apply]
  rw [productStructure_apply]
  funext j
  fin_cases j
  · simp only [h1, Pi.smul_apply, smul_eq_mul]
    exact (mul_left_comm _ _ _).trans (congrArg (I * ·)
      (mul_inv_cancel_left₀ (tube_apply_zero_ne_zero z) _))
  · simp [h1]
  · simp [h1]

/-- **The annulus** between the two solid tori is a holomorphic curve. -/
theorem exists_annulus : ∃ u : BareMap (range tubeBrane),
    u.IsHolomorphic (fun _ => productStructure 1 1) ∧ IsClean (Fin 3 → ℂ) u ∧
      eulerCharacteristic u.carrier = 0 ∧ Nonempty u.carrier := by
  obtain ⟨S, _, _, _, f, _, hf, hf1, hf2, hf3, hf4, hf5⟩ :=
    exists_ringSurface zero_le_one one_lt_two
  have hf2' (p) : ‖f p‖ ∈ Icc 1 2 := hf2.le ⟨p, rfl⟩
  let g (p : S) : Fin 3 → ℂ := ![f p, 0, 0]
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ g :=
    contMDiff_pi_space.2 fun j => by
      fin_cases j
      · exact hf.1
      · exact contMDiff_const
      · exact contMDiff_const
  let v (p : S) : tube := ⟨g p, ⟨(by norm_num : (1 / 2 : ℝ) < 1).trans_le (hf2' p).1,
    (hf2' p).2.trans_lt (by norm_num)⟩,
    by simp [g], by simp [g]⟩
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ v := (ContMDiff.subtypeVal_comp_iff tube v).1 hg
  have hd (p : S) (a : EuclideanSpace ℝ (Fin 2)) :
      curveDeriv (E := Fin 3 → ℂ) v p a = ![curveDeriv (E := ℂ) f p a, 0, 0] := by
    have h1 (j : Fin 3) : curveDeriv (E := Fin 3 → ℂ) v p a j =
        curveDeriv (E := ℂ) (fun p => (v p).1 j) p a := by
      rw [curveDeriv, curveDeriv,
        (hasMFDerivAt_comp_val (A := fun z : Fin 3 → ℂ => z j) (differentiableAt_apply j _)
        (hv.mdifferentiableAt (by simp))).mfderiv, (hasFDerivAt_apply (𝕜 := ℝ) j (v p).1).fderiv]
      rfl
    funext j
    rw [h1]
    fin_cases j
    · rfl
    · exact DFunLike.congr_fun mfderiv_const _
    · exact DFunLike.congr_fun mfderiv_const _
  have hvi : Function.Injective v := fun p q h => hf1 (congrFun (congrArg Subtype.val h) 0)
  have hb (p) : v p ∈ range tubeBrane ↔ p ∈ (𝓡∂ 2).boundary S := by
    rw [mem_range_tubeBrane, hf4]
    simp [v, g, or_comm]
  refine ⟨⟨S, v, hv.continuous, fun p hp => (hb p).2 hp, fun p => ?_⟩, ⟨hv, fun p => ?_⟩,
    ⟨hv, hvi, fun p a b h => hf3 p ?_, fun p hp h => ?_⟩, hf5.trans (if_neg one_ne_zero), ?_⟩
  · have h1 : partialDeriv f 1 p ≠ 0 := fun h => by
      have h2 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 := hf3 p (h.trans (map_zero _).symm)
      simp at h2
    obtain ⟨q, hq, hqp⟩ := exists_ne_of_partialDeriv_ne_zero h1
    exact ⟨q, hq, fun h => hqp (congrArg f (hvi h))⟩
  · refine (hd p _).trans (Eq.trans ?_ (productStructure_one_apply _ _).symm)
    refine Eq.trans ?_ (congrArg (I • ·) (hd p (EuclideanSpace.single 1 1)).symm)
    have h1 := hf.2 p
    funext j
    fin_cases j
    · exact h1
    · simp
    · simp
  · have h1 := (hd p a).symm.trans (Eq.trans h (hd p b))
    exact congrFun h1 0
  · exact ((𝓡∂ 2).disjoint_interior_boundary.ne_of_mem hp ((hb p).1 h)) rfl
  · obtain ⟨p, -⟩ : (1 : ℂ) ∈ range f := hf2 ▸ (by simp)
    exact ⟨p⟩

/-- The curves that wind once around the tube are isomorphic. -/
theorem isIsomorphic_of_area_eq (hσ : IsProductForm c c' σ)
    (hu : u.IsHolomorphic fun _ => productStructure 1 1)
    (hv : v.IsHolomorphic fun _ => productStructure 1 1)
    (hu' : area u σ = 2 * Real.pi * Real.log 2 * c)
    (hv' : area v σ = 2 * Real.pi * Real.log 2 * c) : u.IsIsomorphic v := by
  have hd {d : ℕ} (h : 2 * Real.pi * Real.log 2 * c = d * (2 * Real.pi * Real.log 2 * c)) :
      d = 1 := by
    have h1 : 2 * Real.pi * Real.log 2 * c ≠ 0 := by
      have := hσ.1
      have := Real.log_pos one_lt_two
      positivity
    exact_mod_cast (right_eq_mul₀ h1).1 h
  obtain ⟨d, h1, -, -, h2⟩ := exists_sheets_tube hσ hu
  obtain ⟨d', h3, -, -, h4⟩ := exists_sheets_tube hσ hv
  obtain ⟨h5, h6, h7⟩ := h2 (hd (hu'.symm.trans h1))
  obtain ⟨h8, h9, h10⟩ := h4 (hd (hv'.symm.trans h3))
  obtain ⟨e, he, h⟩ := exists_biholomorphism (isHolomorphicFunction_tube hu)
    (isHolomorphicFunction_tube hv) h5 h8 h7 h10 (h6.trans h9.symm)
  refine ⟨e, he, funext fun p => Subtype.ext (funext fun j => ?_)⟩
  have h11 := eq_zero_of_isHolomorphic one_pos hu p
  have h12 := eq_zero_of_isHolomorphic one_pos hv (e p)
  fin_cases j
  · exact congrFun h p
  · exact h12.1.trans h11.1.symm
  · exact h12.2.1.trans h11.2.1.symm

/-- The tangent spaces of the two solid tori. -/
theorem apply_threefoldDeriv_tubeBrane {m : thickening tubeRegion} {A : ℂ →L[ℝ] ℝ} {j : Fin 3}
    (h : ∀ᶠ m' in 𝓝 m, A ((tubeBrane m').1 j) = 0) (v : EuclideanSpace ℝ (Fin 3)) :
    A (threefoldDeriv (E := Fin 3 → ℂ) tubeBrane m v j) = 0 := by
  have h1 : HasFDerivAt (fun z : Fin 3 → ℂ => A (z j)) (A.comp (.proj j)) (tubeBrane m).1 :=
    A.hasFDerivAt.comp _ (hasFDerivAt_apply j _)
  have h2 := (hasMFDerivAt_comp_val h1.differentiableAt
    (contMDiff_tubeBrane.mdifferentiableAt (by simp))).mfderiv
  rw [Filter.EventuallyEq.mfderiv_eq h, mfderiv_const, h1.fderiv] at h2
  exact (DFunLike.congr_fun h2 v).symm

/-- **The curves in the tube are rigid.** -/
theorem isRigid_tube (hu : u.IsHolomorphic fun _ => productStructure 1 1)
    (hu' : IsClean (Fin 3 → ℂ) u) : IsRigid (productStructure 1 1) tubeBrane u.toFun := by
  intro w hw hb hD
  obtain ⟨-, hws⟩ := isSmoothAlong_opens_iff.1 hw
  have hu0 (q) := eq_zero_of_isHolomorphic one_pos hu q
  have hud (q) (a : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
      curveDeriv (E := Fin 3 → ℂ) u.toFun q a j =
        curveDeriv (E := ℂ) (fun q => (u.toFun q).1 j) q a := by
    rw [curveDeriv, curveDeriv,
      (hasMFDerivAt_comp_val (A := fun z : Fin 3 → ℂ => z j) (differentiableAt_apply j _)
        (hu.1.mdifferentiableAt (by simp))).mfderiv,
      (hasFDerivAt_apply (𝕜 := ℝ) j (u.toFun q).1).fderiv]
    rfl
  have hud' (q) (a : EuclideanSpace ℝ (Fin 2)) {j : Fin 3} (hj : j ≠ 0) :
      curveDeriv (E := Fin 3 → ℂ) u.toFun q a j = 0 := by
    have h1 : (fun q => (u.toFun q).1 j) = fun _ => 0 := funext fun q => by
      fin_cases j
      · exact absurd rfl hj
      · exact (hu0 q).1
      · exact (hu0 q).2.1
    rw [hud, h1]
    exact DFunLike.congr_fun mfderiv_const _
  let F : (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ := fun _ =>
    (I • ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).restrictScalars ℝ
  have hF (z : tube) : structureAt (productStructure 1 1) z = F z :=
    ContinuousLinearMap.ext fun v => productStructure_one_apply z v
  -- the normal components are holomorphic functions
  have hwd (q) (k : Fin 2) (j : Fin 3) : partialDeriv (fun q => w q j) k q =
      curveDeriv (E := Fin 3 → ℂ) w q (EuclideanSpace.single k 1) j := by
    rw [partialDeriv_comp_fderiv (A := fun z : Fin 3 → ℂ => z j) (differentiableAt_apply j _)
      (hws.mdifferentiableAt (by simp)), (hasFDerivAt_apply (𝕜 := ℝ) j _).fderiv]
    rfl
  have hwj {j : Fin 3} (hj : j ≠ 0) : IsHolomorphicFunction fun q => w q j := by
    refine ⟨(contDiff_apply ℝ ℂ j).contMDiff.comp hws, fun q => ?_⟩
    obtain ⟨a, ha⟩ := hD q (EuclideanSpace.single 1 1)
    have h1 := congrFun ha j
    rw [hud' q a hj, linearisedEquation_opens hF, turn_single_one] at h1
    have h2 : fderiv ℝ F (u.toFun q).1 (w q) = 0 := by
      rw [fderiv_fun_const]
      rfl
    rw [h2] at h1
    rw [hwd, hwd]
    have h3 : (0 : ℂ) = curveDeriv (E := Fin 3 → ℂ) w q (EuclideanSpace.single 1 1) j +
        I * curveDeriv (E := Fin 3 → ℂ) w q (EuclideanSpace.single 0 1) j + 0 := h1
    linear_combination I * h3 + curveDeriv (E := Fin 3 → ℂ) w q (EuclideanSpace.single 0 1) j * I_sq
  -- at the boundary they are real or imaginary
  have hc : Continuous fun m => ‖(tubeBrane m).1 0‖ :=
    ((continuous_apply 0).comp (continuous_subtype_val.comp contMDiff_tubeBrane.continuous)).norm
  have hb' {q} (hq : q ∈ (𝓡∂ 2).boundary u.carrier) {j : Fin 3} (hj : j ≠ 0) :
      (‖(u.toFun q).1 0‖ = 1 → (w q j).im = 0) ∧ (‖(u.toFun q).1 0‖ = 2 → (w q j).re = 0) := by
    obtain ⟨m, hm, v, hv⟩ := hb q hq
    rw [hv, ← hm]
    constructor
    · refine fun h => apply_threefoldDeriv_tubeBrane (A := imCLM) ?_ v
      filter_upwards [hc.continuousAt.eventually_lt_const (h.trans_lt one_lt_two)] with m' hm'
      have h1 := (mem_range_tubeBrane.1 (mem_range_self m')).resolve_right fun h => hm'.ne h.1
      fin_cases j
      · exact absurd rfl hj
      · exact h1.2.1
      · exact h1.2.2
    · refine fun h => apply_threefoldDeriv_tubeBrane (A := reCLM) ?_ v
      filter_upwards [hc.continuousAt.eventually_const_lt (one_lt_two.trans_eq h.symm)] with m' hm'
      have h1 := (mem_range_tubeBrane.1 (mem_range_self m')).resolve_left fun h => hm'.ne' h.1
      fin_cases j
      · exact absurd rfl hj
      · exact h1.2.1
      · exact h1.2.2
  have hbd {q} (hq : u.toFun q ∈ range tubeBrane) : q ∈ (𝓡∂ 2).boundary u.carrier := by
    rw [← ModelWithCorners.compl_interior]
    exact fun h => hu'.2.2.2 q h hq
  have hw0 {j : Fin 3} (hj : j ≠ 0) (q) : w q j = 0 := by
    refine (hwj hj).eq_zero_of_re_im (fun q hq => ?_) (fun q => ⟨?_, ?_⟩) q
    · exact (mem_range_tubeBrane.1 (u.mapsTo_boundary hq)).imp (fun h => (hb' hq hj).1 h.1)
        fun h => (hb' hq hj).2 h.1
    · obtain ⟨r, hr, h1⟩ := exists_norm_apply_zero_eq one_pos hu q (r := 1) ⟨le_rfl, one_le_two⟩
      exact ⟨r, hr, (hb' (hbd (mem_range_tubeBrane.2 (.inl ⟨h1, by simp [hu0], by simp [hu0]⟩)))
        hj).1 h1⟩
    · obtain ⟨r, hr, h1⟩ := exists_norm_apply_zero_eq one_pos hu q (r := 2) ⟨one_le_two, le_rfl⟩
      exact ⟨r, hr, (hb' (hbd (mem_range_tubeBrane.2 (.inr ⟨h1, by simp [hu0], by simp [hu0]⟩)))
        hj).2 h1⟩
  -- so the field is tangent to the curve
  intro p
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ :=
    (curveDeriv (E := ℂ) (fun q => (u.toFun q).1 0) p).toLinearMap
  have hL : Function.Injective L := fun a b hab => hu'.2.2.1 p <| by
    refine funext (f := curveDeriv (E := Fin 3 → ℂ) u.toFun p a)
      (g := curveDeriv (E := Fin 3 → ℂ) u.toFun p b) fun j => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hud, hud]
      exact hab
    · rw [hud' p a hj, hud' p b hj]
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [Complex.finrank_real_complex])).1 hL (w p 0)
  refine ⟨a, funext fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · exact (hud p a 0).trans ha
  · rw [hud' p a hj, hw0 hj]

end BareCurves
