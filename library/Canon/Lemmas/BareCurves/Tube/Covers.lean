/-
The holomorphic curves in the standard tube.
-/
import Canon.Lemmas.BareCurves.HolomorphicComponents
import Canon.Lemmas.BareCurves.Tube.Tori

/-!
# The curves in the standard tube

The functions `z 0 * ‖z 0‖ ^ (l - 1)`, `z 1` and `z 2` are holomorphic for the product structure. So
all holomorphic curves with boundary on the two solid tori lie in the annulus.

## Main definition

* `BareCurves.radialPower l`: the map `z ↦ z * ‖z‖ ^ (l - 1)` of the plane.

## Main results

* `BareCurves.partialDeriv_radialPower`, `BareCurves.partialDeriv_coordinate`: the equation of these
  functions, at one point.
* `BareCurves.eq_zero_of_isHolomorphicFunction`: holomorphic maps with boundary on two tori.
* `BareCurves.eq_zero_of_isHolomorphic`: the curves lie in the annulus.
-/

open Complex Manifold Set SkeinCount TopologicalSpace
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The map `z ↦ z * ‖z‖ ^ (l - 1)` of the plane, which raises the radius to the power `l`. -/
def radialPower (l : ℝ) (z : ℂ) : ℂ :=
  z * ((‖z‖ ^ (l - 1) : ℝ) : ℂ)

theorem radialPower_ne_zero (l : ℝ) {z : ℂ} (hz : z ≠ 0) : radialPower l z ≠ 0 :=
  mul_ne_zero hz (ofReal_ne_zero.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _).ne')

theorem norm_radialPower (l : ℝ) {z : ℂ} (hz : z ≠ 0) : ‖radialPower l z‖ = ‖z‖ ^ l := by
  have h := norm_pos_iff.2 hz
  rw [radialPower, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h.le _),
    Real.rpow_sub_one h.ne']
  field_simp

theorem eq_of_radialPower_eq {l : ℝ} (hl : l ≠ 0) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : radialPower l z = radialPower l w) : z = w := by
  have h1 := congrArg norm h
  rw [norm_radialPower l hz, norm_radialPower l hw,
    Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hl] at h1
  rw [radialPower, radialPower, h1] at h
  exact mul_right_cancel₀ (ofReal_ne_zero.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hw) _).ne') h

theorem radialPower_radialPower_inv {l : ℝ} (hl : l ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    radialPower l (radialPower l⁻¹ z) = z := by
  have h := norm_pos_iff.2 hz
  have h1 : l⁻¹ - 1 + l⁻¹ * (l - 1) = 0 := by field
  rw [radialPower, norm_radialPower _ hz, radialPower, mul_assoc, ← ofReal_mul,
    ← Real.rpow_mul h.le, ← Real.rpow_add h, h1, Real.rpow_zero, ofReal_one, mul_one]

theorem contDiffAt_radialPower (l : ℝ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (radialPower l) z :=
  contDiffAt_id.mul (ofRealCLM.contDiff.contDiffAt.comp z
    ((contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.2 hz)))

/-- The derivative of the radial power in logarithmic coordinates. -/
theorem fderiv_radialPower (l : ℝ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (radialPower l) z (z * v) = radialPower l z * (l * v.re + I * v.im) := by
  have h0 : ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.rpow_const (p := (l - 1) / 2) (.inl h0)
  have h2 (z : ℂ) : ‖z‖ ^ (l - 1) = (‖z‖ ^ 2) ^ ((l - 1) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have h3 := ((hasFDerivAt_id z).mul (ofRealCLM.hasFDerivAt.comp z h1)).fderiv
  have h4 : radialPower l = fun z : ℂ => id z * ofRealCLM ((‖z‖ ^ 2) ^ ((l - 1) / 2)) :=
    funext fun z => by simp [radialPower, h2]
  have h5 : inner ℝ z (z * v) = ‖z‖ ^ 2 * v.re := by
    rw [Complex.inner, mul_right_comm, mul_conj, normSq_eq_norm_sq, re_ofReal_mul]
  rw [h4]
  refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L (z * v)) h3).trans ?_
  have h6 : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  simp only [id, ofRealCLM_apply, Function.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, h5,
    Real.rpow_sub_one h0, innerSL_apply_apply]
  push_cast
  field_simp
  linear_combination (-2 * ‖z‖ ^ 2 * (((‖z‖ ^ 2) ^ ((l - 1) / 2) : ℝ) : ℂ)) * re_add_im v

section Point

variable {U : Opens (Fin 3 → ℂ)} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → U} {p : S} {l : ℝ} {ρ : ℝ → ℝ}

/-- The derivatives of a function of a map to an open part of `ℂ³`. -/
theorem partialDeriv_comp_val {A : (Fin 3 → ℂ) → ℂ} (hA : DifferentiableAt ℝ A (u p))
    (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p) (j : Fin 2) :
    partialDeriv (fun q => A (u q)) j p = fderiv ℝ A (u p) (show Fin 3 → ℂ from
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (EuclideanSpace.single j (1 : ℝ))) :=
  DFunLike.congr_fun (hasMFDerivAt_comp_val hA hu).mfderiv _

variable (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p)
  (h : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (EuclideanSpace.single 0 (1 : ℝ)) =
    productStructure l ρ (u p)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (EuclideanSpace.single 1 (1 : ℝ))))
include hu h

/-- Where a map to an open part of `ℂ³` is holomorphic for a product structure, so is the radial
power of its first coordinate. -/
theorem partialDeriv_radialPower (hl : l ≠ 0) (h0 : (u p).1 0 ≠ 0) :
    partialDeriv (fun q => radialPower l ((u q).1 0)) 0 p =
      I * partialDeriv (fun q => radialPower l ((u q).1 0)) 1 p := by
  have h1 := HasFDerivAt.comp (f := fun z : Fin 3 → ℂ => z 0) (u p).1
    ((contDiffAt_radialPower l h0).differentiableAt (by simp)).hasFDerivAt
    (hasFDerivAt_apply 0 (u p).1)
  have h2 (v : Fin 3 → ℂ) : fderiv ℝ (fun z : Fin 3 → ℂ => radialPower l (z 0)) (u p) v =
      radialPower l ((u p).1 0) *
        (l * (((u p).1 0)⁻¹ * v 0).re + I * (((u p).1 0)⁻¹ * v 0).im) := by
    rw [← fderiv_radialPower l h0, mul_inv_cancel_left₀ h0]
    exact DFunLike.congr_fun h1.fderiv v
  rw [partialDeriv_comp_val (A := fun z => radialPower l (z 0)) h1.differentiableAt hu,
    partialDeriv_comp_val (A := fun z => radialPower l (z 0)) h1.differentiableAt hu, h, h2, h2]
  set v : Fin 3 → ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (EuclideanSpace.single 1 (1 : ℝ))
  have h3 : ((u p).1 0)⁻¹ * (show Fin 3 → ℂ from productStructure l ρ (u p) v) 0 =
      stretch l (((u p).1 0)⁻¹ * v 0) := inv_mul_cancel_left₀ h0 _
  have h4 (w : ℂ) : (stretch l w).re = -(l⁻¹ * w.im) ∧ (stretch l w).im = l * w.re := by
    constructor <;> simp [stretch, mul_comm]
  have h5 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
  rw [h3, (h4 _).1, (h4 _).2]
  generalize ((u p).1 0)⁻¹ * v 0 = w
  push_cast
  linear_combination -(radialPower l ((u p).1 0) * w.im) * (mul_inv_cancel₀ h5 + I_sq)

/-- Where a map to an open part of `ℂ³` is holomorphic for a product structure with `ρ = 1`, so are
its other coordinates. -/
theorem partialDeriv_coordinate (hρ : ρ ‖(u p).1 0‖ = 1) {j : Fin 3} (hj : j ≠ 0) :
    partialDeriv (fun q => (u q).1 j) 0 p = I * partialDeriv (fun q => (u q).1 j) 1 p := by
  have h1 : DifferentiableAt ℝ (fun z : Fin 3 → ℂ => z j) (u p) := differentiableAt_apply j _
  rw [partialDeriv_comp_val (A := fun z => z j) h1 hu,
    partialDeriv_comp_val (A := fun z => z j) h1 hu, h,
    (hasFDerivAt_apply (𝕜 := ℝ) j (u p).1).fderiv]
  set v : Fin 3 → ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (EuclideanSpace.single 1 (1 : ℝ))
  have h2 : (show Fin 3 → ℂ from productStructure l ρ (u p) v) j = stretch (ρ ‖(u p).1 0‖) (v j) :=
    congrArg (fun A : (Fin 3 → ℂ) →L[ℝ] ℂ => A v) (if_neg hj)
  refine h2.trans ?_
  rw [hρ]
  refine Complex.ext ?_ ?_ <;> simp [stretch]

end Point

/-- Holomorphic functions `f 0`, `f 1`, `f 2` on a surface with boundary on the two tori
`‖z 0‖ = 1`, `z 1` and `z 2` real, and `‖z 0‖ = R`, `z 1` and `z 2` imaginary, of which no component
is mapped to a point: the surface lies in the annulus. -/
theorem eq_zero_of_isHolomorphicFunction {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    {f : Fin 3 → S → ℂ} (hf : ∀ k, IsHolomorphicFunction (f k)) (h0 : ∀ p, f 0 p ≠ 0) {R : ℝ}
    (hR : 1 ≤ R) (hb : ∀ p ∈ (𝓡∂ 2).boundary S, (‖f 0 p‖ = 1 ∧ ∀ k ≠ 0, (f k p).im = 0) ∨
      (‖f 0 p‖ = R ∧ ∀ k ≠ 0, (f k p).re = 0))
    (hf' : ∀ p, ∃ q ∈ connectedComponent p, ∃ k, f k q ≠ f k p) (p : S) :
    f 1 p = 0 ∧ f 2 p = 0 ∧ ‖f 0 p‖ ∈ Icc 1 R := by
  have h1 {k : Fin 3} (hk : k ≠ 0) (p) : ∀ q ∈ connectedComponent p, f k q = f k p := fun q hq => by
    have h1 := eq_of_im_eq_zero ((hf k).mul (hf k)) (fun p hp => by
      rcases hb p hp with h | h <;> simp [h.2 k hk]) p
    exact isPreconnected_connectedComponent.constant_of_mapsTo
      (toFinite {f k p, -f k p}).isDiscrete (hf k).1.continuous.continuousOn
      (fun q hq => mul_self_eq_mul_self_iff.1 (h1 q hq)) hq mem_connectedComponent
  have h2 (p) (h : ∀ q ∈ connectedComponent p, f 0 q = f 0 p) : False := by
    obtain ⟨q, hq, k, h2⟩ := hf' p
    rcases eq_or_ne k 0 with rfl | hk
    · exact h2 (h q hq)
    · exact h2 (h1 hk p q hq)
  have h3 {c : ℝ} (hc : 0 < c)
      (h : ∀ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).boundary S → ‖f 0 q‖ = c) : False :=
    h2 p (eq_of_norm_eq_of_mem (hf 0) (fun q _ => h0 q) hc h)
  have h4 {k : Fin 3} (hk : k ≠ 0) : f k p = 0 := by
    refine Complex.ext (by_contra fun h => h3 one_pos fun q hq hqb => ?_)
      (by_contra fun h => h3 (zero_lt_one.trans_le hR) fun q hq hqb => ?_)
    · exact ((hb q hqb).resolve_right fun h4 => h (h1 hk p q hq ▸ h4.2 k hk)).1
    · exact ((hb q hqb).resolve_left fun h4 => h (h1 hk p q hq ▸ h4.2 k hk)).1
  exact ⟨h4 (by decide), h4 (by decide), (norm_mem_Icc_or_eq_of_forall (hf 0).1 h0 one_pos hR
    (fun q _ => (hf 0).2 q) (fun q hq => (hb q hq).elim (fun h => .inr (.inl h.1))
      fun h => .inl h.1) p).resolve_right (h2 p)⟩

/-- The holomorphic curves in an open part of `ℂ³` are covers of the annulus if their boundary lies
on the two Lagrangians. -/
theorem eq_zero_of_isHolomorphic_of_forall {U : Opens (Fin 3 → ℂ)} (hU : ∀ z ∈ U, z 0 ≠ 0)
    {L : Set U} (hL : ∀ z ∈ L, (‖z.1 0‖ = 1 ∧ (z.1 1).im = 0 ∧ (z.1 2).im = 0) ∨
      (‖z.1 0‖ = 2 ∧ (z.1 1).re = 0 ∧ (z.1 2).re = 0)) {l : ℝ} (hl : 0 < l) {u : BareMap L}
    (hu : u.IsHolomorphic fun _ => productStructure l 1) (p : u.carrier) :
    (u.toFun p).1 1 = 0 ∧ (u.toFun p).1 2 = 0 ∧ ‖(u.toFun p).1 0‖ ∈ Icc 1 2 := by
  have hd (p) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p :=
    hu.1.mdifferentiableAt (by simp)
  have h0 (p) : (u.toFun p).1 0 ≠ 0 := hU _ (u.toFun p).2
  have hs (k : Fin 3) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => (u.toFun p).1 k :=
    (contDiff_apply ℝ ℂ k).contMDiff.comp (contMDiff_subtype_val.comp hu.1)
  have hf : IsHolomorphicFunction fun p => radialPower l ((u.toFun p).1 0) :=
    ⟨fun p => (contDiffAt_radialPower l (h0 p)).contMDiffAt.comp p (hs 0 p),
      fun p => partialDeriv_radialPower (hd p) (hu.2 p) hl.ne' (h0 p)⟩
  have hζ {k : Fin 3} (hk : k ≠ 0) : IsHolomorphicFunction fun p => (u.toFun p).1 k :=
    ⟨hs k, fun p => partialDeriv_coordinate (hd p) (hu.2 p) rfl hk⟩
  let f : Fin 3 → u.carrier → ℂ := ![fun p => radialPower l ((u.toFun p).1 0),
    fun p => (u.toFun p).1 1, fun p => (u.toFun p).1 2]
  have hb (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) : (‖f 0 p‖ = 1 ∧ ∀ k ≠ 0, (f k p).im = 0) ∨
      (‖f 0 p‖ = 2 ^ l ∧ ∀ k ≠ 0, (f k p).re = 0) := by
    have h1 : ‖f 0 p‖ = _ := norm_radialPower l (h0 p)
    rw [h1]
    refine (hL _ (u.mapsTo_boundary hp)).imp (fun h => ⟨?_, ?_⟩) fun h => ⟨?_, ?_⟩
    · rw [h.1, Real.one_rpow]
    · simpa [Fin.forall_fin_succ, f] using h.2
    · rw [h.1]
    · simpa [Fin.forall_fin_succ, f] using h.2
  obtain ⟨h1, h2, h3⟩ := eq_zero_of_isHolomorphicFunction (f := f)
    (Fin.forall_fin_succ.2 ⟨hf, Fin.forall_fin_two.2 ⟨hζ (by decide), hζ (by decide)⟩⟩)
    (fun p => radialPower_ne_zero l (h0 p)) (Real.one_le_rpow one_le_two hl.le) hb (fun p => by
      obtain ⟨q, hq, h⟩ := u.isBare p
      refine ⟨q, hq, by_contra fun h1 => h (Subtype.ext (funext ?_))⟩
      push Not at h1
      exact Fin.forall_fin_succ.2 ⟨eq_of_radialPower_eq hl.ne' (h0 q) (h0 p) (h1 0),
        Fin.forall_fin_two.2 ⟨h1 1, h1 2⟩⟩) p
  refine ⟨h1, h2, ?_⟩
  change ‖radialPower l ((u.toFun p).1 0)‖ ∈ Icc 1 (2 ^ l) at h3
  rw [norm_radialPower l (h0 p)] at h3
  exact ⟨(Real.rpow_le_rpow_iff zero_le_one (norm_nonneg _) hl).1 ((Real.one_rpow l).trans_le h3.1),
    (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_two hl).1 h3.2⟩

/-- All holomorphic curves in the tube are covers of the annulus. -/
theorem eq_zero_of_isHolomorphic {l : ℝ} (hl : 0 < l) {u : BareMap (range tubeBrane)}
    (hu : u.IsHolomorphic fun _ => productStructure l 1) (p : u.carrier) :
    (u.toFun p).1 1 = 0 ∧ (u.toFun p).1 2 = 0 ∧ ‖(u.toFun p).1 0‖ ∈ Icc 1 2 :=
  eq_zero_of_isHolomorphic_of_forall (fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩)
    (fun _ => mem_range_tubeBrane.1) hl hu p

end BareCurves

end
