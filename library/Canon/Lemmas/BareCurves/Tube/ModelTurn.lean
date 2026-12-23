/-
Lemmas only: the directions of the boundaries of the simple curves in the model.
-/
import Canon.Lemmas.BareCurves.BoundarySpeed
import Canon.Lemmas.BareCurves.Tube.ModelRigid

/-!
# The boundaries of the simple curves

The simple curves of the model lie in fibres `z 0 = x`.  In the coordinates `ζ₀`, `ζ₁` of the fibre
their boundaries are circles.  On the first two Lagrangians they run in the direction of the angle,
on the third one in the other direction.

## Main results

* `BareCurves.exists_partialDeriv_eq_of_mul_eq`: the speed where a function of the pair is largest.
* `BareCurves.exists_curveDeriv_model`: the directions of the boundaries.
-/

open Complex Filter Manifold Set SkeinCount TopologicalSpace Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Functions

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- **Two holomorphic functions with a constant product.** Where the absolute value of the first one
is largest, this one turns forwards along the boundary, and the second one turns backwards. -/
theorem exists_partialDeriv_eq_of_mul_eq {f g : S → ℂ} (hf : IsHolomorphicFunction f)
    (hg : IsHolomorphicFunction g) {Q : ℂ} (hQ : ∀ q, f q * g q = Q) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) (h0 : f p ≠ 0) (hmax : ∀ q, ‖f q‖ ≤ ‖f p‖) {r : ℝ}
    (hr : r < ‖f p‖) (hb : ∀ q ∈ (𝓡∂ 2).boundary S, ‖f q‖ = ‖f p‖ ∨ ‖f q‖ ≤ r)
    (h1 : partialDeriv f 1 p ≠ 0 ∨ partialDeriv g 1 p ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ partialDeriv f 1 p = c * I * f p ∧ partialDeriv g 1 p = -(c * I * g p) := by
  have h2 : f p * partialDeriv g 1 p + g p * partialDeriv f 1 p = 0 := by
    rw [← partialDeriv_mul (hf.1.mdifferentiableAt (by simp)) (hg.1.mdifferentiableAt (by simp)),
      show (fun q => f q * g q) = fun _ => Q from funext hQ, partialDeriv_const]
  have h3 : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → ‖f q‖ = ‖f p‖ := by
    filter_upwards [hf.1.continuous.norm.continuousAt.eventually_const_lt hr] with q hq hq'
    exact (hb q hq').resolve_right hq.not_ge
  rcases exists_partialDeriv_eq hf.1 hp h0 (fun q _ => .of_forall hf.2) (.of_forall hmax) h3 with
    h | ⟨c, hc, h⟩
  · have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
    have h4 : f =ᶠ[𝓝 p] fun _ => f p :=
      (isOpen_connectedComponent.eventually_mem mem_connectedComponent).mono h
    replace h4 : partialDeriv f 1 p = 0 :=
      (DFunLike.congr_fun h4.mfderiv_eq _).trans (partialDeriv_const (f p) 1)
    rw [h4, mul_zero, add_zero] at h2
    exact absurd h4 (h1.resolve_right fun h => h ((mul_eq_zero.1 h2).resolve_left h0))
  · refine ⟨c, hc, h, mul_left_cancel₀ h0 ?_⟩
    rw [h] at h2
    linear_combination h2

end Functions

/-- **The directions of the boundary** of a simple curve: they turn with the angle on the first two
Lagrangians, and against it on the third one. -/
theorem exists_curveDeriv_model {t x : ℝ} (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t)
    {u : BareMap (range modelBrane)} (hu : u.IsHolomorphic fun _ => modelStructure t)
    (hu' : IsClean (Fin 3 → ℂ) u) (hux : ∀ p, u.toFun p ∈ modelPiece x (modelSlope t x))
    {p : u.carrier} (hp : p ∈ (𝓡∂ 2).boundary u.carrier) :
    ∃ c : ℝ, (0 < c ∧ ¬IsOnMeridian 2 1 ![(u.toFun p).1 1, (u.toFun p).1 2] ∨
        c < 0 ∧ IsOnMeridian 2 1 ![(u.toFun p).1 1, (u.toFun p).1 2]) ∧
      curveDeriv (E := Fin 3 → ℂ) u.toFun p (EuclideanSpace.single 1 1) =
        c • ![0, -(u.toFun p).1 2, (u.toFun p).1 1] := by
  have hux0 (p) : (u.toFun p).1 0 = x := (hux p).1
  have hd (p) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p :=
    hu.1.mdifferentiableAt (by simp)
  obtain ⟨hx0, hρ⟩ : 0 < x ∧ 0 < modelSlope t x := by
    rcases modelPoints_cases ht hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h0, -, -, h, -⟩ <;> rw [h]
    · norm_num
    · norm_num
    · exact ⟨h0, by norm_num⟩
  have hhol (p) {j : Fin 3} (hj : j ≠ 0) :=
    partialDeriv_slopeCoordinate_zero hx0 hρ.ne' (hd p) hux0 (hu.2 p) hj
  have hcases := modelPoints_cases ht hx
  generalize modelSlope t x = ρ at *
  let ζ (j : Fin 2) (p : u.carrier) : ℂ := slopeCoordinate ρ ((u.toFun p).1 j.succ)
  have hζ (j : Fin 2) : IsHolomorphicFunction (ζ j) :=
    ⟨((slopeCoordinate ρ).contDiff.comp (contDiff_apply ℝ ℂ j.succ)).contMDiff.comp
      (contMDiff_subtype_val.comp hu.1), fun p => hhol p (Fin.succ_ne_zero j)⟩
  have hQ (p) : ζ 0 p ^ 2 + ζ 1 p ^ 2 = (4 - (ρ ^ 2)⁻¹ : ℝ) ∧
      ‖ζ 0 p + I * ζ 1 p‖ ^ 2 ≤ |4 - (ρ ^ 2)⁻¹| ∧ ‖ζ 0 p - I * ζ 1 p‖ ≤ 2 + ρ⁻¹ := by
    obtain ⟨-, h⟩ := hux p
    have h3 (z : ℂ) : z.re + ρ⁻¹ * z.im * I = slopeCoordinate ρ z := by
      apply Complex.ext <;> simp [slopeCoordinate_apply]
    simp only [h3] at h
    exact h
  have hA : IsHolomorphicFunction fun p => ζ 0 p + I * ζ 1 p :=
    (hζ 0).add ((hζ 1).comp fun p => contDiffAt_const.mul contDiffAt_id)
  have hB : IsHolomorphicFunction fun p => ζ 0 p - I * ζ 1 p := by
    simpa only [neg_mul, ← sub_eq_add_neg] using
      (hζ 0).add ((hζ 1).comp (A := fun z => -I * z) fun p => contDiffAt_const.mul contDiffAt_id)
  have hAB (p) : (ζ 0 p + I * ζ 1 p) * (ζ 0 p - I * ζ 1 p) = (4 - (ρ ^ 2)⁻¹ : ℝ) := by
    rw [← (hQ p).1]
    linear_combination -ζ 1 p ^ 2 * I_sq
  have hb (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) : ((x = 1 ∨ x = 2) ∧
      ‖ζ 0 p + I * ζ 1 p‖ ^ 2 = |4 - (ρ ^ 2)⁻¹|) ∨ IsOnMeridian 2 ρ⁻¹ fun j => ζ j p := by
    obtain ⟨m, hm⟩ := u.mapsTo_boundary hp
    exact (threefoldDeriv_modelBrane (ρ := ρ) hx0 (hm ▸ hux0 p) (v := 0) (map_zero _).symm
      (ζ := fun j => ζ j p) (fun j => by rw [hm]) (η := 0) (fun j => (map_zero _).symm)
      (hQ p).1).imp (fun h => ⟨h.1, h.2.1⟩) And.left
  have hm (p) (h : IsOnMeridian 2 ρ⁻¹ fun j => ζ j p) :
      ‖ζ 0 p + I * ζ 1 p‖ = |2 - ρ⁻¹| ∧ ‖ζ 0 p - I * ζ 1 p‖ = 2 + ρ⁻¹ := by
    obtain ⟨h1, h2, -⟩ := h.norm_sq two_pos
    simp only [(hQ p).1, ofReal_re, ← inv_pow] at h1 h2
    have h3 : 0 < ρ⁻¹ := inv_pos.2 hρ
    exact ⟨(sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 (by rw [h1, sq_abs]; ring),
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by rw [h2]; ring)⟩
  have hd' (a : ℂ) : partialDeriv (fun p => ζ 0 p + a * ζ 1 p) 1 p =
      partialDeriv (ζ 0) 1 p + a * partialDeriv (ζ 1) 1 p := by
    have h : IsHolomorphicFunction fun p => a * ζ 1 p :=
      (hζ 1).comp (A := fun z => a * z) fun p => contDiffAt_const.mul contDiffAt_id
    rw [partialDeriv_add ((hζ 0).1.mdifferentiableAt (by simp)) (h.1.mdifferentiableAt (by simp)),
      partialDeriv_mul mdifferentiableAt_const ((hζ 1).1.mdifferentiableAt (by simp)),
      partialDeriv_const, mul_zero, add_zero]
  have key {c : ℝ}
      (h1 : partialDeriv (fun p => ζ 0 p + I * ζ 1 p) 1 p = c * I * (ζ 0 p + I * ζ 1 p))
      (h2 : partialDeriv (fun p => ζ 0 p - I * ζ 1 p) 1 p = -(c * I * (ζ 0 p - I * ζ 1 p))) :
      curveDeriv (E := Fin 3 → ℂ) u.toFun p (EuclideanSpace.single 1 1) =
        c • ![0, -(u.toFun p).1 2, (u.toFun p).1 1] := by
    simp only [sub_eq_add_neg (ζ 0 _), ← neg_mul I] at h2
    rw [hd'] at h1 h2
    have h3 : partialDeriv (ζ 0) 1 p = -(c * ζ 1 p) := by
      linear_combination (h1 + h2) / 2 + c * ζ 1 p * I_sq
    have h4 : partialDeriv (ζ 1) 1 p = c * ζ 0 p := by
      linear_combination -I * (h1 - h2) / 2 + (partialDeriv (ζ 1) 1 p - c * ζ 0 p) * I_sq
    refine funext (Fin.cases ((curveDeriv_apply_zero (hd p) hux0 _).trans (by simp)) fun j =>
      injective_slopeCoordinate hρ.ne' ?_)
    rw [← partialDeriv_slopeCoordinate (hd p)]
    revert j
    refine Fin.forall_fin_two.2 ⟨h3.trans ?_, h4.trans ?_⟩
    · rw [← mul_neg, ← real_smul, ← map_neg, ← map_smul]
      rfl
    · rw [← real_smul, ← map_smul]
      rfl
  have hne : partialDeriv (fun p => ζ 0 p + I * ζ 1 p) 1 p ≠ 0 ∨
      partialDeriv (fun p => ζ 0 p - I * ζ 1 p) 1 p ≠ 0 := by
    by_contra! h
    have h1 := key (c := 0) (by simp [h.1]) (by simp [h.2])
    rw [zero_smul] at h1
    have h2 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 :=
      hu'.2.2.1 p (h1.trans (map_zero _).symm)
    simp at h2
  have hor : IsOnMeridian 2 1 ![(u.toFun p).1 1, (u.toFun p).1 2] ↔
      IsOnMeridian 2 ρ⁻¹ fun j => ζ j p := by
    have h0 : ρ⁻¹ ≠ 0 := inv_ne_zero hρ.ne'
    simp only [IsOnMeridian, ζ, slopeCoordinate_apply]
    change _ ∧ ((u.toFun p).1 1).re * ((u.toFun p).1 2).im -
      ((u.toFun p).1 2).re * ((u.toFun p).1 1).im = 2 * 1 ↔ _ ∧ ((u.toFun p).1 1).re *
        (ρ⁻¹ * ((u.toFun p).1 2).im) - ((u.toFun p).1 2).re * (ρ⁻¹ * ((u.toFun p).1 1).im) = 2 * ρ⁻¹
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => mul_left_cancel₀ h0 ?_⟩
    · linear_combination ρ⁻¹ * h
    · linear_combination h
  have hρ' (h : x = 1 ∨ x = 2) : ρ = 1 ∨ ρ = 1 / 4 := by
    rcases hcases with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h1, h2, -⟩
    exacts [.inl h, .inr h, absurd h (not_or.2 ⟨h1, h2⟩)]
  have hK {q} (h : (x = 1 ∨ x = 2) ∧ ‖ζ 0 q + I * ζ 1 q‖ ^ 2 = |4 - (ρ ^ 2)⁻¹|) :
      |2 - ρ⁻¹| < ‖ζ 0 q + I * ζ 1 q‖ ∧ ‖ζ 0 q - I * ζ 1 q‖ = √|4 - (ρ ^ 2)⁻¹| := by
    have h1 : |2 - ρ⁻¹| < ‖ζ 0 q + I * ζ 1 q‖ := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _), h.2]
      rcases hρ' h.1 with rfl | rfl <;> norm_num [abs_of_neg]
    have h2 : ‖ζ 0 q + I * ζ 1 q‖ * ‖ζ 0 q - I * ζ 1 q‖ = |4 - (ρ ^ 2)⁻¹| := by
      rw [← norm_mul, hAB, norm_real, Real.norm_eq_abs]
    refine ⟨h1, ?_⟩
    rw [← h.2, Real.sqrt_sq (norm_nonneg _)]
    exact mul_left_cancel₀ ((abs_nonneg _).trans_lt h1).ne' (by rw [h2, ← h.2, sq])
  rcases hb p hp with h | h
  · obtain ⟨c, hc, h1, h2⟩ := exists_partialDeriv_eq_of_mul_eq hA hB hAB hp (r := |2 - ρ⁻¹|)
      (norm_pos_iff.1 ((abs_nonneg _).trans_lt (hK h).1))
      (fun q => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h.2 ▸ (hQ q).2.1)) (hK h).1
      (fun q hq => (hb q hq).imp (fun h' => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        (h'.2.trans h.2.symm)) fun h' => (hm q h').1.le) hne
    exact ⟨c, .inl ⟨hc, fun h' => (hK h).1.ne' (hm p (hor.1 h')).1⟩, key h1 h2⟩
  · have h3 := (hm p h).2
    have h4 : 0 < ρ⁻¹ := inv_pos.2 hρ
    obtain ⟨c, hc, h1, h2⟩ := exists_partialDeriv_eq_of_mul_eq hB hA
      (fun q => (mul_comm _ _).trans (hAB q)) hp (r := √|4 - (ρ ^ 2)⁻¹|)
      (norm_pos_iff.1 (by rw [h3]; positivity)) (fun q => h3 ▸ (hQ q).2.2)
      (by
        rw [h3, Real.sqrt_lt' (by positivity), ← inv_pow, abs_lt]
        constructor <;> nlinarith)
      (fun q hq => (hb q hq).elim (fun h' => .inr (hK h').2.le)
        fun h' => .inl ((hm q h').2.trans h3.symm)) hne.symm
    exact ⟨-c, .inr ⟨neg_lt_zero.2 hc, hor.2 h⟩, key (by rw [h2]; push_cast; ring)
      (by rw [h1]; push_cast; ring)⟩

end BareCurves
