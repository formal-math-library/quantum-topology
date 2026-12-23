/-
The intersections of nearly tangent curves with the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscBounds
import Canon.Lemmas.EmbeddedContact.Nearby.TangentPlanes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscFamily
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscSum
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Positivity

/-!
# Normal discs and nearly tangent curves

A holomorphic curve, for a structure near that of a symplectisation, that is nearly tangent to a
given curve meets the normal discs of this curve positively.

## Main results

* `EmbeddedContact.IsNearlyTangent.intersectionSign_eq`: the sign of the intersections.
* `EmbeddedContact.exists_normalDisc`: the normal discs as smooth maps of the plane.
-/

universe u

open Complex FarFloer.Taubes Function Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) M → M} {u v : Parametrisation M}
  {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}

theorem IsNearlyTangent.mono {η η' : ℝ} {z : u.Domain} {w : ℂ} {ζ : v.Domain}
    (h : IsNearlyTangent α J E u f Y v η z w ζ) (hη : η ≤ η') :
    IsNearlyTangent α J E u f Y v η' z w ζ := by
  obtain ⟨A, L, hL, h⟩ := h
  exact ⟨A, L, hL.trans hη, h⟩

/-- A curve is tangent to itself. -/
theorem isNearlyTangent_self (hE : IsLocalAddition E) {z : u.Domain} (hY : Y z ≠ 0) {η : ℝ}
    (hη : 0 ≤ η) : IsNearlyTangent α J E u f Y u η z 0 z := by
  refine ⟨(ContinuousLinearEquiv.unitsEquivAut ℂ
    (Units.mk0 (Y z)⁻¹ (inv_ne_zero hY))).restrictScalars ℝ, 0, by simpa, fun h => ?_⟩
  rw [normalDeriv_zero hE, _root_.zero_apply, map_zero, add_zero]
  exact congrArg _ (by simp [mul_comm (h : ℂ), hY])

/-- **A holomorphic curve that is nearly tangent** to the curve `u` meets the normal discs of `u`
positively. -/
theorem IsNearlyTangent.volume_pos (hX : IsTamedStructure α' X) {z : u.Domain} {w : ℂ}
    {ζ : v.Domain} (h : IsNearlyTangent α J E u f Y v 1 z w ζ)
    (hv : ∀ h, curveDeriv v ζ (I * h) = X (v.map ζ).2 (curveDeriv v ζ h))
    (h0 : v.map ζ = (constantMove α J E u f w).map z)
    (hN : (normalDeriv α J E u f Y z w).IsInvertible)
    (hS : ‖normalStructure α J X E u f Y z w - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ 1 / 4) :
    0 < volume α' (v.map ζ).2 ![normalDeriv α J E u f Y z w (0, 1),
      normalDeriv α J E u f Y z w (0, I), curveDeriv v ζ 1, curveDeriv v ζ I] := by
  obtain ⟨A, L, hL, hA⟩ := h
  set N := normalDeriv α J E u f Y z w
  set S := normalStructure α J X E u f Y z w
  have h1 : N (S (0, 1)) = X (v.map ζ).2 (N (0, 1)) := by
    rw [h0]
    exact hN.self_apply_inverse _
  set p := (S (0, 1)).1
  set q := (S (0, 1)).2
  have h2 : ‖S (0, 1) - (0, I)‖ ≤ 1 / 4 := by
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ hS (0, 1)
    simpa using h2
  have hp : ‖p‖ ≤ 1 / 4 := by
    simpa using (norm_fst_le _).trans h2
  have hq : |q.im - 1| ≤ 1 / 4 := by
    simpa using (abs_im_le_norm _).trans ((norm_snd_le _).trans h2)
  have hLp : |(L p).im| ≤ 1 / 4 :=
    (abs_im_le_norm _).trans ((L.le_of_opNorm_le hL p).trans (by linarith))
  set y := q - L p
  have hy : 0 < y.im := by
    rw [sub_im]
    linarith [abs_le.1 hq, abs_le.1 hLp]
  have h3 : X (v.map ζ).2 (N (0, 1)) = y.re • N (0, 1) + y.im • N (0, I) +
      (A.symm p).re • curveDeriv v ζ 1 + (A.symm p).im • curveDeriv v ζ I := by
    have h3 : S (0, 1) = y.re • ((0, 1) : ℂ × ℂ) + y.im • (0, I) + (p, L p) := by
      refine Prod.ext (by simp [p]) ?_
      change q = y.re • (1 : ℂ) + y.im • I + L p
      rw [real_smul, real_smul, mul_one, re_add_im, sub_add_cancel]
    have h4 : N (p, L p) = curveDeriv v ζ (A.symm p) := by
      rw [hA, A.apply_symm_apply]
    have h5 : A.symm p = (A.symm p).re • (1 : ℂ) + (A.symm p).im • I := by simp
    rw [← h1, h3, map_add, map_add, map_smul, map_smul, h4, add_assoc _ (_ • curveDeriv v ζ 1)]
    conv_lhs => rw [h5, map_add, map_smul, map_smul]
  have hV : curveDeriv v ζ I = X (v.map ζ).2 (curveDeriv v ζ 1) := by
    rw [← hv, mul_one]
  have h4 := hX.volume_pos (v.map ζ).2 (u := N (0, 1)) (v := curveDeriv v ζ 1) ?_ fun a b hab => ?_
  · rw [← hV, ← volumeForm_apply] at h4
    rw [← volumeForm_apply]
    set Ω := volumeForm α' (v.map ζ).2
    set W := ![N (0, 1), N (0, I), curveDeriv v ζ 1, curveDeriv v ζ I]
    have h5 : ![N (0, 1), X (v.map ζ).2 (N (0, 1)), curveDeriv v ζ 1, curveDeriv v ζ I] =
        update W 1 (y.re • W 0 + y.im • W 1 + (A.symm p).re • W 2 + (A.symm p).im • W 3) := by
      rw [h3]
      ext i : 1
      fin_cases i <;> rfl
    have h6 (i : Fin 4) (hi : 1 ≠ i) : Ω (update W 1 (W i)) = 0 :=
      Ω.toAlternatingMap.map_update_self W hi
    rw [h5, Ω.map_update_add, Ω.map_update_add, Ω.map_update_add, Ω.map_update_smul,
      Ω.map_update_smul, Ω.map_update_smul, Ω.map_update_smul, h6 0 (by simp), h6 2 (by simp),
      h6 3 (by simp), update_eq_self, smul_zero, smul_zero, smul_zero, zero_add, add_zero, add_zero,
      smul_eq_mul] at h4
    exact (pos_iff_pos_of_mul_pos h4).1 hy
  · exact fun h4 => by simpa using hN.injective (h4.trans (map_zero N).symm)
  · rw [← h1, ← map_smul, ← map_smul, ← map_add, hA] at hab
    obtain ⟨h5, h6⟩ := Prod.ext_iff.1 (hN.injective hab)
    have h7 : A 1 = b • p := by simpa using h5
    have h8 : L (A 1) = a + b • q := by simpa using h6
    rw [h7, map_smul] at h8
    have h9 : b * y.im = 0 := by
      have h9 := congrArg im h8
      rw [smul_im, add_im, ofReal_im, smul_im, zero_add] at h9
      rw [sub_im, mul_sub]
      exact sub_eq_zero.2 h9.symm
    rw [(mul_eq_zero.1 h9).resolve_right hy.ne', zero_smul] at h7
    exact one_ne_zero (A.injective (h7.trans (map_zero A).symm))

/-- **A holomorphic curve that is nearly tangent** to the curve `u` meets the normal discs of `u`
with the sign one. -/
theorem IsNearlyTangent.intersectionSign_eq (hX : IsTamedStructure α' X) {z : u.Domain} {r : ℝ}
    (hr : r ≠ 0) {x : ℂ} {ζ : v.Domain} (h : IsNearlyTangent α J E u f Y v 1 z (r * x) ζ)
    (hv : ∀ h, curveDeriv v ζ (I * h) = X (v.map ζ).2 (curveDeriv v ζ h))
    (h0 : v.map ζ = (constantMove α J E u f (r * x)).map z)
    (hN : (normalDeriv α J E u f Y z (r * x)).IsInvertible)
    (hS : ‖normalStructure α J X E u f Y z (r * x) - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ 1 / 4)
    {D : ℂ → ℝ × M} (hD : D x = v.map ζ)
    (hD' : ∀ a, pairDeriv D x a = normalDeriv α J E u f Y z (r * x) (0, r * a)) :
    intersectionSign α' D v.map x ζ = 1 := by
  have h1 := sign_volume_mul (α := α') (v.map ζ).2 ((normalDeriv α J E u f Y z (r * x)).comp
    (.inr ℝ ℂ ℂ)).toLinearMap (curveDeriv v ζ).toLinearMap (ofReal_ne_zero.2 hr) one_ne_zero
  rw [one_mul] at h1
  rw [intersectionSign, hD, hD', hD', mul_one]
  exact congrArg SignType.cast (h1.trans (sign_pos (h.volume_pos hX hv h0 hN hS)))

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {τ : u.Domain → ℤˣ}
  {l : u.Domain → ℤ} {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **The normal discs** of a holomorphic curve are parts of smooth maps of the plane. -/
theorem exists_normalDisc (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hu : IsFramedCurve α J u τ l f Y T A) : ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ D : u.Domain → ℂ → ℝ × M,
        ContinuousOn (fun q : u.Domain × ℂ => D q.1 q.2) (u.interior ×ˢ univ) ∧
        ∀ z ∈ u.interior, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (D z) ∧ ∀ x, ‖x‖ ≤ 1 →
          D z x = (constantMove α J E u f (r * x)).map z ∧
            ∀ h, pairDeriv (D z) x h = normalDeriv α J E u f Y z (r * x) (0, r * h) := by
  obtain ⟨r₀, hr₀, h⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  refine ⟨r₀, hr₀, fun r hr hr' => ?_⟩
  obtain ⟨χ, hχ, h1, h2⟩ := exists_contDiff_eventuallyEq_id (W := ball 0 (r₀ / r)) isOpen_ball
    (closedBall_subset_ball ((one_lt_div hr).2 hr'))
  have h3 (x : ℂ) : ‖r * χ x‖ < r₀ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le, mul_comm, ← lt_div_iff₀ hr]
    exact mem_ball_zero_iff.1 (h1 x)
  have h4 (z) (hz : z ∈ u.interior) (w : ℂ) (hw : ‖w‖ < r₀) : ContMDiffAt 𝓘(ℝ, ℂ)
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun w => (constantMove α J E u f w).map z) w :=
    (h z hz w hw).1.comp (f := fun w => (z, w)) w (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨fun z x => (constantMove α J E u f (r * χ x)).map z, fun q hq => ?_,
    fun z hz => ⟨fun x => ?_, fun x hx => ⟨?_, fun a => ?_⟩⟩⟩
  · exact ((h q.1 hq.1 _ (h3 q.2)).1.continuousAt.comp
      (f := fun q : u.Domain × ℂ => (q.1, r * χ q.2)) (continuousAt_fst.prodMk
        (continuousAt_const.mul (hχ.continuous.continuousAt.comp
          continuousAt_snd)))).continuousWithinAt
  · exact (h4 z hz _ (h3 x)).comp x ((contDiff_const.mul hχ).contMDiff x)
  · exact congrArg (fun x : ℂ => (constantMove α J E u f (r * x)).map z) (h2 x hx).self_of_nhds
  · let G (w : ℂ) : ℝ × M := (constantMove α J E u f w).map z
    have h5 : (fun x => G (r * χ x)) =ᶠ[𝓝 x] fun x => G (0 + r * x) := by
      filter_upwards [h2 x hx] with y hy
      rw [hy, id, zero_add]
    have h6 : ‖(0 : ℂ) + r * x‖ < r₀ := by
      have h6 := h3 x
      rwa [(h2 x hx).self_of_nhds, id, ← zero_add (_ * x)] at h6
    refine (congrFun (pairDeriv_congr h5) a).trans ((pairDeriv_add_mul
      ((h4 z hz _ h6).mdifferentiableAt (by simp)) a).trans ?_)
    rw [zero_add]
    change _ = curveDeriv (constantMove α J E u f (r * x)) z (Y z * 0) +
      pairDeriv G ((r : ℂ) * x) (r * a)
    rw [mul_zero, map_zero, zero_add]

end EmbeddedContact
