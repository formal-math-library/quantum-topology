/-
Isotopies which move the circles around the centre of a disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LineMap
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Twist

/-!
# Dilations of discs

In the coordinates of an interior disc with centre `c` a dilation moves the point of radius `ρ` to
the radius `ρ + g ρ` on the same ray.

## Main definitions

* `DefectTQFT.Net.dilate`: dilations of the plane.

## Main results

* `DefectTQFT.Net.Disc.exists_dilate_of`: the isotopy of the surface for a change of the radius.
* `DefectTQFT.Net.Disc.exists_dilate`: its instance for one circle moved to another.
-/

open Set Metric Filter Real
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DefectTQFT.Net

/-- The dilation of the plane about `c` by the displacement `g` of the radius. -/
def dilate (c : Plane) (g : ℝ → ℝ) (z : Plane) : Plane :=
  c + (1 + g (dist z c) / dist z c) • (z - c)

variable {c : Plane} {g : ℝ → ℝ} {a : ℝ}

/-- A dilation in polar coordinates. -/
theorem dilate_polar (hg : ∀ ρ < a, g ρ = 0) (ha : 0 < a) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    dilate c g (polar c ρ θ) = polar c (ρ + g ρ) θ := by
  rw [dilate, dist_polar, abs_of_nonneg hρ, polar, add_sub_cancel_left, polar, smul_smul]
  rcases hρ.eq_or_lt with rfl | hpos
  · simp [hg 0 ha]
  · congr 2
    field_simp

/-- A dilation moves distances by the displacement. -/
theorem dist_dilate (hg : ∀ ρ < a, g ρ = 0) (ha : 0 < a) (hpos : ∀ ρ, 0 ≤ ρ → 0 ≤ ρ + g ρ)
    (z : Plane) : dist (dilate c g z) c = dist z c + g (dist z c) := by
  obtain ⟨θ, hθ⟩ := exists_polar_eq c z
  nth_rewrite 1 [← hθ]
  rw [dilate_polar hg ha dist_nonneg, dist_polar, abs_of_nonneg (hpos _ dist_nonneg)]

/-- Where the displacement is zero the dilation rests. -/
theorem dilate_of_eq_zero {z : Plane} (h : g (dist z c) = 0) : dilate c g z = z := by
  simp [dilate, h]

/-- Dilations by increasing radii are injective. -/
theorem injective_dilate (hg : ∀ ρ < a, g ρ = 0) (ha : 0 < a)
    (hm : StrictMono fun ρ => ρ + g ρ) : Function.Injective (dilate c g) := by
  intro z w h
  have hpos : ∀ ρ, 0 ≤ ρ → 0 ≤ ρ + g ρ := fun ρ hρ => by
    simpa [hg 0 ha] using hm.monotone hρ
  have hd : dist z c = dist w c :=
    hm.injective ((dist_dilate hg ha hpos z).symm.trans
      ((congrArg (dist · c) h).trans (dist_dilate hg ha hpos w)))
  rcases eq_or_ne (dist z c) 0 with h0 | h0
  · have h0' : dist w c = 0 := hd ▸ h0
    rw [dist_eq_zero.1 h0, dist_eq_zero.1 h0']
  simp only [dilate, hd, add_right_inj] at h
  refine sub_left_injective (smul_right_injective Plane ?_ h)
  intro e
  have hp : 0 < dist w c + g (dist w c) := by
    have := hm (lt_of_le_of_ne dist_nonneg (Ne.symm (hd ▸ h0)) : (0 : ℝ) < dist w c)
    simpa [hg 0 ha] using this
  have := congrArg (· * dist w c) e
  simp only [add_mul, div_mul_cancel₀ _ (hd ▸ h0 : dist w c ≠ 0), one_mul, zero_mul] at this
  linarith

/-- Dilations are smooth in time and point together. -/
theorem contDiff_dilate (hs : ContDiff ℝ ∞ g) (ha : 0 < a) (hg : ∀ ρ < a, g ρ = 0) :
    ContDiff ℝ ∞ fun p : ℝ × Plane => dilate c (fun ρ => smoothTransition p.1 * g ρ) p.2 := by
  have hq : ContDiff ℝ ∞ fun ρ => g ρ / ρ := contDiff_iff_contDiffAt.2 fun ρ => by
    rcases eq_or_ne ρ 0 with rfl | hρ
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ha] with x hx
      simp [hg x hx]
    · exact hs.contDiffAt.div contDiffAt_id hρ
  have h : (fun p : ℝ × Plane => dilate c (fun ρ => smoothTransition p.1 * g ρ) p.2) =
      fun p => c + (1 + smoothTransition p.1 * (fun ρ => g ρ / ρ) (dist p.2 c)) • (p.2 - c) := by
    funext p
    simp only [dilate, mul_div_assoc]
  rw [h]
  exact contDiff_const.add ((contDiff_const.add
    ((smoothTransition.contDiff.comp contDiff_fst).mul ((contDiff_comp_dist hq ha fun ρ hρ => by
      simp [hg ρ hρ]).comp contDiff_snd))).smul (contDiff_snd.sub contDiff_const))

/-- The differentials of dilations by radii with positive derivatives are injective. -/
theorem injective_fderiv_dilate (hs : ContDiff ℝ ∞ g) (ha : 0 < a) (hg : ∀ ρ < a, g ρ = 0)
    (hd : ∀ ρ, -1 < deriv g ρ) (z : Plane) : Function.Injective (fderiv ℝ (dilate c g) z) := by
  rcases lt_or_ge (dist z c) a with hlt | hge
  · have hev : dilate c g =ᶠ[𝓝 z] id := by
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (eventually_lt_nhds hlt)] with w hw
      exact dilate_of_eq_zero (hg _ hw)
    rw [hev.fderiv_eq, fderiv_id]
    exact Function.injective_id
  set n := dist z c with hn
  have hn0 : 0 < n := ha.trans_le hge
  set u := z - c with hu
  have hun : ‖u‖ = n := (dist_eq_norm z c).symm
  have hu0 : u ≠ 0 := norm_pos_iff.1 (hun ▸ hn0)
  have hsub : HasFDerivAt (fun w : Plane => w - c) (ContinuousLinearMap.id ℝ Plane) z :=
    (hasFDerivAt_id z).sub_const c
  have hnorm : HasFDerivAt (fun w : Plane => dist w c) (n⁻¹ • innerSL ℝ u) z := by
    have h := (hsub.norm_sq).sqrt (by rw [← hu, hun]; positivity)
    have he : (fun w : Plane => √(‖w - c‖ ^ 2)) = fun w => dist w c := by
      funext w
      rw [sqrt_sq (norm_nonneg _), dist_eq_norm]
    rw [he] at h
    refine h.congr_fderiv ?_
    ext v
    simp [← hu, hun, sqrt_sq hn0.le]
    field_simp
  have hgd := (hs.differentiable (by simp) n).hasDerivAt
  have hq : HasDerivAt (fun ρ => 1 + g ρ / ρ) ((deriv g n * n - g n * 1) / n ^ 2) n :=
    ((hgd.fun_div (hasDerivAt_id' n) hn0.ne').const_add 1)
  have hf := ((hq.comp_hasFDerivAt z hnorm).smul hsub).const_add c
  change HasFDerivAt (dilate c g) _ z at hf
  rw [hf.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    Function.comp_apply, smul_eq_mul, ← hu, ← hn] at hv
  have hi := congrArg (fun w => ⟪u, w⟫) hv
  simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
    hun] at hi
  have h0 : ⟪u, v⟫ = 0 := by
    have : (1 + deriv g n) * ⟪u, v⟫ = 0 := by
      field_simp at hi
      have h' : n * ((1 + deriv g n) * ⟪u, v⟫) = n * 0 := by linear_combination hi
      exact mul_left_cancel₀ hn0.ne' (h'.trans (by ring))
    exact (mul_eq_zero.1 this).resolve_left (by linarith [hd n])
  rw [h0, mul_zero, mul_zero, zero_smul, add_zero] at hv
  rcases smul_eq_zero.1 hv with hcoef | hv0
  · exfalso
    rcases eq_or_ne (g n) 0 with hg0 | hg0
    · simp [hg0] at hcoef
    · have hpos : 0 < n + g n := by
        have hm : StrictMono fun ρ => ρ + g ρ := strictMono_of_deriv_pos fun ρ => by
          rw [deriv_fun_add differentiableAt_fun_id (hs.differentiable (by simp) ρ), deriv_id'']
          linarith [hd ρ]
        simpa [hg 0 ha] using hm hn0
      field_simp at hcoef
      linarith
  · exact hv0

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X]

/-- **Dilations of a disc.** An increasing change of the radius, the identity off `[a', b']`, is
the end of an isotopy of the surface supported in this ring. -/
theorem Disc.exists_dilate_of (D : Disc X) (hD : D.radius < D.centre 0) {g : ℝ → ℝ} {a' b' : ℝ}
    (hs : ContDiff ℝ ∞ g) (hd : ∀ ρ, -1 < deriv g ρ) (hm : StrictMono fun ρ => ρ + g ρ)
    (ha : 0 < a') (hb : b' < D.radius) (hg' : ∀ ρ ∉ Icc a' b', g ρ = 0) :
    ∃ ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X,
      ψ.support = D.coord.symm '' (closedBall D.centre b' \ ball D.centre a') ∧
      ∀ ρ ∈ Ico 0 D.radius, ∀ θ, ψ.toFun 1 (D.coord.symm (polar D.centre ρ θ)) =
        D.coord.symm (polar D.centre (ρ + g ρ) θ) := by
  have hga : ∀ ρ < a', g ρ = 0 := fun ρ hρ => hg' ρ fun h => h.1.not_gt hρ
  have hsa : ∀ s, ∀ ρ < a', smoothTransition s * g ρ = 0 := fun s ρ hρ => by simp [hga ρ hρ]
  have hms : ∀ s, StrictMono fun ρ => ρ + smoothTransition s * g ρ := fun s x y hxy => by
    rcases (smoothTransition.nonneg s).eq_or_lt with h | h
    · simp [← h, hxy]
    · show x + _ < y + _
      have h' := hm hxy
      simp only at h'
      nlinarith [smoothTransition.le_one s, mul_pos h (sub_pos.2 h'),
        mul_nonneg (sub_nonneg.2 (smoothTransition.le_one s)) (sub_nonneg.2 hxy.le)]
  obtain ⟨φ, hφs, hφ⟩ := Clasper.SupportedIsotopy.exists_ofFamily
    (κ := fun s => dilate D.centre fun ρ => smoothTransition s * g ρ) (contDiff_dilate hs ha hga)
    (IsCompact.diff (isCompact_closedBall D.centre b') (isOpen_ball (x := D.centre) (ε := a')))
    (fun z => dilate_of_eq_zero (by simp [smoothTransition.zero_of_nonpos le_rfl]))
    (fun s z hz => dilate_of_eq_zero (by
      rw [hg' _ fun h => hz ⟨mem_closedBall.2 h.2, fun h' => h.1.not_gt (mem_ball.1 h')⟩,
        mul_zero]))
    (fun s => injective_dilate (hsa s) ha (hms s))
    (fun s z => injective_fderiv_dilate (contDiff_const.mul hs) ha (hsa s) (fun ρ => by
      rw [deriv_const_mul _ (hs.differentiable (by simp) ρ)]
      rcases (smoothTransition.nonneg s).eq_or_lt with h | h
      · rw [← h, zero_mul]; norm_num
      · nlinarith [mul_lt_mul_of_pos_left (hd ρ) h, smoothTransition.le_one s]) z)
  obtain ⟨hps, ht, hbij⟩ := D.parametrisation hD
  obtain ⟨ψ, hψs, hψ, -⟩ := φ.exists_push isOpen_ball
    (by simp [ModelWithCorners.interior_eq_univ]) hps (D.coord.symm.injOn.mono ht) hbij
    (hφs ▸ sdiff_subset.trans (closedBall_subset_ball hb))
  refine ⟨ψ, hψs.trans (by rw [hφs]), fun ρ hρ θ => ?_⟩
  rw [hψ 1 _ (mem_ball.2 (by rw [dist_polar, abs_of_nonneg hρ.1]; exact hρ.2)), hφ]
  show D.coord.symm (dilate D.centre _ _) = _
  rw [dilate_polar (hsa 1) ha hρ.1, smoothTransition.one_of_one_le le_rfl, one_mul]

/-- **One circle moved to another**, inside an open ring, along the radii. -/
theorem Disc.exists_dilate (D : Disc X) (hD : D.radius < D.centre 0) {b ρ₀ ρ₁ : ℝ} (ha : 0 < a)
    (hb : b ≤ D.radius) (h₀ : ρ₀ ∈ Ioo a b) (h₁ : ρ₁ ∈ Ioo a b) :
    ∃ (g : ℝ → ℝ) (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X),
      (∀ ρ ∉ Ioo a b, g ρ = 0) ∧ (StrictMono fun ρ => ρ + g ρ) ∧ ρ₀ + g ρ₀ = ρ₁ ∧
      (∃ a' b', a < a' ∧ b' < b ∧
        ψ.support = D.coord.symm '' (closedBall D.centre b' \ ball D.centre a')) ∧
      ∀ ρ ∈ Ico 0 D.radius, ∀ θ, ψ.toFun 1 (D.coord.symm (polar D.centre ρ θ)) =
        D.coord.symm (polar D.centre (ρ + g ρ) θ) := by
  obtain ⟨g, hs, hd, hm, ⟨S, hS, hSI, hout⟩, hmove⟩ := FRS.exists_movePointLine h₀ h₁
  have hg : ∀ ρ ∉ Ioo a b, g ρ = 0 := fun ρ hρ => hout ρ fun h => hρ (hSI h)
  obtain ⟨a', b', haa, hab, hbb, hSab⟩ : ∃ a' b', a < a' ∧ a' ≤ b' ∧ b' < b ∧ S ⊆ Icc a' b' := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨(a + b) / 2, (a + b) / 2, by linarith [h₀.1, h₀.2], le_rfl,
        by linarith [h₀.1, h₀.2], by simp [he]⟩
    · exact ⟨sInf S, sSup S, (hSI (hS.sInf_mem hne)).1, csInf_le_csSup hne hS.bddBelow hS.bddAbove,
        (hSI (hS.sSup_mem hne)).2, subset_Icc_csInf_csSup hS.bddBelow hS.bddAbove⟩
  have hg' : ∀ ρ ∉ Icc a' b', g ρ = 0 := fun ρ hρ => hout ρ fun h => hρ (hSab h)
  obtain ⟨ψ, hψs, hψ⟩ := D.exists_dilate_of hD hs hd hm (ha.trans haa) (hbb.trans_le hb) hg'
  exact ⟨g, ψ, hg, hm, hmove, ⟨a', b', haa, hbb, hψs⟩, hψ⟩

end DefectTQFT.Net

end
