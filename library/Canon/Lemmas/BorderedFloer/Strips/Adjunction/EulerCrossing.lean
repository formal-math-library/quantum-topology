/-
The angle of the paired gradient of the height at a crossing, quarter by quarter.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerLocal
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.HeegaardFloer.Winding

/-!
# Quarters at a crossing

At a crossing a smooth positive chart has the two curves as its axes, and the height is there the
product of the squares of the coordinates.  In each open quarter the pairing of its gradient with
a field that crosses both curves has a continuous angle of the square.  At the ends of the quarter
it is near whole turns, and it gains one turn in the two quarters in which the product of the
coordinates has the sign opposite to that of the product of the slopes, and none in the others.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_crossChart`: the chart.
* `BorderedFloer.Strips.Adjunction.eventually_quarter_angle`: the angles in the quarters.
* `BorderedFloer.Strips.Adjunction.turn_iff_slopes`: the turn at the crossing and the slopes.
-/

open Set Filter Metric FloerAnalysis FloerAnalysis.RegionIndex FloerAnalysis.TransverseField
open HeegaardFloer
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The chart at a crossing.** -/
theorem exists_crossChart {A B : Set S} {a b : Circle → S} {s t : Circle}
    (ha : Topology.IsEmbedding a) (hb : Topology.IsEmbedding b)
    (has : ∀ᶠ u in 𝓝 s, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ a u)
    (hbt : ∀ᶠ u in 𝓝 t, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ b u)
    (h : a s = b t) (hv : (conj (velocity a s) * velocity b t).im ≠ 0)
    (haA : range a ⊆ A) (hbB : range b ⊆ B)
    (hA : ∀ᶠ x in 𝓝 (a s), x ∈ A → x ∈ range a) (hB : ∀ᶠ x in 𝓝 (a s), x ∈ B → x ∈ range b) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening ⊤ (a s) Ψ ∧
      ∀ y ∈ Ψ.source, (y ∈ A ↔ (Ψ y).im = 0) ∧ (y ∈ B ↔ (Ψ y).re = 0) := by
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < σ * (conj (velocity a s) * velocity b t).im := by
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  set γ₁ : ℝ → S := fun u => a (s * Circle.exp u)
  set γ₂ : ℝ → S := fun u => b (t * Circle.exp (σ * u))
  have hd₁ : HasDerivAt (chartAt ℂ (a s) ∘ γ₁) (velocity a s) 0 :=
    Gluing.hasDerivAt_velocity has.self_of_nhds
  have hd₂ : HasDerivAt (chartAt ℂ (a s) ∘ γ₂) ((σ : ℂ) * velocity b t) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => σ * u) σ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul σ
    have h2 := (Gluing.hasDerivAt_velocity hbt.self_of_nhds).scomp_of_eq (0 : ℝ) h1 (by simp)
    rw [Complex.real_smul] at h2
    rw [h]
    exact h2
  have h₁ := eventually_smooth_turn ha.continuous has 1
  simp only [one_mul] at h₁
  obtain ⟨r, ρ, hr, -, -, Ψ, hΨ, hsub, hsa, hsb, haxis⟩ :=
    exists_straightening_pair (n := ⊤) (by simp) (p := a s) (γ₁ := γ₁) (γ₂ := γ₂)
      (by simp [γ₁]) (by simp [γ₂, h]) h₁ (h ▸ eventually_smooth_turn hb.continuous hbt σ) hd₁ hd₂
      (by rwa [mul_left_comm, Complex.im_ofReal_mul])
      (U := fun ρ => {x | (x ∈ A → ∃ θ : ℝ, |θ| < ρ ∧ a (s * Circle.exp θ) = x) ∧
        (x ∈ B → ∃ θ : ℝ, |θ| < ρ ∧ b (t * Circle.exp θ) = x)})
      (fun ρ hρ => by
        filter_upwards [hA, hB, eventually_exists_parameter ha s hρ,
          h ▸ eventually_exists_parameter hb t hρ] with x h1 h2 h3 h4
        exact ⟨fun hx => h3 (h1 hx), fun hx => h4 (h2 hx)⟩)
      one_pos
  refine ⟨Ψ, hΨ, fun y hy => ?_⟩
  have hn : ‖Ψ y‖ < 1 := mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hy)
  refine ⟨⟨fun hm => ?_, fun h0 => ?_⟩, ⟨fun hm => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨θ, hθ, he⟩ := (hsub hy).1 hm
    exact (haxis y hy θ hθ).1 he
  · rw [← Ψ.left_inv hy, show Ψ y = ((Ψ y).re : ℂ) from Complex.ext rfl (by simp [h0]),
      hsa _ ((Complex.abs_re_le_norm _).trans_lt hn)]
    exact haA (mem_range_self _)
  · obtain ⟨θ, hθ, he⟩ := (hsub hy).2 hm
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    exact (haxis y hy (σ * θ) (by rcases hσ with rfl | rfl <;> simpa using hθ)).2
      (by rw [show γ₂ (σ * θ) = b (t * Circle.exp (σ * (σ * θ))) from rfl, ← mul_assoc, hσσ,
        one_mul, he])
  · rw [← Ψ.left_inv hy, show Ψ y = ((Ψ y).im : ℂ) * Complex.I from
        Complex.ext (by simp [h0]) (by simp),
      hsb _ ((Complex.abs_im_le_norm _).trans_lt hn)]
    exact hbB (mem_range_self _)

/-- A straightening chart is a chart of the smooth atlas. -/
theorem isStraightening_mem_maximalAtlas {x : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening ⊤ x Ψ) : Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S :=
  Ψ.mem_maximalAtlas_of_contMDiffOn hΨ.contMDiffOn hΨ.contMDiffOn_symm

/-- The derivative of a straightening chart in the chart at the point has positive determinant. -/
theorem det_pos_at {x : S} {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening ⊤ x Ψ) :
    0 < (fderiv ℝ (Ψ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).det := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x :=
    (hΨ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hΨ.mem_source)).mdifferentiableAt (by simp)
  have h := hΨ.det_mfderiv_pos hΨ.mem_source
  rw [hd.mfderiv] at h
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, chartAt_self_eq] at h
  exact h

/-- The slopes of the coordinates of a real chart are the components of the image of the field. -/
theorem fieldSlope_coordinates {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {x : S} (hx : x ∈ Ψ.source) (W : S → ℂ) :
    fieldSlope (fun y => (Ψ y).re) W x =
        (fderiv ℝ (Ψ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) (W x)).re ∧
      fieldSlope (fun y => (Ψ y).im) W x =
        (fderiv ℝ (Ψ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) (W x)).im := by
  obtain ⟨h1, h2⟩ := apply_chartGradient hΨ hx (W x)
  exact ⟨(re_gradientPairing _ W x).symm.trans h1, (re_gradientPairing _ W x).symm.trans h2⟩

/-- **The turn and the slopes.**  At a crossing in a positive chart with the curves as axes the
field lies in the positive pair of opposite quarters exactly when its slopes have one sign. -/
theorem turn_iff_slopes {M : ℂ →L[ℝ] ℂ} (hM : 0 < M.det) {u v V : ℂ} (hu : (M u).im = 0)
    (hv : (M v).re = 0) (huv : (conj u * v).im ≠ 0) :
    (conj u * v).im * (conj V * u).im * (conj V * v).im < 0 ↔ 0 < (M V).re * (M V).im := by
  have e1 := im_conj_map_mul_map M u v
  have e2 := im_conj_map_mul_map M V u
  have e3 := im_conj_map_mul_map M V v
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, hu, hv] at e1 e2 e3 huv ⊢
  set D := M.det
  set t₁ := (M u).re
  set t₂ := (M v).im
  set p := u.re * v.im + -u.im * v.re
  set q := V.re * u.im + -V.im * u.re
  set w := V.re * v.im + -V.im * v.re
  set a := (M V).re
  set b := (M V).im
  have key : D ^ 3 * (p * q * w) = -((t₁ * t₂) ^ 2 * (a * b)) := by
    rw [show D ^ 3 * (p * q * w) = (D * p) * (D * q) * (D * w) by ring, ← e1, ← e2, ← e3]
    ring
  have ht : 0 < (t₁ * t₂) ^ 2 := pow_two_pos_of_ne_zero fun h0 => huv (by
    have : D * p = 0 := by rw [← e1]; linarith
    exact (mul_eq_zero.1 this).resolve_left hM.ne')
  have hD3 : 0 < D ^ 3 := pow_pos hM 3
  constructor
  · intro hlt
    nlinarith [mul_neg_of_pos_of_neg hD3 hlt]
  · intro hpos
    nlinarith [mul_pos ht hpos]

variable {V : S → ℂ} {x : S} {Ψ : OpenPartialHomeomorph S ℂ} {h : S → ℝ}

/-- The pairing of the gradient of the product of the squares of the coordinates. -/
theorem eventually_pairing_eq (hΨ : Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) (hx : x ∈ Ψ.source)
    (hh : ∀ᶠ y in 𝓝 x, h y = (Ψ y).re ^ 2 * (Ψ y).im ^ 2) :
    ∀ᶠ y in 𝓝 x, gradientPairing h V y = ((2 * ((Ψ y).re * (Ψ y).im) : ℝ) : ℂ) *
      (((Ψ y).im : ℂ) * gradientPairing (fun z => (Ψ z).re) V y +
        ((Ψ y).re : ℂ) * gradientPairing (fun z => (Ψ z).im) V y) := by
  obtain ⟨hre, him⟩ := contMDiffOn_coordinates hΨ
  filter_upwards [hh.eventually_nhds, Ψ.open_source.mem_nhds hx] with y hy hys
  have hR : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (fun z => (Ψ z).re) y :=
    (hre.contMDiffAt (Ψ.open_source.mem_nhds hys)).of_le (by simp)
  have hP : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (fun z => (Ψ z).im) y :=
    (him.contMDiffAt (Ψ.open_source.mem_nhds hys)).of_le (by simp)
  have hRP : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (fun z => (Ψ z).re * (Ψ z).im) y := hR.mul hP
  have e1 : chartGradient h y = (((Ψ y).re * (Ψ y).im : ℝ) : ℂ) *
      gradient (fun _ => (1 : ℝ)) (fun z => (Ψ z).re * (Ψ z).im) y +
      (((Ψ y).re * (Ψ y).im : ℝ) : ℂ) *
        gradient (fun _ => (1 : ℝ)) (fun z => (Ψ z).re * (Ψ z).im) y := by
    rw [← gradient_mul hRP hRP]
    rw [gradient, Complex.ofReal_one, one_mul]
    exact chartGradient_congr (hy.mono fun z hz => hz.trans (by ring))
  rw [gradientPairing, e1, gradient_mul hR hP]
  simp only [gradient, gradientPairing, Complex.ofReal_one, one_mul, map_add, map_mul,
    Complex.conj_ofReal]
  push_cast
  ring

/-- The two quarters in which the square gains a turn. -/
def quarterTurn (c : ℝ) (j : ℕ) : ℤ :=
  if (0 < c ↔ Odd j) then 1 else 0

/-- The circle of radius `r` in a chart. -/
def chartPoint (Ψ : OpenPartialHomeomorph S ℂ) (r θ : ℝ) : S :=
  Ψ.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- In the quarter `j` the sign of the product of the coordinates is that of the parity. -/
theorem sign_quarter (j : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo ((j : ℝ) * (π / 2)) ((j + 1 : ℕ) * (π / 2))) :
    0 < (-1 : ℝ) ^ j * (Real.cos θ * Real.sin θ) := by
  have h : 0 < (-1 : ℝ) ^ j * Real.sin (2 * θ) := by
    rw [← Real.sin_sub_nat_mul_pi]
    have h1 := hθ.1
    have h2 := hθ.2
    push_cast at h2
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_two_mul] at h
  linarith

/-- At the multiples of a right angle one of the two is zero and the other is not. -/
theorem cos_sin_axis (m : ℕ) :
    (Even m → Real.sin (m * (π / 2)) = 0 ∧ Real.cos (m * (π / 2)) ≠ 0) ∧
      (Odd m → Real.cos (m * (π / 2)) = 0 ∧ Real.sin (m * (π / 2)) ≠ 0) := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [show ((k + k : ℕ) : ℝ) * (π / 2) = (k : ℕ) * π by push_cast; ring, Real.sin_nat_mul_pi,
      Real.cos_nat_mul_pi]
    exact ⟨rfl, pow_ne_zero k (by norm_num)⟩
  · rintro ⟨k, rfl⟩
    rw [show ((2 * k + 1 : ℕ) : ℝ) * (π / 2) = π / 2 + (k : ℕ) * π by push_cast; ring,
      Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
    simp

/-- The argument of a number above the real axis, and below. -/
theorem abs_two_mul_arg_sub_pi {W : ℂ} :
    (0 < W.im → |2 * Complex.arg W - π - 2 * π * ((0 : ℤ) : ℝ)| < π) ∧
      (W.im < 0 → |2 * Complex.arg W - π - 2 * π * ((-1 : ℤ) : ℝ)| < π) := by
  constructor <;> intro hW <;> rw [abs_lt]
  · have h1 : 0 < Complex.arg W := (Complex.arg_nonneg_iff.2 hW.le).lt_of_ne fun e =>
      hW.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    have h2 : Complex.arg W < π := Complex.arg_lt_pi_iff.2 (Or.inr hW.ne')
    push_cast
    constructor <;> linarith
  · have h1 : Complex.arg W < 0 := Complex.arg_neg_iff.2 hW
    have h2 := Complex.neg_pi_lt_arg W
    push_cast
    constructor <;> linarith

/-- The turns at the ends of a quarter differ by the turn of the quarter. -/
theorem quarterTurn_eq (c : ℝ) (j : ℕ) :
    (if Even (j + 1) then (if 0 < c then (0 : ℤ) else -1) else (if Even j then 0 else -1)) -
      (if Even j then (if 0 < c then (0 : ℤ) else -1) else (if Even j then 0 else -1)) =
    quarterTurn c j := by
  rw [quarterTurn]
  by_cases hj : Even j <;> by_cases hc : 0 < c <;> simp [hj, hc, Nat.even_add_one]

/-- **The angles in the quarters.** -/
theorem eventually_quarter_angle (hV : IsContinuousField V) (hΨ : IsStraightening ⊤ x Ψ)
    (hh : ∀ᶠ y in 𝓝 x, h y = (Ψ y).re ^ 2 * (Ψ y).im ^ 2)
    (hre : fieldSlope (fun y => (Ψ y).re) V x ≠ 0) (him : fieldSlope (fun y => (Ψ y).im) V x ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j : ℕ,
      (∀ θ ∈ Ioo ((j : ℝ) * (π / 2)) ((j + 1 : ℕ) * (π / 2)),
        gradientPairing h V (chartPoint Ψ r θ) ≠ 0) ∧
      ∃ (A : ℝ → ℝ) (ja jb : ℤ),
        ContinuousOn A (Ioo ((j : ℝ) * (π / 2)) ((j + 1 : ℕ) * (π / 2))) ∧
        (∀ θ ∈ Ioo ((j : ℝ) * (π / 2)) ((j + 1 : ℕ) * (π / 2)),
          Complex.exp ((A θ : ℂ) * Complex.I) = gradientPairing h V (chartPoint Ψ r θ) ^ 2 /
            ‖gradientPairing h V (chartPoint Ψ r θ) ^ 2‖) ∧
        (∀ᶠ θ in 𝓝[>] ((j : ℝ) * (π / 2)), |A θ - 2 * π * ja| < π) ∧
        (∀ᶠ θ in 𝓝[<] (((j + 1 : ℕ) : ℝ) * (π / 2)), |A θ - 2 * π * jb| < π) ∧
        jb - ja = quarterTurn
          (fieldSlope (fun y => (Ψ y).re) V x * fieldSlope (fun y => (Ψ y).im) V x) j := by
  have hΨa := isStraightening_mem_maximalAtlas hΨ
  obtain ⟨hcre, hcim⟩ := contMDiffOn_coordinates hΨa
  set PA := gradientPairing (fun z => (Ψ z).re) V with hPA
  set PB := gradientPairing (fun z => (Ψ z).im) V with hPB
  have hAc : ContinuousOn PA Ψ.source :=
    continuousOn_gradientPairing hV Ψ.open_source (hcre.of_le (by simp))
  have hBc : ContinuousOn PB Ψ.source :=
    continuousOn_gradientPairing hV Ψ.open_source (hcim.of_le (by simp))
  set a := fieldSlope (fun y => (Ψ y).re) V x with ha
  set b := fieldSlope (fun y => (Ψ y).im) V x with hb
  have hxA : (PA x).re = a := re_gradientPairing _ _ _
  have hxB : (PB x).re = b := re_gradientPairing _ _ _
  have hV0 : V x ≠ 0 := fun h0 => hre (by simp [ha, fieldSlope, h0])
  have hneg : (conj (PA x) * PB x).im < 0 := by
    set M := fderiv ℝ (Ψ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) with hM
    set gr := chartGradient (fun z => (Ψ z).re) x with hgr
    set gp := chartGradient (fun z => (Ψ z).im) x with hgp
    obtain ⟨r1, p1⟩ := apply_chartGradient hΨa hΨ.mem_source (1 : ℂ)
    obtain ⟨r2, p2⟩ := apply_chartGradient hΨa hΨ.mem_source Complex.I
    simp only [← hgr, ← hgp, ← hM, mul_one, Complex.conj_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, mul_zero, zero_sub, Complex.conj_im, neg_neg] at r1 p1 r2 p2
    have hdet : (conj gr * gp).im = M.det := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
        ← r1, ← p1, ← r2, ← p2]
      ring
    have he : (conj (PA x) * PB x).im = -Complex.normSq (V x) * M.det := by
      rw [hPA, hPB, gradientPairing, gradientPairing, ← hgr, ← hgp, ← hdet]
      simp [Complex.normSq_apply]
      ring
    rw [he]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.2 (Complex.normSq_pos.2 hV0)) (det_pos_at hΨ)
  have hxs := hΨ.mem_source
  have hcA := hAc.continuousAt (Ψ.open_source.mem_nhds hxs)
  have hcB := hBc.continuousAt (Ψ.open_source.mem_nhds hxs)
  have hgood : ∀ᶠ y in 𝓝 x, y ∈ Ψ.source ∧
      gradientPairing h V y = ((2 * ((Ψ y).re * (Ψ y).im) : ℝ) : ℂ) *
        (((Ψ y).im : ℂ) * PA y + ((Ψ y).re : ℂ) * PB y) ∧
      (conj (PA y) * PB y).im < 0 ∧ 0 < a * (PA y).re ∧ 0 < b * (PB y).re := by
    have c1 : ContinuousAt (fun y => (conj (PA y) * PB y).im) x :=
      Complex.continuous_im.continuousAt.comp
        ((Complex.continuous_conj.continuousAt.comp hcA).mul hcB)
    have c2 : ContinuousAt (fun y => a * (PA y).re) x :=
      continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hcA)
    have c3 : ContinuousAt (fun y => b * (PB y).re) x :=
      continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hcB)
    filter_upwards [Ψ.open_source.mem_nhds hxs, eventually_pairing_eq hΨa hxs hh,
      c1.eventually (eventually_lt_nhds hneg),
      c2.eventually (eventually_gt_nhds (show 0 < a * (PA x).re by
        rw [hxA]; exact mul_self_pos.2 hre)),
      c3.eventually (eventually_gt_nhds (show 0 < b * (PB x).re by
        rw [hxB]; exact mul_self_pos.2 him))] with y h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  -- small circles
  have h0t : (0 : ℂ) ∈ Ψ.target := by rw [hΨ.target_eq]; exact mem_ball_self one_pos
  have hs0 : Ψ.symm 0 = x := by rw [← hΨ.map_self, Ψ.left_inv hxs]
  have hΨc : ContinuousAt Ψ.symm 0 := Ψ.continuousAt_symm h0t
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hΨc.tendsto.eventually (by rw [hs0]; exact hgood)).and (Ψ.open_target.eventually_mem h0t))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r
    (hr0 : 0 < r) (hr : r < ε) j
  set z : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hz
  have hzn : ∀ θ, dist (z θ) 0 < ε := fun θ => by
    rw [dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    exact hr
  have hzre : ∀ θ, (z θ).re = r * Real.cos θ := fun θ => by
    simp [hz, Complex.exp_ofReal_mul_I_re]
  have hzim : ∀ θ, (z θ).im = r * Real.sin θ := fun θ => by
    simp [hz, Complex.exp_ofReal_mul_I_im]
  have hΨz : ∀ θ, Ψ (chartPoint Ψ r θ) = z θ := fun θ => Ψ.right_inv (hball (hzn θ)).2
  have hyc : Continuous fun θ => chartPoint Ψ r θ :=
    Ψ.continuousOn_symm.comp_continuous (by fun_prop) fun θ => (hball (hzn θ)).2
  set R : ℝ → ℝ := fun θ => r * Real.cos θ
  set P : ℝ → ℝ := fun θ => r * Real.sin θ
  set E : ℝ → ℂ := fun θ => (P θ : ℂ) * PA (chartPoint Ψ r θ) +
    (R θ : ℂ) * PB (chartPoint Ψ r θ) with hE
  have hq : ∀ θ, gradientPairing h V (chartPoint Ψ r θ) = ((2 * (R θ * P θ) : ℝ) : ℂ) * E θ :=
    fun θ => by
      have e := (hball (hzn θ)).1.2.1
      rw [show Ψ.symm (z θ) = chartPoint Ψ r θ from rfl, hΨz, hzre, hzim] at e
      exact e
  set W : ℝ → ℂ := fun θ => Complex.I * ((R θ * a : ℝ) : ℂ) * E θ with hW
  have hRP : ∀ θ ∈ Ioo ((j : ℝ) * (π / 2)) ((j + 1 : ℕ) * (π / 2)),
      R θ ≠ 0 ∧ P θ ≠ 0 ∧ 0 < (-1 : ℝ) ^ j * (R θ * P θ) := fun θ hθ => by
    have hs := sign_quarter j hθ
    have hs' : 0 < (-1 : ℝ) ^ j * (R θ * P θ) := by
      rw [show R θ * P θ = r ^ 2 * (Real.cos θ * Real.sin θ) by simp only [R, P]; ring,
        mul_left_comm]
      exact mul_pos (pow_pos hr0 2) hs
    exact ⟨fun h0 => by simp [h0] at hs', fun h0 => by simp [h0] at hs', hs'⟩
  have hWim : ∀ θ, (W θ).im = R θ * a * (E θ).re := fun θ => by
    simp [hW]
  have hWre : ∀ θ, (W θ).re = -(R θ * a * (E θ).im) := fun θ => by
    simp [hW]
  have hslit : ∀ θ ∈ Ioo ((j : ℝ) * (π / 2)) ((j + 1 : ℕ) * (π / 2)),
      W θ ∈ Complex.slitPlane := fun θ hθ => by
    by_cases h0 : (W θ).im = 0
    swap
    · exact Complex.mem_slitPlane_iff.2 (Or.inr h0)
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    obtain ⟨hR0, -, -⟩ := hRP θ hθ
    obtain ⟨-, -, hc, hA0, -⟩ := (hball (hzn θ)).1
    have hEre : (E θ).re = 0 :=
      (mul_eq_zero.1 ((hWim θ).symm.trans h0)).resolve_left (mul_ne_zero hR0 hre)
    set A' := PA (chartPoint Ψ r θ)
    set B' := PB (chartPoint Ψ r θ)
    change (conj A' * B').im < 0 at hc
    change 0 < a * A'.re at hA0
    simp only [hE, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hEre
    rw [hWre]
    have hkey : (E θ).im * A'.re = R θ * (conj A' * B').im := by
      simp only [hE, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.conj_re, Complex.conj_im]
      linear_combination A'.im * hEre
    have hR2 : 0 < R θ ^ 2 := pow_two_pos_of_ne_zero hR0
    have hmul : (-(R θ * a * (E θ).im)) * A'.re ^ 2 =
        -(R θ ^ 2 * (a * A'.re) * (conj A' * B').im) := by
      linear_combination (-(R θ * a * A'.re)) * hkey
    have hpos : 0 < -(R θ ^ 2 * (a * A'.re) * (conj A' * B').im) :=
      neg_pos.2 (mul_neg_of_pos_of_neg (mul_pos hR2 hA0) hc)
    rw [← hmul] at hpos
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  have hne : ∀ θ ∈ Ioo ((j : ℝ) * (π / 2)) ((j + 1 : ℕ) * (π / 2)), E θ ≠ 0 := fun θ hθ h0 =>
    Complex.slitPlane_ne_zero (hslit θ hθ) (by simp [hW, h0])
  refine ⟨fun θ hθ => ?_, fun θ => 2 * Complex.arg (W θ) - π, ?_⟩
  · obtain ⟨h1, h2, -⟩ := hRP θ hθ
    rw [hq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero two_ne_zero (mul_ne_zero h1 h2)))
      (hne θ hθ)
  have hmem : ∀ θ, chartPoint Ψ r θ ∈ Ψ.source := fun θ => (hball (hzn θ)).1.1
  have hEc : Continuous E :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_sin)).mul
      (hAc.comp_continuous hyc hmem)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos)).mul
        (hBc.comp_continuous hyc hmem))
  have hRc : Continuous R := continuous_const.mul Real.continuous_cos
  have hPc : Continuous P := continuous_const.mul Real.continuous_sin
  have hWc : Continuous W := (continuous_const.mul
    (Complex.continuous_ofReal.comp (hRc.mul continuous_const))).mul hEc
  -- the turns at the two kinds of ends
  set je : ℕ → ℤ := fun m => if Even m then (if 0 < a * b then 0 else -1) else
    (if Even j then 0 else -1) with hje
  have hend : ∀ (m : ℕ) (l : Filter ℝ), l ≤ 𝓝 ((m : ℝ) * (π / 2)) →
      (∀ᶠ θ in l, θ ∈ Ioo ((j : ℝ) * (π / 2)) ((j + 1 : ℕ) * (π / 2))) →
      ∀ᶠ θ in l, |(2 * Complex.arg (W θ) - π) - 2 * π * (je m : ℝ)| < π := by
    intro m l hl hin
    set θ₀ := (m : ℝ) * (π / 2)
    have hEre : (E θ₀).re = P θ₀ * (PA (chartPoint Ψ r θ₀)).re +
        R θ₀ * (PB (chartPoint Ψ r θ₀)).re := by simp [hE]
    obtain ⟨-, -, -, hA0, hB0⟩ := (hball (hzn θ₀)).1
    change 0 < a * (PA (chartPoint Ψ r θ₀)).re at hA0
    change 0 < b * (PB (chartPoint Ψ r θ₀)).re at hB0
    have hab : a * b ≠ 0 := mul_ne_zero hre him
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨hsin, hcos⟩ := (cos_sin_axis m).1 hm
      have hR0 : R θ₀ ≠ 0 := mul_ne_zero hr0.ne' hcos
      have hP0 : P θ₀ = 0 := by simp [P, hsin, θ₀]
      have hb' : (PB (chartPoint Ψ r θ₀)).re ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hB0; exact lt_irrefl _ hB0
      have hval : (a * b) * (W θ₀).im =
          (a * R θ₀) ^ 2 * (b * (PB (chartPoint Ψ r θ₀)).re) := by
        rw [hWim, hEre, hP0]
        ring
      have hpos : 0 < (a * b) * (W θ₀).im := by
        rw [hval]
        exact mul_pos (pow_two_pos_of_ne_zero (mul_ne_zero hre hR0)) hB0
      have hev : ∀ᶠ θ in l, 0 < (a * b) * (W θ).im :=
        (((Complex.continuous_im.comp hWc).const_mul (a * b)).continuousAt.eventually
          (eventually_gt_nhds hpos)).filter_mono hl
      refine hev.mono fun θ hθ => ?_
      simp only [hje, if_pos hm]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [if_neg hlt.not_gt]
        exact abs_two_mul_arg_sub_pi.2 (neg_of_mul_pos_right hθ hlt.le)
      · rw [if_pos hgt]
        exact abs_two_mul_arg_sub_pi.1 (pos_of_mul_pos_right hθ hgt.le)
    · obtain ⟨hcos, hsin⟩ := (cos_sin_axis m).2 hm
      have hP0 : P θ₀ ≠ 0 := mul_ne_zero hr0.ne' hsin
      have hR0 : R θ₀ = 0 := by simp [R, hcos, θ₀]
      have hpos : 0 < a * P θ₀ * (E θ₀).re := by
        rw [hEre, hR0, zero_mul, add_zero, show a * P θ₀ * (P θ₀ *
          (PA (chartPoint Ψ r θ₀)).re) = P θ₀ ^ 2 * (a * (PA (chartPoint Ψ r θ₀)).re) by ring]
        exact mul_pos (pow_two_pos_of_ne_zero hP0) hA0
      have hev : ∀ᶠ θ in l, 0 < a * P θ * (E θ).re :=
        (((continuous_const.mul hPc).mul (Complex.continuous_re.comp hEc)).continuousAt.eventually
          (eventually_gt_nhds hpos)).filter_mono hl
      filter_upwards [hev, hin] with θ hθ hθI
      obtain ⟨-, hP1, hs⟩ := hRP θ hθI
      have hs2 : 0 < (-1 : ℝ) ^ j * (W θ).im := by
        have h1 := mul_pos hs hθ
        rw [show (-1 : ℝ) ^ j * (R θ * P θ) * (a * P θ * (E θ).re) =
          P θ ^ 2 * ((-1 : ℝ) ^ j * (W θ).im) by rw [hWim]; ring] at h1
        exact pos_of_mul_pos_right h1 (sq_nonneg _)
      simp only [hje, if_neg (Nat.not_even_iff_odd.2 hm)]
      rcases Nat.even_or_odd j with hj | hj
      · rw [if_pos hj]
        rw [hj.neg_one_pow, one_mul] at hs2
        exact abs_two_mul_arg_sub_pi.1 hs2
      · rw [if_neg (Nat.not_even_iff_odd.2 hj)]
        rw [hj.neg_one_pow] at hs2
        exact abs_two_mul_arg_sub_pi.2 (by linarith)
  refine ⟨je j, je (j + 1), ?_, fun θ hθ => ?_, ?_, ?_, ?_⟩
  · intro θ hθ
    exact ((continuousAt_const.mul ((Complex.continuousAt_arg (hslit θ hθ)).comp
      hWc.continuousAt)).sub continuousAt_const).continuousWithinAt
  · have hE0 := hne θ hθ
    obtain ⟨h1, h2, -⟩ := hRP θ hθ
    have hexp : Complex.exp (((2 * Complex.arg (W θ) - π : ℝ) : ℂ) * Complex.I) =
        -(W θ / ‖W θ‖) ^ 2 := by
      rw [← HeegaardFloer.ModelDisk.exp_arg_mul_I (Complex.slitPlane_ne_zero (hslit θ hθ)),
        ← Complex.exp_nat_mul, show (((2 * Complex.arg (W θ) - π : ℝ) : ℂ) * Complex.I) =
        ((2 : ℕ) : ℂ) * ((Complex.arg (W θ) : ℂ) * Complex.I) - (π : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    rw [hexp, hq, hW]
    have hR' : (R θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
    have hP' : (P θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hre
    have hnE : (‖E θ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hE0)
    have hsq : ∀ c : ℝ, ((|c| : ℝ) : ℂ) ^ 2 = (c : ℂ) ^ 2 := fun c => by
      rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    simp only [mul_pow, div_pow, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.I_sq, Complex.ofReal_mul, Complex.ofReal_pow, hsq]
    field_simp
  · exact hend j _ nhdsWithin_le_nhds (Ioo_mem_nhdsGT (by
      push_cast
      linarith [Real.pi_pos]))
  · exact hend (j + 1) _ nhdsWithin_le_nhds (Ioo_mem_nhdsLT (by
      push_cast
      linarith [Real.pi_pos]))
  · exact quarterTurn_eq _ j

end BorderedFloer.Strips.Adjunction

end
