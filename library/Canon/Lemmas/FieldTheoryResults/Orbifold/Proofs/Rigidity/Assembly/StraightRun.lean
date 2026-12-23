/-
Legs of pieces from traces that are straightened near their ports.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.RunLeg
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Shown
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.ShortLeg
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Upright

/-!
# Traces straightened near their ports

A framed curve in the prism over a square whose place and velocity are near those at a port, and
whose framing is near the segment between the front and the framing there, satisfies the open
conditions of a leg as the port does.  So a trace of a leg that is changed in such a window, with
a straight start, is a run of a leg.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_near_port`: the conditions hold near a port.
* `FieldTheoryResults.Orbifold.Rigidity.isLegRun_of_window`: a trace changed near its port is a run.
-/

open Set Filter Function RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The front in coordinates along a leg points to the side of its face. -/
theorem legVector_symm_front_zero (j : Fin 4) :
    (legVector j).symm (front 0) = Real.sqrt 2 • ((0, 0, faceSide j / 4) : ℝ × ℝ × ℝ) := by
  rw [← frameVector_one j 0, frameVector, ContinuousLinearEquiv.symm_apply_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  ring

/-- The derivative of a prism. -/
theorem fderiv_prism {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) (m v : ℝ × ℝ × ℝ) :
    fderiv ℝ (prism κ) m v = fderiv ℝ κ (m.1, m.2.1) (v.1, v.2.1) + v.2.2 • front 0 := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => (w.1, w.2.1)) horizontal m := horizontal.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => κ (w.1, w.2.1))
      ((fderiv ℝ κ (m.1, m.2.1)).comp horizontal) m :=
    (hκ.differentiable (by simp) (m.1, m.2.1)).hasFDerivAt.comp m h1
  have h3 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.2 • front 0)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (front 0)) m :=
    (hasFDerivAt_snd.comp _ hasFDerivAt_snd).smul_const _
  rw [show fderiv ℝ (prism κ) m = _ from (h2.add h3).fderiv]
  simp [horizontal_apply]

/-- The sign of a framing is not changed by a positive factor or a multiple of the velocity. -/
theorem det3_rescale (d s n : ℝ × ℝ × ℝ) (μ β c : ℝ) :
    det3 (μ • d) s (β • n + c • d) = μ * β * det3 d s n := by
  simp [det3]
  ring

variable {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {j : Fin 4}

/-- **Near a port the conditions of a leg hold** for places and velocities near those at the port
and framings near the segment between the front and the framing at the port. -/
theorem exists_near_port (hκ : ContDiff ℝ ∞ κ) {m₀ d₀ : ℝ × ℝ × ℝ} {ρ₀ : ℝ}
    (hmem : prism κ m₀ ∈ openTetrahedron)
    (hquarter : 0 < (legCoord j (prism κ m₀)).1 ∧ 0 < (legCoord j (prism κ m₀)).2.1)
    (happ : ((legVector j).symm (fderiv ℝ (prism κ) m₀ d₀)).2.2 < 0)
    (hfront : outward (isUpper j) * det3 ((legVector j).symm (fderiv ℝ (prism κ) m₀ d₀)) (sheet j)
      (0, 0, faceSide j / 4) < 0)
    (hframe : outward (isUpper j) * det3 ((legVector j).symm (fderiv ℝ (prism κ) m₀ d₀)) (sheet j)
      ((legVector j).symm (fderiv ℝ (prism κ) m₀ (ρ₀, 0, 1))) < 0) :
    ∃ ε > (0 : ℝ), ∀ (m d : ℝ × ℝ × ℝ) (r θ : ℝ), θ ∈ Icc (0 : ℝ) 1 → ‖m - m₀‖ < ε →
      ‖d - d₀‖ < ε → |r - θ * ρ₀| < ε → ∀ μ > (0 : ℝ), ∀ β > (0 : ℝ), ∀ c : ℝ,
        prism κ m ∈ openTetrahedron ∧
        (0 < (legCoord j (prism κ m)).1 ∧ 0 < (legCoord j (prism κ m)).2.1) ∧
        ((legVector j).symm (μ • fderiv ℝ (prism κ) m d)).2.2 < 0 ∧
        outward (isUpper j) * det3 ((legVector j).symm (μ • fderiv ℝ (prism κ) m d)) (sheet j)
          ((legVector j).symm
            (β • fderiv ℝ (prism κ) m (r, 0, 1) + c • fderiv ℝ (prism κ) m d)) < 0 ∧
        outward (isUpper j) * det3 ((legVector j).symm (μ • fderiv ℝ (prism κ) m d)) (sheet j)
          (0, 0, faceSide j / 4) < 0 := by
  set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := ((legVector j).symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    with hL
  set D : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := fderiv ℝ (prism κ)
  have hP : Continuous (prism κ) := (contDiff_prism hκ).continuous
  have hD : Continuous D := (contDiff_prism hκ).continuous_fderiv (by simp)
  have hC : Continuous (legCoord j) := (contDiff_legCoord j).continuous
  set S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ) := {x | prism κ x.1 ∈ openTetrahedron ∧
    0 < (legCoord j (prism κ x.1)).1 ∧ 0 < (legCoord j (prism κ x.1)).2.1 ∧
    (L (D x.1 x.2.1)).2.2 < 0 ∧
    outward (isUpper j) * det3 (L (D x.1 x.2.1)) (sheet j) (L (D x.1 (x.2.2, 0, 1))) < 0 ∧
    outward (isUpper j) * det3 (L (D x.1 x.2.1)) (sheet j) (0, 0, faceSide j / 4) < 0}
  have hd : Continuous fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ => L (D x.1 x.2.1) :=
    L.continuous.comp ((hD.comp continuous_fst).clm_apply continuous_snd.fst)
  have hn : Continuous fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ => L (D x.1 (x.2.2, 0, 1)) :=
    L.continuous.comp ((hD.comp continuous_fst).clm_apply
      (continuous_snd.snd.prodMk continuous_const))
  have hS : IsOpen S := by
    refine (isOpen_openTetrahedron.preimage (hP.comp continuous_fst)).inter ?_
    refine (isOpen_lt continuous_const (hC.comp (hP.comp continuous_fst)).fst).inter ?_
    refine (isOpen_lt continuous_const (hC.comp (hP.comp continuous_fst)).snd.fst).inter ?_
    refine (isOpen_lt hd.snd.snd continuous_const).inter ?_
    have hdet : ∀ w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ, Continuous w →
        Continuous fun x => outward (isUpper j) * det3 (L (D x.1 x.2.1)) (sheet j) (w x) :=
      fun w hw => by
        unfold det3
        fun_prop
    exact (isOpen_lt (hdet _ hn) continuous_const).inter
      (isOpen_lt (hdet _ continuous_const) continuous_const)
  set K := (fun θ : ℝ => ((m₀, d₀, θ * ρ₀) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ)) '' Icc 0 1
  have hKS : K ⊆ S := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨hmem, hquarter.1, hquarter.2, happ, ?_, hfront⟩
    have e : D m₀ (θ * ρ₀, 0, 1) = (1 - θ) • front 0 + θ • D m₀ (ρ₀, 0, 1) := by
      have h0 : D m₀ (0, 0, 1) = front 0 := by
        rw [fderiv_prism hκ]
        simp [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl]
      conv_rhs => rw [← h0, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
    show outward (isUpper j) * det3 (L (D m₀ d₀)) (sheet j) (L (D m₀ (θ * ρ₀, 0, 1))) < 0
    rw [e, map_add, map_smul, map_smul, show L (front 0) = _ from legVector_symm_front_zero j]
    have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
    refine lt_of_eq_of_lt (b := (1 - θ) * Real.sqrt 2 * (outward (isUpper j) *
      det3 (L (D m₀ d₀)) (sheet j) (0, 0, faceSide j / 4)) + θ * (outward (isUpper j) *
        det3 (L (D m₀ d₀)) (sheet j) (L (D m₀ (ρ₀, 0, 1))))) ?_ ?_
    · simp [det3]
      ring
    · rcases hθ.1.eq_or_lt with rfl | h0
      · rw [sub_zero, one_mul, zero_mul, add_zero]
        exact mul_neg_of_pos_of_neg hs hfront
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (sub_nonneg.2 hθ.2) hs.le) hfront.le) (mul_neg_of_pos_of_neg h0 hframe)
  obtain ⟨ε, hε, hεS⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    (show Continuous fun θ : ℝ => ((m₀, d₀, θ * ρ₀) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ) by
      fun_prop)).exists_thickening_subset_open hS hKS
  refine ⟨ε, hε, fun m d r θ hθ hm hd' hr μ hμ β hβ c => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hεS (Metric.mem_thickening_iff.2
    ⟨_, ⟨θ, hθ, rfl⟩, show dist (m, d, r) (m₀, d₀, θ * ρ₀) < ε by
      rw [dist_eq_norm, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_mk, Prod.norm_mk,
        Real.norm_eq_abs]
      exact max_lt hm (max_lt hd' hr)⟩)
  refine ⟨h1, ⟨h2, h3⟩, ?_, ?_, ?_⟩
  · show (L (μ • D m d)).2.2 < 0
    rw [map_smul]
    exact mul_neg_of_pos_of_neg hμ h4
  · show outward (isUpper j) * det3 (L (μ • D m d)) (sheet j)
      (L (β • D m (r, 0, 1) + c • D m d)) < 0
    rw [map_smul, map_add, map_smul, map_smul, det3_rescale, mul_left_comm]
    exact mul_neg_of_pos_of_neg (mul_pos hμ hβ) h5
  · show outward (isUpper j) * det3 (L (μ • D m d)) (sheet j) (0, 0, faceSide j / 4) < 0
    rw [map_smul]
    refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg hμ h6)
    simp [det3]
    ring

variable {h : ℝ × ℝ → ℝ} {γ f z ν : ℝ → ℝ × ℝ × ℝ}

/-- **A trace changed near its port is a run of a leg**: at every parameter it is either the
trace, framed as it up to the velocity, or in the window, where it satisfies the conditions of a
leg and is seen on the square only at its port; its start is straight and its end untouched. -/
theorem isLegRun_of_window (hh : IsRowMap h) (hγ : ContDiff ℝ ∞ γ)
    (htr : IsLegTrace (κ '' unitSquare) j 1 γ f)
    (hfin : ∀ᶠ u in 𝓝[≤] (1 : ℝ), γ u = leg j u ∧ f u = legFraming j u)
    (hz : ContDiff ℝ ∞ z) (hν : ContDiff ℝ ∞ ν)
    (hend : ∀ᶠ u in 𝓝 (1 : ℝ), z u = γ u ∧ ν u = f u)
    (hstart : ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ p 0 = 0 ∧ 0 < deriv p 0 ∧ ∀ᶠ v in 𝓝[≥] (0 : ℝ),
      z v = prism (κ ∘ rowMap h) (portLine j (p v)) ∧
        ∃ b > (0 : ℝ), ∃ c : ℝ, ν v = b • front 0 + c • deriv z v)
    (hfrontUp : outward (isUpper j) * det3 ((legVector j).symm (deriv z 0)) (sheet j)
      (0, 0, faceSide j / 4) < 0)
    (hcases : ∀ u ∈ Icc (0 : ℝ) 1,
      (0 < u ∧ z =ᶠ[𝓝 u] γ ∧ ∃ b > (0 : ℝ), ∃ c : ℝ, ν u = b • f u + c • deriv γ u) ∨
      (z u ∈ openTetrahedron ∧ (0 < (legCoord j (z u)).1 ∧ 0 < (legCoord j (z u)).2.1) ∧
        ((legVector j).symm (deriv z u)).2.2 < 0 ∧
        outward (isUpper j) * det3 ((legVector j).symm (deriv z u)) (sheet j)
          ((legVector j).symm (ν u)) < 0 ∧
        ∀ q ∈ unitSquare, frontView (z u) = frontView (κ q) →
          u = 0 ∧ q = rowMap h (portPoint j))) :
    IsLegRun (κ ∘ rowMap h) j z ν 1 := by
  have hc : ContDiff ℝ ∞ fun v => legCoord j (γ v) := (contDiff_legCoord j).comp hγ
  have hzd : ∀ u, deriv (fun v => legCoord j (z v)) u = (legVector j).symm (deriv z u) :=
    fun u => deriv_legCoord_comp j (hz.differentiable (by simp) u)
  have hold : ∀ u ∈ Icc (0 : ℝ) 1, derivWithin (fun v => legCoord j (γ v)) (Icc 0 1) u =
      (legVector j).symm (deriv γ u) := fun u hu =>
    ((hc.differentiable (by simp) u).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)).trans
      (deriv_legCoord_comp j (hγ.differentiable (by simp) u))
  have happ : ∀ u ∈ Icc (0 : ℝ) 1, ((legVector j).symm (deriv γ u)).2.2 < 0 := fun u hu => by
    rw [← hold u hu]
    exact htr.approach u hu
  -- the signs of all framings
  have hsign : ∀ u ∈ Icc (0 : ℝ) 1, ((legVector j).symm (deriv z u)).2.2 < 0 ∧
      outward (isUpper j) * det3 ((legVector j).symm (deriv z u)) (sheet j)
        ((legVector j).symm (ν u)) < 0 := fun u hu => by
    rcases hcases u hu with ⟨-, hev, b, hb, c, e⟩ | ⟨-, -, h3, h4, -⟩
    · rw [hev.deriv_eq, e]
      refine ⟨happ u hu, ?_⟩
      set d := (legVector j).symm (deriv γ u)
      have hn : outward (isUpper j) * det3 d (sheet j) ((legVector j).symm (f u)) < 0 := by
        rcases hu.2.lt_or_eq with h1 | rfl
        · have := htr.framed u ⟨hu.1, h1⟩
          rw [hold u hu, (hasFDerivAt_legCoord j _).fderiv] at this
          exact this
        · have h1 := hfin.self_of_nhdsWithin self_mem_Iic
          have h2 : (legVector j).symm (f 1) = faceFraming j := by
            have e1 := fderiv_legCoord_legFraming j
            rw [(hasFDerivAt_legCoord j _).fderiv] at e1
            rw [h1.2]
            exact e1
          rw [h2]
          exact det3_sheet_faceFraming j (happ 1 hu)
      rw [map_add, map_smul, map_smul, ← one_smul ℝ d]
      refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg hb hn)
      simp [det3]
      ring
    · exact ⟨h3, h4⟩
  refine ⟨one_pos, ⟨univ, isOpen_univ, subset_univ _, hz.contDiffOn, hν.contDiffOn⟩, hstart,
    ⟨id, contDiff_id, rfl, by simp, ?_⟩, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu q hq e => ?_, fun u hu r hr => ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hend, hfin] with u hu hu'
    exact ⟨hu.1.trans hu'.1, 1, one_pos, 0, by simp [hu.2, hu'.2]⟩
  · rcases hcases u (Ico_subset_Icc_self hu) with ⟨-, hev, -⟩ | ⟨h1, -⟩
    · rw [hev.self_of_nhds]
      exact htr.mem u hu
    · exact h1
  · rcases hcases u hu with ⟨-, hev, -⟩ | ⟨-, h2, -⟩
    · rw [hev.self_of_nhds]
      exact htr.quarter u hu
    · exact h2
  · have hd : HasDerivAt (fun v => (legCoord j (z v)).2.2)
        (deriv (fun v => legCoord j (z v)) u).2.2 u :=
      (((contDiff_legCoord j).comp hz).differentiable (by simp) u).hasDerivAt.snd.snd
    rw [hd.deriv, hzd u]
    exact (hsign u hu).1
  · rcases hcases u hu with ⟨hu0, hev, -⟩ | ⟨-, -, -, -, h5⟩
    · rw [hev.self_of_nhds] at e ⊢
      rcases htr.beside u hu _ (mem_image_of_mem κ (hh.rowMap_mem hq)) e with ⟨h0, -⟩ | hlt
      · exact absurd h0 hu0.ne'
      · exact Or.inr fun q' hq' => hlt _ (mem_image_of_mem κ (hh.rowMap_mem hq'))
    · obtain ⟨h0, hrow⟩ := h5 _ (hh.rowMap_mem hq) e
      obtain ⟨x, y⟩ := q
      obtain ⟨ex, ey⟩ := Prod.ext_iff.1 hrow
      have hyl : y = level (isUpper j) := ey
      subst hyl
      exact Or.inl ⟨h0, Prod.ext ((hh.strictMonoOn hq.2).injOn hq.1 (portPoint_mem j).1 ex) rfl⟩
  · rw [hzd u, (hasFDerivAt_legCoord j _).fderiv]
    obtain ⟨h1, h2⟩ := hsign u hu
    exact linearIndependent_of_det3_neg hr h2 (det3_sheet_faceFraming j h1)
  · rw [hzd 0]
    exact hfrontUp

end FieldTheoryResults.Orbifold.Rigidity

end
