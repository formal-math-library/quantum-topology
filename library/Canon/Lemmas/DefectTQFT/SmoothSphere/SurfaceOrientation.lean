/-
The orientation of a decorated sphere in a plane chart.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.IsoIsotopic
import Canon.Lemmas.DefectTQFT.SmoothSphere.Basic
import Canon.Lemmas.TQFT.Defect.DefectSphere

/-!
# The orientation of a decorated sphere

A decorated sphere is a sphere, and the signs of its triangles are the local degrees of their
barycentric coordinates in a plane chart of the whole sphere.

## Main results

* `DefectTQFT.StratifiedComplex.exists_positiveChart`
* `DefectTQFT.StratifiedComplex.hasLocalDegree_simplexCoords`
-/

open Finset DefectTQFT.RTDefect FurtherNotions.RTDefect SignedModel Topology
open OrientedStratified.PlanePiece
open scoped ComplexConjugate OnePoint

universe u

noncomputable section

namespace DefectTQFT.StratifiedComplex

/-- Every point of the sphere is moved to infinity by a homeomorphism. -/
theorem exists_homeomorph_eq_infty (w : OnePoint ℂ) : ∃ m : OnePoint ℂ ≃ₜ OnePoint ℂ, m w = ∞ := by
  induction w using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl⟩
  | coe z =>
    refine ⟨(Homeomorph.addRight (-z)).onePointCongr.trans
      OrientedStratified.DefectSphere.flipSphere, ?_⟩
    change OrientedStratified.DefectSphere.flipFun ((z + -z : ℂ) : OnePoint ℂ) = ∞
    rw [add_neg_cancel]
    exact OrientedStratified.DefectSphere.flipFun_zero

variable {D : DefectData.{u} 3} {S : StratifiedComplex D.Label 1}

/-- A decorated sphere has a plane chart with a vertex at infinity to which the plane charts at the
vertices have the local sign one. -/
theorem exists_positiveChart (hS : IsDefectSphere D.adjacency (i := 0) S) :
    ∃ c : S.Space ≃ₜ OnePoint ℂ, (∃ v, S.support (c.symm ∞).1 = {v}) ∧
      ∀ (z : ℂ) (v : ℕ) (C : CyclicOrder (S.link v)), 0 < (c.symm z).1 v →
        Complex.localSign (fun w : ℂ => starMap C (c.symm w)) z = 1 := by
  obtain ⟨c₀⟩ := nonempty_homeomorph_onePoint hS
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (c₀.symm ∞).2.2.2.1
  have hv := mem_vertices_of_mem (c₀.symm ∞).2.2.2.1 hv
  let x₀ : S.Space := ⟨_, single_mem_points hv⟩
  have hx₀ : S.support x₀.1 = {v} := by
    ext i
    rw [← ne_zero_iff_mem_support]
    simp [x₀, Pi.single_apply]
  obtain ⟨m, hm⟩ := exists_homeomorph_eq_infty (c₀ x₀)
  have hc₁ : (c₀.trans m).symm ∞ = x₀ := (c₀.trans m).symm_apply_eq.2 hm.symm
  generalize c₀.trans m = c₁ at hc₁
  obtain ⟨ε, hε⟩ := exists_localSign_starMap hS c₁
  by_cases h₁ : ε = 1
  · exact ⟨c₁, ⟨v, hc₁ ▸ hx₀⟩, fun z v C hz => (hε z v C hz).trans h₁⟩
  refine ⟨c₁.trans Complex.conjCLE.toHomeomorph.onePointCongr, ⟨v, ?_⟩, fun z v C hz => ?_⟩
  · change S.support (c₁.symm ∞).1 = {v}
    rw [hc₁, hx₀]
  · change 0 < (c₁.symm (conj z : ℂ)).1 v at hz
    change Complex.localSign ((fun w : ℂ => starMap C (c₁.symm w)) ∘ fun w => conj w) z = 1
    have hj : IsOpenEmbedding fun z : ℂ => c₁.symm z :=
      c₁.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
    have h : Complex.localSign (fun w : ℂ => conj w) z = -1 :=
      if_neg (Complex.not_isOrientationPreservingAt_conj (isOrientationPreservingAt_id z))
    rw [Complex.localSign_comp (k := fun w : ℂ => starMap C (c₁.symm w)) isOpen_univ
      Complex.continuous_conj.continuousOn (starRingEnd ℂ).injective.injOn
      (isOpen_lt continuous_const (((continuous_apply v).comp continuous_subtype_val).comp
        hj.continuous)) ((continuous_starMap C).comp hj.continuous).continuousOn
      (fun w hw w' hw' h => hj.injective (injOn_starMap C hw hw' h)) (Set.mem_univ z) hz, h,
      (Complex.localSign_eq_one_or _ _).resolve_left fun h => h₁ ((hε _ v C hz).symm.trans h)]
    norm_num

/-- Near a point where a map of the plane is injective, its local sign is its local degree. -/
theorem hasLocalDegree_of_localSign {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn φ U) (hi : Set.InjOn φ U) {z : ℂ} (hz : z ∈ U) {σ : ℤˣ}
    (h : Complex.localSign φ z = sign σ) :
    HasLocalDegree σ (toFin ∘ φ ∘ toFin.symm) (toFin z) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · have h₁ : IsOrientationPreservingAt φ z := by
      by_contra h'
      rw [Complex.localSign, if_neg h', sign_one] at h
      norm_num at h
    exact ⟨ContinuousLinearEquiv.refl ℝ _, by simp [sign_one, ContinuousLinearMap.det],
      h₁.conj toFin⟩
  · have h₁ : IsOrientationPreservingAt (fun w => conj (φ w)) z :=
      (Complex.isOrientationPreservingAt_or_conj hU hc hi hz).resolve_left fun h' => by
        rw [Complex.localSign, if_pos h'] at h
        norm_num [sign] at h
    refine ⟨(toFin.symm.trans Complex.conjCLE).trans toFin, ?_,
      (h₁.conj toFin).congr (.of_forall fun w => ?_)⟩
    · have h : ((toFin.symm.trans Complex.conjCLE).trans toFin :
          (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ).det = -1 := by
        refine (LinearMap.det_conj (Complex.conjCLE : ℂ →ₗ[ℝ] ℂ) toFin.toLinearEquiv).trans ?_
        exact Complex.det_conjAe
      rw [h]
      norm_num [sign]
    · simp
      rfl

/-- The sign of a triangle is the local degree of its barycentric coordinates. -/
theorem hasLocalDegree_simplexCoords {c : S.Space ≃ₜ OnePoint ℂ} {v : ℕ}
    (C : CyclicOrder (S.link v)) {s : Finset ℕ} (hs : s.card = 2 + 1) (hv : v ∈ s) {z : ℂ}
    (hz : S.support (c.symm z).1 = s)
    (hc : Complex.localSign (fun w : ℂ => starMap C (c.symm w)) z = 1) :
    HasLocalDegree (S.orient s) (fun u => simplexCoords hs (c.symm (toFin.symm u : ℂ)).1)
      (toFin z) := by
  have hsf : s ∈ S.faces := hz ▸ (c.symm z).2.2.2.1
  have ho (i) : s.orderEmbOfFin hs i ∈ s := s.orderEmbOfFin_mem hs i
  have hx (i : ℕ) : Continuous fun w : ℂ => (c.symm w).1 i := ((continuous_apply i).comp
    continuous_subtype_val).comp (c.symm.continuous.comp OnePoint.continuous_coe)
  let φ : ℂ → ℂ := fun w => toFin.symm (simplexCoords hs (c.symm w).1)
  let U : Set ℂ := {w | S.support (c.symm w).1 = s}
  have hφ (w : ℂ) : (φ w).re = (c.symm w).1 (s.orderEmbOfFin hs 1) ∧
      (φ w).im = (c.symm w).1 (s.orderEmbOfFin hs 2) := ⟨rfl, rfl⟩
  have hU : IsOpen U := by
    have h : U = ⋂ i ∈ s, {w : ℂ | (c.symm w).1 i ≠ 0} := by
      ext w
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, ne_zero_iff_mem_support]
      refine ⟨fun h i hi => h ▸ hi, fun h => (eq_of_subset_of_card_le h ?_).symm⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (c.symm w).2.2.2.1)
      have := S.card_le hy
      have := y.1.isLt
      omega
    rw [h]
    exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (hx i) continuous_const
  have hφc : Continuous φ := toFin.symm.continuous.comp (continuous_pi fun i => hx _)
  let p : Fin 3 → S.Space := fun i => ⟨_, single_mem_points (mem_vertices_of_mem hsf (ho i))⟩
  have hsum (F : ℕ → ℝ) : ∑ v ∈ s, F v = ∑ i, F (s.orderEmbOfFin hs i) := by
    conv_lhs => rw [← map_orderEmbOfFin_univ s hs, sum_map]
    rfl
  have hw {w : ℂ} (hw : w ∈ U) : (c.symm w).1 = ∑ i, weights (φ w) i • (p i).1 := by
    have h : weights (φ w) = fun i => (c.symm w).1 (s.orderEmbOfFin hs i) := by
      have h := (hsum _).symm.trans
        (sum_eq_one S (c.symm w) (subset_vertexFinset hsf) (le_of_eq hw))
      rw [Fin.sum_univ_three] at h
      funext i
      fin_cases i
      · simp only [weights, hφ, Fin.zero_eta, Matrix.cons_val]
        linarith
      · rfl
      · rfl
    rw [h]
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p]
    rw [← hsum fun u => (c.symm w).1 u * (Pi.single u (1 : ℝ) : ℕ → ℝ) v]
    by_cases hv : v ∈ s
    · simp [Pi.single_apply, hv]
    · simp [Pi.single_apply, hv, eq_zero_of_support_subset _ (le_of_eq hw) hv]
  have hφi : Set.InjOn φ U := fun w h w' h' he => OnePoint.coe_injective <| c.symm.injective <|
    Subtype.ext (by rw [hw h, hw h', he])
  have hps (i) : S.support (p i).1 ⊆ s := fun v hv => by
    by_contra hvs
    exact (mem_filter.1 hv).2 (Pi.single_eq_of_ne (ne_of_mem_of_not_mem (ho i) hvs).symm _)
  have hp : frameDet s hs (fun i => (p i).1) = 1 := by
    refine (congrArg Matrix.det ?_).trans Matrix.det_one
    ext i j
    simp [p, Pi.single_apply, Matrix.one_apply, eq_comm]
  -- the chart at the vertex is affine on the triangle
  let T : ℂ → ℂ := fun w => starMap C (p 0) + w.re * (starMap C (p 1) - starMap C (p 0)) +
    w.im * (starMap C (p 2) - starMap C (p 0))
  have hT : (fun w : ℂ => starMap C (c.symm w)) =ᶠ[𝓝 z] T ∘ φ := by
    filter_upwards [hU.mem_nhds hz] with w hwU
    have e : starMap C (c.symm w) = ∑ i, (weights (φ w) i : ℂ) * starMap C (p i) := by
      simp only [starMap, hw hwU, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by
        push_cast
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [e]
    simp only [weights, Fin.sum_univ_three, Matrix.cons_val, T, Function.comp_apply]
    push_cast
    ring
  have hf := starMap_frame C hs hsf hv p hps
  rw [hp, mul_one] at hf
  have hθ := Real.sin_pos_of_pos_of_lt_pi (angle_pos_lt C).1 (angle_pos_lt C).2
  have hd := mul_ne_zero hθ.ne' (by simp : ((S.orient s : ℤ) : ℝ) ≠ 0)
  have hTi : Function.Injective T := fun w w' h => by
    have h' := hf ▸ hd
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    simp only [T, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      at h₁ h₂
    refine Complex.ext (mul_right_cancel₀ h' ?_) (mul_right_cancel₀ h' ?_)
    · linear_combination (starMap C (p 2) - starMap C (p 0)).im * h₁ -
        (starMap C (p 2) - starMap C (p 0)).re * h₂
    · linear_combination (starMap C (p 1) - starMap C (p 0)).re * h₂ -
        (starMap C (p 1) - starMap C (p 0)).im * h₁
  have h₁ := localSign_affine_pos (a := starMap C (p 0)) (hf ▸ hd) (φ z)
  rw [Complex.localSign_congr hT, Complex.localSign_comp hU hφc.continuousOn hφi isOpen_univ
    (by fun_prop) hTi.injOn hz (Set.mem_univ _)] at hc
  refine (congrFun (congrArg _ (funext fun u => ?_)) _).mp
    (hasLocalDegree_of_localSign hU hφc.continuousOn hφi hz (σ := S.orient s) ?_)
  · exact toFin.apply_symm_apply _
  · rw [hf] at h₁
    change 0 < Complex.localSign T (φ z) * _ at h₁
    rcases Complex.localSign_eq_one_or T (φ z) with h | h <;>
      rcases Int.units_eq_one_or (S.orient s) with h' | h' <;> rw [h, h'] at h₁ <;>
        rw [h] at hc <;> norm_num [h', sign] at h₁ hc ⊢ <;> linarith

end DefectTQFT.StratifiedComplex

end
