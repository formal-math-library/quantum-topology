/-
The orientation of a parametrised boundary read in the preferred charts.
-/
import Canon.BorderedFloer.BorderedManifold
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonCharts
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Sutured.DiagramOfField.Frames

/-!
# Parametrised boundaries and orientation

A parametrisation of the boundary preserves orientation in the sense of winding numbers exactly
when, read in the polygon coordinates at the centre, it preserves the orientation of the boundary
as an oriented surface; where it is differentiable, an inward vector with the images of `I` and
`1` is then a positive frame.

## Main results

* `BorderedFloer.isOrientationPreservingAt_iff_exists_winding`
* `BorderedFloer.map_orientation_eq_iff_det`
* `BorderedFloer.preservesBoundaryOrientation_iff`
* `BorderedFloer.isPositiveFrame_of_preservesOrientationAt`
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Metric Function Module Manifold.BoundaryStatement
  Manifold.BoundaryChartChange

noncomputable section

namespace BorderedFloer

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two continuous arguments of the same loop make the same number of turns. -/
theorem sub_eq_sub_of_exp_eq {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (a t) = Circle.exp (b t)) :
    a 1 - a 0 = b 1 - b 0 := by
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ m : ℤ, a t - b t = m * (2 * π) := fun t ht => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h t ht)
    exact ⟨m, by rw [hm]; ring⟩
  obtain ⟨m, hm⟩ := hint 0 (by simp)
  obtain ⟨n, hn⟩ := hint 1 (by simp)
  suffices hmn : m = n by subst hmn; linarith
  by_contra hne
  have hmid : (((min m n : ℤ) : ℝ) + 1 / 2) * (2 * π) ∈ uIcc (a 0 - b 0) (a 1 - b 1) := by
    rw [hm, hn]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (m : ℝ) + 1 ≤ n := mod_cast hlt
      rw [min_eq_left hlt.le]
      exact mem_uIcc.2 (.inl ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
    · have : (n : ℝ) + 1 ≤ m := mod_cast hlt
      rw [min_eq_right hlt.le]
      exact mem_uIcc.2 (.inr ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  obtain ⟨t, ht, he⟩ := intermediate_value_uIcc
    (f := fun t => a t - b t) (by rw [uIcc_of_le zero_le_one]; exact ha.sub hb) hmid
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨j, hj⟩ := hint t ht
  have h2 : ((min m n : ℤ) : ℝ) + 1 / 2 = j :=
    mul_right_cancel₀ Real.two_pi_pos.ne' (he.symm.trans hj)
  have h3 : ((2 * min m n + 1 : ℤ) : ℝ) = ((2 * j : ℤ) : ℝ) := by push_cast at h2 ⊢; linarith
  have h4 := Int.cast_injective h3
  omega

/-- An injective continuous map of the plane preserves orientation at the origin exactly when its
small loops about the value there make one positive turn. -/
theorem isOrientationPreservingAt_iff_exists_winding {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) (h0 : (0 : ℂ) ∈ U) :
    IsOrientationPreservingAt g 0 ↔ ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ, ∃ θ : ℝ → ℝ, Continuous θ ∧
      θ 1 - θ 0 = 2 * π ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        let v := g ((r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)) - g 0
        v ≠ 0 ∧ v = (‖v‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
  have key : ∀ {g : ℂ → ℂ}, IsOrientationPreservingAt g 0 → ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ,
      ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 1 - θ 0 = 2 * π ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        let v := g ((r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)) - g 0
        v ≠ 0 ∧ v = (‖v‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := fun {g} h => by
    obtain ⟨ε, hε, hr⟩ := h.exists_homotopic_id_circle
    refine ⟨ε, hε, fun r hr' => ?_⟩
    obtain ⟨hne, f, hf, hhom⟩ := hr r hr'.1 hr'.2
    obtain ⟨F, hF⟩ := Circle.exists_lift f
    refine ⟨fun t => F (2 * π * t), by fun_prop, ?_, fun t _ => ?_⟩
    · have h2 := Circle.lift_add_two_pi F.continuous hF 0
      rw [Circle.degree_eq_of_homotopic hhom, Circle.degree_id] at h2
      simp only [zero_add, Int.cast_one, one_mul] at h2
      simp [h2]
    · have h1 : (Circle.exp (2 * π * t) : ℂ) = Complex.exp ((2 * π * t : ℝ) * Complex.I) :=
        Circle.coe_exp _
      have h2 : (f (Circle.exp (2 * π * t)) : ℂ) =
          Complex.exp ((F (2 * π * t) : ℂ) * Complex.I) := by rw [← hF, Circle.coe_exp]
      have h3 := hne (Circle.exp (2 * π * t))
      have h4 := hf (Circle.exp (2 * π * t))
      simp only [zero_add, h1] at h3 h4
      rw [h2] at h4
      exact ⟨sub_ne_zero.2 h3, h4⟩
  refine ⟨key, fun ⟨δ, hδ, h⟩ => ?_⟩
  refine (Complex.isOrientationPreservingAt_or_conj hU hc hi h0).resolve_right fun h' => ?_
  obtain ⟨δ', hδ', hr'⟩ := key h'
  obtain ⟨r, hr⟩ : (Ioo (0 : ℝ) (min δ δ')).Nonempty := nonempty_Ioo.2 (lt_min hδ hδ')
  obtain ⟨a, ha, hat, hav⟩ := h r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  obtain ⟨b, hb, hbt, hbv⟩ := hr' r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  have := sub_eq_sub_of_exp_eq ha.continuousOn hb.neg.continuousOn fun t ht => ?_
  · simp only [hat, Pi.neg_apply] at this
    linarith [Real.pi_pos]
  obtain ⟨hv, ea⟩ := hav t ht
  obtain ⟨-, eb⟩ := hbv t ht
  rw [← map_sub, Complex.norm_conj] at eb
  have eb' := congrArg (starRingEnd ℂ) eb
  rw [Complex.conj_conj, map_mul, Complex.conj_ofReal, ← Complex.exp_conj] at eb'
  refine Circle.ext ?_
  rw [Circle.coe_exp, Circle.coe_exp]
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv))
    (ea.symm.trans (eb'.trans ?_))
  simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y}
  [cs : ChartedSpace E2 ((𝓡∂ 3).boundary Y)] [IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary Y)]
  {oB : Manifold.Orientation (𝓡 2) ((𝓡∂ 3).boundary Y)}

/-- The determinant of two vectors of the plane. -/
def planeDet (x y : E2) : ℝ := x 0 * y 1 - x 1 * y 0

/-- A coordinate vector followed by two vectors of the hyperplane. -/
theorem spaceDet_insertZero (u : E3) (x y : E2) :
    Sutured.spaceDet ![u, insertZero 3 x, insertZero 3 y] = u 0 * planeDet x y := by
  have h := Manifold.det_cons_insertZero (m := 2) u ![x, y]
  have h2 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![x, y] = x 0 * y 1 - x 1 * y 0 := by
    simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply]
    ring
  rw [h2] at h
  rw [planeDet]
  refine Eq.trans (congrArg _ ?_) h
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  fin_cases j <;> rfl

/-- **The oriented boundary in coordinates.**  A frame of the boundary is positive exactly when
its determinant has the sign opposite to that of the manifold. -/
theorem map_orientation_eq_iff_det (hcs : ChartsRestrict (n := 3) cs)
    (hoB : oB.IsBoundary Subtype.val o) (y : (𝓡∂ 3).boundary Y)
    (A : ℂ ≃ₗ[ℝ] TangentSpace (𝓡 2) y) :
    _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) y)
        ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
        (_root_.Orientation.map (Fin 2) A Complex.orientation) = oB.toFun y ↔
      o.sign Sutured.spaceBasis.orientation (y : Y) * planeDet (A 1) (A Complex.I) < 0 := by
  obtain ⟨-, -, -, -, hfr, hor⟩ := hoB
  set b : Basis (Fin (finrank ℝ E2)) ℝ (TangentSpace (𝓡 2) y) :=
    (Complex.basisOneI.map A).reindex
      ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
  have hb : b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) y)
      ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
      (_root_.Orientation.map (Fin 2) A Complex.orientation) := by
    have h1 : Complex.orientation = Complex.basisOneI.orientation := rfl
    rw [h1]
    exact (Basis.orientation_reindex _ _).trans (congrArg _ (Basis.orientation_map _ _))
  obtain ⟨c₀, hc0', hcs'', -⟩ := Manifold.exists_basis_neg_single_cons (m := 2)
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin b hfr
  let c : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡∂ 3) (y : Y)) := c₀
  have hc0 : (c (Fin.cast hfr 0) : E3) = -EuclideanSpace.single 0 1 := hc0'
  have hcs' : ∀ i, (c (Fin.cast hfr i.succ) : E3) = insertZero 3 (b i) := hcs''
  have hout : Manifold.IsOutwardPointing (𝓡∂ 3) (y : Y) (c (Fin.cast hfr 0)) :=
    (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨y.2, by rw [hc0]; simp⟩
  have hbc := hor y b c hout fun i => (hcs' i).trans
    (Manifold.BoundaryChart.mfderiv_subtypeVal (n := 3) cs hcs y _).symm
  refine Iff.trans ⟨fun h => hbc.1 (hb.trans h), fun h => hb.symm.trans (hbc.2 h)⟩ ?_
  have hb' : ∀ l : Fin 2, b (Fin.cast finrank_euclideanSpace_fin.symm l) =
      A (![(1 : ℂ), Complex.I] l) := fun l => by
    simp [b, Complex.coe_basisOneI, finCongr]
  let v₀ : Fin 3 → E3 :=
    ![-EuclideanSpace.single 0 1, insertZero 3 (A 1 : E2), insertZero 3 (A Complex.I : E2)]
  let v : Fin 3 → TangentSpace (𝓡∂ 3) (y : Y) := v₀
  have hv : ∀ i, c i = v (Fin.cast finrank_euclideanSpace_fin i) := fun i => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin (finrank ℝ E2 + 1), Fin.cast hfr j = i :=
      ⟨Fin.cast hfr.symm i, by simp⟩
    refine Fin.cases hc0 (fun l => ?_) j
    rw [hcs' l]
    obtain ⟨l, rfl⟩ : ∃ m : Fin 2, Fin.cast finrank_euclideanSpace_fin.symm m = l :=
      ⟨Fin.cast finrank_euclideanSpace_fin l, by simp⟩
    fin_cases l
    · exact congrArg (fun x : E2 => insertZero 3 x) (hb' 0)
    · exact congrArg (fun x : E2 => insertZero 3 x) (hb' 1)
  have hiff : c.orientation = o.toFun (y : Y) ↔ Sutured.IsPositiveFrame o (y : Y) v := by
    refine ⟨fun h => ⟨c, hv, h⟩, fun ⟨d, hd, hdo⟩ => ?_⟩
    obtain rfl : d = c := Basis.eq_of_apply_eq fun i => (hd i).trans (hv i).symm
    exact hdo
  refine hiff.trans ((Sutured.isPositiveFrame_iff_det _ _).trans ?_)
  change 0 < _ * Sutured.spaceDet v₀ ↔ _
  rw [show Sutured.spaceDet v₀ = (-EuclideanSpace.single 0 1 : E3) 0 *
    planeDet (A 1) (A Complex.I) from spaceDet_insertZero _ _ _]
  simp only [WithLp.ofLp_neg, Pi.neg_apply, PiLp.single_apply, if_true]
  constructor <;> intro h <;> linarith

/-- **A parametrisation of the boundary preserves orientation** exactly when it preserves that
of the oriented boundary at the centre. -/
theorem preservesBoundaryOrientation_iff [T2Space Y] {k : ℕ} {Z : PointedMatchedCircle k}
    (hcs : ChartsRestrict (n := 3) cs) (hoB : oB.IsBoundary Subtype.val o)
    (ψ : Z.Surface ≃ₜ (𝓡∂ 3).boundary Y) :
    PreservesBoundaryOrientation Z o (fun x => (ψ x : Y)) ↔
      _root_.Surface.PreservesOrientationAt oB (fun w => ψ (Z.planePoint w)) 0 := by
  set f : ℂ → (𝓡∂ 3).boundary Y := fun w => ψ (Z.planePoint w)
  have hfc : ContinuousOn f (ball 0 1) :=
    ψ.continuous.comp_continuousOn (Z.continuousOn_planePoint.mono ball_subset_closedBall)
  have hfi : InjOn f (ball 0 1) := fun a ha b hb e =>
    Z.eq_of_planePoint_eq (mem_ball_zero_iff.1 ha) (mem_ball_zero_iff.1 hb).le (ψ.injective e)
  set χ := extChartAt (𝓡 2) (f 0)
  obtain ⟨W, hW, hW0, hW1, hWs⟩ : ∃ W, IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ ball 0 1 ∧
      MapsTo f W χ.source :=
    ⟨_, hfc.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source _),
      ⟨mem_ball_self one_pos, mem_extChartAt_source _⟩, inter_subset_left, fun _ h => h.2⟩
  -- the chart of the boundary is the chart of the manifold
  have hread : ∀ q ∈ χ.source, (q : Y) ∈ (extChartAt (𝓡∂ 3) (f 0 : Y)).source ∧
      ∀ i : Fin 2, (χ q : E2) i = extChartAt (𝓡∂ 3) (f 0 : Y) q i.succ := fun q hq => by
    rw [extChartAt_source] at hq
    have h := (hcs.1 (f 0)).2 q hq
    refine ⟨?_, fun i => ?_⟩
    · rw [(hcs.1 (f 0)).1] at hq
      rw [extChartAt_source]
      exact hq
    · show (chartAt E2 (f 0) q : E2) i = _
      rw [show chartAt E2 (f 0) q = _ from h]
      rfl
  set G : ℂ → ℂ := fun w => ⟨(χ (f w) : E2) 0, (χ (f w) : E2) 1⟩
  have hGc : ContinuousOn G W := by
    have h : ContinuousOn (fun w => χ (f w)) W :=
      (continuousOn_extChartAt (f 0)).comp (hfc.mono hW1) hWs
    have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp_continuousOn h
    have h1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp_continuousOn h
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (h0.prodMk h1)
  have hGi : InjOn G W := fun a ha b hb e => by
    refine hfi (hW1 ha) (hW1 hb) (χ.injOn (hWs ha) (hWs hb) ?_)
    ext i
    fin_cases i
    exacts [congrArg Complex.re e, congrArg Complex.im e]
  set s := o.sign Sutured.spaceBasis.orientation (f 0 : Y)
  have hs : s = 1 ∨ s = -1 := by
    simp only [s, Manifold.Orientation.sign]
    split_ifs <;> simp
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, ((σ : ℤ) : ℝ) = -s :=
    hs.elim (fun h => ⟨-1, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
  -- the isomorphism of the plane with the tangent plane of positive sign
  let L : ℂ ≃ₗ[ℝ] E2 :=
    { toFun := fun z => !₂[z.re, -s * z.im]
      invFun := fun v => ⟨v 0, -s * v 1⟩
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun a b => by ext i; fin_cases i <;> simp; ring
      left_inv := fun z => by
        rcases hs with h | h <;> simp [h]
      right_inv := fun v => by
        ext i; fin_cases i <;> rcases hs with h | h <;> simp [h] }
  have hL : _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) (f 0))
      ((finCongr Complex.finrank_real_complex.symm).trans (finCongr L.finrank_eq))
      (_root_.Orientation.map (Fin 2) L Complex.orientation) = oB.toFun (f 0) := by
    refine (map_orientation_eq_iff_det hcs hoB _ L).2 ?_
    show s * ((1 : ℝ) * (-s * 1) - (-s * 0) * 0) < 0
    rcases hs with h | h <;> rw [h] <;> norm_num
  set Gs : ℂ → ℂ := fun w => L.symm (χ (f w))
  have hGs : ∀ w, Gs w = if σ = 1 then G w else conj (G w) := fun w => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at hσ <;>
      simp [Gs, G, L, Complex.ext_iff, ← hσ]
  have hPO : _root_.Surface.PreservesOrientationAt oB f 0 ↔ IsOrientationPreservingAt Gs 0 := by
    refine ⟨fun h => ?_, fun h => ⟨L, hL, h⟩⟩
    have hGsc : ContinuousOn Gs W := by
      simp only [funext hGs]
      split_ifs
      exacts [hGc, Complex.continuous_conj.comp_continuousOn hGc]
    have hGsi : InjOn Gs W := fun a ha b hb e =>
      hGi ha hb (by simp only [hGs] at e; split_ifs at e; exacts [e, (starRingEnd ℂ).injective e])
    refine (Complex.isOrientationPreservingAt_or_conj hW hGsc hGsi hW0).resolve_right fun h' => ?_
    refine BordismPresentation.not_preservesOrientationAt_conj h ?_
    rw [map_zero]
    refine ⟨(?_ : ℂ ≃ₗ[ℝ] E2), ?_, ?_⟩
    · exact L
    · simp only [comp_apply]
      rw [map_zero]
      exact hL
    · have h'' := h'.conj Complex.conjCLE
      simp only [map_zero] at h''
      refine h''.congr (Eventually.of_forall fun w => ?_)
      simp [Gs, χ, show Complex.conjCLE.symm w = conj w from rfl]
      rfl
  have hpolar : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ψ (PointedMatchedCircle.Surface.polar Z r t) =
      f ((r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)) := fun r hr t => by
    rw [Z.polar_eq_planePoint hr]
  have hy₀ : ψ (PointedMatchedCircle.Surface.polar Z 0 0) = f 0 := by
    simpa using hpolar 0 (by simp) 0
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW 0 hW0
  have hcoord : ∀ w ∈ W,
      (⟨(extChartAt (𝓡∂ 3) (f 0 : Y) (f w) - extChartAt (𝓡∂ 3) (f 0 : Y) (f 0)) 1,
        (extChartAt (𝓡∂ 3) (f 0 : Y) (f w) - extChartAt (𝓡∂ 3) (f 0 : Y) (f 0)) 2⟩ : ℂ) =
      G w - G 0 := fun w hw => by
    refine Complex.ext ?_ ?_ <;>
      simp only [G, Complex.sub_re, Complex.sub_im, PiLp.sub_apply]
    · rw [(hread _ (hWs hw)).2 0, (hread _ (hWs hW0)).2 0]; rfl
    · rw [(hread _ (hWs hw)).2 1, (hread _ (hWs hW0)).2 1]; rfl
  have hGsC : ContinuousOn Gs W := by
    simp only [funext hGs]
    split_ifs
    exacts [hGc, Complex.continuous_conj.comp_continuousOn hGc]
  have hGsI : InjOn Gs W := fun a ha b hb e =>
    hGi ha hb (by simp only [hGs] at e; split_ifs at e; exacts [e, (starRingEnd ℂ).injective e])
  rw [hPO, isOrientationPreservingAt_iff_exists_winding hW hGsC hGsI hW0]
  -- the sign of the basis of the chart
  have hbasis : ∀ b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡∂ 3) (f 0 : Y)),
      (∀ i : Fin 3, b (i.cast finrank_euclideanSpace_fin.symm) =
        (EuclideanSpace.single i (if i = 0 then -1 else 1) : E3)) →
      (σ = 1 ↔ b.orientation = o.toFun (f 0 : Y)) := fun b hb => by
    have hfr : Sutured.IsPositiveFrame o (f 0 : Y)
        (fun i => (EuclideanSpace.single i (if i = 0 then -1 else 1) : E3)) ↔
        b.orientation = o.toFun (f 0 : Y) := by
      refine ⟨fun ⟨d, hd, hdo⟩ => ?_, fun h => ⟨b, fun i => ?_, h⟩⟩
      · obtain rfl : d = b := Basis.eq_of_apply_eq fun i =>
          (hd i).trans (by simpa using (hb (Fin.cast finrank_euclideanSpace_fin i)).symm)
        exact hdo
      · simpa using hb (Fin.cast finrank_euclideanSpace_fin i)
    have hdet : Sutured.spaceDet
        (fun i => (EuclideanSpace.single i (if i = 0 then -1 else 1) : E3)) = -1 := by
      simp [Sutured.spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
    refine Iff.trans ?_ hfr
    refine Iff.trans ?_ (Sutured.isPositiveFrame_iff_det _ _).symm
    change _ ↔ 0 < _ * Sutured.spaceDet _
    rw [hdet]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at hσ <;>
      simp only [s] at hσ <;> constructor <;> intro h <;>
      first | linarith | trivial
  have hbasis' : ∀ b : Basis (Fin (finrank ℝ E3)) ℝ
      (TangentSpace (𝓡∂ 3) (ψ (PointedMatchedCircle.Surface.polar Z 0 0) : Y)),
      (∀ i : Fin 3, b (i.cast finrank_euclideanSpace_fin.symm) =
        (EuclideanSpace.single i (if i = 0 then -1 else 1) : E3)) →
      (σ = 1 ↔ b.orientation = o.toFun (ψ (PointedMatchedCircle.Surface.polar Z 0 0) : Y)) := by
    rw [hy₀]
    exact hbasis
  constructor
  · rintro ⟨b, ε, hb, hε, δ, hδ, hr⟩
    simp only [hy₀] at hr
    have hεσ : ε = σ := by
      have h : σ = 1 ↔ ε = 1 := (hbasis' b hb).trans hε.symm
      rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;>
        simp_all
    rw [hεσ] at hr
    refine ⟨min δ (min ρ 1), by positivity, fun r hr' => ?_⟩
    simp only [lt_min_iff, mem_Ioo] at hr'
    obtain ⟨-, θ, hθ, hθt, hθv⟩ := hr r ⟨hr'.1, hr'.2.1⟩
    refine ⟨fun t => ((σ : ℤ) : ℝ) * θ t, by fun_prop, ?_, fun t ht => ?_⟩
    · rw [← mul_sub, hθt, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    · have hw : (r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I) ∈ W := hρW <| by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg hr'.1.le]
        exact hr'.2.2.1
      obtain ⟨hv, he⟩ := hθv t ht
      simp only [hpolar r ⟨hr'.1.le, hr'.2.2.2.le⟩, hcoord _ hw] at hv he
      rcases Int.units_eq_one_or σ with hu | hu <;> subst hu <;> simp only [hGs] <;>
        simp only [if_true, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg,
          neg_mul, show (-1 : ℤˣ) ≠ 1 by decide, if_false, ← map_sub, Complex.norm_conj]
      · exact ⟨hv, he⟩
      · refine ⟨fun h => hv ((map_eq_zero _).1 h), ?_⟩
        conv_lhs => rw [he]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp
  · rintro ⟨δ, hδ, hr⟩
    obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ E3)) ℝ E3, ∀ i : Fin 3,
        b (i.cast finrank_euclideanSpace_fin.symm) =
          (EuclideanSpace.single i (if i = 0 then -1 else 1) : E3) := by
      refine ⟨((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.unitsSMul
        fun i => if i = 0 then -1 else 1).reindex (finCongr finrank_euclideanSpace_fin.symm),
        fun i => ?_⟩
      fin_cases i <;>
        simp [Basis.unitsSMul_apply, EuclideanSpace.basisFun_apply, Units.smul_def, ← PiLp.single_neg]
    simp only [PreservesBoundaryOrientation, hy₀]
    refine ⟨b, σ, hb, hbasis' b hb, min δ (min ρ 1), by positivity, fun r hr' => ?_⟩
    simp only [lt_min_iff, mem_Ioo] at hr'
    have hwm : ∀ t : ℝ, (r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I) ∈ W := fun t =>
      hρW <| by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg hr'.1.le]
        exact hr'.2.2.1
    refine ⟨fun t => ?_, ?_⟩
    · rw [hpolar r ⟨hr'.1.le, hr'.2.2.2.le⟩]
      exact (hread _ (hWs (hwm t))).1
    obtain ⟨θ, hθ, hθt, hθv⟩ := hr r ⟨hr'.1, hr'.2.1⟩
    refine ⟨fun t => ((σ : ℤ) : ℝ) * θ t, by fun_prop, by rw [← mul_sub, hθt], fun t ht => ?_⟩
    obtain ⟨hv, he⟩ := hθv t ht
    simp only [hpolar r ⟨hr'.1.le, hr'.2.2.2.le⟩, hcoord _ (hwm t)]
    rcases Int.units_eq_one_or σ with hu | hu <;> subst hu <;> simp only [hGs] at hv he <;>
      simp only [if_true, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg,
        neg_mul, show (-1 : ℤˣ) ≠ 1 by decide, if_false, ← map_sub, Complex.norm_conj] at hv he ⊢
    · exact ⟨hv, he⟩
    · refine ⟨fun h => hv (by rw [h, map_zero]), ?_⟩
      have he' := congrArg (starRingEnd ℂ) he
      rw [Complex.conj_conj, map_mul, Complex.conj_ofReal, ← Complex.exp_conj] at he'
      conv_lhs => rw [he']
      simp

/-- **An inward vector with the images of `I` and `1`.**  Where a parametrisation preserving the
orientation of the boundary is differentiable with bijective differential, they are a positive
frame of the manifold. -/
theorem isPositiveFrame_of_preservesOrientationAt (hcs : ChartsRestrict (n := 3) cs)
    (hoB : oB.IsBoundary Subtype.val o) {g : ℂ → (𝓡∂ 3).boundary Y} {z : ℂ}
    (h : _root_.Surface.PreservesOrientationAt oB g z)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) g z)
    (hb : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z))
    {u : E3} (hu : 0 < u 0) :
    Sutured.IsPositiveFrame o (g z : Y) (![u,
      insertZero 3 (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z Complex.I : E2),
      insertZero 3 (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z (1 : ℂ) : E2)] : Fin 3 → E3) := by
  obtain ⟨A, hA, hop⟩ := h
  let A' : ℂ ≃ₗ[ℝ] E2 := A
  let D : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z
  let L : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.ofBijective (D : ℂ →ₗ[ℝ] E2) hb).trans A'.symm
  have hder : HasFDerivAt (fun w => A.symm (extChartAt (𝓡 2) (g z) (g w)))
      (L.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) z := by
    have h1 : HasFDerivAt (fun w => extChartAt (𝓡 2) (g z) (g w)) D z := by
      have h2 := hg.hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        PartialEquiv.refl_symm, id, comp_id, modelWithCornersSelf_coe, range_id] at h2
      exact hasFDerivWithinAt_univ.1 h2
    exact (A'.symm.toContinuousLinearEquiv.hasFDerivAt.comp z h1).congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  have hdet : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) :=
    (lt_or_gt_of_ne (LinearEquiv.isUnit_det' L).ne_zero).resolve_left fun hneg =>
      not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hder hneg hop
  have hA' := (map_orientation_eq_iff_det hcs hoB (g z) A).1 hA
  have hexp : ∀ v : ℂ, D v = (L v).re • A' 1 + (L v).im • A' Complex.I :=
    fun v => by
    have hAL : A' (L v) = D v := A'.apply_symm_apply _
    rw [← hAL]
    show A' (L v) = (L v).re • A' 1 + (L v).im • A' Complex.I
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.re_add_im]
  have hL : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) =
      (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
    ring
  refine (Sutured.isPositiveFrame_iff_det _ _).2 ?_
  change 0 < _ * Sutured.spaceDet
    ![(u : E3), insertZero 3 (D Complex.I), insertZero 3 (D 1)]
  rw [spaceDet_insertZero, hexp 1, hexp Complex.I]
  change _ * planeDet (A' 1) (A' Complex.I) < 0 at hA'
  simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hA' ⊢
  have := mul_pos hu (mul_pos hdet (neg_pos.2 hA'))
  rw [hL] at this
  nlinarith [this]

end BorderedFloer
