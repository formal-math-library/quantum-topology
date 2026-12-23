/-
Seifert surfaces of knots given by an equation and an inequality.
-/
import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.SeifertLevelSet
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Seifert surfaces from half-levels

Let `g` and `h` be smooth functions on space, such that `g` is regular at the points of the
half-level `{h ≥ 0, g = 0}` and the two functions are independent at those of its edge
`{h = 0, g = 0}`.  If the half-level is compact and its edge is a knot, then the component of the
half-level at the knot is a Seifert surface of the knot.

## Main results

* `Canon.SeifertSurface.exists_carrier_eq_component`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Gradient RealInnerProductSpace Matrix

namespace Canon

variable {g h : EuclideanSpace ℝ (Fin 3) → ℝ} {p x₀ : EuclideanSpace ℝ (Fin 3)}

/-- Near each of its points a component of a regular half-level is the whole half-level. -/
theorem exists_isOpen_component_halfLevel (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hreg : ∀ v, 0 ≤ h v → g v = 0 → fderiv ℝ g v ≠ 0)
    (htr : ∀ v, h v = 0 → g v = 0 → Surjective fun u => (fderiv ℝ h v u, fderiv ℝ g v u))
    (hp : p ∈ connectedComponentIn {y | 0 ≤ h y ∧ g y = 0} x₀) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ connectedComponentIn {y | 0 ≤ h y ∧ g y = 0} x₀ ∩ U =
      {y | 0 ≤ h y ∧ g y = 0} ∩ U := by
  obtain ⟨h0, g0⟩ := connectedComponentIn_subset _ _ hp
  obtain h0 | h0 := h0.eq_or_lt
  · obtain ⟨v, hv⟩ := htr p h0.symm g0 (0, 1)
    obtain ⟨w, hw⟩ := htr p h0.symm g0 (1, 0)
    rw [Prod.mk.injEq] at hv hw
    obtain ⟨φ, -, hpφ, hφ, -⟩ := Knot.isSurfaceWithEdgeAt_of_levelSet
      (F := {y | 0 ≤ h y ∧ g y = 0}) (C := {y | g y = 0 ∧ h y = 0}) isOpen_univ (mem_univ p)
      hg.contMDiff.contMDiffOn hh.contMDiff.contMDiffOn (v := v) (w := w)
      (by rw [mfderiv_eq_fderiv]; exact hv.2.trans_ne (one_ne_zero (α := ℝ)))
      (by rw [mfderiv_eq_fderiv]; exact hw.2)
      (by rw [mfderiv_eq_fderiv]; exact hw.1.trans_ne (one_ne_zero (α := ℝ)))
      (by rw [inter_univ, inter_univ]; exact Set.ext fun _ => and_comm) rfl
    exact Knot.exists_isOpen_connectedComponentIn_inter_eq Knot.convex_halfPlane hpφ hp hφ
  · obtain ⟨φ, -, hpφ, hφ⟩ := Knot.isSurfaceAt_of_levelSet (F := {y | 0 ≤ h y ∧ g y = 0})
      (isOpen_lt continuous_const hh.continuous) (show p ∈ {y | 0 < h y} from h0)
      hg.contMDiff.contMDiffOn (by rw [mfderiv_eq_fderiv]; exact hreg p h0.le g0)
      (Set.ext fun _ => ⟨fun q => ⟨q.1.2, q.2⟩, fun q => ⟨⟨q.2.le, q.1⟩, q.2⟩⟩)
    exact Knot.exists_isOpen_connectedComponentIn_inter_eq Knot.convex_plane hpφ hp hφ

/-- If `n` is orthogonal to `u` and `w`, and `a` to `w` alone, then `a` is not orthogonal to the
cross product of `n` and `w`. -/
theorem inner_crossProduct_ne_zero {a n w u : EuclideanSpace ℝ (Fin 3)} (hau : ⟪a, u⟫ ≠ 0)
    (haw : ⟪a, w⟫ = 0) (hnu : ⟪n, u⟫ = 0) (hnw : ⟪n, w⟫ = 0) (hn : n ≠ 0) (hw : w ≠ 0) :
    ⟪a, WithLp.toLp 2 (WithLp.ofLp n ⨯₃ WithLp.ofLp w)⟫ ≠ 0 := by
  refine fun e => mul_ne_zero hau (mul_ne_zero (inner_self_eq_zero.not.2 hn)
    (inner_self_eq_zero.not.2 hw)) (?_ : ⟪a, u⟫ * (⟪n, n⟫ * ⟪w, w⟫) = 0)
  simp only [PiLp.inner_apply, Fin.sum_univ_three, cross_apply, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val] at e haw hnu hnw ⊢
  linear_combination (u 0 * (n 1 * w 2 - n 2 * w 1) + u 1 * (n 2 * w 0 - n 0 * w 2) +
      u 2 * (n 0 * w 1 - n 1 * w 0)) * e +
    ((a 0 * u 0 + a 1 * u 1 + a 2 * u 2) * (n 0 * w 0 + n 1 * w 1 + n 2 * w 2) -
      (a 0 * n 0 + a 1 * n 1 + a 2 * n 2) * (w 0 * u 0 + w 1 * u 1 + w 2 * u 2)) * hnw +
    (a 0 * n 0 + a 1 * n 1 + a 2 * n 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * hnu -
    ((n 0 * u 0 + n 1 * u 1 + n 2 * u 2) * (n 0 * w 0 + n 1 * w 1 + n 2 * w 2) -
      (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * (w 0 * u 0 + w 1 * u 1 + w 2 * u 2)) * haw

/-- The component of a knot in a compact regular half-level with edge the knot is a Seifert surface
of the knot. -/
theorem SeifertSurface.exists_carrier_eq_component {K : Knot} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hc : IsCompact {y | 0 ≤ h y ∧ g y = 0})
    (hK : K.1.image = {y | h y = 0 ∧ g y = 0})
    (hreg : ∀ v, 0 ≤ h v → g v = 0 → fderiv ℝ g v ≠ 0)
    (htr : ∀ v, h v = 0 → g v = 0 → Surjective fun u => (fderiv ℝ h v u, fderiv ℝ g v u)) (t : ℝ) :
    ∃ F : SeifertSurface K.1,
      F.carrier = connectedComponentIn {y | 0 ≤ h y ∧ g y = 0} (K.curve t) := by
  have hKt : ∀ s, h (K.curve s) = 0 ∧ g (K.curve s) = 0 := fun s =>
    hK.le (mem_iUnion.2 ⟨_, s, rfl⟩)
  have hCs : ∀ s, K.curve s ∈ connectedComponentIn {y | 0 ≤ h y ∧ g y = 0} (K.curve t) :=
    range_subset_iff.1 ((isPreconnected_range
      K.contDiff_curve.continuous).subset_connectedComponentIn (mem_range_self t)
        (range_subset_iff.2 fun s => ⟨(hKt s).1.ge, (hKt s).2⟩))
  -- the gradients
  have hgrad : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ f →
      ∃ a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), Continuous a ∧
        ∀ y v, fderiv ℝ f y v = ⟪a y, v⟫ := fun {f} hf =>
    ⟨∇ f, (LinearIsometryEquiv.continuous _).comp (hf.continuous_fderiv (by simp)),
      fun _ _ => inner_gradient_left.symm⟩
  obtain ⟨n, hn, hgn⟩ := hgrad hg
  obtain ⟨a, ha, hha⟩ := hgrad hh
  have hn0 : ∀ y, 0 ≤ h y → g y = 0 → n y ≠ 0 := fun y h1 h2 e =>
    hreg y h1 h2 (ContinuousLinearMap.ext fun v => by rw [hgn, e, inner_zero_left]; rfl)
  have hw : Continuous (deriv K.curve) := K.contDiff_curve.continuous_deriv (by simp)
  have hvel : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ f → (∀ s, f (K.curve s) = 0) →
      ∀ s, fderiv ℝ f (K.curve s) (deriv K.curve s) = 0 := fun {f} hf h0 s => by
    rw [← fderiv_comp_deriv s (hf.differentiable (by simp) _)
      (K.contDiff_curve.differentiable (by simp) s), show f ∘ K.curve = fun _ => 0 from funext h0,
      deriv_const]
  -- the knot sees one side of the surface
  let S s := ⟪a (K.curve s),
    WithLp.toLp 2 (WithLp.ofLp (n (K.curve s)) ⨯₃ WithLp.ofLp (deriv K.curve s))⟫
  have hS0 : ∀ s, S s ≠ 0 := fun s => by
    obtain ⟨u, hu⟩ := htr _ (hKt s).1 (hKt s).2 (1, 0)
    rw [Prod.mk.injEq, hha, hgn] at hu
    exact inner_crossProduct_ne_zero (hu.1.trans_ne one_ne_zero)
      ((hha _ _).symm.trans (hvel hh (fun s => (hKt s).1) s)) hu.2
      ((hgn _ _).symm.trans (hvel hg (fun s => (hKt s).2) s)) (hn0 _ (hKt s).1.ge (hKt s).2)
      (K.deriv_curve_ne_zero s)
  have hSc : Continuous S := by
    have hc := K.contDiff_curve.continuous
    simp only [S, PiLp.inner_apply, Fin.sum_univ_three, cross_apply, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val]
    fun_prop
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ ∀ s, 0 < σ * S s := by
    have hS : ∀ s, 0 < S 0 * S s := fun s => by
      by_contra hs
      obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge (continuous_const.mul hSc)
        ⟨s, not_lt.1 hs⟩ ⟨0, mul_self_nonneg (S 0)⟩
      exact mul_ne_zero (hS0 0) (hS0 r) hr
    refine ⟨S 0 / |S 0|, ?_, fun s => ?_⟩
    · rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_self_ne_zero.2 (hS0 0))]
    · rw [div_mul_eq_mul_div]
      exact div_pos (hS s) (abs_pos.2 (hS0 0))
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  have hσ0' : ∀ y, σ * g y = 0 ↔ g y = 0 := fun y => mul_eq_zero_iff_left hσ0
  have hC := connectedComponentIn_subset {y | 0 ≤ h y ∧ g y = 0} (K.curve t)
  let ν y := (σ / ‖n y‖) • n y
  have hσg : ∀ y v, fderiv ℝ (fun y => σ * g y) y v = σ * ⟪n y, v⟫ := fun y v => by
    rw [fderiv_const_mul (hg.differentiable (by simp) y), ← hgn]
    rfl
  have hν : ∀ y, 0 ≤ h y → g y = 0 → ‖ν y‖ = 1 ∧ 0 < fderiv ℝ (fun y => σ * g y) y (ν y) ∧
      ∀ v, ⟪ν y, v⟫ = 0 → fderiv ℝ (fun y => σ * g y) y v = 0 := fun y h1 h2 => by
    have hn1 := norm_pos_iff.2 (hn0 y h1 h2)
    have hσ1 : |σ| = 1 := by nlinarith [abs_mul_abs_self σ, abs_nonneg σ]
    refine ⟨?_, ?_, fun v hv => ?_⟩
    · rw [norm_smul, norm_div, norm_norm, Real.norm_eq_abs, hσ1, one_div_mul_cancel hn1.ne']
    · rw [hσg, inner_smul_right, real_inner_self_eq_norm_sq]
      have : σ * (σ / ‖n y‖ * ‖n y‖ ^ 2) = ‖n y‖ := by
        field_simp
        linear_combination hσ
      rwa [this]
    · rw [inner_smul_left, conj_trivial] at hv
      have := (mul_eq_zero.1 hv).resolve_left (div_ne_zero hσ0 hn1.ne')
      rw [hσg, this, mul_zero]
  refine ⟨{
    carrier := connectedComponentIn {y | 0 ≤ h y ∧ g y = 0} (K.curve t)
    normal := ν
    numComponents_pos := Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm
    isCompact := ?_
    isConnected := isConnected_connectedComponentIn_iff.2 (hC (hCs t))
    image_subset := iUnion_subset fun i => range_subset_iff.2 fun s =>
      (K.curve_apply i).symm ▸ hCs s
    continuousOn_normal := (continuousOn_const.div hn.norm.continuousOn fun y hy =>
      norm_ne_zero_iff.2 (hn0 y (hC hy).1 (hC hy).2)).smul hn.continuousOn
    norm_normal := fun x hx => (hν x (hC hx).1 (hC hx).2).1
    exists_chart := fun x hx hxK => ?_
    exists_boundary_chart := fun i s => ?_ }, rfl⟩
  · refine hc.of_isClosed_subset ?_ hC
    rw [connectedComponentIn_eq_image (hC (hCs t))]
    exact hc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · obtain ⟨U, hU, hxU, hCU⟩ := exists_isOpen_component_halfLevel hg hh hreg htr hx
    have hx0 : 0 < h x := (hC hx).1.lt_of_ne fun e => hxK (hK.ge ⟨e.symm, (hC hx).2⟩)
    refine ⟨U ∩ {y | 0 < h y}, hU.inter (isOpen_lt continuous_const hh.continuous), ⟨hxU, hx0⟩,
      fun y => σ * g y, (contDiff_const.mul hg).contDiffOn, Set.ext fun y => ⟨fun hy => ⟨hy.2, ?_⟩,
        fun hy => ⟨(hCU.ge ⟨⟨hy.1.2.le, (hσ0' y).1 hy.2⟩, hy.1.1⟩).1, hy.1⟩⟩,
      (hν x (hC hx).1 (hC hx).2).2⟩
    exact (hσ0' y).2 (hC hy.1).2
  · rw [K.curve_apply i]
    obtain ⟨U, hU, hxU, hCU⟩ := exists_isOpen_component_halfLevel hg hh hreg htr (hCs s)
    have hνs := (hν _ (hKt s).1.ge (hKt s).2).2
    refine ⟨U, hU, hxU, fun y => σ * g y, h, (contDiff_const.mul hg).contDiffOn, hh.contDiffOn,
      Set.ext fun y => ⟨fun hy => ⟨hy.2, ?_, (hC hy.1).1⟩, fun hy =>
        ⟨(hCU.ge ⟨⟨hy.2.2, (hσ0' y).1 hy.2.1⟩, hy.1⟩).1, hy.1⟩⟩,
      (hKt s).1, hνs.1, hνs.2, ?_⟩
    · exact (hσ0' y).2 (hC hy.1).2
    · have e : fderiv ℝ h (K.curve s) (WithLp.toLp 2
          (WithLp.ofLp (ν (K.curve s)) ⨯₃ WithLp.ofLp (deriv K.curve s))) =
          σ * S s / ‖n (K.curve s)‖ := by
        rw [hha, WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, WithLp.toLp_smul,
          inner_smul_right, div_mul_eq_mul_div]
      exact e ▸ div_pos (hσs s) (norm_pos_iff.2 (hn0 _ (hKt s).1.ge (hKt s).2))

end Canon
