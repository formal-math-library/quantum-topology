/-
The coordinates of one field of the contact planes in a frame.
-/
import Canon.Lemmas.EmbeddedContact.FrameTurns
import Canon.Lemmas.EmbeddedContact.ZeroCount.Frame

/-!
# Coordinates in a frame along a closed orbit

## Main results

* `EmbeddedContact.contMDiff_frameMap`: the coordinates of a smooth field are smooth.
* `EmbeddedContact.HasFrameTurns.hasTurns_frameMap`: they turn as often as the field does.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ ψ' X : (x : M) → TangentSpace (𝓡 3) x} {C : Set M}

/-- The coordinates of a vector in a frame give its direction. -/
theorem isFrameDirection_frameMap (hα : Manifold3.IsContactForm o α) {x : M}
    {v v' w : EuclideanSpace ℝ (Fin 3)} (hv : GaugeAnalysis.formAt α x v = 0)
    (hw : GaugeAnalysis.formAt α x w = 0) (hv' : GaugeAnalysis.formAt α x v' = 0)
    (hpos : 0 < GaugeAnalysis.curvatureAt α x v v') (hw0 : w ≠ 0) :
    contactFrameMap α x v v' w ≠ 0 ∧
      IsFrameDirection α x v w (Circle.exp (contactFrameMap α x v v' w).arg) := by
  have h := smul_eq_frame hα hv hv' hw fun h0 => by simp [h0] at hpos
  set c := GaugeAnalysis.curvatureAt α x v v'
  have h0 : contactFrameMap α x v v' w ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re, Complex.zero_im, zero_smul, zero_smul, add_zero] at h
    exact (smul_eq_zero.1 h).elim hpos.ne' hw0
  refine ⟨h0, ‖contactFrameMap α x v v' w‖ / c, v', div_pos (norm_pos_iff.2 h0) hpos, hv', hpos, ?_⟩
  have h1 : w = c⁻¹ • c • w := by rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  generalize contactFrameMap α x v v' w = z at h ⊢
  rw [h1, h, div_eq_inv_mul, mul_smul]
  congr 1
  rw [smul_add, smul_smul, smul_smul, ← Complex.re_ofReal_mul, ← Complex.im_ofReal_mul,
    Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- The coordinates of a smooth field in two smooth fields are smooth. -/
theorem contMDiff_frameMap (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M))
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => contactFrameMap α x (ψ x) (X x) (ψ' x) := by
  have h1 := hα.extDeriv.contMDiff_apply_vectorFields hX hψ'
  have h2 := hα.extDeriv.contMDiff_apply_vectorFields hψ hψ'
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (-q.1 : ℂ) + q.2 * Complex.I :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).neg).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  refine (h3.contMDiff.comp (h1.prodMk_space h2)).congr fun x => ?_
  have h4 : ∀ v v' w : EuclideanSpace ℝ (Fin 3), contactFrameMap α x v v' w =
      (-GaugeAnalysis.curvatureAt α x v' w : ℂ) + GaugeAnalysis.curvatureAt α x v w * Complex.I :=
    fun v v' w => by simp [contactFrameMap]
  refine (h4 _ _ _).trans ?_
  rw [show GaugeAnalysis.curvatureAt α x (X x) (ψ' x) = _ from GaugeAnalysis.bilinear_apply _ _ _,
    show GaugeAnalysis.curvatureAt α x (ψ x) (ψ' x) = _ from GaugeAnalysis.bilinear_apply _ _ _]
  rfl

/-- The turns of a field along a closed orbit are those of its coordinates in a frame. -/
theorem HasFrameTurns.hasTurns_frameMap [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) {γ : ℝ → M} {T : ℝ} (hγ : Manifold3.IsReebOrbit α γ T)
    {q : ℤ} (h : HasFrameTurns α ψ ψ' (range γ) q)
    (hψ : ∀ x ∈ range γ, GaugeAnalysis.formAt α x (ψ x) = 0 ∧ GaugeAnalysis.formAt α x (ψ' x) = 0 ∧
      GaugeAnalysis.formAt α x (X x) = 0 ∧ 0 < GaugeAnalysis.curvatureAt α x (ψ x) (X x) ∧ ψ' x ≠ 0)
    (hc : Continuous fun x => contactFrameMap α x (ψ x) (X x) (ψ' x)) :
    (∀ t, contactFrameMap α (γ t) (ψ (γ t)) (X (γ t)) (ψ' (γ t)) ≠ 0) ∧
    Circle.HasTurns (fun t => Circle.exp (contactFrameMap α (γ (T * t)) (ψ (γ (T * t))) (X (γ (T * t)))
      (ψ' (γ (T * t)))).arg) q := by
  obtain ⟨u, hu, hd⟩ := h.exists_direction hα hγ rfl
  have h0 := fun t => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hψ (γ t) (mem_range_self t)
    exact isFrameDirection_frameMap hα h1 h2 h3 h4 h5
  refine ⟨fun t => (h0 t).1, hu.congr_of_ne_neg ?_ (fun t => ?_) fun t =>
    (hd t).ne_neg (h0 (T * t)).2 hα⟩
  · exact ContinuousLog.continuousOn_exp_arg.comp_continuous
      (hc.comp (hγ.2.1.1.continuous.comp (continuous_const.mul continuous_id))) fun t => (h0 _).1
  · rw [mul_add, mul_one, hγ.2.2.1]

end EmbeddedContact
