/-
Triangles whose edges follow the arcs of the quarter disc the other way round.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterTriangle

/-!
# The quarter disc in the other order

A triangle whose edges on the real, the imaginary and the round arc follow one another
counterclockwise instead of clockwise has Maslov index `-1`, so it is not rigid.

## Main results

* `FloerAnalysis.QuarterDisc.plane_edges_of`: the edges and vertices of a plane triangle.
* `FloerAnalysis.QuarterDisc.not_isTriangleIndex_zero_reversed`: the index is not zero.
-/

noncomputable section

namespace FloerAnalysis

namespace QuarterDisc

open Complex Metric Set HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open TriangleModel
open scoped Manifold ContDiff Real

/-- The edges and the vertices of a plane triangle on three arcs. -/
theorem plane_edges_of {A B C : Set ℂ} {x y v : ℂ} {g : C(closedBall (0 : ℂ) 1, ℂ)}
    (h : IsWhitneyTriangle (torus (single A)) (torus (single B)) (torus (single C))
      (pt x) (pt y) (pt v) (symDisk g)) :
    (∀ t ∈ Icc (-(π / 2)) (π / 2), g (circlePt t) ∈ A) ∧
      (∀ t ∈ Icc (π / 2) π, g (circlePt t) ∈ C) ∧
      (∀ t ∈ Icc π (3 * π / 2), g (circlePt t) ∈ B) ∧
      g (circlePt (-(π / 2))) = x ∧ g (circlePt (π / 2)) = v := by
  have hT : ∀ {A z}, symDisk g z ∈ torus (single A) → g z ∈ A := fun {A z} hA =>
    (mk_mem_torus_single_iff _).1 (symDisk_apply g z ▸ hA)
  have hpt : ∀ {z p}, symDisk g z = pt p → g z = p := fun {z p} e => by
    rw [symDisk_apply] at e
    exact congrFun (TorusModel.mk_injective e) 0
  obtain ⟨hx, -, hv, ha, hb, hc⟩ := h
  refine ⟨fun t ht => hT (ha _ (norm_circlePt t) ?_), fun t ht => hT (hc _ (norm_circlePt t) ?_ ?_),
    fun t ht => hT (hb _ (norm_circlePt t) ?_ ?_), hpt (hx _ ?_),
    hpt (hv _ coe_circlePt_pi_div_two)⟩
  · rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc ht
  · rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
  · rw [im_circlePt]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2
  · rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  · rw [im_circlePt]
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - π) (by linarith [ht.1])
      (by linarith [ht.2, Real.pi_pos])
    rw [Real.sin_sub_pi] at h
    linarith
  · apply Complex.ext
    · simp [re_circlePt]
    · simp [im_circlePt]

/-- With the edges in the other order no class of triangles on the arcs has index zero. -/
theorem not_isTriangleIndex_zero_reversed
    (ψ : TriangleClass (torus (single roundArc)) (torus (single imagArc))
      (torus (single realArc)) (pt I) (pt 0) (pt 1)) :
    ¬ IsTriangleIndex (single roundArc) (single imagArc) (single realArc) ψ 0 := by
  rintro ⟨u', hu', -, hμ⟩
  obtain ⟨g, rfl⟩ := exists_eq_symDisk u'
  obtain ⟨hA, hC, hB, hx0, hv0⟩ := plane_edges_of hu'
  have h' := hasTriangleIndex_comp planeSym.symm hμ
  have e1 : (planeSym.symm : _ → Fin 1 → ℂ) ∘ SymmetricProductSpace.mk =
      fun p : Fin 1 → ℂ => p := by
    rw [← planeSym_comp]
    funext p
    exact planeSym.symm_apply_apply p
  have e2 : ∀ p : ℂ, planeSym.symm (pt p) = fun _ => p := fun p => congrFun e1 _
  have e3 : (planeSym.symm.toHomeomorph : C(SymmetricProductSpace ℂ 1, Fin 1 → ℂ)).comp
      (symDisk g) = planeDisk g :=
    ContinuousMap.ext fun z => planeSym.symm_apply_apply (planeDisk g z)
  rw [e1, e2, e2, e2, e3] at h'
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, hϑa, hϑc, hϑb, hx, hy, hv, he⟩ := h'
  -- twice the angle of the tangent line of the round arc
  set ga : ℝ → ℝ := fun t => π + 2 * (g (circlePt t)).arg with hga
  have hgac : ContinuousOn ga (Icc (-(π / 2)) (π / 2)) :=
    continuousOn_const.add (continuousOn_const.mul fun t ht =>
      ContinuousWithinAt.comp (g := Complex.arg) (t := univ)
        (continuousAt_arg (mem_slitPlane_of_roundArc (hA t ht))).continuousWithinAt
        (g.continuous.comp continuous_circlePt).continuousWithinAt (mapsTo_univ _ _))
  have hsq : ∀ t ∈ Icc (-(π / 2)) (π / 2), (I * g (circlePt t)) ^ 2 = Complex.exp (ga t * I) := by
    intro t ht
    set p := g (circlePt t)
    have e := Complex.norm_mul_exp_arg_mul_I p
    rw [(hA t ht).1, ofReal_one, one_mul] at e
    rw [hga, show ((π + 2 * p.arg : ℝ) : ℂ) * I = (π : ℂ) * I + (2 : ℕ) * (p.arg * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, e]
    linear_combination p ^ 2 * Complex.I_sq
  have hinc : ga (π / 2) - ga (-(π / 2)) = -π := by
    simp only [hga, hv0, hx0, Complex.arg_I, Complex.arg_one]
    ring
  have hsum := TriangleTurning.increase_eq_of_isBoundaryAngle hΨ hϑa hϑc hϑb
    (va := fun t => I * g (circlePt t)) (vc := fun _ => 1) (vb := fun _ => I)
    (ga := ga) (gc := fun _ => 0) (gb := fun _ => π) hgac continuousOn_const continuousOn_const
    (fun t ht => ⟨fun τ hτ => (isTangentVector_roundArc_iff (hA t ht)).1 hτ, hsq t ht⟩)
    (fun t ht => ⟨fun τ hτ => (isTangentVector_realArc_iff (hC t ht)).1 hτ, by simp⟩)
    (fun t ht => ⟨fun τ hτ => (isTangentVector_imagArc_iff (hB t ht)).1 hτ, by simp⟩)
  have hIb : I ∈ imagArc := by norm_num [imagArc]
  have hIc : I ∈ roundArc := by norm_num [roundArc]
  have h0a : (0 : ℂ) ∈ realArc := by norm_num [realArc]
  have h0b : (0 : ℂ) ∈ imagArc := by norm_num [imagArc]
  have h1a : (1 : ℂ) ∈ realArc := by norm_num [realArc]
  have h1c : (1 : ℂ) ∈ roundArc := by norm_num [roundArc]
  unfold single at hx hy hv
  rw [isCornerAngle_iff_of (va := 1) hIc
    (fun τ => (isTangentVector_roundArc_iff hIc).trans
      ⟨fun ⟨r, h⟩ => ⟨-r, by rw [h, I_mul_I]; simp⟩, fun ⟨r, h⟩ => ⟨-r, by rw [h, I_mul_I]; simp⟩⟩)
    (fun τ => isTangentVector_imagArc_iff hIb) (by simp), lineAngle_one_I] at hx
  rw [isCornerAngle_iff_of h0b (fun τ => isTangentVector_imagArc_iff h0b)
    (fun τ => isTangentVector_realArc_iff h0a) (by simp), lineAngle_I_one] at hy
  rw [isCornerAngle_iff_of (va := I * 1) h1c (fun τ => isTangentVector_roundArc_iff h1c)
    (fun τ => isTangentVector_realArc_iff h1a) (by simp), mul_one, lineAngle_I_one] at hv
  rw [hsum, hinc, hx, hy, hv] at he
  push_cast at he
  nlinarith [Real.pi_pos]

end QuarterDisc

end FloerAnalysis
