/-
A hole of the plane pushed open onto a convex compact set.
-/
import Canon.Bridge.Proofs.Manifold3.YFiltration.PlaneSqueeze

/-!
# Pushing a hole open

The plane less a point of a convex compact set is embedded, preserving orientation, in the plane
less that set, fixing a given closed set which misses it: it is the squeeze of the plane into a
starlike region, conjugated by the inversion about the point.

## Main results

* `FiniteTypeFoundations.exists_holePush`.
-/

open Set Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

/-- A map with a complex derivative has that squared modulus for real Jacobian. -/
theorem det_fderiv_of_complexDeriv {f : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt f d z) :
    (fderiv ℝ f z).det = Complex.normSq d := by
  have h' : HasFDerivAt f (d • (1 : ℂ →L[ℝ] ℂ)) z := h.complexToReal_fderiv
  rw [h'.fderiv, ContinuousLinearMap.det]
  have e : ((d • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ d := by
    ext w; simp
  rw [e, ← Algebra.norm_apply, Algebra.norm_complex_apply]

/-- **A hole is pushed open** onto a convex compact set around it. -/
theorem exists_holePush {H K : Set ℂ} {c : ℂ} (hH : IsCompact H) (hconv : Convex ℝ H)
    (hc : c ∈ H) (hK : IsClosed K) (hKH : Disjoint K H) :
    ∃ P : ℂ → ℂ, InjOn P {c}ᶜ ∧ (∀ z ≠ c, ContDiffAt ℝ ∞ P z ∧ 0 < (fderiv ℝ P z).det) ∧
      (∀ z ≠ c, P z ∉ H) ∧ EqOn P id K := by
  let U : Set ℂ := {w | w = 0 ∨ c + w⁻¹ ∉ H}
  let K' : Set ℂ := {w | w = 0 ∨ c + w⁻¹ ∈ K}
  obtain ⟨R, hR⟩ := hH.isBounded.subset_closedBall c
  have hcont : ContinuousOn (fun w : ℂ => c + w⁻¹) {0}ᶜ :=
    continuousOn_const.add (continuousOn_inv₀.mono fun _ h => h)
  -- near the origin the inverted point is far away
  have hfar : ∀ A : ℝ, 0 < A → ∀ w : ℂ, w ≠ 0 → ‖w‖ < A⁻¹ → A < ‖(c + w⁻¹) - c‖ :=
    fun A hA w hw0 hw => by
      rw [add_sub_cancel_left, norm_inv]
      exact (lt_inv_comm₀ hA (norm_pos_iff.2 hw0)).2 hw
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · have hA : 0 < |R| + 1 := by positivity
      refine mem_of_superset (ball_mem_nhds 0 (inv_pos.2 hA)) fun v hv => ?_
      rcases eq_or_ne v 0 with h | h
      · exact Or.inl h
      · refine Or.inr fun hm => ?_
        have h1 := hR hm
        rw [mem_closedBall, dist_eq_norm] at h1
        linarith [hfar _ hA v h (mem_ball_zero_iff.1 hv), le_abs_self R]
    · exact mem_of_superset ((hcont.isOpen_inter_preimage isOpen_compl_singleton
        hH.isClosed.isOpen_compl).mem_nhds ⟨hw0, hw.resolve_left hw0⟩) fun v hv => Or.inr hv.2
  have hcK : c ∉ K := fun h => disjoint_left.1 hKH h hc
  obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl c hcK
  have hK' : IsCompact K' := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [← isOpen_compl_iff]
      have : K'ᶜ = {0}ᶜ ∩ (fun w : ℂ => c + w⁻¹) ⁻¹' Kᶜ := by
        ext v; simp [K']
      rw [this]
      exact hcont.isOpen_inter_preimage isOpen_compl_singleton hK.isOpen_compl
    · refine isBounded_closedBall (x := (0 : ℂ)) (r := δ⁻¹) |>.subset fun v hv => ?_
      rw [mem_closedBall_zero_iff]
      rcases eq_or_ne v 0 with rfl | h
      · simp [hδ.le]
      · have hm := hv.resolve_left h
        by_contra hlt
        refine hδK ?_ hm
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_inv]
        exact inv_lt_of_inv_lt₀ hδ (not_le.1 hlt)
  obtain ⟨g, hg, hinj, hdet, hgU, hgK⟩ := Clasper.exists_planeSqueeze hU (Or.inl rfl) hK'
    fun v hv s hs => by
      rcases eq_or_ne s 0 with rfl | hs0
      · exact Or.inl (zero_smul _ _)
      rcases eq_or_ne v 0 with rfl | hv0
      · exact Or.inl (smul_zero _)
      refine Or.inr fun hm => disjoint_left.1 hKH (hv.resolve_left hv0) ?_
      have := hconv hc hm (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
      convert this using 1
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      field_simp
      ring
  have hg0 : g 0 = 0 := hgK (Or.inl rfl)
  have hne : ∀ z ≠ c, g (z - c)⁻¹ ≠ 0 := fun z hz e =>
    inv_ne_zero (sub_ne_zero.2 hz) (hinj (e.trans hg0.symm))
  refine ⟨fun z => c + (g (z - c)⁻¹)⁻¹, fun z hz z' hz' e => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · exact sub_left_inj.1 (inv_injective (hinj (inv_injective (add_left_cancel e))))
  · have h1 : HasDerivAt (fun v : ℂ => (v - c)⁻¹) (-1 / (z - c) ^ 2) z :=
      ((hasDerivAt_id z).sub_const c).inv (sub_ne_zero.2 hz)
    have h3 : HasDerivAt (fun v : ℂ => c + v⁻¹) (-((g (z - c)⁻¹) ^ 2)⁻¹) (g (z - c)⁻¹) :=
      (hasDerivAt_inv (hne z hz)).const_add c
    have hs1 : ContDiffAt ℝ ∞ (fun v : ℂ => (v - c)⁻¹) z :=
      (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 hz)
    have hs3 : ContDiffAt ℝ ∞ (fun v : ℂ => c + v⁻¹) (g (z - c)⁻¹) :=
      contDiffAt_const.add (contDiffAt_id.inv (hne z hz))
    refine ⟨ContDiffAt.comp (f := fun v : ℂ => g (v - c)⁻¹) (g := fun v : ℂ => c + v⁻¹) z hs3
      (ContDiffAt.comp (f := fun v : ℂ => (v - c)⁻¹) (g := g) z hg.contDiffAt hs1), ?_⟩
    have e := ((hs3.differentiableAt (by simp)).hasFDerivAt.comp z
      ((hg.differentiable (by simp) _).hasFDerivAt.comp z
        (hs1.differentiableAt (by simp)).hasFDerivAt)).fderiv
    rw [Function.comp_def, Function.comp_def] at e
    rw [e]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos ?_ (mul_pos (hdet _) ?_)
    · exact lt_of_lt_of_eq (Complex.normSq_pos.2 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 (hne z hz)))))
        (det_fderiv_of_complexDeriv h3).symm
    · exact lt_of_lt_of_eq (Complex.normSq_pos.2 (div_ne_zero (by norm_num)
        (pow_ne_zero 2 (sub_ne_zero.2 hz)))) (det_fderiv_of_complexDeriv h1).symm
  · exact (hgU _).resolve_left (hne z hz)
  · have hz0 : z ≠ c := fun e => hcK (e ▸ hz)
    have : (z - c)⁻¹ ∈ K' := Or.inr (by rwa [inv_inv, add_sub_cancel])
    show c + (g (z - c)⁻¹)⁻¹ = z
    rw [hgK this, id, inv_inv, add_sub_cancel]

end FiniteTypeFoundations

end
