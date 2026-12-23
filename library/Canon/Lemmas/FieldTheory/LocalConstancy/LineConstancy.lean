/-
Linear functionals of an elliptic complex on the line.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Globalise
import Canon.Lemmas.FieldTheory.LocalConstancy.LineHomotopy
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearLifting

/-!
# Linear functionals of an elliptic complex on the line

On the line ellipticity alone makes the complexes of linear functionals constant on balls: the
homotopy from the centre of the smaller ball moves a functional to one supported there.

## Main results

* `BVTheory.IsEllipticComplex.isConstantOnBalls`: the complexes are constant on balls.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function

noncomputable section

namespace BVTheory

variable {E : FieldBundle 1 (EuclideanSpace ℝ (Fin 1))} {Q : FieldOp E}

/-- In one place symmetry says nothing. -/
theorem mem_observableTerms_one {U : Set (EuclideanSpace ℝ (Fin 1))} {d : ℤ} {F : Functional E 1} :
    F ∈ observableTerms E 1 U d ↔ F ∈ slotTerms E (fun _ => U) d := by
  refine ⟨fun ⟨h1, h2, _, h4⟩ => ⟨h1, h2.isCompact_distSupport, ?_, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨(fun x => x 0) '' distSupport F, ?_,
      h2.image (continuous_apply 0), fun x hx i _ => ?_⟩,
      fun π t _ => by rw [Subsingleton.elim π 1, reindex_one], h4⟩⟩
  · obtain ⟨C, hCU, -, hC⟩ := h2
    exact hC.trans (pi_mono fun _ _ => hCU)
  · rintro _ ⟨x, hx, rfl⟩
    exact h3 hx 0 trivial
  · rw [Fin.fin_one_eq_zero i]
    exact mem_image_of_mem _ hx

/-- **Elliptic complexes on the line are constant on balls.** -/
theorem IsEllipticComplex.isConstantOnBalls (hQ : IsEllipticComplex Q) : IsConstantOnBalls Q := by
  intro c c' r r' hr hr' hsub p q hpq F hF hdF
  obtain ⟨H, hH, hHh, hHk, hHR⟩ := hQ.exists_lineHomotopy c (dist c' c + r')
  rw [mem_observableTerms_one] at hF hdF
  have hcV : c ∈ ball c r := mem_ball_self hr
  have hk := slotDerivation_mem' hH hHh isOpen_ball (hHk c' r' (hsub hcV)) 0 hF
    (show q + -1 = p by omega)
  have hdk : slotDerivation H 0 (opDerivationSmooth Q F) ∈ slotTerms E (fun _ => ball c r) q :=
    slotDerivation_mem' hH hHh isOpen_ball (hHk c r hcV) 0 hdF (by omega)
  have hRp : IsProperFieldMap (homotopyRemainder Q H) := by
    rw [homotopyRemainder_eq]
    have hQp := hQ.isFieldOperator.isProperFieldMap
    exact (isProperFieldMap_mul_projectField contMDiff_const).add
      (((hQp.comp hH).const_smul _).add ((hH.comp hQp).const_smul _))
  have hform := add_slotDerivation_homotopy hQ.isFieldOperator hH hHh 0 hF.1 hF.2.1
  set G := slotDerivation H 0 F
  have hdG : opDerivationSmooth Q G ∈ slotTerms E (fun _ => ball c' r') q := by
    rw [← mem_observableTerms_one]
    exact opDerivationSmooth_mem hQ.isFieldOperator (mem_observableTerms_one.2 hk) hpq
  have hR : slotMap 0 (homotopyRemainder Q H) 0 F ∈ slotTerms E (fun _ => ball c r) q := by
    have h := hform ▸ add_mem (add_mem hF hdG) (slotTerms_mono (fun _ => hsub) q hdk)
    refine ⟨h.1, h.2.1, fun x hx i _ => ?_, h.2.2.2⟩
    rw [Fin.fin_one_eq_zero i]
    by_contra hxc
    have hx0 : x 0 ≠ c := fun h0 => hxc (h0 ▸ hcV)
    refine notMem_distSupport (W := {y | y 0 ∈ ({c} : Set _)ᶜ})
      (isOpen_compl_singleton.preimage (continuous_apply 0)) hx0 (fun t ht hts => ?_) hx
    rw [slotMap_apply _ _ 0 F ht.1]
    refine (hF.1.apply_congr hF.2.1 (hRp.isSmoothKernel_applyAt 0 0 ht.1) isSmoothKernel_zero
      fun y hy => ?_).trans hF.1.map_zero
    have hy0 : y 0 ∈ ball c (dist c' c + r') := ball_subset_ball' (by linarith [dist_comm c c'])
      (hF.2.2.1 hy 0 trivial)
    filter_upwards [((continuous_apply (0 : Fin 1)).tendsto y).eventually
      (isOpen_ball.mem_nhds hy0)] with z hz
    funext α
    rw [applyAt_eq, hHR _ (ht.1.contMDiff_slotField 0 z α) ?_ _ hz]
    · simp
    · have hc : Continuous fun w => update z 0 w := continuous_const.update 0 continuous_id
      have h0 : t =ᶠ[𝓝 (update z 0 c)] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hz' =>
        hts hz' (mem_singleton_iff.2 (update_self 0 c z))
      filter_upwards [(hc.tendsto c).eventually h0] with w hw
      exact funext fun b => congrFun hw _
  refine ⟨-G, neg_mem (mem_observableTerms_one.2 hk), ?_⟩
  rw [mem_observableTerms_one, map_neg, sub_neg_eq_add, ← add_sub_cancel_right (F + _) _, hform]
  exact sub_mem hR hdk

end BVTheory
