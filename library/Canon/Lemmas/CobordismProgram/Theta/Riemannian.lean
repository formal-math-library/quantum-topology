import Canon.CobordismProgram.TangentialStructure
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# The dot products on the bundle of a tangential structure

The bundle `θ^*γ_d` of a tangential structure, so the tautological bundle over `BO(d)` for the
identity, is a continuous Riemannian bundle for the dot products of `ℝ^∞`.

## Main results

* `CobordismProgram.TangentialFibre.isContinuousRiemannianBundle`: the dot products vary
  continuously.
-/

open Set Topology Bundle

noncomputable section

namespace CobordismProgram

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

namespace TangentialFibre

/-- Over a chart, the dot product of two vectors with constant coordinates is continuous. -/
theorem continuousOn_inner_ofCoords {q : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin q))
    (c c' : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun x => inner ℝ (ofCoords θ b x c) (ofCoords θ b x c'))
      (θ ⁻¹' Theta.chartSet b) := by
  classical
  let g : TopCat.infiniteGrassmannian d → ℝ := fun W =>
    if h : W ∈ Theta.chartSet b then
      Theta.dot (Theta.chartLiftLinear b W h c.ofLp : ℕ →₀ ℝ)
        (Theta.chartLiftLinear b W h c'.ofLp : ℕ →₀ ℝ)
    else 0
  have hg : ContinuousOn g (Theta.chartSet b) := by
    refine Theta.continuousOn_of_frames (Theta.isOpen_chartSet b) fun r => ?_
    have key : EqOn (fun v => g (Theta.plane d r v))
        (fun v => ∑ m : Fin r, Theta.chartLift b (Theta.plane d r v) c.ofLp m *
          Theta.chartLift b (Theta.plane d r v) c'.ofLp m)
        (Theta.plane d r ⁻¹' Theta.chartSet b) := by
      intro v hv
      have hW : Theta.plane d r v ∈ Theta.chartSet b := hv
      simp only [g, dif_pos hW, Theta.chartLift]
      obtain ⟨u, hu⟩ : ∃ u, TopCat.finiteCoordinates r u =
          (Theta.chartLiftLinear b _ hW c.ofLp : ℕ →₀ ℝ) :=
        Submodule.span_le.2 (range_subset_iff.2 fun i => LinearMap.mem_range_self _ _)
          (Theta.chartLiftLinear b _ hW c.ofLp).2
      rw [← hu, Theta.dot_finiteCoordinates]
      exact Finset.sum_congr rfl fun m _ => by
        rw [TopCat.finiteCoordinates_apply, dif_pos m.2, Fin.eta]
    refine ContinuousOn.congr (continuousOn_finsetSum _ fun m _ => ?_) key
    have h : ∀ c : Fin d → ℝ, ContinuousOn (fun v => Theta.chartLift b (Theta.plane d r v) c m)
        (Theta.plane d r ⁻¹' Theta.chartSet b) := fun c =>
      (continuous_apply (m : ℕ)).comp_continuousOn (ContinuousOn.comp
        (g := fun p : TopCat.infiniteGrassmannian d × (Fin d → ℝ) => Theta.chartLift b p.1 p.2)
        (f := fun v => (Theta.plane d r v, c)) (Theta.continuousOn_chartLift b)
        ((Theta.continuous_plane r).prodMk continuous_const).continuousOn
        fun v hv => Set.mk_mem_prod hv (mem_univ c))
    exact (h _).mul (h _)
  have h := hg.comp θ.continuous.continuousOn (mapsTo_preimage θ (Theta.chartSet b))
  refine h.congr fun x hx => ?_
  have e : ∀ c, ofCoords θ b x c = Theta.chartLiftLinear b (θ x) hx c.ofLp :=
    fun c => dif_pos hx
  have eg : g (θ x) = Theta.dot (Theta.chartLiftLinear b (θ x) hx c.ofLp : ℕ →₀ ℝ)
      (Theta.chartLiftLinear b (θ x) hx c'.ofLp : ℕ →₀ ℝ) := dif_pos hx
  rw [Function.comp_apply, eg, e, e]
  rfl

/-- The bundle of a tangential structure is a continuous Riemannian bundle for the dot
products of `ℝ^∞`. -/
instance isContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) := by
  refine ⟨fun x => innerSL ℝ, continuous_iff_continuousAt.2 fun x₀ => ?_, fun x v w => rfl⟩
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  let b := (Theta.exists_mem_chartSet (θ x₀)).choose_spec.choose
  have hx₀ : θ x₀ ∈ Theta.chartSet b :=
    (Theta.exists_mem_chartSet (θ x₀)).choose_spec.choose_spec
  refine ContinuousOn.continuousAt ?_
    (((Theta.isOpen_chartSet b).preimage θ.continuous).mem_nhds hx₀)
  refine continuousOn_clm_apply.2 fun v => continuousOn_clm_apply.2 fun w =>
    (continuousOn_inner_ofCoords θ b v w).congr fun x hx => ?_
  have hsymm : ∀ c, (triv θ b).symm x c = ofCoords θ b x c := fun c => by
    have h : ((triv θ b) ⟨x, ofCoords θ b x c⟩).2 = c := by
      change WithLp.toLp 2 (Theta.pairing b (vec (ofCoords θ b x c))) = c
      rw [coe_vec_ofCoords, Theta.pairing_chartLift b hx]
    conv_lhs => rw [← h]
    exact (triv θ b).symm_apply_apply_mk hx _
  rw [inCoordinates_apply_eq₂ (by exact hx) (by exact hx) (mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  exact congrArg₂ (inner ℝ) (hsymm v) (hsymm w)

end TangentialFibre

end CobordismProgram
