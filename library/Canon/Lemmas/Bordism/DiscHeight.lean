/-
The radial height function of the standard disc: level sets, critical point, index.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Manifold.Morse

/-!
# The radial height function of the standard disc

On a bordism `W` from the empty manifold to the circle with the standard disc model `ι`, the
function `x ↦ (1 + ‖ι x‖²) / 2` takes the value `1` exactly on the boundary circle and never the
value `0`; its only critical point is the centre, a non-degenerate minimum of index `0`.  The
reversed function `x ↦ 1 - (1 + ‖ι x‖²) / 2` has index `2` at the centre.
-/

open scoped Manifold ContDiff
open Set

namespace BordismB

variable {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}

/-- In the standard disc model the outgoing end is the set of the points of norm one. -/
theorem norm_eq_one_iff_of_isStandardDisc (h : IsStandardDisc W ι) (x : W.carrier) :
    ‖ι x‖ = 1 ↔ x ∈ W.outCollar '' {p | p.1.1 0 = 0} := by
  constructor
  · intro hx
    have hw : ι x ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.2 hx
    have h0 : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0 = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    have e : ι (W.outCollar (Manifold.halfLineMk 0, (⟨ι x, hw⟩ : Circle))) =
        ((1 - Real.arctan ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0) / Real.pi : ℝ) : ℂ)
          * ι x := h.2.2 (Manifold.halfLineMk 0, (⟨ι x, hw⟩ : Circle))
    rw [h0] at e
    exact ⟨_, h0, h.1.1 (by rw [e]; simp)⟩
  · rintro ⟨p, hp, rfl⟩
    have hp' : p.1.1 0 = 0 := hp
    have e : ι (W.outCollar p) =
        ((1 - Real.arctan (p.1.1 0) / Real.pi : ℝ) : ℂ) * ((show Circle from p.2 : Circle) : ℂ) :=
      h.2.2 p
    rw [e, hp']
    simpa using Circle.norm_coe p.2

/-- In the standard disc model every point has norm at most one. -/
theorem norm_le_one_of_isStandardDisc (h : IsStandardDisc W ι) (x : W.carrier) : ‖ι x‖ ≤ 1 := by
  have hx : ι x ∈ Metric.closedBall (0 : ℂ) 1 := h.2.1 ▸ Set.mem_range_self x
  exact mem_closedBall_zero_iff.1 hx

/-- In the standard disc model the points of norm less than one are interior points. -/
theorem isInteriorPoint_of_isStandardDisc (h : IsStandardDisc W ι) {x : W.carrier}
    (hx : ‖ι x‖ ≠ 1) : (𝓡∂ 2).IsInteriorPoint x := by
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hi | hb
  · exact hi
  · have hmem : x ∈ (𝓡∂ 2).boundary W.carrier := hb
    rw [W.boundary_eq] at hmem
    rcases hmem with ⟨p, -, -⟩ | hout
    · exact isEmptyElim p.2
    · exact absurd ((norm_eq_one_iff_of_isStandardDisc h x).2 hout) hx

/-- The only critical point of `x ↦ (1 + ‖ι x‖²) / 2` on the standard disc is the centre. -/
theorem isCriticalPoint_half_norm_sq_iff (h : IsStandardDisc W ι) (x : W.carrier) :
    Manifold.IsCriticalPoint (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 2) / 2) x ↔ ι x = 0 := by
  have hι : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x := h.1.2.1.mdifferentiableAt (by simp)
  have key := Manifold.isCriticalPoint_comp_iff (I := 𝓡∂ 2)
    (g := fun z : ℂ => (1 + ‖z‖ ^ 2) / 2) hι (h.1.preserves x).bijective_mfderiv.2
    (((SecondDerivative.contDiff_half_norm_sq (n := 1) 1).differentiable (by simp)) _)
  rw [show (fun x => (1 + ‖ι x‖ ^ 2) / 2) = (fun z : ℂ => (1 + ‖z‖ ^ 2) / 2) ∘ ι from rfl, key,
    SecondDerivative.fderiv_half_norm_sq]
  constructor
  · intro h0
    have h1 := DFunLike.congr_fun h0 (ι x)
    rw [innerSL_apply_apply] at h1
    exact inner_self_eq_zero.1 h1
  · intro h0
    rw [h0]
    exact map_zero _

/-- The radial height function of the standard disc is smooth. -/
theorem contMDiff_half_norm_sq (h : IsStandardDisc W ι) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (1 + ‖ι x‖ ^ 2) / 2) :=
  (SecondDerivative.contDiff_half_norm_sq 1).contMDiff.comp h.1.2.1

/-- The radial height function of the standard disc never vanishes: its zero set is the
incoming end, which is empty. -/
theorem half_norm_sq_preimage_zero (ι : W.carrier → ℂ) :
    (fun x => (1 + ‖ι x‖ ^ 2) / 2) ⁻¹' {0} = W.inCollar '' {p | p.1.1 0 = 0} := by
  have h1 : (fun x => (1 + ‖ι x‖ ^ 2) / 2) ⁻¹' {0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => by
      have hx' : (1 + ‖ι x‖ ^ 2) / 2 = 0 := hx
      nlinarith [sq_nonneg ‖ι x‖]
  rw [h1, Set.eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 ×
    (ClosedOrientedManifold.empty 1).carrier | p.1.1 0 = 0}, Set.image_empty]

/-- The radial height function of the standard disc takes the value `1` exactly on the outgoing
end, the boundary circle. -/
theorem half_norm_sq_preimage_one (h : IsStandardDisc W ι) :
    (fun x => (1 + ‖ι x‖ ^ 2) / 2) ⁻¹' {1} = W.outCollar '' {p | p.1.1 0 = 0} := by
  ext x
  rw [← norm_eq_one_iff_of_isStandardDisc h x]
  change (1 + ‖ι x‖ ^ 2) / 2 = 1 ↔ ‖ι x‖ = 1
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg (ι x)) two_ne_zero]
  constructor <;> intro hx <;> linarith

/-- The radial height function of the standard disc takes its values in `[0, 1]`. -/
theorem half_norm_sq_mem_Icc (h : IsStandardDisc W ι) (x : W.carrier) :
    (1 + ‖ι x‖ ^ 2) / 2 ∈ Icc (0 : ℝ) 1 := by
  have h1 := norm_le_one_of_isStandardDisc h x
  have h0 := norm_nonneg (ι x)
  constructor <;> nlinarith

/-- The centre of the standard disc is a non-degenerate critical point of the radial height
function. -/
theorem isNondegenerateCriticalPoint_half_norm_sq (h : IsStandardDisc W ι) {x : W.carrier}
    (h0 : ι x = 0) :
    Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 2) / 2) x := by
  refine Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp (I := 𝓡∂ 2)
    (g := fun z : ℂ => (1 + ‖z‖ ^ 2) / 2)
    (isInteriorPoint_of_isStandardDisc h (by simp [h0]))
    (h.1.2.1.contMDiffAt.of_le ENat.LEInfty.out) (h.1.preserves x).bijective_mfderiv
    (SecondDerivative.contDiff_half_norm_sq 1).contDiffAt ?_ (fun w hw => ⟨w, ?_⟩)
    Filter.EventuallyEq.rfl
  · rw [SecondDerivative.fderiv_half_norm_sq, h0]
    exact map_zero _
  · rw [SecondDerivative.fderiv_fderiv_half_norm_sq, innerSL_apply_apply]
    exact fun h' => hw (inner_self_eq_zero.1 h')

/-- The Hessian of the radial height function at the centre of the standard disc is the
standard inner product of the plane, transported by the differential of the model. -/
theorem chartHessian_half_norm_sq (h : IsStandardDisc W ι) {x : W.carrier} (h0 : ι x = 0)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    Manifold.chartHessianB (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 2) / 2) x u v =
      @inner ℝ ℂ _ (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x u) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x v) := by
  have key := Manifold.chartHessian_of_eventuallyEq_comp (I := 𝓡∂ 2)
    (f := fun x => (1 + ‖ι x‖ ^ 2) / 2) (g := fun z : ℂ => (1 + ‖z‖ ^ 2) / 2) (x := x)
    (isInteriorPoint_of_isStandardDisc h (by simp [h0]))
    (h.1.2.1.contMDiffAt.of_le ENat.LEInfty.out)
    (SecondDerivative.contDiff_half_norm_sq 1).contDiffAt
    (by rw [SecondDerivative.fderiv_half_norm_sq, h0]; exact map_zero _)
    Filter.EventuallyEq.rfl u v
  rw [key, SecondDerivative.fderiv_fderiv_half_norm_sq]
  rfl

/-- **The centre of the disc has index `0`** for the radial height function: it is a minimum. -/
theorem morseIndex_half_norm_sq_of_isStandardDisc (h : IsStandardDisc W ι) {x : W.carrier}
    (h0 : ι x = 0) :
    Manifold.morseIndexB (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 2) / 2) x = 0 := by
  refine Manifold.morseIndex_eq_zero_of_nonneg fun u => ?_
  rw [chartHessian_half_norm_sq h h0]
  exact @real_inner_self_nonneg ℂ _ _ (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x u)

/-- **The centre of the disc has index `2`** for the reversed radial height function: it is a
maximum. -/
theorem morseIndex_one_sub_half_norm_sq_of_isStandardDisc (h : IsStandardDisc W ι)
    {x : W.carrier} (h0 : ι x = 0) :
    Manifold.morseIndexB (𝓡∂ 2) (fun x => 1 - (1 + ‖ι x‖ ^ 2) / 2) x = 2 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  refine (Manifold.morseIndex_eq_finrank_of_neg
    (isInteriorPoint_of_isStandardDisc h (by simp [h0])) fun u hu => ?_).trans hfin
  rw [Manifold.chartHessian_const_sub, neg_apply, neg_apply, chartHessian_half_norm_sq h h0,
    neg_lt_zero]
  refine (@real_inner_self_pos ℂ _ _ (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x u)).2 fun h' => hu ?_
  exact (h.1.preserves x).bijective_mfderiv.1 (h'.trans (map_zero _).symm)

end BordismB
