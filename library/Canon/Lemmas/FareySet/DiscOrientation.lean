/-
The orientation given by the cusps of the disc.
-/
import Canon.FareySet.SurfaceSymmetry
import Canon.Lemmas.FareySet.DiscModel

/-!
# The orientation given by the cusps of the disc

With every boundary point as a cusp, the counterclockwise order of the cusps of the open disc is
counterclockwise for the standard orientation and not for the opposite one, for which the
clockwise order is.

## Main results

* `FareySet.DiscModel.inducesOrientation`, `FareySet.DiscModel.inducesOrientation_neg`,
  `FareySet.DiscModel.not_inducesOrientation_neg`.
-/

noncomputable section

namespace FareySet.DiscModel

open Filter Topology Metric
open scoped Manifold ComplexConjugate

/-- The standard orientation of the disc makes the counterclockwise order counterclockwise. -/
theorem inducesOrientation : InducesOrientation orientation (id : disc → disc) cusp :=
  ⟨Subtype.val, id, continuous_subtype_val, Subtype.val_injective, norm_lt_one,
    fun _ => tendsto_comap, fun _ _ _ => Iff.rfl, fun e => ⟨toDisc, e, toDisc_of_mem e.2,
      Filter.eventually_of_mem (disc.2.mem_nhds e.2) fun z hz => continuousAt_toDisc ⟨z, hz⟩,
      preservesAt_toDisc e,
      (isOrientationPreservingAt_id (e : ℂ)).congr
        ((eventually_coe_toDisc e).mono fun _ h => h.symm)⟩⟩

/-- The opposite orientation makes the clockwise order counterclockwise. -/
theorem inducesOrientation_neg :
    InducesOrientation (-orientation) (id : disc → disc) (fun c => cusp (-c)) :=
  ⟨fun e => conj (e : ℂ), id, Complex.continuous_conj.comp continuous_subtype_val,
    fun _ _ h => Subtype.ext ((starRingEnd ℂ).injective h),
    fun e => (RCLike.norm_conj _).trans_lt (norm_lt_one e),
    fun c => by simpa using tendsto_conj_cusp (-c), fun _ _ _ => Iff.rfl,
    fun e => ⟨fun z => toDisc (conj z), conj (e : ℂ), toDisc_conj_conj e,
      eventually_continuousAt_toDisc_conj e, preservesAt_toDisc_conj e,
      (isOrientationPreservingAt_id _).congr
        ((eventually_conj_toDisc_conj e).mono fun _ h => h.symm)⟩⟩

/-- The opposite orientation does not make the counterclockwise order counterclockwise. -/
theorem not_inducesOrientation_neg :
    ¬ InducesOrientation (-orientation) (id : disc → disc) cusp := by
  rintro ⟨h, θ, hc, hi, hlt, hlim, hθ, hloc⟩
  obtain ⟨σ, a, hσ, hev, hor, hop⟩ := hloc ⟨0, mem_ball_self one_pos⟩
  obtain ⟨A, hd, ho⟩ := hasFDerivAt_val_comp (σ := σ) hor
  have hdet : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) < 0 :=
    (_root_.Orientation.map_eq_neg_iff_det_neg (M := ℂ) _ A (by simp)).1 ho
  set g : ℂ → ℂ := fun z => h (toDisc z) with hg
  have hgc : ContinuousOn g (ball 0 1) := fun z hz =>
    (hc.continuousAt.comp (continuousAt_toDisc ⟨z, hz⟩)).continuousWithinAt
  have hgi : Set.InjOn g (ball 0 1) := fun z hz w hw he => by
    have := hi he
    rw [toDisc_of_mem hz, toDisc_of_mem hw] at this
    exact congrArg Subtype.val this
  have hglim : ∀ c : Real.Angle,
      Tendsto g (𝓝[ball 0 1] (c.toCircle : ℂ)) (𝓝 ((θ c).toCircle : ℂ)) := fun c => by
    refine (hlim c).comp (tendsto_comap_iff.2 (Tendsto.congr' ?_ (tendsto_id.mono_left
      nhdsWithin_le_nhds)))
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [toDisc_of_mem hz]
  have hbad : ¬ IsOrientationPreservingAt (fun z => conj (g z)) 0 :=
    not_isOrientationPreservingAt_conj_drawing hgc hgi (fun z _ => hlt _) hθ hglim
  have hgood : IsOrientationPreservingAt g 0 :=
    (Complex.isOrientationPreservingAt_or_conj isOpen_ball hgc hgi
      (mem_ball_self one_pos)).resolve_right hbad
  set L : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
    (A.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ)
  have hdet' : 0 < L.det := by
    show 0 < LinearMap.det ((Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ (A : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp, det_conj_equiv]
    linarith
  have hcont : ∀ᶠ y in 𝓝 a, ContinuousAt (fun z => conj (σ z : ℂ)) y := by
    filter_upwards [hev] with y hy
    exact Complex.continuous_conj.continuousAt.comp (continuous_subtype_val.continuousAt.comp hy)
  have hσ' : IsOrientationPreservingAt (fun z => conj (σ z : ℂ)) a :=
    isOrientationPreservingAt_of_hasFDerivAt (L := L)
      (Complex.conjCLE.hasFDerivAt.comp a hd) hcont hdet'
  have hgg : IsOrientationPreservingAt (fun z => conj (g (conj z))) 0 := by
    have h2 := hgood.conj Complex.conjCLE
    rw [map_zero] at h2
    exact h2
  have h3 : IsOrientationPreservingAt (fun z => conj (g (conj (conj (σ z : ℂ))))) a := by
    have hval : conj (σ a : ℂ) = 0 := by rw [hσ]; exact map_zero _
    have hgg' : IsOrientationPreservingAt (fun z => conj (g (conj z))) (conj (σ a : ℂ)) :=
      hval.symm ▸ hgg
    exact IsOrientationPreservingAt.comp (k := fun z => conj (g (conj z)))
      (g := fun z => conj (σ z : ℂ)) hgg' hσ'
  refine Complex.not_isOrientationPreservingAt_conj hop
    (h3.congr (Eventually.of_forall fun z => ?_))
  show conj (g (conj (conj (σ z : ℂ)))) = conj (h (σ z))
  rw [Complex.conj_conj]
  exact congrArg (fun w => conj (h w)) (toDisc_of_mem (σ z).2)

end FareySet.DiscModel
