/-
The handles of a framed surgery satisfy their description.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleEnds
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleModel

/-!
# The handles of a framed surgery satisfy their description

The constructed cobordism of the handles of a surgery gluing, with its levels and its handles, is
a handle model for the profile of the ends.

## Main results

* `BordismPresentation.Signature.isHandleModel_handleCobordism`.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB
open Canon (coreCircle IsFramedSurgeryGluing)
open Canon.RokhlinTrace

noncomputable section

namespace BordismPresentation.Signature

open HandleCobordism

/-- The handles of a surgery gluing, with their levels and charts, are a handle model. -/
theorem isHandleModel_handleCobordism {N N' : ClosedOrientedManifold 3} [Nonempty N.carrier]
    {ι : Type} {τ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier}
    {ψ : N.carrier → N'.carrier}
    (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ) :
    IsHandleModel endProfile τ σ ψ (handleCobordism g) (level g) (handle g) := by
  have haxis : ∀ (i : ι) {T : ℝ}, 0 < T → ∀ z : Circle,
      handleTube (((√T : ℝ) : ℂ) * z, 0) = ((z, 0), -T) := fun i T hT z => by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact Canon.circleDir_mul (Real.sqrt_pos.2 hT) z
    · simp [handleTube]
    · simp [handleTube, Circle.norm_coe, abs_of_nonneg (Real.sqrt_nonneg T), Real.sq_sqrt hT.le]
  have hne : ∀ T : ℝ, 0 < T → ∀ z : Circle, ((√T : ℝ) : ℂ) * z ≠ 0 := fun T hT z =>
    mul_ne_zero (by simp [Real.sqrt_ne_zero', hT]) (Circle.coe_ne_zero z)
  refine
    { profile := isEndProfile_endProfile
      gluing := g
      isLocalDiffeomorphAt_left := fun v p hp => isLocalDiffeomorphAt_level g (.inr hp)
      injOn_left := (injOn_level g).mono fun q hq => .inr hq
      preservesAt_left := fun v p hp => preservesAt_level g (.inr hp)
      isLocalDiffeomorph_handle := isLocalDiffeomorph_handle g
      handle_eq_left := fun i x hx _ => handle_eq_level g i hx
      handle_eq_handle := fun i j x y _ h => (handle_eq_iff g).1 h
      handle_ne_left := fun i x v p hx hp h => ?_
      cover := fun z => ?_
      inMap_eq := fun _ _ _ => rfl
      outMap_eq := fun t p hp => topPoint_image g _ hp
      inMap_core := fun i t z => ?_
      outMap_core := fun i t z => ?_ }
  · obtain ⟨hx1, he⟩ := (level_eq_handle_iff g (.inr hp)).1 h.symm
    refine hp (mem_iUnion.2 ⟨i, (handleTube x).1.1, ?_⟩)
    refine Eq.trans ?_ (Prod.ext_iff.1 he).2.symm
    refine congrArg (τ i) (Prod.ext rfl ?_)
    simp [handleTube, hx.resolve_left hx1]
  · obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g z
    · by_cases hc : q.2 ∈ ⋃ i, coreCircle (τ i)
      · obtain ⟨i, w, hw⟩ := mem_iUnion.1 hc
        have hT : 0 < -q.1 := neg_pos.2 (hq.resolve_right fun h => h hc)
        refine .inr ⟨i, (((√(-q.1) : ℝ) : ℂ) * w, 0), .inr rfl, ?_⟩
        rw [handle_eq_level g i (hne _ hT w), haxis i hT w, neg_neg]
        exact congrArg (level g) (Prod.ext rfl hw)
      · exact .inl ⟨q.1, q.2, hc, rfl⟩
    · exact .inr ⟨i, (0, w), .inl rfl, rfl⟩
  · have hT := isEndProfile_endProfile.pos (-t)
    rw [handle_eq_level g i (hne _ hT z), haxis i hT z]
    rfl
  · have hT := isEndProfile_endProfile.pos t
    show topPoint g (endProfile t, σ i (z, 0)) = _
    rw [topPoint_newTube, handle_eq_iff]
    refine ⟨rfl, ?_⟩
    rw [newTubePoint, ← haxis i hT z, handleUntube_handleTube (hne _ hT z)]
    rfl

end BordismPresentation.Signature
