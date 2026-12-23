/-
An arc moved into the collar kills a straightened link.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.Main
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Wall

/-!
# An arc in the collar of a straightened tangle

When one arc of a straightened tangle is replaced by an arc lying in the collar, the other
components cross the circle at depth one transversely, once below each of their ends.  So the
class of the new tangle vanishes in the reduced algebra.

## Main results

* `Skein.MarkedBridge.IsStraightened.toReduced_mk_eq_zero`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}
  {α : Canon.Skein.StatedTangle S.punctured} {δ : ℝ} {x : α.End → ℝ × ℝ}

/-- An arc meets the circle at depth one only below an end. -/
theorem IsStraightened.eq_of_mem_innerCircle (hs : IsStraightened π α δ x) {j : Fin α.numArcs}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ((α.arc j t).proj.1 : S.carrier) ∈ innerCircle π) :
    ∃ b, (j, b) ∈ collarEnds π α ∧ t = cond b (1 - δ) δ := by
  obtain ⟨⟨q₁, q₂⟩, ⟨-, hq : q₂ = 1⟩, he⟩ := h
  subst hq
  have hc : (arcCurve α j t).1 ∈ closedCollar π :=
    ⟨(q₁, 1), ⟨trivial, zero_le_one, le_rfl⟩, he⟩
  obtain ⟨b, hb, hτ⟩ := hs.arc_collar j t ht hc
  refine ⟨b, hb, ?_⟩
  set τ : ℝ := cond b (1 - t) t with hτdef
  have hτ0 : 0 ≤ τ := by cases b <;> simp [τ, ht.1, ht.2]
  have hst := hs.straight (j, b) hb τ ⟨hτ0, by linarith [hs.pos]⟩
  rw [show cond b (1 - τ) τ = t by cases b <;> simp [τ]] at hst
  have h1 : π ((x (j, b)).1, τ / δ) = π (q₁, 1) := (congrArg Prod.fst hst).symm.trans he.symm
  have h2 := ((hs.strip.eq_iff _ ⟨trivial, div_nonneg hτ0 hs.pos.le, by
    rw [div_lt_iff₀ hs.pos]; linarith [hs.pos]⟩ _ ⟨trivial, zero_le_one, one_lt_two⟩).1 h1).1
  rw [div_eq_one_iff_eq hs.pos.ne'] at h2
  cases b <;> simp only [hτdef, cond_true, cond_false] at h2 ⊢ <;> linarith

/-- **An arc in the collar.** -/
theorem IsStraightened.toReduced_mk_eq_zero (hs : IsStraightened π α δ x) (hb : S.BoundaryMarked)
    (R : Type*) [CommRing R] (A : Rˣ) {i : Fin α.numArcs}
    {arc : Fin α.numArcs → ℝ → FramedPoint S.punctured} {hband : IsTangleBand α.loop arc}
    (hl : S.IsLink ⟨⟨α.numLoops, α.numArcs, α.loop, arc, hband⟩, α.state⟩)
    (harc : ∀ j, j ≠ i → arc j = α.arc j)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, ((arc i t).proj.1 : S.carrier) ∈ π '' (univ ×ˢ Ico (0 : ℝ) 1)) :
    S.toReducedSkeinAlgebra R A (Canon.MarkedSurface.MarkedSkeinAlgebra.mk R A _ hl) = 0 := by
  set β : Canon.Skein.StatedTangle S.punctured :=
    ⟨⟨α.numLoops, α.numArcs, α.loop, arc, hband⟩, α.state⟩
  have hnot : ∀ t ∈ Icc (0 : ℝ) 1, ((β.arc i t).proj.1 : S.carrier) ∉ innerCircle π := by
    intro t ht
    rintro ⟨⟨q₁, q₂⟩, ⟨-, hq : q₂ = 1⟩, he⟩
    obtain ⟨⟨p₁, p₂⟩, ⟨-, hp⟩, he'⟩ := hi t ht
    subst hq
    have h : π (p₁, p₂) = π (q₁, 1) := he'.trans he.symm
    exact hp.2.ne ((hs.strip.eq_iff _ ⟨trivial, hp.1, hp.2.trans one_lt_two⟩ _
      ⟨trivial, zero_le_one, one_lt_two⟩).1 h).1
  have hloop : ∀ j t, ((β.loop j t).proj.1 : S.carrier) ∉ innerCircle π := fun j t h =>
    hs.loop_collar j t (image_mono (prod_mono_right fun r (hr : r = 1) =>
      by subst hr; exact ⟨zero_le_one, le_rfl⟩) h)
  refine toReduced_mk_eq_zero_of_arc_in_collar hs.strip hb R A hl (i := i) hi
    (w := fun p => (α.arc p.1 (cond p.2 (1 - δ) δ)).proj) ?_ hloop ?_
  · rintro _ ⟨q, hq, rfl⟩ hy
    rcases hq with hq | hq
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
      exact absurd hy (hloop j t)
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hq
      have hji : j ≠ i := fun h => hnot t ht (h ▸ hy)
      change ((arc j t).proj.1 : S.carrier) ∈ innerCircle π at hy
      rw [harc j hji] at hy
      obtain ⟨b, hbm, rfl⟩ := hs.eq_of_mem_innerCircle ht hy
      refine ⟨(j, b), hji, ?_, congrArg Bundle.TotalSpace.proj (congrFun (harc j hji) _)⟩
      show ((arc j (endTime b)).proj.1 : S.carrier) ∈ outerCircle π
      rw [harc j hji]
      exact hbm
  · intro j t ht hy
    have hji : j ≠ i := fun h => hnot t ht (h ▸ hy)
    change ((arc j t).proj.1 : S.carrier) ∈ innerCircle π at hy
    show shadowVelocity (fun u => (arc j u).proj.1) t ≠ 0
    rw [harc j hji] at hy ⊢
    obtain ⟨b, hbm, rfl⟩ := hs.eq_of_mem_innerCircle ht hy
    intro h0
    have hcurve : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (α.arc j u).proj.1) (Icc 0 1)
        (cond b (1 - δ) δ) :=
      (((contMDiff_fst.comp (Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : S.punctured × ℝ → Type _))).comp_contMDiffOn
          (α.isTangleBand.smooth j)) _ ht).mdifferentiableWithinAt (by simp)
    have hu := (uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt
    -- the line in the collar
    set c : ℝ → ℝ × ℝ := fun u => ((x (j, b)).1, cond b (1 - u) u / δ)
    have hc1 : c (cond b (1 - δ) δ) = ((x (j, b)).1, 1) := by
      cases b <;> simp [c, hs.pos.ne']
    have hcd : HasDerivAt c (0, cond b (-1) 1 / δ) (cond b (1 - δ) δ) := by
      cases b
      · exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).div_const δ)
      · exact (hasDerivAt_const _ _).prodMk
          (((hasDerivAt_id _).const_sub 1).div_const δ)
    have hev : (fun u => ((α.arc j u).proj.1 : S.carrier)) =ᶠ[𝓝[Icc 0 1] cond b (1 - δ) δ]
        π ∘ c := by
      have hopen : IsOpen {u : ℝ | cond b (1 - u) u < 2 * δ} := by
        cases b
        · exact isOpen_lt continuous_id continuous_const
        · exact isOpen_lt (continuous_const.sub continuous_id) continuous_const
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (by
        cases b <;> simp <;> linarith [hs.pos]))] with v hv₁ hv₂
      have hst := hs.straight (j, b) hbm (cond b (1 - v) v) ⟨by
        cases b <;> simp only [cond_true, cond_false] <;> linarith [hv₁.1, hv₁.2], hv₂⟩
      rw [show cond b (1 - cond b (1 - v) v) (cond b (1 - v) v) = v by cases b <;> simp] at hst
      exact congrArg Prod.fst hst
    have hloc := hs.strip.isLocalDiffeomorphAt (c (cond b (1 - δ) δ))
      (by rw [hc1]; exact ⟨one_pos, one_lt_two⟩)
    have hd := (hloc.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
      (cond b (1 - δ) δ) hcd.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt (s := Icc 0 1)
    have hv := ((contMDiff_subtype_val (I := 𝓡∂ 2) (n := ∞)
      (U := S.punctured)) _).mdifferentiableAt (by simp)
      |>.hasMFDerivAt.comp_hasMFDerivWithinAt _ hcurve.hasMFDerivWithinAt
    have he := (hd.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)).mfderivWithin hu
    have he' := hv.mfderivWithin hu
    have hz := congrArg (fun L => L (1 : ℝ)) (he'.symm.trans he)
    have hker : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π (c (cond b (1 - δ) δ))
        ((0 : ℝ), cond b (-1 : ℝ) 1 / δ) = 0 := by
      refine Eq.trans ?_ (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : S.punctured → S.carrier)
        ((α.arc j (cond b (1 - δ) δ)).proj.1)))
      refine Eq.trans ?_ (congrArg _ h0)
      refine Eq.trans ?_ hz.symm
      show _ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π (c (cond b (1 - δ) δ))
        ((1 : ℝ) • (((0 : ℝ), cond b (-1 : ℝ) 1 / δ) : ℝ × ℝ))
      rw [one_smul]
    have hinj := (hloc.mfderivToContinuousLinearEquiv (by simp)).injective
    have h1 : (((0 : ℝ), cond b (-1 : ℝ) 1 / δ) : ℝ × ℝ) = 0 :=
      hinj (hker.trans (map_zero _).symm)
    cases b <;> simp [hs.pos.ne'] at h1

end Skein.MarkedBridge
