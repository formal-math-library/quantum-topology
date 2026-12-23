/-
The reflection of a vacuum circle about the middle of the black half.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleReflection

/-!
# The reflection about the middle of the black half

Conjugated by an implementer of the rotation by `1`, the reflection of a vacuum circle about `0`
becomes the one about `1`, which exchanges the two defect points.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.exists_reflection_one`: this antiunitary involution.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net.CircleRep

variable {A : Net} {C : CircleRep A}

/-- **The reflection `t ↦ 2 - t` of the vacuum circle.** -/
theorem IsVacuum.exists_reflection_one (hC : C.IsVacuum) (hA : A.IsConformal) :
    ∃ Θ : C.space ≃ₗᵢ⋆[ℂ] C.space, (∀ v, Θ (Θ v) = v) ∧
      ∀ {J J' : Interval} (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4)
        (f : Interval.Emb J J'), (∀ t, (f t : ℝ) = 2 - t) → ∀ x,
          transpose Θ (C.act J hJ x) = C.act J' hJ' (A.map f x) := by
  have hΦ : IsCircleDiffeo fun t : ℝ => t + 1 :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, fun t => by ring⟩
  obtain ⟨Θ₀, hΘ₀, hrefl⟩ := hC.exists_reflection hA
  obtain ⟨V, hV⟩ := C.exists_implements hA hΦ
  let u : C.space ≃ₗᵢ[ℂ] C.space := Unitary.linearIsometryEquiv V
  have hu : ∀ v, (V : C.space →L[ℂ] C.space) v = u v := fun _ => rfl
  have hu' : ∀ v, star (V : C.space →L[ℂ] C.space) v = u.symm v := fun v => u.injective <| by
    rw [u.apply_symm_apply, ← hu]
    exact DFunLike.congr_fun (Unitary.mul_star_self_of_mem V.2) v
  refine ⟨(u.symm.trans Θ₀).trans u, fun v => ?_, fun {J J'} hJ hJ' f hf x => ?_⟩
  · show u (Θ₀ (u.symm (u (Θ₀ (u.symm v))))) = v
    rw [u.symm_apply_apply, hΘ₀, u.apply_symm_apply]
  · let L : Interval := ⟨J.lo - 1, J.hi - 1, by linarith [J.lt]⟩
    let L' : Interval := ⟨-L.hi, -L.lo, neg_lt_neg L.lt⟩
    have hL : L.hi - L.lo < 4 := by show J.hi - 1 - (J.lo - 1) < 4; linarith
    have hL' : L'.hi - L'.lo < 4 := by
      show -(J.lo - 1) - -(J.hi - 1) < 4; linarith
    let d : Interval.Emb J L :=
      Interval.Emb.shift (-1) (show J.lo - 1 ≤ _ by linarith) (show _ ≤ J.hi - 1 by linarith)
    let g : Interval.Emb L J :=
      Interval.Emb.shift 1 (show J.lo ≤ J.lo - 1 + 1 by linarith)
        (show J.hi - 1 + 1 ≤ J.hi by linarith)
    let f₀ : Interval.Emb L L' := Interval.Emb.reflect 0 (by simp [L']) (by simp [L'])
    let g' : Interval.Emb L' J' := Interval.Emb.shift 1
      (show J'.lo ≤ -(J.hi - 1) + 1 by linarith [(f ⟨J.hi, J.hi_mem⟩).2.1, hf ⟨J.hi, J.hi_mem⟩])
      (show -(J.lo - 1) + 1 ≤ J'.hi by linarith [(f ⟨J.lo, J.lo_mem⟩).2.2, hf ⟨J.lo, J.lo_mem⟩])
    have e : A.map g (A.map d x) = x :=
      (A.map_map_eq g d (Interval.Emb.id J) (fun t => neg_add_cancel_right (t : ℝ) 1) x).trans
        (A.map_id J x)
    have h₁ : C.act J hJ x =
        (V : C.space →L[ℂ] C.space) * C.act L hL (A.map d x) *
          star (V : C.space →L[ℂ] C.space) := by
      rw [hV hL hJ g (fun _ => rfl), e]
    have h₂ := hV hL' hJ' g' (fun _ => rfl) (A.map f₀ (A.map d x))
    have h₃ : A.map g' (A.map f₀ (A.map d x)) = A.map f x := by
      rw [← A.map_comp, ← A.map_comp]
      exact A.map_congr (fun t => (show 0 - ((t : ℝ) + -1) + 1 = 2 - t by ring).trans (hf t).symm) x
    rw [h₃, ← hrefl hL hL' f₀ (fun t => zero_sub (t : ℝ))] at h₂
    rw [← h₂]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [transpose_apply]
    show u (Θ₀ (u.symm (star (C.act J hJ x) (u (Θ₀ (u.symm v)))))) =
      (V : C.space →L[ℂ] C.space) (transpose Θ₀ (C.act L hL (A.map d x))
        (star (V : C.space →L[ℂ] C.space) v))
    rw [transpose_apply, hu, hu', h₁, star_mul, star_mul, star_star]
    show u (Θ₀ (u.symm ((V : C.space →L[ℂ] C.space) (star (C.act L hL (A.map d x))
      (star (V : C.space →L[ℂ] C.space) (u (Θ₀ (u.symm v)))))))) = _
    rw [hu, hu', u.symm_apply_apply, u.symm_apply_apply]

end Net.CircleRep

end ConformalNet
