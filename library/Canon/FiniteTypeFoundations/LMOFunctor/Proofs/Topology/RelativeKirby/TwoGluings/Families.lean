/-
Framed tangles joined by families of closed components.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Components
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SphereBox
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlackboardHomotopy

/-!
# Moves along families of closed components

Two framed tangles with the same arcs, their framings differing along the arcs by positive
multiples and velocities, are one isotopy move apart when a family of closed components in the box
off the arcs joins their closed components, renumbered and run backwards as one likes.

## Main results

* `FiniteTypeFoundations.RelativeKirby.tangleMove_of_family`
* `FiniteTypeFoundations.RelativeKirby.tangleMove_of_framings`
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a k k' : ℕ}

/-- The vector `w` is a positive multiple of `v` up to a multiple of the velocity `u`. -/
def IsPositiveMultiple {V : Type*} [AddCommGroup V] [Module ℝ V] (u v w : V) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ w = c • v + d • u

namespace IsPositiveMultiple

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {u v w : V}

/-- A vector is a positive multiple of itself. -/
theorem refl (u v : V) : IsPositiveMultiple u v v := ⟨1, 0, one_pos, by simp⟩

/-- The relation is symmetric. -/
theorem symm (h : IsPositiveMultiple u v w) : IsPositiveMultiple u w v := by
  obtain ⟨c, d, hc, rfl⟩ := h
  refine ⟨c⁻¹, -(c⁻¹ * d), inv_pos.2 hc, ?_⟩
  rw [smul_add, inv_smul_smul₀ hc.ne', smul_smul, neg_smul, add_neg_cancel_right]

/-- A linear map keeps the relation. -/
theorem map {V' : Type*} [AddCommGroup V'] [Module ℝ V'] (f : V →ₗ[ℝ] V')
    (h : IsPositiveMultiple u v w) : IsPositiveMultiple (f u) (f v) (f w) := by
  obtain ⟨c, d, hc, rfl⟩ := h
  exact ⟨c, d, hc, by simp⟩

/-- A velocity with the other sign gives the same relation. -/
theorem smul_velocity {e : ℝ} (he : e ≠ 0) (h : IsPositiveMultiple u v w) :
    IsPositiveMultiple (e • u) v w := by
  obtain ⟨c, d, hc, rfl⟩ := h
  exact ⟨c, d * e⁻¹, hc, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ he, mul_one]⟩

/-- On the segment between related vectors no vector is along the velocity. -/
theorem segment_ne (h : IsPositiveMultiple u v w) (hv : ∀ c : ℝ, v ≠ c • u) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (e : ℝ) : (1 - s) • v + s • w ≠ e • u := by
  obtain ⟨c, d, hc, rfl⟩ := h
  intro he
  have hpos : 0 < 1 - s + s * c := by
    rcases hs.1.eq_or_lt with rfl | h0
    · simp
    · nlinarith [mul_pos h0 hc, hs.2]
  refine hv ((1 - s + s * c)⁻¹ * (e - s * d)) ?_
  have h1 : (1 - s + s * c) • v = (e - s * d) • u := by
    rw [sub_smul e, ← he]
    module
  rw [mul_smul, ← h1, inv_smul_smul₀ hpos.ne']

end IsPositiveMultiple

/-- Framings related by positive multiples and velocities are homotopic. -/
theorem areFramingsHomotopic_of_multiple {γ v w : ℝ → E} (hv : Canon.IsFraming γ v)
    (hw : Canon.IsFraming γ w) (h : ∀ t, IsPositiveMultiple (deriv γ t) (v t) (w t)) :
    Canon.AreFramingsHomotopic γ v w :=
  Canon.areFramingsHomotopic_of_segment hv hw fun _ hs t c =>
    (h t).segment_ne (hv.ne_smul_deriv t) hs c

/-- The velocity of a curve seen in space. -/
theorem deriv_spaceEquiv {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    deriv (fun t => spaceEquiv (γ t)) t = spaceEquiv (deriv γ t) :=
  (spaceEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

/-- The framing of a closed component, run either way, is a framing in space. -/
theorem isFraming_circle (S : FramedTangleB a k) (j : Fin k) (b : Bool) :
    Canon.IsFraming (fun t => spaceEquiv (S.circle j (TangleB.negParam b t)))
      fun t => spaceEquiv (S.circleFrame j (TangleB.negParam b t)) := by
  have hR := (S.reverse (fun _ => false) fun _ => b).circleFrame_not_tangent j
  refine ⟨spaceEquiv.contDiff.comp ((S.circleFrame_contDiff j).comp
    (TangleB.negParam_contDiff b)), fun t => ?_, fun t c e => hR t c ?_⟩
  · exact congrArg spaceEquiv
      ((S.reverse (fun _ => false) fun _ => b).circleFrame_periodic j t)
  · refine spaceEquiv.injective (e.trans ?_)
    rw [map_smul]
    congr 1
    exact deriv_spaceEquiv
      (((S.circle_contDiff j).comp (TangleB.negParam_contDiff b)).differentiable (by simp) t)

/-- **Tangles joined by a family of closed components in the box off the arcs differ by an
isotopy move.** -/
theorem tangleMove_of_family {S : FramedTangleB a k} {S' : FramedTangleB a k'}
    (e : Fin k ≃ Fin k') (r : Fin k → Bool) (hw : S'.width = S.width) (hh : S'.height = S.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S'.arc i t = S.arc i t ∧
      IsPositiveMultiple (deriv (S.arc i) t) (S.arcFrame i t) (S'.arcFrame i t))
    (γ ν : Fin k → ℝ → ℝ → ℝ × ℝ × ℝ) (hγ : ∀ j, ContDiff ℝ ∞ (Function.uncurry (γ j)))
    (hν : ∀ j, ContDiff ℝ ∞ (Function.uncurry (ν j)))
    (hγp : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (γ j s) 1)
    (hνp : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (ν j s) 1)
    (hnd : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      deriv (γ j s) t ≠ 0 ∧ ∀ c : ℝ, ν j s t ≠ c • deriv (γ j s) t)
    (hinj : ∀ j j', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      γ j s t = γ j' s t' → j = j' ∧ t = t')
    (hbox : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      γ j s t ∈ TangleB.openBox S.width S.height ∧
        ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, S.arc i u ≠ γ j s t)
    (h0 : ∀ j t, γ j 0 t = S.circle j (TangleB.negParam (r j) t) ∧
      ν j 0 t = S.circleFrame j (TangleB.negParam (r j) t))
    (h1 : ∀ j t, γ j 1 t = S'.circle (e j) t ∧ ν j 1 t = S'.circleFrame (e j) t) :
    TangleMove ⟨k, S⟩ ⟨k', S'⟩ := by
  obtain rfl : k = k' := by simpa using Fintype.card_congr e
  set σ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hsγ : ∀ f : ℝ → ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (Function.uncurry f) →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => f (σ p.1) p.2 := fun f hf =>
    hf.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  let R := S.reverse (fun _ => false) r
  let F : Fin a → ℝ → ℝ → ℝ × ℝ × ℝ := fun i s t =>
    (1 - σ s) • S.arcFrame i t + σ s • S'.arcFrame i t
  have hF : ∀ i, ContDiff ℝ ∞ (Function.uncurry (F i)) := fun i => by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h).smul ((S.arcFrame_contDiff i).comp contDiff_snd)).add
      (h.smul ((S'.arcFrame_contDiff i).comp contDiff_snd))
  let K : ℝ → FramedTangleB a k := fun s =>
    { width := S.width
      height := S.height
      width_pos := S.width_pos
      height_pos := S.height_pos
      arc := R.arc
      circle := fun j => γ j (σ s)
      arc_contDiff := R.arc_contDiff
      circle_contDiff := fun j => (hγ j).comp ((contDiff_const (c := σ s)).prodMk contDiff_id)
      circle_periodic := fun j => hγp j _ (hσ s)
      arc_deriv_ne_zero := R.arc_deriv_ne_zero
      circle_deriv_ne_zero := fun j t => (hnd j _ (hσ s) t).1
      arc_injective := R.arc_injective
      circle_injective := fun j j' t ht t' ht' => hinj j j' _ (hσ s) t ht t' ht'
      arc_ne_circle := fun i j t ht t' => (hbox j _ (hσ s) t').2 i t ht
      arc_mem_openBox := R.arc_mem_openBox
      circle_mem_openBox := fun j t => (hbox j _ (hσ s) t).1
      arc_zero_mem := R.arc_zero_mem
      arc_one_mem := R.arc_one_mem
      arcFrame := fun i => F i s
      circleFrame := fun j => ν j (σ s)
      arcFrame_not_tangent := fun i t ht =>
        (harc i t ht).2.segment_ne (S.arcFrame_not_tangent i t ht) (hσ s)
      arcFrame_zero := fun i => by
        show F i s 0 = _
        simp only [F, S.arcFrame_zero, S'.arcFrame_zero, ← add_smul, sub_add_cancel, one_smul]
      arcFrame_one := fun i => by
        show F i s 1 = _
        simp only [F, S.arcFrame_one, S'.arcFrame_one, ← add_smul, sub_add_cancel, one_smul]
      arcFrame_contDiff := fun i => (hF i).comp ((contDiff_const (c := s)).prodMk contDiff_id)
      circleFrame_not_tangent := fun j t => (hnd j _ (hσ s) t).2
      circleFrame_periodic := fun j => hνp j _ (hσ s)
      circleFrame_contDiff := fun j =>
        (hν j).comp ((contDiff_const (c := σ s)).prodMk contDiff_id) }
  refine .isotopy r ⟨K, ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl)
      (fun i => (R.arc_contDiff i).comp contDiff_snd) (fun j => hsγ _ (hγ j)),
      hF, fun j => hsγ _ (hν j)⟩,
    TangleB.HasFixedEnds.of_forall (fun _ _ => rfl) (fun _ _ => rfl), ?_, ?_⟩
  · refine ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun _ t => t, TangleB.IsReparamVia.of_forall
      rfl rfl (fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun _ _ => rfl⟩)
      (fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t => ?_⟩), fun i t _ => ?_,
      fun j t => ?_⟩
    · show γ j (σ 0) t = _
      simp only [σ, Real.smoothTransition.zero]
      rw [(h0 j t).1]
      rfl
    · show F i 0 t = _
      simp only [F, σ, Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
      rfl
    · show ν j (σ 0) t = _
      simp only [σ, Real.smoothTransition.zero]
      rw [(h0 j t).2]
      rfl
  · refine ⟨Equiv.refl _, e, fun _ t => t, fun _ t => t, TangleB.IsReparamVia.of_forall
      hw.symm hh.symm (fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t ht => (harc i t ht).1⟩)
      (fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t => ?_⟩),
      fun i t _ => ?_, fun j t => ?_⟩
    · show _ = γ j (σ 1) t
      simp only [σ, Real.smoothTransition.one]
      rw [(h1 j t).1]
    · show _ = F i 1 t
      simp only [F, σ, Real.smoothTransition.one, sub_self, one_smul, zero_smul, zero_add]
      rfl
    · show _ = ν j (σ 1) t
      simp only [σ, Real.smoothTransition.one]
      rw [(h1 j t).2]

/-- **Tangles with the same closed components up to renumbering and reversal, their framings
homotopic, differ by an isotopy move.** -/
theorem tangleMove_of_framings {S : FramedTangleB a k} {S' : FramedTangleB a k'}
    (e : Fin k ≃ Fin k') (r : Fin k → Bool) (hw : S'.width = S.width) (hh : S'.height = S.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S'.arc i t = S.arc i t ∧
      IsPositiveMultiple (deriv (S.arc i) t) (S.arcFrame i t) (S'.arcFrame i t))
    (hcirc : ∀ j t, S'.circle (e j) t = S.circle j (TangleB.negParam (r j) t))
    (hframe : ∀ j, Canon.AreFramingsHomotopic
      (fun t => spaceEquiv (S.circle j (TangleB.negParam (r j) t)))
      (fun t => spaceEquiv (S.circleFrame j (TangleB.negParam (r j) t)))
      (fun t => spaceEquiv (S'.circleFrame (e j) t))) :
    TangleMove ⟨k, S⟩ ⟨k', S'⟩ := by
  choose F hFs hFf hF0 hF1 using hframe
  let R := S.reverse (fun _ => false) r
  refine tangleMove_of_family e r hw hh harc (fun j _ => R.circle j)
    (fun j s t => spaceEquiv.symm (F j s t)) (fun j => (R.circle_contDiff j).comp contDiff_snd)
    (fun j => spaceEquiv.symm.contDiff.comp (hFs j)) (fun j _ _ => R.circle_periodic j)
    (fun j s _ t => congrArg spaceEquiv.symm ((hFf j s).periodic t))
    (fun j s _ t => ⟨R.circle_deriv_ne_zero j t, fun c he => (hFf j s).ne_smul_deriv t c ?_⟩)
    (fun j j' _ _ => R.circle_injective j j')
    (fun j _ _ t => ⟨R.circle_mem_openBox j t, fun i u hu => R.arc_ne_circle i j u hu t⟩)
    (fun j t => ⟨rfl, ?_⟩) fun j t => ⟨(hcirc j t).symm, ?_⟩
  · refine (spaceEquiv.apply_symm_apply _).symm.trans ((congrArg spaceEquiv he).trans ?_)
    rw [map_smul]
    congr 1
    exact (deriv_spaceEquiv ((R.circle_contDiff j).differentiable (by simp) t)).symm
  · show spaceEquiv.symm (F j 0 t) = _
    rw [hF0, ContinuousLinearEquiv.symm_apply_apply]
  · show spaceEquiv.symm (F j 1 t) = _
    rw [hF1, ContinuousLinearEquiv.symm_apply_apply]

/-- The framed tangle of some of the closed components. -/
def selectCircles (S : FramedTangleB a k) (f : Fin k' ↪ Fin k) : FramedTangleB a k' where
  width := S.width
  height := S.height
  width_pos := S.width_pos
  height_pos := S.height_pos
  arc := S.arc
  circle j := S.circle (f j)
  arc_contDiff := S.arc_contDiff
  circle_contDiff j := S.circle_contDiff (f j)
  circle_periodic j := S.circle_periodic (f j)
  arc_deriv_ne_zero := S.arc_deriv_ne_zero
  circle_deriv_ne_zero j := S.circle_deriv_ne_zero (f j)
  arc_injective := S.arc_injective
  circle_injective j j' t ht t' ht' h :=
    (S.circle_injective (f j) (f j') t ht t' ht' h).imp_left fun hj => f.injective hj
  arc_ne_circle i j := S.arc_ne_circle i (f j)
  arc_mem_openBox := S.arc_mem_openBox
  circle_mem_openBox j := S.circle_mem_openBox (f j)
  arc_zero_mem := S.arc_zero_mem
  arc_one_mem := S.arc_one_mem
  arcFrame := S.arcFrame
  circleFrame j := S.circleFrame (f j)
  arcFrame_not_tangent := S.arcFrame_not_tangent
  arcFrame_zero := S.arcFrame_zero
  arcFrame_one := S.arcFrame_one
  arcFrame_contDiff := S.arcFrame_contDiff
  circleFrame_not_tangent j := S.circleFrame_not_tangent (f j)
  circleFrame_periodic j := S.circleFrame_periodic (f j)
  circleFrame_contDiff j := S.circleFrame_contDiff (f j)

end FiniteTypeFoundations.RelativeKirby

end
