/-
Rotations that are adapted to frames along the boundary of nearby curves.
-/
import Canon.Lemmas.BareCurves.Linear.Adapted
import Canon.Lemmas.BareCurves.Linear.CarriedRotation
import Canon.Lemmas.BareCurves.Linear.NearFrames
import Canon.Lemmas.BareCurves.Linear.TangentLines
import Canon.Lemmas.BareCurves.Linear.TransportExists
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Adapted rotations along nearby curves

In a smooth family of holomorphic curves transport carries the direction of the boundary of a curve
to positive multiples of the directions of the nearby boundaries.  So it carries frames along the
boundary that begin with its direction to such frames, and adapted rotations to adapted rotations.

## Main results

* `BareCurves.IsTransport.eventually_exists_single`: the directions of the boundaries.
* `BareCurves.IsTransport.eventually_exists_isAdapted`: the rotations.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- At the boundary a diffeomorphism keeps the side of the surface. -/
private theorem surfaceDeriv_single_zero_pos {S T : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T]
    (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) :
    0 < surfaceDeriv e p (EuclideanSpace.single 0 1) 0 := by
  have hin {S T : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T]
    (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) : 0 ≤ surfaceDeriv e p v 0 := by
    let : ChartedSpace (EuclideanHalfSpace (1 + 1)) T :=
      inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) T)
    refine Manifold.mfderiv_apply_zero_nonneg (m := 1) (W := T) (e.mdifferentiable (by simp) p)
      ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp) ?_
    have hr := extChartAt_target_subset_range p (mem_extChartAt_target (I := 𝓡∂ 2) p)
    rw [range_modelWithCornersEuclideanHalfSpace] at hr ⊢
    exact add_nonneg hr hv
  refine (hin e hp (by simp)).lt_of_ne fun h => ?_
  have h1 := hin e.symm ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
    (v := -surfaceDeriv e p (EuclideanSpace.single 0 1)) (by rw [PiLp.neg_apply, ← h, neg_zero])
  have h2 := DFunLike.congr_fun (surfaceDeriv_symm_comp e p) (EuclideanSpace.single 0 1)
  rw [ContinuousLinearMap.comp_apply] at h2
  rw [map_neg, h2] at h1
  simp at h1
  linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {S S' : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S] [BorderedRiemannSurface S']

section CommonPart

variable {J J' : EndoField E X} {u : S → X} {u' : S' → X} {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'}
  {T T' I : S → E →L[ℝ] E} {I' : S' → E →L[ℝ] E}

/-- The direction of the boundary of one curve is carried to a multiple of that of the other. -/
private theorem IsCommonPart.exists_single (h : IsCommonPart J J' i u u' univ φ φ.symm T T' I I')
    (hu : IsBorderedCurve J i u) (hu' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u')
    (hi' : ∀ p, Injective (curveDeriv (E := E) u' p))
    (hb : MapsTo u' ((𝓡∂ 2).boundary S') (range i)) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) :
    ∃ c : ℝ, c ≠ 0 ∧
      T' p (curveDeriv u' (φ p) (EuclideanSpace.single 1 1)) =
        c • curveDeriv u p (EuclideanSpace.single 1 1) := by
  have hp' := (BorderedRiemannSurface.apply_mem_boundary_iff φ p).2 hp
  obtain ⟨m, hm⟩ := hu.mapsTo hp
  obtain ⟨m', hm'⟩ := hb hp'
  obtain ⟨v, hv⟩ := exists_threefoldDeriv_eq_of_eventually hu.isSmoothEmbedding
    ((hu' (φ p)).mdifferentiableAt (by simp)) hp' (.of_forall fun q hq => hb hq) hm'
    (EuclideanSpace.single 0 1)
  have h1 : Manifold.BoundaryStatement.insertZero 2 (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp [Manifold.BoundaryStatement.insertZero]
  rw [h1] at hv
  obtain ⟨w, hw⟩ := h.exists_threefoldDeriv hu trivial hp hm hm' v
  obtain ⟨a, ha⟩ := h.exists_curveDeriv hu.injective hi' (p := p) trivial
    (EuclideanSpace.single 1 1)
  obtain ⟨w₁, hw₁⟩ := hu.exists_threefoldDeriv_eq hp hm
  have h2 : threefoldDeriv i m w = curveDeriv u p a :=
    h.injective (p := p) trivial (hw.trans (hv.trans ha.symm))
  have h3 : a = a 1 • EuclideanSpace.single 1 1 + a 0 • turn (EuclideanSpace.single 1 1) := by
    ext k
    fin_cases k <;> simp [turn]
  replace h3 := congrArg (curveDeriv (E := E) u p) h3
  rw [map_add, map_smul, map_smul] at h3
  have h4 := hu.isTotallyReal m (w - a 1 • w₁) (a 0 • w₁) (by
    rw [hm, map_sub, map_smul, map_smul, map_smul, hw₁, h2, ← hu.isHolomorphic, h3,
      add_sub_cancel_left])
  have h5 : T' p (curveDeriv u' (φ p) (EuclideanSpace.single 1 1)) =
      a 1 • curveDeriv u p (EuclideanSpace.single 1 1) := by
    rw [← hv, ← hw, (h.symm_apply p trivial _).1, sub_eq_zero.1 h4, map_smul, hw₁]
  refine ⟨a 1, fun h6 => ?_, h5⟩
  rw [h6, zero_smul] at h5
  have h7 := (h.symm_apply p trivial (curveDeriv u' (φ p) (EuclideanSpace.single 1 1))).2
  rw [h5, map_zero, ← map_zero (curveDeriv (E := E) u' (φ p))] at h7
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hi' _ h7)

/-- The sign of the multiple is the side to which vectors pointing into the surface are carried. -/
private theorem IsCommonPart.exists_pos (h : IsCommonPart J J' i u u' univ φ φ.symm T T' I I')
    (hu : IsBorderedCurve J i u) (hu' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u')
    (hi' : ∀ p, Injective (curveDeriv (E := E) u' p))
    (hh' : ∀ p v, curveDeriv (E := E) u' p (turn v) = structureAt J' (u' p) (curveDeriv u' p v))
    (hb : MapsTo u' ((𝓡∂ 2).boundary S') (range i)) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {r : ℝ}
    (hr : 0 < r) : ∃ c : ℝ, c ≠ 0 ∧ T' p (curveDeriv u' (φ p) (EuclideanSpace.single 1 1)) =
        c • curveDeriv u p (EuclideanSpace.single 1 1) ∧ ∃ g > 0,
      (curveDeriv (E := E) u p).toLinearMap.leftInverse
        (T' p (curveDeriv (u' ∘ φ) p (EuclideanSpace.single 0 r))) 0 = g * c := by
  obtain ⟨c, hc, h1⟩ := h.exists_single hu hu' hi' hb hp
  set w := surfaceDeriv φ p (EuclideanSpace.single 0 r) with hw
  have h2 : 0 < w 0 := by
    have h3 : (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 2)) =
        r • EuclideanSpace.single 0 1 := by
      ext k
      fin_cases k <;> simp
    rw [hw, h3, map_smul]
    exact mul_pos hr (surfaceDeriv_single_zero_pos φ hp)
  refine ⟨c, hc, h1, w 0, h2, ?_⟩
  have h3 : w = w 1 • EuclideanSpace.single 1 1 + w 0 • turn (EuclideanSpace.single 1 1) := by
    ext k
    fin_cases k <;> simp [turn]
  have h5 : T' p (curveDeriv (u' ∘ φ) p (EuclideanSpace.single 0 r)) = curveDeriv u p (c • w) := by
    have h6 (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) : D w =
        w 1 • D (EuclideanSpace.single 1 1) + w 0 • D (turn (EuclideanSpace.single 1 1)) :=
      (congrArg D h3).trans (by rw [map_add, map_smul, map_smul])
    rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, ← hw, map_smul, h6, h6, hh', map_add,
      map_smul, map_smul, h.symm_structure, h1, map_smul, hu.isHolomorphic]
    module
  rw [h5]
  have h6 := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 (hu.injective p)) (c • w)
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h6).trans (mul_comm _ _)

end CommonPart

omit [IsManifold 𝓘(ℝ, E) ∞ X] [BorderedRiemannSurface S] [BorderedRiemannSurface S'] in
/-- Immersed surfaces are immersed in every parametrisation. -/
private theorem injective_curveDeriv_of_diffeomorph {v : S' → X} (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S')
    (h : ∀ p, Injective (curveDeriv (E := E) (v ∘ φ) p)) (q : S') :
    Injective (curveDeriv (E := E) v q) := by
  have h1 := curveDeriv_comp (E := E) (v ∘ φ) φ.symm q
  rw [show (v ∘ φ) ∘ φ.symm = v from funext fun q => congrArg v (φ.apply_symm_apply q)] at h1
  rw [h1]
  exact (h _).comp (LeftInverse.injective fun a =>
    DFunLike.congr_fun (surfaceDeriv_symm_comp φ.symm q) a)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P}
  {y : P → S → X} {Θ Θ' : P → S → E →L[ℝ] E}

omit [BorderedRiemannSurface S] in
/-- Nearby curves are immersed. -/
theorem IsTransport.eventually_forall_injective [FiniteDimensional ℝ E] [IsManifold (𝓡∂ 2) ∞ S]
    [CompactSpace S] (hΘ : IsTransport J' i e₀ y univ Θ Θ')
    (hu : IsBorderedCurve (J' e₀) i (y e₀)) :
    ∀ᶠ e in 𝓝 e₀, ∀ {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
      {v : S' → X} (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'), v ∘ φ = y e →
        ∀ q, Injective (curveDeriv (E := E) v q) := by
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun e p => Injective (curveDeriv (E := E) (y e) p)) fun p _ =>
      eventually_injective_curveDeriv (e := Prod.fst) (p := Prod.snd)
        (hΘ.eventually_contMDiffAt hu.contMDiff (p := p) trivial).self_of_nhds (hu.injective p)
          contMDiffAt_fst contMDiffAt_snd] with e h S' _ _ v φ hv
  exact injective_curveDeriv_of_diffeomorph φ fun p => hv ▸ h p trivial

/-- **Transport to nearby curves** carries the direction of the boundary to that of the nearby
curves. -/
theorem IsTransport.eventually_exists_single [FiniteDimensional ℝ E] [CompactSpace S]
    (hΘ : IsTransport J' i e₀ y univ Θ Θ') (hJ : IsSmoothFamily J' e₀)
    (hu : IsBorderedCurve (J' e₀) i (y e₀))
    (hh : ∀ᶠ e in 𝓝 e₀, ∃ v : BareMap (range i), v.IsHolomorphic (fun _ => J' e) ∧
      ∃ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ φ = y e) :
    ∀ᶠ e in 𝓝 e₀, ∀ v : BareMap (range i), v.IsHolomorphic (fun _ => J' e) →
      ∀ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ φ = y e → ∀ p ∈ (𝓡∂ 2).boundary S,
        ∃ c > 0, Θ e p (curveDeriv (y e₀) p (EuclideanSpace.single 1 1)) =
          curveDeriv v.toFun (φ p) (EuclideanSpace.single 1 c) := by
  obtain ⟨b, hb, hb'⟩ := exists_boundaryField (S := S)
  obtain ⟨O, hO, hO1, -⟩ := hJ
  have hev {Q : P × S → Prop} (h : ∀ p, ∀ᶠ q in 𝓝 (e₀, p), Q q) : ∀ᶠ e in 𝓝 e₀, ∀ p, Q (e, p) :=
    (isCompact_univ.eventually_forall_of_forall_eventually fun p _ => h p).mono
      fun e he p => he p trivial
  have h1 := ((((hΘ.eventually_forall_isCommonPart isCompact_univ hu.contMDiff).and hh).and
    (hΘ.eventually_forall_injective hu)).and (hev fun p =>
      (hΘ.eventually_contMDiffAt hu.contMDiff (p := p) trivial).and
        ((hΘ.contMDiffAt_symm p trivial).and (hΘ.symm_apply p trivial)))).and hO
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  have key (e) (he : e ∈ Metric.ball e₀ δ) (v : BareMap (range i))
      (hv : v.IsHolomorphic fun _ => J' e) (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier)
      (hvφ : v.toFun ∘ φ = y e) (p) (hp : p ∈ (𝓡∂ 2).boundary S) : ∃ c : ℝ, c ≠ 0 ∧
        Θ' e p (curveDeriv v.toFun (φ p) (EuclideanSpace.single 1 1)) =
          c • curveDeriv (y e₀) p (EuclideanSpace.single 1 1) ∧ ∃ g > 0,
        (curveDeriv (E := E) (y e₀) p).toLinearMap.leftInverse
          (Θ' e p (curveDeriv (y e) p (turn (b p)))) 0 = g * c := by
    obtain ⟨⟨⟨⟨h3, -⟩, h4⟩, -⟩, h5⟩ := h2 he
    have h6 := h3 (φ := φ) (ψ := φ.symm) (I := 0) (I' := 0) hv.1 (fun p _ =>
      ⟨φ.contMDiff.contMDiffAt, φ.symm.contMDiff.contMDiffAt, .of_forall fun q =>
        ⟨φ.symm_apply_apply q, congrFun hvφ q, BorderedRiemannSurface.apply_mem_boundary_iff φ q⟩,
          .of_forall φ.apply_symm_apply⟩) fun p _ a => by simp
    obtain ⟨r, hr, hbr⟩ := hb' p hp
    have h7 : turn (b p) = EuclideanSpace.single 0 r := by
      rw [hbr]
      ext k
      fin_cases k <;> simp [turn]
    rw [h7, ← hvφ]
    exact h6.exists_pos hu hv.1 (h4 φ hvφ)
      (fun p a => hv.curveDeriv_turn ((hO1 e h5).comp_self _) a) v.mapsTo_boundary hp hr
  filter_upwards [Metric.ball_mem_nhds e₀ hδ] with e he v hv φ hvφ p hp
  obtain ⟨c, hc, h3, g, hg, h4⟩ := key e he v hv φ hvφ p hp
  -- the side of the surface along the segment
  let L : E →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (curveDeriv (E := E) (y e₀) p).toLinearMap.leftInverse.toContinuousLinearMap
  let a (e' : P) : ℝ := L (Θ' e' p (curveDeriv (y e') p (turn (b p)))) 0
  have h5 (e') (he' : e' ∈ Metric.ball e₀ δ) : ContinuousAt a e' := by
    obtain ⟨⟨-, h5⟩, -⟩ := h2 he'
    have h6 := continuousAt_field_apply (f := fun r : P × S => y r.1 r.2)
      (g := fun r => y e₀ r.2) (T := fun r => Θ' r.1 r.2) (r := (e', p)) (h := fun e => (e, p))
      (h5 p).1 (h5 p).2.1 (by fun_prop) rfl (ContinuousAt.comp (f := fun e => (e, p))
        (contMDiffAt_curveDeriv_family (h5 p).1 (a := fun p => turn (b p))
          (contMDiff_turn.comp hb).contMDiffAt).continuousAt (by fun_prop))
    have h7 : ContinuousAt (fun e => Θ' e p (curveDeriv (y e) p (turn (b p)))) e' :=
      ((FiberBundle.continuousAt_totalSpace E _).1 h6).2.congr
        (.of_forall fun e => tangentCoordChange_self (mem_extChartAt_source _))
    exact ((EuclideanSpace.proj (0 : Fin 2)).comp L).continuous.continuousAt.comp h7
  have h6 : 0 < a e₀ := by
    obtain ⟨r, hr, hbr⟩ := hb' p hp
    have h7 (w : E) : Θ' e₀ p w = w := by
      simpa [(hΘ.apply_self p trivial).self_of_nhds] using
        ((hΘ.symm_apply p trivial).self_of_nhds w).1
    have h8 := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 (hu.injective p))
      (turn (b p))
    change 0 < L (Θ' e₀ p (curveDeriv (y e₀) p (turn (b p)))) 0
    rw [h7]
    refine hr.trans_eq (Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h8).symm)
    simp [hbr, turn]
  have h7 : 0 < a e := by
    by_contra! h7
    obtain ⟨e', he', h8⟩ := (convex_ball e₀ δ).isPreconnected.intermediate_value he
      (Metric.mem_ball_self hδ) (fun e' he' => (h5 e' he').continuousWithinAt) ⟨h7, h6.le⟩
    obtain ⟨⟨⟨⟨-, v', hv', φ', hvφ'⟩, -⟩, -⟩, -⟩ := h2 he'
    obtain ⟨c', hc', -, g', hg', h9⟩ := key e' he' v' hv' φ' hvφ' p hp
    exact mul_ne_zero hg'.ne' hc' (h9.symm.trans h8)
  replace hc : 0 < c := (mul_pos_iff_of_pos_left hg).1 (h4 ▸ h7)
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  have h8 := congrArg (Θ e p) h3
  rw [(((h2 he).1.2 p).2.2 _).2, map_smul] at h8
  have h9 : (EuclideanSpace.single 1 c⁻¹ : EuclideanSpace ℝ (Fin 2)) =
      c⁻¹ • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  rw [h9, map_smul, h8, inv_smul_smul₀ hc.ne']

variable [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] [CompactSpace S]
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- **Adapted rotations along nearby curves.** Transport carries a rotation that is adapted to
frames along the boundary to such rotations along the nearby curves. -/
theorem IsTransport.eventually_exists_isAdapted (hΘ : IsTransport J' i e₀ y univ Θ Θ')
    (hc : IsSpinTest closes) (hJ : IsSmoothFamily J' e₀) (hu : IsBorderedCurve (J' e₀) i (y e₀))
    (hh : ∀ᶠ e in 𝓝 e₀, ∃ v : BareMap (range i), v.IsHolomorphic (fun _ => J' e) ∧
      ∃ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ φ = y e) {I : S → E →L[ℝ] E}
    {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hI : IsNormalRotation (J' e₀) (y e₀) I)
    (hf : IsFrameFor (E := E) i closes (y e₀) f) (hA : IsAdapted (J' e₀) (y e₀) i I f) :
    ∀ᶠ e in 𝓝 e₀, ∀ v : BareMap (range i), v.IsHolomorphic (fun _ => J' e) →
      ∀ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ φ = y e →
        ∃ (I' : v.carrier → E →L[ℝ] E) (f' : C((𝓡∂ 2).boundary v.carrier, OrientedFrameBundle o)),
          IsCommonPart (J' e₀) (J' e) i (y e₀) v.toFun univ φ φ.symm (Θ e) (Θ' e) I I' ∧
          IsNormalRotation (J' e) v.toFun I' ∧ IsFrameFor (E := E) i closes v.toFun f' ∧
          IsAdapted (J' e) v.toFun i I' f' := by
  have hev {Q : P × S → Prop} (h : ∀ p, ∀ᶠ q in 𝓝 (e₀, p), Q q) : ∀ᶠ e in 𝓝 e₀, ∀ p, Q (e, p) :=
    (isCompact_univ.eventually_forall_of_forall_eventually fun p _ => h p).mono
      fun e he p => he p trivial
  filter_upwards [hΘ.eventually_forall_isCommonPart isCompact_univ hu.contMDiff,
    hΘ.eventually_exists_single hJ hu hh, hΘ.eventually_exists_frames hu fun p => (hf.1 p).1,
    hev fun p => hΘ.symm_apply p trivial, hΘ.eventually_forall_injective hu]
    with e h1 h2 ⟨f', hff', hf'⟩ h3 h4 v hv φ hvφ
  have h5 := h1 (φ := φ) (ψ := φ.symm) (I := I)
    (I' := fun q => (Θ e (φ.symm q)).comp ((I (φ.symm q)).comp (Θ' e (φ.symm q)))) hv.1 (fun p _ =>
      ⟨φ.contMDiff.contMDiffAt, φ.symm.contMDiff.contMDiffAt, .of_forall fun q =>
        ⟨φ.symm_apply_apply q, congrFun hvφ q, BorderedRiemannSurface.apply_mem_boundary_iff φ q⟩,
          .of_forall φ.apply_symm_apply⟩) fun p _ a => by
            simp [φ.symm_apply_apply, (h3 p a).1]
  refine ⟨_, f'.comp (boundaryMap φ.symm), h5, h5.isNormalRotation hu.injective (h4 φ hvφ) hI,
    ⟨fun q => ⟨?_, ?_⟩, fun γ => ?_⟩, h5.isAdapted hA fun p => (hf' p).2⟩
  · exact ((hf' (boundaryMap φ.symm q)).1.trans (congrFun hvφ _).symm).trans
      (congrArg v.toFun (φ.apply_symm_apply q))
  · obtain ⟨r, hr, h6⟩ := (hf.1 (boundaryMap φ.symm q)).2
    obtain ⟨c, hc, h7⟩ := h2 v hv φ hvφ _ (boundaryMap φ.symm q).2
    have h8 (r c : ℝ) : (EuclideanSpace.single 1 (r * c) : EuclideanSpace ℝ (Fin 2)) =
        r • EuclideanSpace.single 1 c := by
      ext k
      fin_cases k <;> simp
    refine ⟨r * c, mul_pos hr hc, ((hf' (boundaryMap φ.symm q)).2 0).trans ?_⟩
    rw [h6, ← mul_one r, h8, map_smul, map_smul, h7, mul_one, h8, map_smul]
    exact congrArg (fun q => r • curveDeriv (E := E) v.toFun q (EuclideanSpace.single 1 c))
      (φ.apply_symm_apply q)
  · exact hc.of_homotopic _ _ (hff'.comp (.refl ((boundaryMap φ.symm).comp γ))) (hf.2 _)

end BareCurves

end
