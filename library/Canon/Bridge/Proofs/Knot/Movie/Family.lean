import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Knot.Movie
import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.PlanarPiece
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TracedSlices

/-!
# Traces of families of links in the slab

The trace of a family `Φ` of links of period `2π`, cut to the slab, is traced by the curves
`t ↦ Φ τ i (2 π t)` of period one, so that the links `Φ τ`, read with period one, sweep it out.
The orientation needs no hypothesis: along a curve in the surface the frame (upward vector,
velocity) cannot change its sign.

## Main results

* `Canon.LinkCobordism.isTracedBy_of_slice_eq`: moving curves that cover every level and start
  with the right directions trace the cobordism.
* `Knot.IsTrace.isTracedBy_toSlab`, `Knot.IsTrace.sweep`: the case of a trace.
* `Knot.IsTrace.curveFamily`: the family as a moving link of period one.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Filter

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {n : ℕ}

/-- Moving curves that cover every level of a cobordism, with a velocity in the parameter that
never vanishes, trace it as soon as they do so at the time `0`. -/
theorem isTracedBy_of_slice_eq {T : LinkCobordism L₀ L₁}
    {c : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ∀ i, ContDiff ℝ ∞ (uncurry (c i)))
    (hd : ∀ i τ t, deriv (c i τ) t ≠ 0)
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, T.slice τ = ⋃ i, range (c i τ))
    (h0 : IsTracedSlice T.carrier T.IsPositiveFrame 0 fun i => c i 0) : T.IsTracedBy c := by
  intro τ hτ
  refine ⟨hS τ hτ, fun i s => ?_⟩
  set U : ℝ → SpaceTime := fun r => (partialTime (uncurry (c i)) (r, s), 1) with hU
  set V : ℝ → SpaceTime := fun r => (deriv (c i r) s, 0) with hV
  have hdiff := (hc i).differentiable (by simp)
  have hVeq : ∀ r, deriv (c i r) s = partialParam (uncurry (c i)) (r, s) := fun r =>
    (hasDerivAt_param (f := uncurry (c i)) (hdiff _)).deriv
  have hcont : Continuous fun r => ((c i r s, r) : SpaceTime) :=
    ((hc i).continuous.comp (Continuous.prodMk continuous_id continuous_const)).prodMk
      continuous_id
  have hUc : Continuous U := ((contDiff_partialTime (hc i)).continuous.comp
    (Continuous.prodMk continuous_id continuous_const)).prodMk continuous_const
  have hVc : Continuous V := by
    simp only [hV, hVeq]
    exact ((contDiff_partialParam (hc i)).continuous.comp
      (Continuous.prodMk continuous_id continuous_const)).prodMk continuous_const
  have hin : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ((c i r t, r) : SpaceTime) ∈ T.carrier := fun r hr t =>
    (Set.ext_iff.1 (hS r hr) _).2 (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ((c i r s, r) : SpaceTime) ∈ T.carrier ∧
      U r ∈ tangentSpan T.carrier (c i r s, r) ∧ V r ∈ tangentSpan T.carrier (c i r s, r) ∧
      LinearIndependent ℝ ![U r, V r] := by
    intro r hr
    refine ⟨hin r hr s, ?_, ?_, ?_⟩
    · have h := hasDerivAt_along (f := uncurry (c i)) (τ := r) (hasDerivAt_const r s) (hdiff _)
      rw [zero_smul, add_zero] at h
      exact mem_tangentSpan_of_hasDerivWithinAt (γ := fun u => ((c i u s, u) : SpaceTime))
        (A := Icc 0 1) (h.prodMk (hasDerivAt_id r)).hasDerivWithinAt
        (uniqueDiffOn_Icc one_pos r hr).accPt fun u hu => hin u hu s
    · exact mem_tangentSpan_of_eventually (γ := fun t => ((c i r t, r) : SpaceTime))
        ((((hdiff.comp (differentiable_const r |>.prodMk differentiable_id)) s).hasDerivAt).prodMk
          (hasDerivAt_const s r)) (Eventually.of_forall (hin r hr))
    · rw [LinearIndependent.pair_iff]
      intro a b hab
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hab
      have ha : a = 0 := by simpa [hU, hV] using h₂
      subst ha
      exact ⟨rfl, by simpa [hV, hd i r s] using h₁⟩
  have key := T.isPositiveFrame_iff_of_path (γ := fun r => ((c i r s, r) : SpaceTime)) hτ.1
    hcont.continuousOn hUc.continuousOn hVc.continuousOn
    fun r hr => hmem r ⟨hr.1, hr.2.trans hτ.2⟩
  refine ⟨U τ, one_pos, key.1 ?_⟩
  -- at the time `0` the upward vector of the curves is a positive multiple of the given one
  obtain ⟨w, hw, hpos⟩ := h0.2 i s
  obtain ⟨-, hUm, -, -⟩ := hmem 0 ⟨le_rfl, zero_le_one⟩
  rw [← T.span_pair_eq_tangentSpan hpos, Submodule.mem_span_pair] at hUm
  obtain ⟨a, b, hab⟩ := hUm
  have ha : 0 < a := by
    have h2 : a * w.2 = 1 := by simpa [hU] using congrArg Prod.snd hab
    by_contra hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hw.le]
  obtain ⟨form, -, halt, -, hiff⟩ := T.exists_form
  obtain ⟨hp, hwS, hvS, hpos'⟩ := (hiff _ _ _).1 hpos
  refine (hiff _ _ _).2 ⟨hp, hab ▸ ?_, hvS, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ hwS) (Submodule.smul_mem _ _ hvS)
  · rw [← hab]
    have h := halt _ hp ((deriv (c i 0) s, 0) : SpaceTime)
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hV, h, mul_zero, add_zero]
    exact mul_pos ha hpos'

end Canon.LinkCobordism

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
      {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
      {e : Fin F.n ≃ Fin G.n}

namespace IsTrace

variable (h : IsTrace F G E Φ e)
include h

/-- The curves of period one of a smooth family of links depend smoothly on time and parameter. -/
theorem contDiff_periodOne (i : Fin F.n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i (2 * π * q.2) :=
  (h.1 i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

/-- A trace in the slab is traced by its family, read with period one. -/
theorem isTracedBy_toSlab :
    E.toSlab.IsTracedBy fun i τ t => (Φ τ).toPeriodOne.curve i t := by
  refine Canon.LinkCobordism.isTracedBy_of_slice_eq (fun i => h.contDiff_periodOne i)
    (fun i τ t => (Φ τ).toPeriodOne.deriv_ne_zero i t) (fun τ hτ => ?_) ?_
  · refine (Set.ext fun x => ?_).trans ((Φ τ).image_toPeriodOne).symm
    exact ⟨fun hx => (h.2.2.2 τ hτ x).1 hx.1, fun hx => ⟨(h.2.2.2 τ hτ x).2 hx, hτ.1, hτ.2⟩⟩
  · have := E.toSlab.slice_zero.isTracedSlice
    rw [h.2.1]
    exact this

/-- At every time of the slab the link of the family is the slice, with its direction. -/
theorem isSliceAt_toSlab {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    E.toSlab.IsSliceAt τ (Φ τ).toPeriodOne :=
  h.isTracedBy_toSlab τ hτ

/-- The links of the family sweep out its trace, the component `i` becoming the component
`e i`. -/
def sweep : E.toSlab.Sweep 0 1 F.link.toPeriodOne G.link.toPeriodOne where
  le := zero_le_one
  link τ := (Φ (projIcc 0 1 zero_le_one τ)).toPeriodOne
  component _ := Equiv.refl (Fin F.n)
  final := e
  start_eq i t := by
    show Φ (projIcc 0 1 zero_le_one (0 : ℝ)) i (2 * π * t) = F.link i (2 * π * t)
    rw [projIcc_left, h.2.1]
  final_eq i := ⟨Canon.CircleReparam.id, fun t => by
    show G.link (e i) (2 * π * t) = Φ (projIcc 0 1 zero_le_one (1 : ℝ)) i (2 * π * t)
    rw [projIcc_right]
    exact (h.2.2.1 i (2 * π * t)).symm⟩
  continuousOn i := ((h.contDiff_periodOne i).continuous.comp
    ((continuous_subtype_val.comp
      ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst)).prodMk
      continuous_snd)).continuousOn
  continuousOn_deriv i :=
    (((Canon.contDiff_partialParam (h.contDiff_periodOne i)).continuous.comp
      ((continuous_subtype_val.comp
      ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst)).prodMk
        continuous_snd)).congr fun _ =>
      (Canon.hasDerivAt_param (f := fun q : ℝ × ℝ => Φ q.1 i (2 * π * q.2))
        ((h.contDiff_periodOne i).differentiable (by simp) _)).deriv.symm).continuousOn
  isSliceAt τ hτ := by
    show E.toSlab.IsSliceAt τ (Φ (projIcc 0 1 zero_le_one τ)).toPeriodOne
    rw [projIcc_of_mem zero_le_one hτ]
    exact h.isSliceAt_toSlab hτ

/-- The family as a moving link of period one, its projection and height kept apart. -/
def curveFamily : Canon.CurveFamily where
  numComponents := F.n
  plane i q := (Φ q.1 i (2 * π * q.2) 0, Φ q.1 i (2 * π * q.2) 1)
  height i q := Φ q.1 i (2 * π * q.2) 2
  contDiff_plane i := (contDiff_euclidean.1 (h.contDiff_periodOne i) 0).prodMk
    (contDiff_euclidean.1 (h.contDiff_periodOne i) 1)
  contDiff_height i := contDiff_euclidean.1 (h.contDiff_periodOne i) 2
  periodic_plane i τ t := by
    show ((Φ τ).toPeriodOne.curve i (t + 1) 0, (Φ τ).toPeriodOne.curve i (t + 1) 1) = _
    rw [(Φ τ).toPeriodOne.periodic i t]
    rfl
  periodic_height i τ t := by
    show (Φ τ).toPeriodOne.curve i (t + 1) 2 = _
    rw [(Φ τ).toPeriodOne.periodic i t]
    rfl
  injective τ _ i j s t hp hz := (Φ τ).toPeriodOne.eq_imp i j s t (by
    obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 hp
    ext k
    fin_cases k
    exacts [h₀, h₁, hz])
  immersed τ _ i t := by
    have hd := ((Φ τ).toPeriodOne.smooth i).differentiable (by simp) t
    have key : ∀ k : Fin 3,
        HasDerivAt (fun s => (Φ τ).toPeriodOne.curve i s k)
          (deriv ((Φ τ).toPeriodOne.curve i) t k) t := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    by_contra! hne
    refine (Φ τ).toPeriodOne.deriv_ne_zero i t ?_
    have h₀₁ := (Canon.hasDerivAt_param
      (((contDiff_euclidean.1 (h.contDiff_periodOne i) 0).prodMk
        (contDiff_euclidean.1 (h.contDiff_periodOne i) 1)).differentiable (by simp) (τ, t))).unique
      ((key 0).prodMk (key 1))
    have h₂ := (Canon.hasDerivAt_param
      ((contDiff_euclidean.1 (h.contDiff_periodOne i) 2).differentiable (by simp) (τ, t))).unique
      (key 2)
    obtain ⟨e₀, e₁⟩ := Prod.ext_iff.1 (h₀₁.symm.trans hne.1)
    ext k
    fin_cases k
    exacts [e₀, e₁, h₂.symm.trans hne.2]

/-- At a time the moving link is the link of the family read with period one. -/
theorem link_curveFamily {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    h.curveFamily.link hτ = (Φ τ).toPeriodOne :=
  Canon.Link.eq_of_curve rfl fun i t => by
    ext k
    fin_cases k <;> simp [Canon.CurveFamily.link, curveFamily] <;> rfl

end IsTrace

end Knot
