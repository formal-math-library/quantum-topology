/-
The global flow of a height with one maximum.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Height
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Sutured.DiagramOfField.SlabCoordinates

/-!
# The flow of a height with one maximum

The field of a height with one maximum, slowed down to zero at the boundary, has a global flow
along which the height increases.  While an orbit is in the collar it stays on one line of the
collar.

## Main results

* `BorderedFloer.IsTopHeight.isBoundaryPoint_iff`: the boundary is the level zero.
* `BorderedFloer.IsTopHeight.exists_heightFlow`: the flow.
* `BorderedFloer.IsTopHeight.flow_inCollar`: orbits in the collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BorderedFloer.IsTopHeight

open Canon

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N} [IsEmpty N.carrier]
  {f : W.carrier → ℝ} {v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high : ℝ}
  {top : W.carrier} (h : IsTopHeight W f v δ low high top)

include h

omit [IsEmpty N.carrier] in
/-- The points below the width are on the collar. -/
theorem exists_inCollar {x : W.carrier} (hx : f x < δ) :
    ∃ p, p.1.1 0 = f x ∧ W.inCollar p = x := by
  by_contra hne
  refine (h.le_of_notMem x fun ⟨p, hp, e⟩ => hne ⟨p, ?_, e⟩).not_gt hx
  rw [← e, h.inCollar p hp]

omit [IsEmpty N.carrier] in
/-- The height is not negative. -/
theorem nonneg (x : W.carrier) : 0 ≤ f x := by
  by_contra hx
  obtain ⟨p, hp, -⟩ := h.exists_inCollar ((not_le.1 hx).trans h.pos)
  linarith [show 0 ≤ p.1.1 0 from p.1.2, not_le.1 hx]

omit [IsEmpty N.carrier] in
/-- The height is below one. -/
theorem lt_one (x : W.carrier) : f x < 1 := by
  rcases eq_or_ne x top with rfl | hne
  · exact h.top_lt_one
  · exact (h.lt_top x hne).trans h.top_lt_one

/-- The boundary is the level zero. -/
theorem isBoundaryPoint_iff (x : W.carrier) : (𝓡∂ 3).IsBoundaryPoint x ↔ f x = 0 := by
  change x ∈ (𝓡∂ 3).boundary W.carrier ↔ _
  rw [W.boundary_eq]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, -, rfl⟩)
    · rw [h.inCollar p (hp.symm ▸ h.pos)]
      exact hp
    · exact isEmptyElim p.2
  · intro hx
    obtain ⟨p, hp, rfl⟩ := h.exists_inCollar (hx.trans_lt h.pos)
    exact .inl ⟨p, hp.trans hx, rfl⟩

/-- The interior is where the height is positive. -/
theorem isInteriorPoint_iff (x : W.carrier) : (𝓡∂ 3).IsInteriorPoint x ↔ 0 < f x := by
  rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint, h.isBoundaryPoint_iff,
    (h.nonneg x).lt_iff_ne, ne_comm]

omit [IsEmpty N.carrier] in
/-- The field vanishes exactly at the critical points. -/
theorem field_eq_zero_iff (x : W.carrier) :
    v x = 0 ↔ Canon.IsCriticalPoint (𝓡∂ 3) f x := by
  refine ⟨fun hx => not_not.1 fun hc => ?_, fun hx => ?_⟩
  · have := h.mfderiv_pos x hc
    rw [hx, map_zero] at this
    exact lt_irrefl _ this
  · obtain ⟨-, -, i, -, φ, hxφ, hφ0, hφ, hφ', hread⟩ := h.critical x hx
    have hlin := (hread x hxφ).2
    have hid : (φ.symm ∘ φ) =ᶠ[𝓝 x] id := by
      filter_upwards [φ.open_source.mem_nhds hxφ] with y hy using φ.left_inv hy
    have hd := (hid.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓡∂ 3)).trans mfderiv_id
    rw [mfderiv_comp x ((hφ'.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hxφ))).mdifferentiableAt
      (by simp)) ((hφ.contMDiffAt (φ.open_source.mem_nhds hxφ)).mdifferentiableAt (by simp))] at hd
    have h0 : differential (𝓡∂ 3) (𝓡 3) φ x (v x) = 0 := PiLp.ext fun l => by
      rw [hlin l, hφ0]
      simp
    have h1 := DFunLike.congr_fun hd (v x)
    rw [ContinuousLinearMap.comp_apply, show mfderiv (𝓡∂ 3) (𝓡 3) φ x (v x) = 0 from h0,
      map_zero] at h1
    exact h1.symm

/-- **The flow.**  The field slowed down below a quarter of the width has a global flow along
which the height above any level between the ends increases. -/
theorem exists_heightFlow {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ (v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → W.carrier → W.carrier),
      Sutured.IsHeightFlow v' (fun q => f q - c) Θ ∧
      (∀ q, δ / 4 ≤ f q → v' q = v q) ∧
      (∃ κ : ℝ → ℝ, ∀ q, v' q = κ (f q) • v q) ∧
      ∀ q, v' q = 0 ↔ f q = 0 ∨ Canon.IsCriticalPoint (𝓡∂ 3) f q := by
  set κ : ℝ → ℝ := fun s => Real.smoothTransition (s / (δ / 4))
  have hκ : ContDiff ℝ ∞ κ := Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  have hκ0 : κ 0 = 0 := by simp [κ]
  have hκp : ∀ s, 0 < s → 0 < κ s := fun s hs =>
    Real.smoothTransition.pos_of_pos (div_pos hs (by linarith [h.pos]))
  set v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q := fun q => κ (f q) • v q
  have hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, v' q⟩ : TangentBundle (𝓡∂ 3) W.carrier) :=
    (hκ.contMDiff.comp h.contMDiff).smul_section h.contMDiff_field
  have hv0 : ∀ q, v' q = 0 ↔ f q = 0 ∨ Canon.IsCriticalPoint (𝓡∂ 3) f q := fun q => by
    rw [← h.field_eq_zero_iff]
    rcases (h.nonneg q).eq_or_lt with h0 | h0
    · simp [v', ← h0, hκ0]
    · simp [v', (hκp _ h0).ne', h0.ne']
  obtain ⟨Θ, hΘc, hΘ0, hΘi, hΘa⟩ := Manifold.exists_continuous_flow_of_tangent
    (hv.of_le (by simp)) fun x hx => by
      rw [(hv0 x).2 (.inl ((h.isBoundaryPoint_iff x).1 hx))]
      rfl
  refine ⟨v', Θ, ⟨hv, h.contMDiff.sub contMDiff_const, hΘc, hΘ0, hΘa, hΘi,
    fun q hq => (hv0 q).2 (.inl ?_), fun q hq => ?_, fun q hq => ?_⟩, fun q hq => ?_,
    ⟨κ, fun q => rfl⟩, hv0⟩
  · have h1 := h.nonneg q
    have h2 := h.lt_one q
    rcases le_abs'.1 hq with h3 | h3 <;> linarith [hc.1, hc.2]
  · obtain ⟨hq0, hqc⟩ := not_or.1 ((not_congr (hv0 q)).1 hq)
    have hd : (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => f q - c) q) =
          (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q) :=
      ((h.contMDiff.mdifferentiable (by simp) q).hasMFDerivAt.sub
        (hasMFDerivAt_const (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ)) c q)).mfderiv.trans (sub_zero _)
    refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun hd (v' q)).symm
    show (0 : ℝ) < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (κ (f q) • v q))
    rw [map_smul]
    exact mul_pos (hκp _ ((h.nonneg q).lt_of_ne' hq0)) (h.mfderiv_pos q hqc)
  · have h1 := (h.isInteriorPoint_iff q).1 hq
    have h2 := h.lt_one q
    exact abs_lt.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩
  · show Real.smoothTransition (f q / (δ / 4)) • v q = v q
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith [h.pos])).2 hq), one_smul]

/-- While an orbit is in the collar it stays on one line of the collar. -/
theorem flow_inCollar {c : ℝ} {v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
    {Θ : ℝ → W.carrier → W.carrier} (hΘ : Sutured.IsHeightFlow v' (fun q => f q - c) Θ)
    {κ : ℝ → ℝ} (hv' : ∀ q, v' q = κ (f q) • v q) {p : EuclideanHalfSpace 1 × M.carrier}
    (hp0 : 0 < p.1.1 0) (hp : p.1.1 0 < δ) {t : ℝ} (ht : f (Θ t (W.inCollar p)) < δ) :
    Θ t (W.inCollar p) = W.inCollar (Manifold.halfLineMk (f (Θ t (W.inCollar p))), p.2) := by
  set q := W.inCollar p
  set σ : ℝ → ℝ := fun s => f (Θ s q)
  have hfq : f q = p.1.1 0 := h.inCollar p hp
  have hσd : ∀ s, HasDerivAt σ
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Θ s q) (v' (Θ s q))) s := fun s =>
    Manifold.hasDerivAt_comp_of_hasMFDerivAt (h.contMDiff.mdifferentiable (by simp) _)
      (hΘ.isMIntegralCurve q s)
  have hσc : Continuous σ := h.contMDiff.continuous.comp (hΘ.continuous_orbit q)
  have hσm : Monotone σ := fun a b hab => by
    have : σ a - c ≤ σ b - c := hΘ.monotone_height q hab
    linarith
  have hσ0 : ∀ s, 0 < σ s := fun s => (h.isInteriorPoint_iff _).1 <|
    (hΘ.mem_interior_iff s q).2 ((h.isInteriorPoint_iff q).2 (hfq.symm ▸ hp0))
  obtain ⟨T, hT, hTδ⟩ : ∃ T, max 0 t < T ∧ σ T < δ := by
    have h1 : σ (max 0 t) < δ := by
      rcases le_total 0 t with h0 | h0
      · rwa [max_eq_right h0]
      · rw [max_eq_left h0]
        show f (Θ 0 q) < δ
        rw [hΘ.map_zero, hfq]
        exact hp
    obtain ⟨T, h2, h3⟩ := ((hσc.continuousAt.eventually (eventually_lt_nhds h1)).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (max 0 t),
        σ s < δ ∧ max 0 t < s).exists
    exact ⟨T, h3, h2⟩
  obtain ⟨hT0, hTt⟩ := max_lt_iff.1 hT
  set γ : ℝ → W.carrier := fun s => W.inCollar (Manifold.halfLineMk (σ s), p.2)
  have hγ : IsMIntegralCurveOn γ v' (Ioo (min 0 t - 1) T) := fun s hs => by
    refine HasMFDerivAt.hasMFDerivWithinAt ?_
    have hsδ : σ s < δ := (hσm hs.2.le).trans_lt hTδ
    set r : EuclideanHalfSpace 1 × M.carrier := (Manifold.halfLineMk (σ s), p.2)
    have hr : r.1.1 0 = σ s := Manifold.halfLineCoord_mk_of_nonneg (hσ0 s).le
    set L := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Θ s q) (v' (Θ s q))
    have hpair : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 2))
        (fun u => (Manifold.halfLineMk (σ u), p.2)) s
        (((((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (show ℝ from L))).prod
          (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) :=
      ((Manifold.hasMFDerivAt_halfLineMk (hσ0 s)).comp s
        (hσd s).hasFDerivAt.hasMFDerivAt).prodMk (hasMFDerivAt_const p.2 s)
    have hc := ((W.isLocalDiffeomorph_inCollar r).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      hpair
    refine hc.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    have hfγ : f (γ s) = σ s := by rw [h.inCollar r (hr.symm ▸ hsδ)]; exact hr
    have hunit : ∀ y : EuclideanHalfSpace 1 × M.carrier, y.1.1 0 < δ →
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (W.inCollar y) (v (W.inCollar y))) = 1 :=
      fun y hy => by
      rw [h.field_inCollar y hy]
      refine Manifold.mfderiv_apply_mfderiv_unitField (a := 0) (σ := 1)
        ((W.isLocalDiffeomorph_inCollar y).mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiable (by simp) _) ?_
      filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds (show Manifold.halfLineCoord y.1 < δ from hy)] with y' hy'
      show f (W.inCollar y') = 0 + 1 * y'.1.1 0
      rw [h.inCollar y' hy', zero_add, one_mul]
    -- both fields are the slowing at the height times the field
    have key : (show ℝ from L) = κ (σ s) := by
      obtain ⟨y, hy, hye⟩ := h.exists_inCollar (x := Θ s q) hsδ
      show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Θ s q) (v' (Θ s q))) = κ (σ s)
      rw [hv', ← hye, map_smul]
      show κ (f (W.inCollar y)) * (show ℝ from _) = _
      rw [hunit y (hy.trans_lt hsδ), hye, mul_one]
    show mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar r
      ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm ((1 : ℝ) • (show ℝ from L)), 0) =
        (1 : ℝ) • v' (γ s)
    rw [one_smul, one_smul, key, hv', hfγ, show v (γ s) = v (W.inCollar r) from rfl,
      h.field_inCollar r (hr.symm ▸ hsδ), Manifold.equivOfUnique_symm_eq_single]
    refine Eq.trans (congrArg _ ?_) (map_smul _ _ _)
    exact Prod.ext (by
      show EuclideanSpace.single (0 : Fin 1) (κ (σ s)) =
        κ (σ s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      ext i
      simp [Subsingleton.elim i 0]) (smul_zero (κ (σ s))).symm
  have h0 : γ 0 = q := by
    show W.inCollar (Manifold.halfLineMk (f (Θ 0 q)), p.2) = q
    rw [hΘ.map_zero, hfq]
    exact congrArg (fun u => W.inCollar (u, p.2)) (Manifold.halfLineMk_coord p.1)
  have e := hΘ.eq_flow hγ (s := 0) (t := t)
    ⟨by linarith [min_le_left (0 : ℝ) t], hT0⟩ ⟨by linarith [min_le_right (0 : ℝ) t], hTt⟩
  rw [sub_zero, h0] at e
  exact e.symm

end BorderedFloer.IsTopHeight
