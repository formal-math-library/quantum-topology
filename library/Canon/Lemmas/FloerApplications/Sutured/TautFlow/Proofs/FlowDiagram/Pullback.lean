/-
A side flow read on a sutured manifold that copies the side.
-/
import Canon.Bridge.Proofs.Sutured.InteriorMorseTransfer
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Narrowing
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Sutured.Diagram

/-!
# The field of a side flow on a copy of the side

An immersion of a 3-manifold with boundary lifts the field of a side flow.  The lift keeps rates
and linear zeros, points out of the manifold where the sign is positive and into it where it is
negative.  After a narrowing of the annuli they lie in any given neighbourhood of the zeros of the
sign, and the height increases along them.

## Main definitions

* `FarFloer.Sutured.TautFlow.liftField`

## Main results

* `FarFloer.Sutured.TautFlow.hasStandardZero_liftField`
* `FarFloer.Sutured.TautFlow.outward_liftField`
* `FarFloer.Sutured.TautFlow.exists_narrow_copy`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

open _root_.Sutured (boundaryCharts isManifold_boundaryCharts)

attribute [local instance] boundaryCharts isManifold_boundaryCharts

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {e : M → N}
  {X : N → EuclideanSpace ℝ (Fin 3)}

/-- A field of the target, lifted along an immersion. -/
def liftField (e : M → N) (X : N → EuclideanSpace ℝ (Fin 3)) (q : M) : TangentSpace (𝓡∂ 3) q :=
  VectorField.mpullback (𝓡∂ 3) (𝓡 3) e (fun y => X y) q

section Immersion

variable (hi : ∀ q, Injective (mfderiv (𝓡∂ 3) (𝓡 3) e q))
include hi

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- An immersion between equal dimensions has bijective differentials. -/
theorem bijective_mfderiv_of_injective (q : M) : Bijective (mfderiv (𝓡∂ 3) (𝓡 3) e q) := by
  let A : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) (𝓡 3) e q
  have hA : Injective A := hi q
  exact ⟨hA, LinearMap.surjective_of_injective (f := A.toLinearMap) hA⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The differentials of an immersion are invertible. -/
theorem isInvertible_mfderiv (q : M) : (mfderiv (𝓡∂ 3) (𝓡 3) e q).IsInvertible := by
  have hb := bijective_mfderiv_of_injective hi q
  let A : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) (𝓡 3) e q
  obtain ⟨L, hL⟩ : ∃ L : E3 ≃L[ℝ] E3, (L : E3 →L[ℝ] E3) = A :=
    ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  exact ⟨L, hL⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The differential carries the lifted field to the field. -/
theorem mfderiv_liftField (q : M) :
    (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) e q (liftField e X q)) = X (e q) :=
  (isInvertible_mfderiv hi q).self_apply_inverse _

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The lifted field vanishes over the zeros. -/
theorem liftField_eq_zero_iff (q : M) : liftField e X q = 0 ↔ X (e q) = 0 := by
  constructor
  · intro h0
    rw [← mfderiv_liftField hi (X := X) q, h0]
    exact map_zero (mfderiv (𝓡∂ 3) (𝓡 3) e q)
  · intro h0
    refine hi q ((mfderiv_liftField hi (X := X) q).trans (h0.trans ?_))
    exact (map_zero (mfderiv (𝓡∂ 3) (𝓡 3) e q)).symm

variable (he : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ e)
include he

/-- The lift of a smooth field is smooth. -/
theorem contMDiff_liftField
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) N)) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, liftField e X q⟩ : TangentBundle (𝓡∂ 3) M) :=
  ContMDiff.mpullback_vectorField hX he (isInvertible_mfderiv hi) (by simp)

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The lift keeps rates. -/
theorem rate_liftField {u : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (q : M) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (u ∘ e) q (liftField e X q)) = rateAlong X u (e q) := by
  rw [mfderiv_comp q ((hu _).mdifferentiableAt (by simp)) ((he _).mdifferentiableAt (by simp))]
  exact congrArg (fun v : E3 => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (e q) v))
    (mfderiv_liftField hi q)

/-- The lift has standard zeros over the linear ones in the interior. -/
theorem hasStandardZero_liftField {p : M} (hp : (𝓡∂ 3).IsInteriorPoint p) {k : ℕ}
    (hk : Canon.IsLinearZero X (e p) k) :
    _root_.Sutured.HasStandardZero (liftField e X) p k := by
  obtain ⟨-, φ, hφ, hpφ, hφ0, hread⟩ := hk
  have hl : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ e p :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hp
      (Eventually.of_forall he) (bijective_mfderiv_of_injective hi p)
  obtain ⟨Ψ, hpΨ, hΨ⟩ := hl
  let e' := Ψ.toOpenPartialHomeomorph.trans φ
  have hΨφ : ∀ q ∈ e'.source, e' q = φ (e q) := fun q hq => congrArg φ (hΨ hq.1).symm
  have hsub : ∀ q ∈ e'.source, e q ∈ φ.source := fun q hq => (hΨ hq.1).symm ▸ hq.2
  obtain ⟨c, hc, b, hpc, hcs, hcv⟩ := _root_.Sutured.exists_halfSpaceChart (e' := e')
    ((contMDiffOn_of_mem_maximalAtlas hφ).comp (Ψ.contMDiffOn_toFun.mono inter_subset_left)
      fun q hq => hq.2)
    ((Ψ.contMDiffOn_invFun.mono fun z hz => hz).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono inter_subset_left) fun z hz => hz.2)
    (p := p) ⟨hpΨ, (show Ψ.toPartialEquiv p ∈ φ.source from (hΨ hpΨ).symm ▸ hpφ)⟩
  refine ⟨hp, c, hc, hpc, fun q hq => ?_⟩
  have hq' := hcs hq
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) φ (e q) :=
    ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds (hsub q hq'))).mdifferentiableAt (by simp)
  have hed := (he q).mdifferentiableAt (n := ∞) (by simp)
  have hev : (fun r => (c r).1) =ᶠ[𝓝 q] fun r => φ (e r) + b := by
    filter_upwards [c.open_source.mem_nhds hq] with r hr
    rw [hcv r hr, hΨφ r (hcs hr)]
  have hD : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, E3) (fun r => φ (e r) + b) q
      ((mfderiv (𝓡 3) (𝓡 3) φ (e q)).comp (mfderiv (𝓡∂ 3) (𝓡 3) e q)) := by
    have h1 := (hd.hasMFDerivAt.comp q hed.hasMFDerivAt).add (hasMFDerivAt_const b q)
    refine h1.congr_mfderiv ?_
    exact add_zero _
  rw [hev.mfderiv_eq, hD.mfderiv]
  refine PiLp.ext fun l => ?_
  have e1 : (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) e q (liftField e X q)) = X (e q) :=
    mfderiv_liftField hi q
  refine (congrArg (fun v : E3 => (show E3 from mfderiv (𝓡 3) (𝓡 3) φ (e q) v) l) e1).trans ?_
  refine (hread _ (hsub q hq') l).trans ?_
  rw [PiLp.toLp_apply, hcv q hq, hcv p hpc, hΨφ q hq', hΨφ p (hcs hpc), hφ0]
  simp [Canon.morseSign]

end Immersion

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The differential at a boundary point of a function that is constant on the boundary near it is
the first coordinate times a number, not negative where the function has a minimum. -/
theorem exists_mfderiv_eq_mul {g : M → ℝ} {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g q)
    (hconst : ∀ᶠ r in 𝓝 q, r ∈ (𝓡∂ 3).boundary M → g r = g q) :
    ∃ k : ℝ, (∀ v : E3, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q v) = k * v 0) ∧
      (IsLocalMin g q → 0 ≤ k) := by
  set p := extChartAt (𝓡∂ 3) q q
  have hp0 : p 0 = 0 := by
    have h := ((𝓡∂ 3).isBoundaryPoint_iff (x := q)).1 hq
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  obtain ⟨D, hD, hd⟩ : ∃ D : E3 →L[ℝ] ℝ,
      (∀ v, D v = (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q v)) ∧
      HasFDerivWithinAt (g ∘ (extChartAt (𝓡∂ 3) q).symm) D (range (𝓡∂ 3)) p :=
    ⟨_, fun v => rfl, hg.hasMFDerivAt.2⟩
  have hline : ∀ (v : E3) (S : Set ℝ), MapsTo (fun t : ℝ => p + t • v) S (range (𝓡∂ 3)) →
      HasDerivWithinAt (fun t : ℝ => g ((extChartAt (𝓡∂ 3) q).symm (p + t • v))) (D v) S 0 := by
    intro v S hS
    have h1 : HasDerivWithinAt (fun t : ℝ => p + t • v) v S 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) S).smul_const v).const_add p
    exact hd.comp_hasDerivWithinAt_of_eq (0 : ℝ) h1 hS (by simp)
  have hsymm0 : (extChartAt (𝓡∂ 3) q).symm p = q :=
    (extChartAt (𝓡∂ 3) q).left_inv (mem_extChartAt_source q)
  have hcont : ContinuousWithinAt (extChartAt (𝓡∂ 3) q).symm (range (𝓡∂ 3)) p :=
    (continuousAt_extChartAt_symm (I := 𝓡∂ 3) q).continuousWithinAt
  have hflat : ∀ v : E3, v 0 = 0 → D v = 0 := fun v hv => by
    have hmem : ∀ t : ℝ, p + t • v ∈ range (𝓡∂ 3) := fun t => by
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (p + t • v) 0
      simp [hp0, hv]
    have hlim : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝[range (𝓡∂ 3)] p) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_const.add (continuous_id.smul
        continuous_const)).tendsto' _ _ (by simp [p]), Eventually.of_forall hmem⟩
    have hev : (fun t : ℝ => g ((extChartAt (𝓡∂ 3) q).symm (p + t • v))) =ᶠ[𝓝 0]
        fun _ => g q := by
      have hin : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ (extChartAt (𝓡∂ 3) q).target :=
        hlim.eventually (extChartAt_target_mem_nhdsWithin q)
      have hto : Tendsto (fun t : ℝ => (extChartAt (𝓡∂ 3) q).symm (p + t • v)) (𝓝 0) (𝓝 q) := by
        have := hcont.tendsto
        rw [hsymm0] at this
        exact this.comp hlim
      filter_upwards [hin, hto.eventually hconst] with t ht hgt
      refine hgt ?_
      set r := (extChartAt (𝓡∂ 3) q).symm (p + t • v)
      have hr : r ∈ (chartAt (EuclideanHalfSpace 3) q).source :=
        extChartAt_source (𝓡∂ 3) q ▸ (extChartAt (𝓡∂ 3) q).map_target ht
      refine (Brouwer.isBoundaryPoint_iff_of_mem_source (𝓡∂ 3) _ hr).2 ?_
      rw [show (𝓡∂ 3) ((chartAt (EuclideanHalfSpace 3) q) r) = p + t • v from
          (extChartAt (𝓡∂ 3) q).right_inv ht, frontier_range_modelWithCornersEuclideanHalfSpace]
      show (0 : ℝ) = (p + t • v) 0
      simp [hp0, hv]
    exact ((hasDerivWithinAt_univ.1 (hline v univ fun t _ => hmem t)).congr_of_eventuallyEq
      hev.symm).unique (hasDerivAt_const (0 : ℝ) (g q))
  set e0 : E3 := EuclideanSpace.single 0 1
  refine ⟨D e0, fun v => ?_, fun hmin => ?_⟩
  · have h0 := hflat (v - v 0 • e0) (by simp [e0])
    rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h0
    rw [← hD, h0, mul_comm]
  · have hmem : MapsTo (fun t : ℝ => p + t • e0) (Ici 0) (range (𝓡∂ 3)) := fun t ht => by
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (p + t • e0) 0
      simpa [hp0, e0] using ht
    have hlim : Tendsto (fun t : ℝ => p + t • e0) (𝓝[Ioi 0] 0) (𝓝[range (𝓡∂ 3)] p) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add (continuous_id.smul
        continuous_const)).tendsto' _ _ (by simp [p])).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => hmem (le_of_lt (mem_Ioi.1 ht))⟩
    have hto : Tendsto (fun t : ℝ => (extChartAt (𝓡∂ 3) q).symm (p + t • e0)) (𝓝[Ioi 0] 0)
        (𝓝 q) := by
      have := hcont.tendsto
      rw [hsymm0] at this
      exact this.comp hlim
    have hs := hasDerivWithinAt_iff_tendsto_slope.1 ((hline e0 _ hmem).mono Ioi_subset_Ici_self)
    rw [sdiff_singleton_eq_self (by simp)] at hs
    refine ge_of_tendsto hs ?_
    filter_upwards [hto.eventually hmin, self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field]
    refine div_nonneg ?_ (by simpa using le_of_lt (mem_Ioi.1 ht0))
    simp only [zero_smul, add_zero, hsymm0]
    linarith

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : _root_.Sutured.SuturedManifold o} {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}

/-- The interior goes to the open side and the boundary to the edge. -/
theorem isSideCopy_signs (hc : γ.IsSideCopy oN h s e) (q : M) :
    (q ∈ (𝓡∂ 3).boundary M ↔ h (e q) = 0) ∧ ((𝓡∂ 3).IsInteriorPoint q ↔ 0 < h (e q)) := by
  have h1 : q ∈ (𝓡∂ 3).boundary M ↔ h (e q) = 0 := by
    refine ⟨fun hq => hc.image_boundary.subset (mem_image_of_mem e hq), fun hq => ?_⟩
    obtain ⟨r, hr, hre⟩ := hc.image_boundary.superset (show e q ∈ {y | h y = 0} from hq)
    rwa [← hc.isEmbedding.injective hre]
  refine ⟨h1, ?_⟩
  rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint]
  refine (not_congr h1).trans ?_
  exact ⟨fun hne => lt_of_le_of_ne (hc.range_eq.subset (mem_range_self q)) (Ne.symm hne),
    fun hlt => hlt.ne'⟩

/-- At a boundary point the rate of the height of the side is a positive multiple of the first
coordinate. -/
theorem exists_height_factor (hc : γ.IsSideCopy oN h s e)
    (hh : Canon.Chartwise.IsCompactSide h) {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) :
    ∃ k : ℝ, 0 < k ∧ ∀ v : E3, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (h ∘ e) q v) = k * v 0 := by
  have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (h ∘ e) q :=
    ((hh.contMDiff.comp hc.contMDiff) q).mdifferentiableAt (by simp)
  have h0 : h (e q) = 0 := (isSideCopy_signs hc q).1.1 hq
  obtain ⟨k, hk, hk0⟩ := exists_mfderiv_eq_mul hq hd
    (Eventually.of_forall fun r hr => ((isSideCopy_signs hc r).1.1 hr).trans h0.symm)
  refine ⟨k, lt_of_le_of_ne (hk0 (Eventually.of_forall fun r => ?_)) fun hz => ?_, hk⟩
  · show h (e q) ≤ h (e r)
    rw [h0]
    exact hc.range_eq.subset (mem_range_self r)
  · refine hh.regular _ h0 (ContinuousLinearMap.ext fun (v : E3) => ?_)
    obtain ⟨u, hu⟩ := (bijective_mfderiv_of_injective hc.injective_mfderiv q).2 v
    have h1 := hk u
    rw [← hz, zero_mul, mfderiv_comp q ((hh.contMDiff _).mdifferentiableAt (by simp))
      ((hc.contMDiff _).mdifferentiableAt (by simp))] at h1
    rw [← hu]
    exact h1

variable (F : SideFlow oN h s)

/-- The lifted field points out where the sign is positive, in where it is negative, and is
tangent to the boundary on the sutures. -/
theorem outward_liftField (hc : γ.IsSideCopy oN h s e) (hh : Canon.Chartwise.IsCompactSide h)
    {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) :
    ∃ c : ℝ, 0 < c ∧ (show E3 from liftField e F.field q) 0 = -(c * s (e q)) := by
  obtain ⟨k, hk, hk'⟩ := exists_height_factor hc hh hq
  obtain ⟨c, -, hcr⟩ := F.rate_edge
  obtain ⟨hc0, hrate⟩ := hcr (e q) ((isSideCopy_signs hc q).1.1 hq)
  refine ⟨c (e q) / k, div_pos hc0 hk, ?_⟩
  have h1 := (hk' (liftField e F.field q)).symm.trans
    ((rate_liftField hc.injective_mfderiv hc.contMDiff hh.contMDiff q).trans hrate)
  field_simp
  linarith

/-- The vertical velocities of a collar and the circle directions span the tangents of the
boundary. -/
theorem exists_collar_velocity (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) {v : E3} (hv : v 0 = 0) :
    ∃ u : EuclideanSpace ℝ (Fin 1) × ℝ,
      (show E3 from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z, t) u) = v := by
  let L : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] E3 :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z, t)
  let H : Submodule ℝ E3 := LinearMap.ker (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).toLinearMap
  have hle : LinearMap.range L.toLinearMap ≤ H := by
    rintro _ ⟨u, rfl⟩
    exact Manifold.mfderiv_apply_zero_eq_zero (((γ.collar i).contMDiff _).mdifferentiableAt
      (by simp)) BoundarylessManifold.isInteriorPoint (γ.collar_subset i (mem_range_self _)) u
  have hsurj : LinearMap.range L.toLinearMap = H := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hp : Surjective (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) :=
      fun a => ⟨EuclideanSpace.single 0 a, by simp⟩
    have h1 := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).toLinearMap
      |>.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hp, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at h1
    rw [LinearMap.finrank_range_of_inj (f := L.toLinearMap) (γ.injective_mfderiv_collar i (z, t)),
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    change 1 + Module.finrank ℝ H = 3 at h1
    omega
  exact (hsurj.ge (show v ∈ H from hv) : v ∈ LinearMap.range L.toLinearMap)

/-- **Narrow annuli.**  A copy of the side composed with a diffeomorphism is one whose annuli lie
in a given neighbourhood of the zeros of the sign on the edge and along whose annuli the height
increases. -/
theorem exists_narrow_copy (hc : γ.IsSideCopy oN h s e) (hh : Canon.Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {U : Set N} (hU : IsOpen U)
    (hSU : ∀ x, h x = 0 → s x = 0 → x ∈ U) :
    ∃ e' : M → N, γ.IsSideCopy oN h s e' ∧ ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1,
      e' (γ.collar i (z, t)) ∈ U ∧
      0 < deriv (fun r => F.height (e' (γ.collar i (z, r)))) t := by
  obtain ⟨δ, hδ, hA, -, -⟩ := hc.exists_width
  let f : Fin γ.numAnnuli → Circle × ℝ → ℝ := fun i p => F.height (e (γ.collar i p))
  let P : Fin γ.numAnnuli → Circle × ℝ → ℝ := fun i p =>
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f i) p ((0, 1) : EuclideanSpace ℝ (Fin 1) × ℝ)
  have hf : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (f i) := fun i =>
    F.contMDiff_height.comp (hc.contMDiff.comp (γ.collar i).contMDiff)
  have hderiv : ∀ i z t, HasDerivAt (fun r => f i (z, r)) (P i (z, t)) t := fun i z t => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun r : ℝ => (z, r)) t
        (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun r : ℝ => (z, r)) t) :=
      ((mdifferentiableAt_const (c := z)).prodMk mdifferentiableAt_id).hasMFDerivAt
    have h2 := (hf i _).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp t h1
    obtain ⟨D, hD, hd⟩ : ∃ D : ℝ →L[ℝ] ℝ, D = (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f i)
        (z, t)).comp (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun r : ℝ => (z, r)) t) ∧
        HasFDerivAt (fun r => f i (z, r)) D t :=
      ⟨_, rfl, hasMFDerivAt_iff_hasFDerivAt.1 h2⟩
    refine hd.hasDerivAt.congr_deriv ?_
    rw [hD]
    show mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f i) (z, t)
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun r : ℝ => (z, r)) t (1 : ℝ)) = _
    rw [mfderiv_prod_right]
    rfl
  have hPc : ∀ i, Continuous (P i) := fun i => by
    have hV : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)).tangent ∞
        fun p : Circle × ℝ => (⟨p, ((0, 1) : EuclideanSpace ℝ (Fin 1) × ℝ)⟩ :
          TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)) :=
      contMDiff_equivTangentBundleProd_symm.comp
        (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))).comp contMDiff_fst).prodMk
          (((contMDiff_vectorSpace_iff_contDiff
            (V := fun t : ℝ => ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t))).2 contDiff_const).comp
              contMDiff_snd))
    exact (contMDiffOn_univ.1
      (Manifold.contMDiffOn_mfderiv_apply_field (hf i) hV.contMDiffOn)).continuous
  -- on the sutures the height increases along the annuli
  have hpos : ∀ i z, 0 < P i (z, 0) := fun i z => by
    set q := γ.collar i (z, 0)
    have hq : q ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self _)
    have hy : h (e q) = 0 := (isSideCopy_signs hc q).1.1 hq
    have hsq : s (e q) = 0 := by
      have := hA i z 0 (by norm_num)
      rwa [mul_zero] at this
    obtain ⟨c, -, hv0⟩ := outward_liftField F hc hh hq
    rw [hsq, mul_zero, neg_zero] at hv0
    obtain ⟨⟨u, b⟩, hub⟩ := exists_collar_velocity (γ := γ) i z 0 hv0
    have key : ∀ {g : N → ℝ} {a : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
        (∀ w : Circle, g (e (γ.collar i (w, 0))) = g (e q)) →
        HasDerivAt (fun r => g (e (γ.collar i (z, r)))) a 0 →
        rateAlong F.field g (e q) = b * a := by
      intro g a hg hconst ha
      let G : Circle × ℝ → ℝ := fun p => g (e (γ.collar i p))
      have hG : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) G (z, 0) :=
        (((hg.comp hc.contMDiff).comp (γ.collar i).contMDiff) _).mdifferentiableAt (by simp)
      refine (rate_liftField hc.injective_mfderiv hc.contMDiff hg q).symm.trans ?_
      refine (congrArg (fun w : E3 => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ e) q w))
        hub.symm).trans ?_
      have hcomp := mfderiv_comp_apply (z, (0 : ℝ))
        (((hg.comp hc.contMDiff) q).mdifferentiableAt (by simp))
        (((γ.collar i).contMDiff _).mdifferentiableAt (by simp))
        ((u, b) : EuclideanSpace ℝ (Fin 1) × ℝ)
      refine hcomp.symm.trans ?_
      show mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) G (z, 0) (u, b) = b * a
      refine (mfderiv_prod_eq_add_apply hG).trans ?_
      show mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun w => G (w, 0)) z u +
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => G (z, r)) 0 b = b * a
      have hl : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun w => G (w, 0)) z u = 0 := by
        rw [show (fun w => G (w, 0)) = fun _ => g (e q) from funext hconst, mfderiv_const]
        rfl
      rw [hl, zero_add, mfderiv_eq_fderiv, ha.hasFDerivAt.fderiv]
      rfl
    have hb : 0 < b := by
      have h1 := key hs (fun w => by rw [hA i w 0 (by norm_num), hA i z 0 (by norm_num)])
        (((hasDerivAt_id (0 : ℝ)).const_mul δ).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)
            fun r hr => hA i z r hr))
      rw [mul_one] at h1
      exact pos_of_mul_pos_left (h1 ▸ F.rate_sign _ hy hsq) hδ.1.le
    have h2 : rateAlong F.field F.height (e q) = b * P i (z, 0) :=
      key F.contMDiff_height (fun w => by
        have hw : γ.collar i (w, 0) ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self _)
        rw [(F.height_edge _ ((isSideCopy_signs hc _).1.1 hw)).2.2
            (by rw [hA i w 0 (by norm_num), mul_zero]), (F.height_edge _ hy).2.2 hsq])
        (hderiv i z 0)
    exact pos_of_mul_pos_right (h2 ▸ F.increases _ hy.ge fun h0 => by
      refine (F.rate_sign _ hy hsq).ne' ?_
      rw [rateAlong, h0]
      exact map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s (e q))) hb.le
  have hnear : ∀ i z, ∀ᶠ p in 𝓝 ((z, 0) : Circle × ℝ), e (γ.collar i p) ∈ U ∧ 0 < P i p := by
    intro i z
    refine Filter.Eventually.and ?_ ((hPc i).continuousAt.eventually (lt_mem_nhds (hpos i z)))
    refine (hc.contMDiff.continuous.comp (γ.collar i).contMDiff.continuous).continuousAt.eventually
      (hU.mem_nhds (hSU _ ((isSideCopy_signs hc _).1.1 (γ.collar_subset i (mem_range_self _))) ?_))
    show s (e (γ.collar i (z, 0))) = 0
    rw [hA i z 0 (by norm_num), mul_zero]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i z, e (γ.collar i (z, t)) ∈ U ∧ 0 < P i (z, t) := by
    refine eventually_all.2 fun i => ?_
    refine (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t z => e (γ.collar i (z, t)) ∈ U ∧ 0 < P i (z, t))
      fun z _ => ?_).mono fun t ht z => ht z (mem_univ z)
    exact (continuous_swap.tendsto ((0 : ℝ), z)).eventually (hnear i z)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set lam := min 1 (r / 2)
  have hlam : lam ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (half_pos hr), min_le_left _ _⟩
  obtain ⟨Φ, hΦo, hΦA, hΦP, hΦm⟩ := exists_narrowing γ hlam
  refine ⟨e ∘ Φ, isSideCopy_comp_narrowing hc hlam hΦo hΦA hΦP hΦm, fun i z t ht => ?_⟩
  have hlt : dist (lam * t) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hlam.1]
    calc lam * |t| ≤ lam * 1 := mul_le_mul_of_nonneg_left (abs_le.2 ht) hlam.1.le
      _ < r := by linarith [min_le_right 1 (r / 2)]
  obtain ⟨hU', hP'⟩ := hball hlt i z
  refine ⟨by simpa [hΦA i z t ht] using hU', ?_⟩
  have heq : (fun u => F.height ((e ∘ Φ) (γ.collar i (z, u)))) =ᶠ[𝓝[Icc (-1) 1] t]
      fun u => f i (z, lam * u) :=
    eventually_nhdsWithin_of_forall fun u hu => by simp [f, hΦA i z u hu]
  have hd1 : HasDerivWithinAt (fun u => F.height ((e ∘ Φ) (γ.collar i (z, u))))
      (P i (z, lam * t) * lam) (Icc (-1) 1) t := by
    refine HasDerivWithinAt.congr_of_eventuallyEq ?_ heq (by simp [f, hΦA i z t ht])
    simpa [Function.comp_def] using ((hderiv i z (lam * t)).comp t
      ((hasDerivAt_id t).const_mul lam)).hasDerivWithinAt
  have hdiff : DifferentiableAt ℝ (fun u => F.height ((e ∘ Φ) (γ.collar i (z, u)))) t :=
    mdifferentiableAt_iff_differentiableAt.1
      (((F.contMDiff_height.comp ((hc.contMDiff.comp Φ.contMDiff).comp
        ((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)))) t).mdifferentiableAt
          (by simp))
  rw [← hdiff.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht),
    hd1.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
  exact mul_pos hP' hlam.1

variable [T2Space N]

/-- Near the zeros of the sign on the edge no orbit tends to a zero inside the side. -/
theorem exists_chordRegion [CompactSpace N] (hh : Canon.Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) :
    ∃ U : Set N, IsOpen U ∧ (∀ x, h x = 0 → s x = 0 → x ∈ U) ∧
      ∀ x ∈ U, ∀ p, x ∉ unstableIn h F.field p ∪ stableIn h F.field p := by
  obtain ⟨φ, hφ⟩ := Canon.exists_isFlowOf F.contMDiff_field
  have hφc : ∀ t, Continuous fun x => φ t x := fun t =>
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨{x | (∃ a < (0 : ℝ), h (φ a x) < 0) ∧ ∃ b > (0 : ℝ), h (φ b x) < 0}, ?_,
    fun x hx hsx => ?_, fun x ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ p => ?_⟩
  · have hopen : ∀ P : ℝ → Prop, IsOpen {x | ∃ a, P a ∧ h (φ a x) < 0} := fun P => by
      have : {x | ∃ a, P a ∧ h (φ a x) < 0} = ⋃ a ∈ {a | P a}, (h ∘ φ a) ⁻¹' Iio 0 := by
        ext
        simp
      rw [this]
      exact isOpen_biUnion fun a _ => isOpen_Iio.preimage (hh.contMDiff.continuous.comp (hφc a))
    exact (hopen (· < 0)).inter (hopen (· > 0))
  · obtain ⟨c, hc, hr⟩ := F.rate_edge
    have ht := eventually_neg_of_touch F.contMDiff_field hφ hh.contMDiff hs hx hsx
      (hh.regular x hx) hc.continuousAt hr (F.rate_sign x hx hsx)
    have hl : ∀ᶠ t in 𝓝[<] (0 : ℝ), h (φ t x) < 0 ∧ t < 0 :=
      (ht.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_lt (mem_Iio.1 ht))).and
        self_mem_nhdsWithin
    have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), h (φ t x) < 0 ∧ 0 < t :=
      (ht.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt (mem_Ioi.1 ht))).and
        self_mem_nhdsWithin
    obtain ⟨a, ha, ha'⟩ := hl.exists
    obtain ⟨b, hb, hb'⟩ := hu.exists
    exact ⟨⟨a, ha', ha⟩, b, hb', hb⟩
  · rintro (h1 | h1)
    · exact lt_asymm (((mem_unstableIn_iff F.contMDiff_field hφ).1 h1).1 a ha.le) ha'
    · exact lt_asymm (((mem_stableIn_iff F.contMDiff_field hφ).1 h1).1 b hb.le) hb'

end FarFloer.Sutured.TautFlow

end
