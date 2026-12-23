/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.CollarNeighbourhood
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pushing a manifold off a collar of its boundary

Given a collar `c : [0, ∞) × M → W` there is a smooth injective map of `W` into itself with
injective differentials whose image is the complement of the points of height less than one.  It
carries the bottom of the collar to the level one and is joined to the identity by a homotopy
that moves the bottom along the collar lines and nothing outside the collar.  It preserves every
orientation.

## Main results

* `Canon.exists_collarPushMap`: the push and the homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace Canon

/-- A smooth increasing function on the line that starts at one at time zero, moves no late time
and is the identity plus a nonnegative function. -/
theorem exists_pushProfile : ∃ (p : ℝ → ℝ) (L : ℝ), ContDiff ℝ ∞ p ∧ p 0 = 1 ∧ (∀ t, 0 ≤ p t) ∧
    (∀ t, L ≤ t → p t = 0) ∧ ∀ t, 0 < 1 + deriv p t := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hzero : ∀ t, t ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition t = 0 := fun t ht => by
    rcases lt_or_ge t 0 with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
        (eventually_lt_nhds h).mono fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
      rw [he.deriv_eq, deriv_const]
    · have h' : 1 < t := lt_of_not_ge fun h' => ht ⟨h, h'⟩
      have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
        (eventually_gt_nhds h').mono fun s hs => Real.smoothTransition.one_of_one_le hs.le
      rw [he.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hs.continuous_deriv (by simp)).continuousOn
  set L : ℝ := |C| + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos (abs_nonneg C) one_pos
  have hbound : ∀ t, deriv Real.smoothTransition t < L := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact ((le_abs_self _).trans ((hC t ht).trans (le_abs_self C))).trans_lt (lt_add_one _)
    · rw [hzero t ht]
      exact hL
  refine ⟨fun t => 1 - Real.smoothTransition (t / L), L,
    contDiff_const.sub (hs.comp (contDiff_id.div_const L)), by simp,
    fun t => sub_nonneg.2 (Real.smoothTransition.le_one _),
    fun t ht => sub_eq_zero.2 (Real.smoothTransition.one_of_one_le ((one_le_div hL).2 ht)).symm,
    fun t => ?_⟩
  have hd : HasDerivAt (fun t => 1 - Real.smoothTransition (t / L))
      (-(deriv Real.smoothTransition (t / L) * (1 / L))) t := by
    simpa [Function.comp_def] using (((hs.differentiable (by simp)) (t / L)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const L)).const_sub 1
  rw [hd.deriv, ← sub_eq_add_neg, sub_pos, ← mul_div_assoc, mul_one, div_lt_one hL]
  exact hbound _

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- **The push off a collar.** For an injective local diffeomorphism `c` of `[0, ∞) × M` into `W`
there is a smooth injective self-map of `W` with injective differentials whose image is the
complement of the points of height less than one, carrying `c (0, b)` to `c (1, b)`, and a
homotopy to it from the identity along which `c (0, b)` goes through `c (s, b)` and the points
outside the collar stay.  The map preserves every orientation. -/
theorem exists_collarPushMap {c : EuclideanHalfSpace 1 × M → W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hinj : Injective c) :
    ∃ (σ : W → W) (H : C(unitInterval × W, W)),
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ σ ∧ Injective σ ∧
      (∀ y, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) σ y)) ∧
      range σ = (c '' {p | halfLineCoord p.1 < 1})ᶜ ∧
      (∀ b, σ (c (halfLineMk 0, b)) = c (halfLineMk 1, b)) ∧
      (∀ y, H (0, y) = y) ∧ (∀ y, H (1, y) = σ y) ∧
      (∀ (s : unitInterval) b, H (s, c (halfLineMk 0, b)) = c (halfLineMk s, b)) ∧
      (∀ (s : unitInterval) (y), y ∉ range c → H (s, y) = y) ∧
      ∀ (o : Manifold.Orientation (𝓡∂ (m + 1)) W) (y), o.PreservesAt o σ y := by
  classical
  obtain ⟨p, Lt, hp, hp0, hpnn, hpL, hp'⟩ := exists_pushProfile
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨id, ⟨fun x => x.2, continuous_snd⟩, contMDiff_id, injective_id, fun y => ?_, ?_,
      fun b => isEmptyElim b, fun _ => rfl, fun _ => rfl, fun _ b => isEmptyElim b,
      fun _ _ _ => rfl, fun o y => o.preservesAt_id y⟩
    · rw [mfderiv_id]
      exact injective_id
    · rw [range_id, eq_comm, compl_univ_iff, image_eq_empty]
      exact eq_empty_of_isEmpty _
  have hg : ∀ q, invFun c (c q) = q := leftInverse_invFun hinj
  have hcont : Continuous c := hloc.contMDiff.continuous
  have hopen : IsOpen (range c) := hloc.isOpenMap.isOpen_range
  set T : W → ℝ := fun y => halfLineCoord (invFun c y).1 with hTdef
  have hT : ∀ y ∈ range c, ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ T y := by
    rintro _ ⟨q, rfl⟩
    exact (contMDiff_halfLineCoord.comp contMDiff_fst).contMDiffAt.comp _
      (contMDiffAt_of_leftInverse_of_isLocalDiffeomorph hloc hg q)
  have hb : ∀ y ∈ range c, ContMDiffAt (𝓡∂ (m + 1)) (𝓡 m) ∞ (fun y => (invFun c y).2) y := by
    rintro _ ⟨q, rfl⟩
    exact contMDiff_snd.contMDiffAt.comp _
      (contMDiffAt_of_leftInverse_of_isLocalDiffeomorph hloc hg q)
  -- the compact part of the collar outside which nothing moves
  set L : Set W := (fun q : Icc (0 : ℝ) Lt × M => c (halfLineMk q.1, q.2)) '' univ
  have hLc : IsClosed L := (isCompact_univ.image (hcont.comp
    ((continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd))).isClosed
  have hLsub : L ⊆ range c := by
    rintro _ ⟨q, -, rfl⟩
    exact mem_range_self _
  set G : ℝ → W → W := fun u y =>
    if y ∈ range c then c (halfLineMk (T y + u * p (T y)), (invFun c y).2) else y with hGdef
  have hGc : ∀ u q, G u (c q) =
      c (halfLineMk (halfLineCoord q.1 + u * p (halfLineCoord q.1)), q.2) := fun u q => by
    simp only [hGdef, hTdef, if_pos (mem_range_self q), hg]
  have hGout : ∀ u y, y ∉ L → G u y = y := fun u y hy => by
    by_cases h : y ∈ range c
    · obtain ⟨q, rfl⟩ := h
      have hq : Lt ≤ halfLineCoord q.1 := le_of_not_ge fun hq =>
        hy ⟨(⟨_, halfLineCoord_nonneg q.1, hq⟩, q.2), mem_univ _, by
          simp only [halfLineMk_coord]⟩
      simp only [hGc, hpL _ hq, mul_zero, add_zero, halfLineMk_coord]
    · simp only [hGdef, if_neg h]
  -- the push on heights
  set φ : ℝ → ℝ := fun t => t + p t with hφdef
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.add hp
  have hφ' : ∀ t, HasDerivAt φ (1 + deriv p t) t := fun t =>
    (hasDerivAt_id t).add ((hp.differentiable (by simp)) t).hasDerivAt
  have hmono : StrictMono φ := strictMono_of_hasDerivAt_pos hφ' hp'
  have hφ0 : φ 0 = 1 := by simp [hφdef, hp0]
  have hφnn : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht => add_nonneg ht (hpnn t)
  have hσc : ∀ q : EuclideanHalfSpace 1 × M, G 1 (c q) = c (halfLineMap φ q.1, q.2) := fun q => by
    simp only [hGc, one_mul, halfLineMap, hφdef]
  have hsmooth : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (G 1) := by
    intro y
    by_cases hy : y ∈ L
    · have hyc := hLsub hy
      have h1 : ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ 1) ∞ (fun z => halfLineMk (φ (T z))) y :=
        contMDiffAt_iff_halfLineCoord_comp.2
          ((hφ.contMDiff.contMDiffAt.comp y (hT y hyc)).congr_of_eventuallyEq
            (Eventually.of_forall fun z =>
              halfLineCoord_mk_of_nonneg (hφnn _ (halfLineCoord_nonneg _))))
      refine (hloc.contMDiff.contMDiffAt.comp y (h1.prodMk (hb y hyc))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hyc] with z hz
      simp only [hGdef, hφdef, if_pos hz, one_mul, comp_apply]
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hLc.isOpen_compl.mem_nhds hy] with z hz
      exact hGout 1 z hz
  have hH : Continuous fun q : unitInterval × W => G q.1 q.2 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨u, y⟩
    by_cases hy : y ∈ L
    · have hyc := hLsub hy
      have hTc : ContinuousAt (fun q : unitInterval × W => T q.2) (u, y) :=
        (hT y hyc).continuousAt.comp' continuousAt_snd
      have hu : ContinuousAt (fun q : unitInterval × W => (q.1 : ℝ)) (u, y) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      refine (hcont.continuousAt.comp' ((continuous_halfLineMk.continuousAt.comp'
        (hTc.add (hu.mul (hp.continuous.continuousAt.comp' hTc)))).prodMk
          ((hb y hyc).continuousAt.comp' continuousAt_snd))).congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hopen.mem_nhds hyc)] with q hq
      simp only [hGdef, if_pos (show q.2 ∈ range c from hq), Pi.add_apply, Pi.mul_apply]
    · refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hLc.isOpen_compl.mem_nhds hy)] with q hq
      exact (hGout _ _ hq).symm
  have hder : ∀ y, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (G 1) y) := by
    intro y
    by_cases hy : y ∈ range c
    swap
    · have hid : G 1 =ᶠ[𝓝 y] id :=
        eventually_of_mem (hLc.isOpen_compl.mem_nhds fun h => hy (hLsub h)) (hGout 1)
      rw [hid.mfderiv_eq, mfderiv_id]
      exact injective_id
    obtain ⟨q, rfl⟩ := hy
    set μ : EuclideanHalfSpace 1 × M → EuclideanHalfSpace 1 × M := Prod.map (halfLineMap φ) id
    have hμ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (halfLineMap φ) q.1 :=
      (contMDiff_halfLineMap hφ hφnn).mdifferentiableAt (by simp)
    have hμd := hμ.hasMFDerivAt.prodMap (hasMFDerivAt_id (I := 𝓡 m) q.2)
    have hinjh : Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfLineMap φ) q.1) := by
      have h₁ := (hasMFDerivAt_halfLineCoord (halfLineMap φ q.1)).comp q.1 hμ.hasMFDerivAt
      have h₂ := (hφ' (halfLineCoord q.1)).hasFDerivAt.hasMFDerivAt.comp q.1
        (hasMFDerivAt_halfLineCoord q.1)
      have h₃ : halfLineCoord ∘ halfLineMap φ = φ ∘ halfLineCoord :=
        funext fun t => halfLineCoord_map (hφnn _ (halfLineCoord_nonneg t))
      rw [h₃] at h₁
      have he := hasMFDerivAt_unique h₁ h₂
      have key : ∀ v : EuclideanSpace ℝ (Fin 1),
          mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfLineMap φ) q.1 v = 0 → v = 0 := fun v hv => by
        have hv' := congrArg (fun D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => D v) he
        have hv0 : v 0 * (1 + deriv p (halfLineCoord q.1)) = 0 := by
          refine Eq.trans ?_ (hv'.symm.trans ((congrArg (EuclideanSpace.proj (𝕜 := ℝ)
            (0 : Fin 1)) hv).trans (map_zero _)))
          rfl
        ext i
        rw [Subsingleton.elim i 0]
        exact (mul_eq_zero.1 hv0).resolve_right (hp' _).ne'
      exact (injective_iff_map_eq_zero _).2 key
    have hc := fun r => ((hloc r).mdifferentiableAt (by simp)).hasMFDerivAt
    have h₁ := ((hsmooth (c q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q (hc q)
    have h₂ := (hc (μ q)).comp q hμd
    rw [show G 1 ∘ c = c ∘ μ from funext hσc] at h₁
    have he := hasMFDerivAt_unique h₁ h₂
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨w, rfl⟩ := ((hloc q).mfderivToContinuousLinearEquiv (by simp)).surjective v
    have hw : mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (μ q)
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfLineMap φ) q.1 w.1, w.2) = 0 := by
      have h' := (congrArg (fun D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)) => D w) he).symm.trans hv
      rw [mfderiv_id] at h'
      exact h'
    have hw0 := ((hloc (μ q)).mfderivToContinuousLinearEquiv (by simp)).injective
      (hw.trans (map_zero _).symm)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw0
    rw [show w = 0 from Prod.ext (hinjh (h1.trans (map_zero _).symm)) h2, map_zero]
  have hpres : ∀ (o : Manifold.Orientation (𝓡∂ (m + 1)) W) (y), o.PreservesAt o (G 1) y := by
    intro o y
    have hid : ∀ z, z ∉ L → o.PreservesAt o (G 1) z := fun z hz =>
      (o.preservesAt_id z).congr_of_eventuallyEq
        (eventually_of_mem (hLc.isOpen_compl.mem_nhds hz) fun w hw => (hGout 1 w hw).symm)
    by_cases hy : y ∈ L
    · obtain ⟨q, rfl⟩ := hLsub hy
      have hU : IsPreconnected (range fun t : ℝ => c (halfLineMk t, q.2)) :=
        isPreconnected_range (hcont.comp (continuous_halfLineMk.prodMk continuous_const))
      have hfar : c (halfLineMk (|Lt| + 1), q.2) ∉ L := by
        rintro ⟨r, -, hr⟩
        have h := congrArg (fun x : EuclideanHalfSpace 1 × M => halfLineCoord x.1) (hinj hr)
        simp only at h
        rw [halfLineCoord_mk_of_nonneg r.1.2.1, halfLineCoord_mk_of_nonneg (by positivity)] at h
        linarith [r.1.2.2, le_abs_self Lt]
      refine (hid _ hfar).of_isPreconnected hU (fun x _ => (hsmooth x).of_le (by simp))
        (fun x _ => ⟨hder x, (LinearMap.injective_iff_surjective
          (f := (show EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) from
            (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (G 1) x).toLinearMap))).1 (hder x)⟩)
        ⟨_, rfl⟩ ⟨halfLineCoord q.1, ?_⟩
      simp only [halfLineMk_coord]
    · exact hid y hy
  refine ⟨G 1, ⟨fun q => G q.1 q.2, hH⟩, hsmooth, ?_, hder, ?_, fun b => ?_, fun y => ?_,
    fun y => rfl, fun s b => ?_, fun s y hy => hGout _ y fun h => hy (hLsub h), hpres⟩
  · intro y y' h
    by_cases hy : y ∈ range c <;> by_cases hy' : y' ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      obtain ⟨q', rfl⟩ := hy'
      rw [hσc, hσc] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj h)
      have h3 := congrArg halfLineCoord h1
      rw [halfLineCoord_map (hφnn _ (halfLineCoord_nonneg _)),
        halfLineCoord_map (hφnn _ (halfLineCoord_nonneg _))] at h3
      exact congrArg c (Prod.ext (halfLine_ext (hmono.injective h3)) h2)
    · obtain ⟨q, rfl⟩ := hy
      rw [hσc, hGout 1 y' fun h' => hy' (hLsub h')] at h
      exact absurd ⟨_, h⟩ hy'
    · obtain ⟨q', rfl⟩ := hy'
      rw [hσc, hGout 1 y fun h' => hy (hLsub h')] at h
      exact absurd ⟨_, h.symm⟩ hy
    · rwa [hGout 1 y fun h' => hy (hLsub h'), hGout 1 y' fun h' => hy' (hLsub h')] at h
  · refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, rfl⟩ ⟨q, hq, hqy⟩
      by_cases hy : y ∈ range c
      · obtain ⟨r, rfl⟩ := hy
        rw [hσc] at hqy
        have h := congrArg (fun x : EuclideanHalfSpace 1 × M => halfLineCoord x.1) (hinj hqy)
        simp only [halfLineCoord_map (hφnn _ (halfLineCoord_nonneg _))] at h
        rw [mem_ofPred_eq, h] at hq
        exact (hφ0.symm.le.trans (hmono.monotone (halfLineCoord_nonneg r.1))).not_gt hq
      · rw [hGout 1 y fun h => hy (hLsub h)] at hqy
        exact hy ⟨q, hqy⟩
    · by_cases hyc : y ∈ range c
      · obtain ⟨r, rfl⟩ := hyc
        have hr : 1 ≤ halfLineCoord r.1 := le_of_not_gt fun h => hy ⟨r, h, rfl⟩
        obtain ⟨t, ht, hte⟩ : halfLineCoord r.1 ∈ φ '' Icc 0 (halfLineCoord r.1) :=
          intermediate_value_Icc (halfLineCoord_nonneg r.1) hφ.continuous.continuousOn
            ⟨hφ0.trans_le hr, le_add_of_nonneg_right (hpnn _)⟩
        refine ⟨c (halfLineMk t, r.2), ?_⟩
        rw [hσc, halfLineMap_mk φ ht.1, hte, halfLineMk_coord]
      · exact ⟨y, hGout 1 y fun h => hyc (hLsub h)⟩
  · rw [hσc, halfLineMap_mk φ le_rfl, hφ0]
  · show G ((0 : unitInterval) : ℝ) y = y
    by_cases h : y ∈ range c
    · obtain ⟨q, rfl⟩ := h
      simp only [hGc, Icc.coe_zero, zero_mul, add_zero, halfLineMk_coord]
    · simp only [hGdef, if_neg h]
  · simp only [ContinuousMap.coe_mk, hGc, halfLineCoord_mk_of_nonneg le_rfl, hp0, mul_one, zero_add]

end Canon

end
