import Canon.Bridge.Proofs.Skein.Marked.Collar.Separation
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.MulticurveMotion
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.EndZone
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Separating ends with different directions

A vertically framed tangle whose shadow is embedded but for ends that share a point of the
boundary and leave it in different directions is isotopic to an embedded diagram: near such a
point each strand is translated along the boundary, at its own height, by a multiple of the slope
of its direction.  Nothing changes outside a given neighbourhood of the ends.

## Main results

* `Export.exists_slopeShift`: the translations at one point.
* `Export.exists_separatedEnds`: the embedded diagram.
-/

noncomputable section

open Set Filter Function Module Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Export

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The framing is vertical, two shadows meet only at common points and at ends, and two ends over
one point leave it in different directions. -/
structure HasSeparableEnds (T : Canon.Skein.Tangle F) : Prop where
  vertical : T.IsVertical
  eq_or_ends : ∀ p q : T.Param, (T.pointAt p).proj.1 = (T.pointAt q).proj.1 →
    (T.pointAt p).proj = (T.pointAt q).proj ∨
      ∃ e e' : T.End, p = T.endParam e ∧ q = T.endParam e'
  independent : ∀ e e' : T.End, e ≠ e' →
    (T.endPoint e).proj.1 = (T.endPoint e').proj.1 →
      LinearIndependent ℝ ![shadowVelocity (fun u => (T.arc e.1 u).proj.1) (endTime e.2),
        shadowVelocity (fun u => (T.arc e'.1 u).proj.1) (endTime e'.2)]

/-- Without two ends over one point the shadow is an embedded diagram. -/
theorem HasSeparableEnds.isEmbeddedDiagram {T : Canon.Skein.Tangle F} (h : HasSeparableEnds T)
    (hne : Injective fun e : T.End => (T.endPoint e).proj.1) : T.IsEmbeddedDiagram := by
  have key : ∀ p q : T.Param, (T.pointAt p).proj.1 = (T.pointAt q).proj.1 →
      (T.pointAt p).proj = (T.pointAt q).proj := fun p q e => by
    rcases h.eq_or_ends p q e with h' | ⟨a, b, rfl, rfl⟩
    · exact h'
    · obtain rfl : a = b := hne e
      rfl
  exact ⟨h.vertical.loop, h.vertical.arc,
    fun i j s t e => T.isTangleBand.loops.injective i j s t (key (.inl (i, s)) (.inl (j, t)) e),
    fun i j s t ht e =>
      T.isTangleBand.disjoint i j s t ht (key (.inl (i, s)) (.inr (j, ⟨t, ht⟩)) e),
    fun i j s hs t ht e =>
      T.isTangleBand.injective i j s hs t ht (key (.inr (i, ⟨s, hs⟩)) (.inr (j, ⟨t, ht⟩)) e)⟩

/-- A path at the edge of the half plane with velocity across the edge stays, for a short time,
within any sector about its slope. -/
theorem eventually_abs_sub_slope_le {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t₀ : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hγ : HasDerivWithinAt γ v s t₀) (h0 : γ t₀ = 0) (hv : v 0 ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[s] t₀, |γ t 1 - v 1 / v 0 * γ t 0| ≤ η * |γ t 0| := by
  set σ := v 1 / v 0
  have hc : ∀ i, HasDerivWithinAt (fun t => γ t i) (v i) s t₀ := fun i =>
    (PiLp.hasFDerivAt_apply 2 (γ t₀) i).comp_hasDerivWithinAt t₀ hγ
  have h1 : HasDerivWithinAt (fun t => γ t 1 - σ * γ t 0) 0 s t₀ := by
    have := (hc 1).fun_sub ((hc 0).const_mul σ)
    rwa [div_mul_cancel₀ _ hv, sub_self] at this
  have hv' : 0 < |v 0| := abs_pos.2 hv
  have e1 := (hasDerivWithinAt_iff_isLittleO.1 h1).def (show 0 < η * (|v 0| / 2) by positivity)
  have e0 := (hasDerivWithinAt_iff_isLittleO.1 (hc 0)).def (show 0 < |v 0| / 2 by positivity)
  filter_upwards [e0, e1] with t ht0 ht1
  simp only [h0, PiLp.zero_apply, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs] at ht0 ht1
  have h2 : |v 0| / 2 * |t - t₀| ≤ |γ t 0| := by
    have h3 : |v 0| * |t - t₀| ≤ |γ t 0| + |γ t 0 - (t - t₀) * v 0| := by
      calc |v 0| * |t - t₀| = |(t - t₀) * v 0| := by rw [abs_mul, mul_comm]
        _ = |γ t 0 - (γ t 0 - (t - t₀) * v 0)| := by rw [sub_sub_cancel]
        _ ≤ _ := abs_sub _ _
    linarith
  calc |γ t 1 - σ * γ t 0| ≤ η * (|v 0| / 2) * |t - t₀| := ht1
    _ = η * (|v 0| / 2 * |t - t₀|) := by ring
    _ ≤ η * |γ t 0| := mul_le_mul_of_nonneg_left h2 hη.le

/-- Two points translated along the edge by amounts in proportion to different slopes stay apart
when each lies in the sector about its slope. -/
theorem slideMap_ne_of_slope {p q : EuclideanSpace ℝ (Fin 2)} {σ τ η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε)
    (hστ : 3 * η ≤ σ - τ) (hp0 : 0 ≤ p 0) (hp : |p 1 - σ * p 0| ≤ η * p 0)
    (hq : |q 1 - τ * q 0| ≤ η * q 0) (hpb : 4 * |p 1| ≤ p 0) (hqb : 4 * |q 1| ≤ q 0) {c : ℝ}
    (hc : 0 < c) :
    slideMap (ε * (c * σ)) p ≠ slideMap (ε * (c * τ)) q := by
  intro h
  have h0 : p 0 = q 0 := by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
  simp only [slideMap_apply_one, ← h0] at h1
  have hb : 0 ≤ slideBump (p 0) := slideBump.nonneg
  have hone : ∀ u : ℝ, 4 * |u| ≤ p 0 → slideBump (p 0) * slideBump u = slideBump (p 0) :=
    fun u hu => by
    rcases lt_or_ge (p 0) 2 with h2 | h2
    · rw [slideBump.one_of_mem_closedBall (x := u) (by
        simp only [slideBump, Metric.mem_closedBall, Real.dist_eq, sub_zero]
        linarith), mul_one]
    · rw [slideBump.zero_of_le_dist (x := p 0) (by
        simpa [slideBump, Real.dist_eq, abs_of_nonneg hp0] using h2), zero_mul]
  rw [hone _ hpb, hone _ (h0 ▸ hqb)] at h1
  have hp' := abs_le.1 hp
  have hq' := abs_le.1 hq
  rw [← h0] at hq'
  have hd : η * p 0 ≤ p 1 - q 1 := by nlinarith [mul_le_mul_of_nonneg_right hστ hp0]
  have hd' : 0 ≤ ε * c * slideBump (p 0) * (σ - τ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hε.le hc.le) hb) (by linarith)
  have hsum : p 1 - q 1 + ε * c * slideBump (p 0) * (σ - τ) = 0 := by linarith
  have hp00 : p 0 = 0 := by nlinarith
  rw [hp00] at hsum hd
  rw [slideBump.one_of_mem_closedBall (x := (0 : ℝ)) (by simp [slideBump]), mul_one] at hsum
  nlinarith [mul_pos (mul_pos hε hc) (show 0 < σ - τ by linarith)]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A family of diffeomorphisms that fixes the points outside a set keeps that set. -/
theorem mem_of_fix_outside {C : Set F} {Φ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (h : ∀ x, x ∉ C → Φ x = x) {x : F} (hx : x ∈ C) : Φ x ∈ C := by
  by_contra hn
  exact hn ((Φ.injective (h _ hn)).symm ▸ hx)

/-- A translation along the edge of a chart, cut off outside a compact part: for small amounts it
is the sliding map in the coordinates of the chart. -/
theorem exists_chartSlide [T2Space F] :
    ∃ δ > 0, ∀ {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F},
      IsPositiveHalfPlaneChart o ψ → ∃ (Φ : ℝ → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (C : Set F),
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧
        (∀ x, Φ 0 x = x) ∧ IsCompact C ∧
        C = ψ '' ((𝓡∂ 2) ⁻¹' Metric.closedBall 0 4) ∧ (∀ a, ∀ x ∉ C, Φ a x = x) ∧
        ∀ a, |a| ≤ δ → Injective (slideMap a) ∧
          ∀ p, Φ a (ψ p) = ψ (halfPlaneMap (slideMap a) p) := by
  obtain ⟨δ₀, hδ₀, -, hbij⟩ := exists_slideMap_bijective
  refine ⟨δ₀, hδ₀, fun {o ψ} hψ => ?_⟩
  set χ : ContDiffBump (0 : ℝ) := ⟨δ₀, 2 * δ₀, hδ₀, by linarith⟩ with hχdef
  set c : ℝ → ℝ := fun a => a * χ a with hc
  have hc2 : ∀ a, |c a| ≤ 2 * δ₀ := fun a => by
    rw [hc, abs_mul, abs_of_nonneg χ.nonneg]
    rcases le_or_gt |a| (2 * δ₀) with h | h
    · exact (mul_le_of_le_one_right (abs_nonneg a) χ.le_one).trans h
    · rw [χ.zero_of_le_dist (by simpa [hχdef, Real.dist_eq] using h.le), mul_zero]
      linarith
  have hcs : ContDiff ℝ ∞ c := contDiff_id.mul χ.contDiff
  have hgs : ∀ a, ContDiff ℝ ∞ (slideMap (c a)) := fun a =>
    contDiff_slideMap.comp ((contDiff_const (c := c a)).prodMk contDiff_id)
  set g : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
    fun a => halfPlaneMap (slideMap (c a)) with hg
  have hgv : ∀ a p, (𝓡∂ 2) (g a p) = slideMap (c a) ((𝓡∂ 2) p) := fun a p =>
    coe_halfPlaneMap (mapsTo_slideMap _) p
  have hgbij : ∀ a, Bijective (g a) := fun a => by
    refine ⟨fun x y e => (𝓡∂ 2).injective ((hbij _ (hc2 a)).1.1 ?_), fun y => ?_⟩
    · rw [← hgv, e, hgv]
    · obtain ⟨v, hv⟩ := (hbij _ (hc2 a)).1.2 ((𝓡∂ 2) y)
      have hv0 : 0 ≤ v 0 := by
        rw [(slideMap_apply_zero (c a) v).symm.trans (congrArg (fun u => u 0) hv)]
        exact y.2
      exact ⟨⟨v, hv0⟩, (𝓡∂ 2).injective ((hgv a _).trans hv)⟩
  have hC : IsCompact ((𝓡∂ 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) :=
    (𝓡∂ 2).isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 4)
  have hgC : ∀ a p, p ∉ (𝓡∂ 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 →
      g a p = p := fun a p hp => by
    refine (𝓡∂ 2).injective ((hgv a p).trans (slideMap_eq_self _ ?_))
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le] at hp
    by_contra hn
    push Not at hn
    have := EuclideanSpace.norm_sq_eq ((𝓡∂ 2) p)
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at this
    nlinarith [abs_lt.1 hn.1, abs_lt.1 hn.2]
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint 0⟩
  obtain ⟨Φ, hΦ, hΦψ, hΦid, hΦout⟩ := exists_diffeomorph_extend hψ.1 hψ.2.1
    hψ.bijective_differential (g := g)
    (contMDiff_halfPlaneMap (γ := fun a => slideMap (c a))
      (contDiff_slideMap.comp ((hcs.comp contDiff_fst).prodMk contDiff_snd))
      fun a => mapsTo_slideMap _) hgbij
    (fun a x => by
      rw [hg, mfderiv_halfPlaneMap (hgs a) (mapsTo_slideMap _)]
      exact (hbij _ (hc2 a)).2 _) hC hgC
  refine ⟨Φ, _, hΦ, hΦid 0 ?_, hC.image hψ.1.continuous, rfl, hΦout, fun a ha => ?_⟩
  · funext p
    refine (𝓡∂ 2).injective ((hgv 0 p).trans ?_)
    simp [hc, slideMap_zero]
  · have he : c a = a := by
      show a * χ a = a
      rw [χ.one_of_mem_closedBall (by simpa [hχdef, Real.dist_eq] using ha), mul_one]
    exact ⟨(hbij a (by linarith)).1.1, fun p => by
      rw [hΦψ]
      show ψ (halfPlaneMap (slideMap (c a)) p) = _
      rw [he]⟩

/-- At a boundary point the chart coordinates of an end path have a velocity, which is the image
of the velocity of the path under an injective linear map and crosses the edge. -/
theorem exists_coord_velocity {o : ManifoldOrientation (𝓡∂ 2) F}
    {ψ : EuclideanHalfSpace 2 → F} (hψ : IsPositiveHalfPlaneChart o ψ)
    {p : EuclideanHalfSpace 2} (hp : p.1 0 = 0) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), Injective L ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), w 0 ≠ 0 → L w 0 ≠ 0) ∧
      ∀ (x : ℝ → F) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → x t = ψ p →
        MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t →
        HasDerivWithinAt (fun u => (invFun ψ (x u)).1) (L (shadowVelocity x t)) (Icc 0 1) t := by
  have : Nonempty (EuclideanHalfSpace 2) := ⟨p⟩
  have hinv : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (invFun ψ) (ψ p) :=
    (hψ.contMDiffAt_invFun p).mdifferentiableAt (by simp)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (invFun ψ) (ψ p)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ p
  have hpe : invFun ψ (ψ p) = p := leftInverse_invFun hψ.1.injective p
  have hDL : ∀ w, D (L w) = w := fun w => by
    have hid : mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ ∘ invFun ψ) (ψ p) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) id (ψ p) := by
      refine Filter.EventuallyEq.mfderiv_eq ?_
      filter_upwards [hψ.1.isOpen_range.mem_nhds (mem_range_self p)] with y hy
      exact invFun_eq hy
    rw [mfderiv_comp _ (hψ.2.1.mdifferentiableAt (by simp)) hinv, mfderiv_id, hpe] at hid
    exact DFunLike.congr_fun hid w
  refine ⟨L, fun a b h => by rw [← hDL a, ← hDL b, h], fun w hw h => hw ?_, fun x t ht hxt hx => ?_⟩
  · rw [← hDL w]
    exact mfderiv_apply_zero_of_isBoundaryPoint (hψ.2.1.mdifferentiableAt (by simp))
      ((isBoundaryPoint_halfPlane p).2 hp) (hψ.isBoundaryPoint hp) _ h
  · have h := ((hxt ▸ hinv).hasMFDerivAt.comp_hasMFDerivWithinAt t hx.hasMFDerivWithinAt)
    have h' := ((𝓡∂ 2).hasMFDerivAt (x := invFun ψ (x t))).comp_hasMFDerivWithinAt t h
    have h'' := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h'
    have h3 : HasFDerivWithinAt (fun u => (invFun ψ (x u)).1)
        (L.comp (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)))
        (Icc 0 1) t := by
      rw [hxt] at h''
      exact h''
    exact h3.hasDerivWithinAt

/-- **The translations at one point.**  A layered map that fixes everything outside a compact part
of a given neighbourhood of a boundary point takes the shadow of a tangle with separable ends to
one without coincidences in that part. -/
theorem exists_slopeShift [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (T : Canon.Skein.Tangle F) (h : HasSeparableEnds T) {x : F}
    (hx : (𝓡∂ 2).IsBoundaryPoint x) {W : Set F} (hW : W ∈ 𝓝 x) :
    ∃ (Φ : ℝ → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (ρ : ℝ → ℝ) (C : Set F),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, Φ 0 z = z) ∧ IsClosed C ∧ C ⊆ W ∧ x ∈ C ∧
      (∀ a, ∀ z ∉ C, Φ a z = z) ∧ (∀ p : T.Param, IsLayerPoint Φ ρ (T.pointAt p).proj) ∧
      ∀ p q : T.Param, (T.pointAt p).proj.1 ∈ C → (T.pointAt q).proj.1 ∈ C →
        (layerMap Φ ρ (T.pointAt p).proj).1 = (layerMap Φ ρ (T.pointAt q).proj).1 →
          (T.pointAt p).proj = (T.pointAt q).proj := by
  classical
  obtain ⟨ψ₁, hψ₁, hψ₁x, hψ₁W⟩ := exists_isPositiveHalfPlaneChart (o := o) hx hW
  have : Nonempty (EuclideanHalfSpace 2) := ⟨halfPlanePoint 0⟩
  set P₀ : EuclideanHalfSpace 2 := halfPlanePoint 0
  have hP₀ : P₀.1 = 0 := by
    rw [val_halfPlanePoint (by simp)]
    ext i
    fin_cases i <;> simp
  obtain ⟨L, hL, hL0, hLd⟩ := exists_coord_velocity hψ₁ (p := P₀) (by rw [hP₀]; rfl)
  -- the ends over the point, with their slopes
  let E := {e : T.End // (T.endPoint e).proj.1 = x}
  let γ : E → ℝ → EuclideanSpace ℝ (Fin 2) := fun e u => (invFun ψ₁ (T.arc e.1.1 u).proj.1).1
  let v : E → EuclideanSpace ℝ (Fin 2) := fun e =>
    L (shadowVelocity (fun u => (T.arc e.1.1 u).proj.1) (endTime e.1.2))
  let σ : E → ℝ := fun e => v e 1 / v e 0
  have hsm : ∀ (i : Fin T.numArcs), ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun u => (T.arc i u).proj.1)
      (Icc 0 1) := fun i => T.contMDiffOn_arcShadow i
  have hγd : ∀ e : E, HasDerivWithinAt (γ e) (v e) (Icc 0 1) (endTime e.1.2) := fun e =>
    hLd _ _ (endTime_mem _) (e.2.trans hψ₁x.symm)
      ((hsm e.1.1 _ (endTime_mem _)).mdifferentiableWithinAt (by simp))
  have hγ0 : ∀ e : E, γ e (endTime e.1.2) = 0 := fun e => by
    show (invFun ψ₁ (T.endPoint e.1).proj.1).1 = 0
    rw [e.2, ← hψ₁x, leftInverse_invFun hψ₁.1.injective, hP₀]
  have hv0 : ∀ e : E, v e 0 ≠ 0 := fun e => hL0 _ fun h0 => by
    have hd : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun u => (T.arc e.1.1 u).proj.2) (Icc 0 1) :=
      ((contMDiff_snd (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ))).comp
        (Bundle.contMDiff_proj _)).comp_contMDiffOn (T.isTangleBand.smooth e.1.1)
    refine T.isTangleBand.transverse e.1.1 e.1.2 ?_
    rw [show (fun u => (T.arc e.1.1 u).proj) =
      fun u => ((T.arc e.1.1 u).proj.1, (T.arc e.1.1 u).proj.2) from rfl,
      arcVelocity_prodMk_fst (endTime_mem _)
        ((hsm e.1.1 _ (endTime_mem _)).mdifferentiableWithinAt (by simp))
        ((hd _ (endTime_mem _)).mdifferentiableWithinAt (by simp))]
    exact h0
  have hσ : Injective σ := fun e e' he => by
    by_contra hne
    have hi := h.independent e.1 e'.1 (fun e'' => hne (Subtype.ext e'')) (e.2.trans e'.2.symm)
    have hpair : v e = (v e 0 / v e' 0) • v e' := by
      ext i
      fin_cases i
      · simp [div_mul_cancel₀ _ (hv0 e')]
      · have he' : v e 1 / v e 0 = v e' 1 / v e' 0 := he
        rw [div_eq_div_iff (hv0 e) (hv0 e')] at he'
        simp only [PiLp.smul_apply, smul_eq_mul]
        show v e 1 = v e 0 / v e' 0 * v e' 1
        rw [div_mul_eq_mul_div, eq_div_iff (hv0 e')]
        linarith
    obtain ⟨h1, -⟩ := LinearIndependent.pair_iff.1 hi 1 (-(v e 0 / v e' 0)) (hL (by
      rw [map_add, map_smul, map_smul, map_zero, one_smul, neg_smul]
      exact add_neg_eq_zero.2 hpair))
    exact one_ne_zero h1
  obtain ⟨η, hη, hηle⟩ : ∃ η > 0, ∀ e e' : E, e ≠ e' → 3 * η ≤ |σ e - σ e'| := by
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e e' : E, e ≠ e' → 3 * η ≤ |σ e - σ e'| :=
      eventually_all.2 fun e => eventually_all.2 fun e' => by
        by_cases hne : e = e'
        · exact .of_forall fun _ h => absurd hne h
        · have h0 := abs_pos.2 (sub_ne_zero.2 (hσ.ne hne))
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < |σ e - σ e'| / 3 by linarith)] with η hη _
          linarith [hη.2]
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
    obtain ⟨η, h1, h2⟩ := (h1.and hev).exists
    exact ⟨η, h1, h2⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ e : E, |σ e| ≤ M :=
    ⟨∑ e, |σ e|, fun e => Finset.single_le_sum (fun i _ => abs_nonneg (σ i)) (Finset.mem_univ e)⟩
  -- the translation at each height
  have hht : ∀ e e' : E, (T.endPoint e.1).height = (T.endPoint e'.1).height → e = e' :=
    fun e e' he => by
    by_contra hne
    refine T.isTangleBand.heights_ne e.1 e'.1 (fun e'' => hne (Subtype.ext e'')) ?_ he
    show SameBoundaryEdge (T.endPoint e.1).proj.1 (T.endPoint e'.1).proj.1
    rw [e.2, e'.2]
    exact mem_connectedComponentIn hx
  let hgt : E → ℝ := fun e => (T.endPoint e.1).height
  obtain ⟨r, hr, hrv⟩ := Skein.MarkedBridge.exists_contDiff_eventuallyEq_const (finite_range hgt)
    (Function.extend hgt σ 0)
  have hre : ∀ e, ∀ᶠ u in 𝓝 (hgt e), r u = σ e := fun e => by
    have := hrv _ (mem_range_self e)
    rwa [Injective.extend_apply (fun a b => hht a b)] at this
  -- a zone of times about each end
  have hU : ∀ e : E, ∃ U ∈ 𝓝 (endTime e.1.2),
      InjOn (fun u => (T.arc e.1.1 u).proj.1) (U ∩ Icc 0 1) ∧
      ∀ u ∈ U ∩ Icc 0 1, |γ e u 1 - σ e * γ e u 0| ≤ η * γ e u 0 ∧
        ∀ᶠ w in 𝓝 (T.arc e.1.1 u).height, r w = σ e := fun e => by
    obtain ⟨U₁, hU₁, hinj, -⟩ := T.eventually_injOn_end e.1.1 e.1.2
    have hhc : ContinuousWithinAt (fun u => (T.arc e.1.1 u).height) (Icc 0 1) (endTime e.1.2) :=
      (Canon.Skein.contMDiff_height.continuous.comp_continuousOn
        (T.isTangleBand.smooth e.1.1).continuousOn) _ (endTime_mem _)
    have h1 := eventually_abs_sub_slope_le (hγd e) (hγ0 e) (hv0 e) hη
    have h2 : ∀ᶠ u in 𝓝[Icc 0 1] endTime e.1.2, ∀ᶠ w in 𝓝 (T.arc e.1.1 u).height, r w = σ e :=
      hhc.eventually (hre e).eventually_nhds
    obtain ⟨U₂, hU₂, hU₂'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h1.and h2)
    refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, hinj.mono (inter_subset_inter_left _ inter_subset_left),
      fun u hu => ?_⟩
    obtain ⟨ha, hb⟩ := hU₂' ⟨hu.1.2, hu.2⟩
    refine ⟨?_, hb⟩
    rwa [abs_of_nonneg (show 0 ≤ γ e u 0 from (invFun ψ₁ (T.arc e.1.1 u).proj.1).2)] at ha
  choose U hU hinj hzone using hU
  -- a neighbourhood of the point that only these zones meet
  obtain ⟨V, hV, hVzone⟩ : ∃ V ∈ 𝓝 x, ∀ p : T.Param, (T.pointAt p).proj.1 ∈ V →
      ∃ (e : E) (u : Icc (0 : ℝ) 1), p = .inr (e.1.1, u) ∧ (u : ℝ) ∈ U e := by
    let R : Set F := (⋃ i, (fun u => (T.loop i u).proj.1) '' Icc 0 1) ∪
      ⋃ i, (fun u => (T.arc i u).proj.1) ''
        (Icc 0 1 \ ⋃ e : E, if e.1.1 = i then interior (U e) else ∅)
    have hcl : IsClosed R := by
      refine (IsCompact.union (isCompact_iUnion fun i => isCompact_Icc.image ?_)
        (isCompact_iUnion fun i => IsCompact.image_of_continuousOn (isCompact_Icc.diff ?_)
          ((hsm i).continuousOn.mono sdiff_subset))).isClosed
      · exact continuous_fst.comp ((Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
          (TangentSpace thickeningModel : F × ℝ → Type _)).continuous.comp
            (T.isTangleBand.loops.smooth i).continuous)
      · refine isOpen_iUnion fun e => ?_
        split_ifs
        exacts [isOpen_interior, isOpen_empty]
    have hxR : x ∉ R := by
      rintro (hR | hR)
      · obtain ⟨i, u, -, hu⟩ := mem_iUnion.1 hR
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (T.isTangleBand.loop_interior i u) (by
            show (𝓡∂ 2).IsBoundaryPoint (T.loop i u).proj.1
            exact (show (T.loop i u).proj.1 = x from hu).symm ▸ hx)
      · obtain ⟨i, u, ⟨hu, hu'⟩, hxu⟩ := mem_iUnion.1 hR
        obtain ⟨b, rfl⟩ := (Canon.Skein.Tangle.exists_endTime_eq hu).resolve_left fun hi =>
          ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (T.isTangleBand.arc_interior i u hi) (by
              show (𝓡∂ 2).IsBoundaryPoint (T.arc i u).proj.1
              exact (show (T.arc i u).proj.1 = x from hxu).symm ▸ hx)
        refine hu' (mem_iUnion.2 ⟨⟨(i, b), hxu⟩, ?_⟩)
        rw [if_pos rfl]
        exact mem_interior_iff_mem_nhds.2 (hU ⟨(i, b), hxu⟩)
    refine ⟨Rᶜ, hcl.isOpen_compl.mem_nhds hxR, fun p hp => ?_⟩
    rcases p with ⟨i, u⟩ | ⟨i, u⟩
    · refine absurd (.inl (mem_iUnion.2 ⟨i, Int.fract u,
        ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_⟩)) hp
      have hh := (T.isTangleBand.loops.periodic i).sub_int_mul_eq (x := u) ⌊u⌋
      rw [mul_one] at hh
      show (T.loop i (u - ⌊u⌋)).proj.1 = _
      rw [hh]
      rfl
    · by_contra hc
      refine hp (.inr (mem_iUnion.2 ⟨i, u, ⟨u.2, fun hm => ?_⟩, rfl⟩))
      obtain ⟨e, he⟩ := mem_iUnion.1 hm
      split_ifs at he with hi
      · subst hi
        exact hc ⟨e, u, rfl, interior_subset he⟩
      · exact he
  -- the chart, scaled
  obtain ⟨ρ₀, hρ₀, hρ₀V⟩ : ∃ ρ₀ > 0, ∀ p : EuclideanHalfSpace 2, ‖p.1‖ < ρ₀ → ψ₁ p ∈ V ∩ W := by
    have hn : ψ₁ ⁻¹' (V ∩ W) ∈ 𝓝 P₀ := hψ₁.1.continuous.continuousAt.preimage_mem_nhds
      (by rw [hψ₁x]; exact inter_mem hV hW)
    rw [(𝓡∂ 2).isClosedEmbedding.isInducing.nhds_eq_comap] at hn
    obtain ⟨O, hO, hOs⟩ := Filter.mem_comap.1 hn
    obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 hO
    refine ⟨ρ₀, hρ₀, fun p hp => hOs (hball ?_)⟩
    show dist p.1 P₀.1 < ρ₀
    rwa [hP₀, dist_zero_right]
  set K : ℝ := 4 * (|M| + η) + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  set s : ℝ := ρ₀ / 10
  have hs : 0 < s := by positivity
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z => !₂[s / K * z 0, s * z 1] with hf
  have hfl : ∃ f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), ∀ z, f' z = f z := by
    refine ⟨(s / K) • (EuclideanSpace.proj (0 : Fin 2)).smulRight
          (EuclideanSpace.single 0 (1 : ℝ)) +
      s • (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ)),
      fun z => ?_⟩
    ext i
    fin_cases i <;> simp [hf]
  obtain ⟨f', hf'⟩ := hfl
  have hsK : 0 < s / K := by positivity
  have hchart : IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2)
      fun p => planeCoords (f p.1 0) (f p.1 1) := by
    have hfe : f = f' := funext fun z => (hf' z).symm
    refine isPositiveHalfPlaneChart_planeCoords (hfe ▸ f'.contDiff) (fun z w e => ?_)
      (fun z => by simp [hf, mul_nonneg_iff_of_pos_left hsK]) fun z => ?_
    · have e0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) e
      have e1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) e
      simp only [hf] at e0 e1
      ext i
      fin_cases i
      · simpa [hsK.ne'] using e0
      · simpa [hs.ne'] using e1
    · rw [hfe, f'.fderiv, hf', hf']
      simp [SmoothDisc.cross, hf]
      positivity
  set ψ : EuclideanHalfSpace 2 → F := ψ₁ ∘ fun p => planeCoords (f p.1 0) (f p.1 1)
  have hψ : IsPositiveHalfPlaneChart o ψ := hψ₁.comp hchart
  have hfval : ∀ p : EuclideanHalfSpace 2, (planeCoords (f p.1 0) (f p.1 1)).1 = f p.1 := fun p =>
    val_planeCoords (by simpa [hf] using mul_nonneg hsK.le p.2)
  obtain ⟨δ, hδ, hslide⟩ := exists_chartSlide (F := F)
  obtain ⟨Φ, C, hΦ, hΦ0, hCc, hCeq, hΦout, hΦψ⟩ := hslide hψ
  set c : ℝ := 1 / K
  have hc : 0 < c := by positivity
  set ε : ℝ := δ / (|M| + 1)
  have hε : 0 < ε := by positivity
  have hsmall : ∀ e, |ε * (c * σ e)| ≤ δ := fun e => by
    rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hc]
    calc ε * (c * |σ e|) ≤ ε * (1 * (|M| + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hε.le
          refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
          · rw [div_le_one (by positivity)]; exact hK
          · linarith [hM e, le_abs_self M]
      _ = δ := by rw [one_mul, div_mul_cancel₀ _ (by positivity)]
  let ρ : ℝ → ℝ := fun u => ε * (c * r u)
  have hCV : C ⊆ V ∩ W := by
    rw [hCeq]
    rintro _ ⟨p, hp, rfl⟩
    refine hρ₀V _ ?_
    rw [hfval]
    have hp4 : ‖p.1‖ ≤ 4 := by simpa using hp
    have hb : ∀ i, |p.1 i| ≤ 4 := fun i => (PiLp.norm_apply_le (x := p.1) i).trans hp4
    have hsq : ‖f p.1‖ ^ 2 ≤ (8 * s) ^ 2 := by
      have := EuclideanSpace.norm_sq_eq (f p.1)
      rw [this, Fin.sum_univ_two]
      have hsk1 : s / K ≤ s := div_le_self hs.le hK
      have h0 : ‖f p.1 0‖ ≤ 4 * s := by
        rw [Real.norm_eq_abs, show f p.1 0 = s / K * p.1 0 by simp [hf], abs_mul, abs_of_pos hsK]
        nlinarith [hb 0, abs_nonneg (p.1 0)]
      have h1 : ‖f p.1 1‖ ≤ 4 * s := by
        rw [Real.norm_eq_abs, show f p.1 1 = s * p.1 1 by simp [hf], abs_mul, abs_of_pos hs]
        nlinarith [hb 1, abs_nonneg (p.1 1)]
      nlinarith [norm_nonneg (f p.1 0), norm_nonneg (f p.1 1)]
    have : ‖f p.1‖ ≤ 8 * s := (abs_le_of_sq_le_sq' hsq (by positivity)).2
    linarith [show 10 * s = ρ₀ by simp [s]; ring]
  have hxC : x ∈ C := by
    rw [hCeq]
    refine ⟨P₀, by simp [hP₀], ?_⟩
    show ψ₁ _ = x
    rw [← hψ₁x]
    refine congrArg ψ₁ (Subtype.ext ((hfval P₀).trans ?_))
    rw [hP₀]
    ext i
    fin_cases i <;> simp [hf]
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.mul (contDiff_const.mul hr)
  -- in the zone of an end, in the coordinates of the scaled chart
  have hloc : ∀ p : T.Param, (T.pointAt p).proj.1 ∈ C → ∃ (e : E)
      (u : Icc (0 : ℝ) 1) (z : EuclideanHalfSpace 2),
      p = .inr (e.1.1, u) ∧ (u : ℝ) ∈ U e ∧ ψ z = (T.pointAt p).proj.1 ∧
      γ e u = f z.1 ∧ (layerMap Φ ρ (T.pointAt p).proj).1 =
        ψ (halfPlaneMap (slideMap (ε * (c * σ e))) z) := fun p hp => by
    obtain ⟨e, u, rfl, hu⟩ := hVzone p (hCV hp).1
    rw [hCeq] at hp
    obtain ⟨z, -, hz⟩ := hp
    refine ⟨e, u, z, rfl, hu, hz, ?_, ?_⟩
    · show (invFun ψ₁ (T.arc e.1.1 u).proj.1).1 = f z.1
      rw [show (T.arc e.1.1 u).proj.1 = ψ z from hz.symm,
        show ψ z = ψ₁ (planeCoords (f z.1 0) (f z.1 1)) from rfl,
        leftInverse_invFun hψ₁.1.injective, hfval]
    · show Φ (ε * (c * r (T.arc e.1.1 u).height)) (T.arc e.1.1 u).proj.1 = _
      rw [((hzone e u ⟨hu, u.2⟩).2).self_of_nhds,
        show (T.arc e.1.1 u).proj.1 = ψ z from hz.symm]
      exact (hΦψ _ (hsmall e)).2 z
  refine ⟨Φ, ρ, C, hΦ, hρ, hΦ0, hCc.isClosed, fun z hz => (hCV hz).2, hxC, hΦout, fun p => ?_,
    fun p q hp hq hpq => ?_⟩
  · by_cases hp : (T.pointAt p).proj.1 ∈ C
    · obtain ⟨e, u, rfl, hu⟩ := hVzone p (hCV hp).1
      have he := (hzone e u ⟨hu, u.2⟩).2
      refine .inl ?_
      filter_upwards [he] with w hw
      show ε * (c * r w) = ε * (c * r (T.arc e.1.1 u).height)
      rw [hw, he.self_of_nhds]
    · exact .inr (Filter.eventually_of_mem (hCc.isClosed.isOpen_compl.mem_nhds hp)
        fun z hz a => hΦout a z hz)
  · obtain ⟨e, u, z, rfl, hu, hz, hγz, hl⟩ := hloc p hp
    obtain ⟨e', u', z', rfl, hu', hz', hγz', hl'⟩ := hloc q hq
    rw [hl, hl'] at hpq
    have heq : slideMap (ε * (c * σ e)) z.1 = slideMap (ε * (c * σ e')) z'.1 := by
      have := congrArg (fun y : EuclideanHalfSpace 2 => (𝓡∂ 2) y) (hψ.1.injective hpq)
      simpa [coe_halfPlaneMap (mapsTo_slideMap _)] using this
    by_cases hee : e = e'
    · subst hee
      have hzz : z = z' := Subtype.ext ((hΦψ _ (hsmall e)).1 heq)
      obtain rfl : u = u' := Subtype.ext (hinj e ⟨hu, u.2⟩ ⟨hu', u'.2⟩
        (hz.symm.trans ((congrArg ψ hzz).trans hz')))
      rfl
    · exfalso
      have hco : ∀ (e : E) (u : ℝ) (z : EuclideanHalfSpace 2), u ∈ U e ∩ Icc 0 1 →
          γ e u = f z.1 →
          |z.1 1 - c * σ e * z.1 0| ≤ c * η * z.1 0 ∧ 4 * |z.1 1| ≤ z.1 0 := fun e u z hu hg => by
        have h1 := (hzone e u hu).1
        rw [hg] at h1
        simp only [hf] at h1
        have hKpos : (0 : ℝ) < K := by linarith
        have h2 : |z.1 1 - c * σ e * z.1 0| ≤ c * η * z.1 0 := by
          have e1 : s * (z.1 1 - c * σ e * z.1 0) = s * z.1 1 - σ e * (s / K * z.1 0) := by
            simp only [c]; field_simp
          have h1' : |s * z.1 1 - σ e * (s / K * z.1 0)| ≤ η * (s / K * z.1 0) := by
            simpa using h1
          rw [← e1, abs_mul, abs_of_pos hs,
            show η * (s / K * z.1 0) = s * (c * η * z.1 0) by simp only [c]; field_simp] at h1'
          exact le_of_mul_le_mul_left h1' hs
        refine ⟨h2, ?_⟩
        have hz0 : 0 ≤ z.1 0 := z.2
        have h3 : |z.1 1| ≤ c * (|σ e| + η) * z.1 0 := by
          have h4 : |c * σ e * z.1 0| = c * |σ e| * z.1 0 := by
            rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hz0]
          have h5 := abs_sub_abs_le_abs_sub (z.1 1) (c * σ e * z.1 0)
          rw [h4] at h5
          nlinarith
        have h6 : c * (|σ e| + η) * 4 ≤ 1 := by
          rw [show c * (|σ e| + η) * 4 = (4 * (|σ e| + η)) / K by simp only [c]; ring,
            div_le_one hKpos]
          simp only [K]
          linarith [hM e, le_abs_self M]
        nlinarith [mul_le_mul_of_nonneg_right h6 hz0]
      obtain ⟨ha, hb⟩ := hco e u z ⟨hu, u.2⟩ hγz
      obtain ⟨ha', hb'⟩ := hco e' u' z' ⟨hu', u'.2⟩ hγz'
      have hgap := hηle e e' hee
      rcases le_total (σ e') (σ e) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hgap
        exact slideMap_ne_of_slope (σ := c * σ e) (τ := c * σ e') (η := c * η) (c := 1)
          (by positivity) hε (by nlinarith) z.2 ha ha' hb hb' one_pos (by simpa using heq)
      · rw [abs_of_nonpos (sub_nonpos.2 hle)] at hgap
        exact slideMap_ne_of_slope (σ := c * σ e') (τ := c * σ e) (η := c * η) (c := 1)
          (by positivity) hε (by nlinarith) z'.2 ha' ha hb' hb one_pos (by simpa using heq.symm)

/-- The points of the boundary over which two ends of a tangle lie. -/
def sharedEnds (T : Canon.Skein.Tangle F) : Set F :=
  {x | ∃ e e' : T.End, e ≠ e' ∧ (T.endPoint e).proj.1 = x ∧ (T.endPoint e').proj.1 = x}

/-- Finitely many points are shared. -/
theorem finite_sharedEnds (T : Canon.Skein.Tangle F) :
    (sharedEnds T).Finite :=
  (finite_range fun e : T.End => (T.endPoint e).proj.1).subset
    fun _ ⟨e, _, _, he, _⟩ => ⟨e, he⟩

/-- A layered map which fixes the points outside a closed set and separates the points inside
keeps separable ends, and what it leaves shared was shared outside. -/
theorem hasSeparableEnds_layerTangle {T : Canon.Skein.Tangle F} (h : HasSeparableEnds T)
    {Φ : ℝ → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F} {ρ : ℝ → ℝ} {C : Set F}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × F => Φ p.1 p.2)
    (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ z, Φ 0 z = z) (hC : IsClosed C)
    (hout : ∀ a, ∀ z ∉ C, Φ a z = z) (hlp : ∀ p : T.Param, IsLayerPoint Φ ρ (T.pointAt p).proj)
    (hsep : ∀ p q : T.Param, (T.pointAt p).proj.1 ∈ C → (T.pointAt q).proj.1 ∈ C →
      (layerMap Φ ρ (T.pointAt p).proj).1 = (layerMap Φ ρ (T.pointAt q).proj).1 →
        (T.pointAt p).proj = (T.pointAt q).proj) :
    HasSeparableEnds (layerTangle hΦ hρ h0 T fun e => hlp (T.endParam e)) ∧
      sharedEnds (layerTangle hΦ hρ h0 T fun e => hlp (T.endParam e)) ⊆ sharedEnds T \ C := by
  set T' := layerTangle hΦ hρ h0 T fun e => hlp (T.endParam e)
  have hproj : ∀ p : T.Param, (T'.pointAt p).proj = layerMap Φ ρ (T.pointAt p).proj := by
    rintro (⟨i, u⟩ | ⟨i, u⟩) <;> rfl
  have hfix : ∀ z : F × ℝ, z.1 ∉ C → layerMap Φ ρ z = z := fun z hz =>
    Prod.ext (hout _ _ hz) rfl
  -- equal new points are equal old points, or old points outside the set
  have hkey : ∀ p q : T.Param, (T'.pointAt p).proj.1 = (T'.pointAt q).proj.1 →
      (T.pointAt p).proj = (T.pointAt q).proj ∨ ((T.pointAt p).proj.1 ∉ C ∧
        (T.pointAt q).proj.1 ∉ C ∧ (T.pointAt p).proj.1 = (T.pointAt q).proj.1) := fun p q e => by
    rw [hproj, hproj] at e
    by_cases hp : (T.pointAt p).proj.1 ∈ C <;> by_cases hq : (T.pointAt q).proj.1 ∈ C
    · exact .inl (hsep p q hp hq e)
    · rw [hfix _ hq] at e
      exact absurd (e ▸ mem_of_fix_outside (hout _) hp) hq
    · rw [hfix _ hp] at e
      exact absurd (e ▸ mem_of_fix_outside (hout _) hq) hp
    · rw [hfix _ hp, hfix _ hq] at e
      exact .inr ⟨hp, hq, e⟩
  have hends : ∀ e e' : T.End, e ≠ e' → (T'.endPoint e).proj.1 = (T'.endPoint e').proj.1 →
      (T.endPoint e).proj.1 ∉ C ∧ (T.endPoint e').proj.1 ∉ C ∧
        (T.endPoint e).proj.1 = (T.endPoint e').proj.1 := fun e e' hne he => by
    rcases hkey (T.endParam e) (T.endParam e') he with h' | h'
    · refine absurd (congrArg Prod.snd h' :) (T.isTangleBand.heights_ne e e' hne ?_)
      show SameBoundaryEdge (T.endPoint e).proj.1 (T.endPoint e').proj.1
      rw [show (T.endPoint e').proj.1 = (T.endPoint e).proj.1 from (congrArg Prod.fst h').symm]
      exact mem_connectedComponentIn (T.isTangleBand.end_boundary e.1 e.2)
    · exact h'
  refine ⟨⟨⟨fun i t => ?_, fun i t ht => ?_⟩, fun p q e => ?_, fun e e' hne he => ?_⟩,
    fun x ⟨e, e', hne, hx, hx'⟩ => ?_⟩
  · obtain ⟨c, hc, e⟩ := h.vertical.loop i t
    refine ⟨c, hc, Eq.trans ?_ (vector_map_of_vertical (Φ (ρ (T.loop i t).proj.2)) e)⟩
    exact DFunLike.congr_fun (hlp (.inl (i, t))).eventuallyEq.mfderiv_eq (T.loop i t).vector
  · obtain ⟨c, hc, e⟩ := h.vertical.arc i t ht
    refine ⟨c, hc, Eq.trans ?_ (vector_map_of_vertical (Φ (ρ (T.arc i t).proj.2)) e)⟩
    exact DFunLike.congr_fun (hlp (.inr (i, ⟨t, ht⟩))).eventuallyEq.mfderiv_eq (T.arc i t).vector
  · rcases hkey p q e with h' | ⟨hp, hq, h'⟩
    · exact .inl ((hproj p).trans ((congrArg _ h').trans (hproj q).symm))
    · rcases h.eq_or_ends p q h' with h'' | h''
      · exact .inl ((hproj p).trans ((congrArg _ h'').trans (hproj q).symm))
      · exact .inr h''
  · obtain ⟨hC1, hC2, he'⟩ := hends e e' hne he
    have hv : ∀ d : T.End, (T.endPoint d).proj.1 ∉ C →
        shadowVelocity (fun u => (T'.arc d.1 u).proj.1) (endTime d.2) =
          shadowVelocity (fun u => (T.arc d.1 u).proj.1) (endTime d.2) := fun d hd => by
      have hev : (fun u => (T'.arc d.1 u).proj.1) =ᶠ[𝓝[Icc 0 1] endTime d.2]
          fun u => (T.arc d.1 u).proj.1 := by
        filter_upwards [((T.contMDiffOn_arcShadow d.1).continuousOn _
          (endTime_mem _)).preimage_mem_nhdsWithin
          (hC.isOpen_compl.mem_nhds hd)] with u hu
        exact congrArg Prod.fst (hfix (T.arc d.1 u).proj hu)
      exact DFunLike.congr_fun (hev.mfderivWithin_eq (congrArg Prod.fst (hfix _ hd))) (1 : ℝ)
    rw [hv e hC1, hv e' hC2]
    exact h.independent e e' hne he'
  · obtain ⟨hC1, -, he'⟩ := hends e e' hne (hx.trans hx'.symm)
    have hxe : (T.endPoint e).proj.1 = x := (congrArg Prod.fst (hfix _ hC1)).symm.trans hx
    exact ⟨⟨e, e', hne, hxe, he'.symm.trans hxe⟩, hxe ▸ hC1⟩

/-- **Ends separated.**  A tangle with separable ends is isotopic, whatever its states, to one
whose shadow is an embedded diagram; only the part over a closed subset of a given neighbourhood
of the shared points changes, it stays over that subset, and ends stay on their boundary edges. -/
theorem exists_separatedEnds [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (T : Canon.Skein.Tangle F) (h : HasSeparableEnds T) {W : Set F}
    (hW : ∀ x ∈ sharedEnds T, W ∈ 𝓝 x) :
    ∃ (loop : Fin T.numLoops → ℝ → FramedPoint F) (arc : Fin T.numArcs → ℝ → FramedPoint F)
      (hT : IsTangleBand loop arc) (C : Set F), IsClosed C ∧ C ⊆ W ∧
      (⟨T.numLoops, T.numArcs, loop, arc, hT⟩ : Canon.Skein.Tangle F).IsEmbeddedDiagram ∧
      (∀ state, StatedTangle.IsIsotopic ⟨T, state⟩
        ⟨⟨T.numLoops, T.numArcs, loop, arc, hT⟩, state⟩) ∧
      (∀ p : T.Param, ((T.pointAt p).proj.1 ∉ C →
          (Sum.elim (fun q => loop q.1 q.2) (fun q => arc q.1 q.2) p : FramedPoint F).proj =
            (T.pointAt p).proj) ∧
        ((T.pointAt p).proj.1 ∈ C →
          (Sum.elim (fun q => loop q.1 q.2) (fun q => arc q.1 q.2) p : FramedPoint F).proj.1 ∈
            C)) ∧
      ∀ e : T.End, SameBoundaryEdge (T.endPoint e).proj.1 (arc e.1 (endTime e.2)).proj.1 := by
  induction hn : (sharedEnds T).ncard using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  rcases (sharedEnds T).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · refine ⟨T.loop, T.arc, T.isTangleBand, ∅, isClosed_empty, empty_subset _,
      h.isEmbeddedDiagram fun e e' hee => by_contra fun hne => ?_,
      fun state => .refl _, fun p => ⟨fun _ => ?_, fun hp => hp.elim⟩,
      fun e => mem_connectedComponentIn (T.isTangleBand.end_boundary e.1 e.2)⟩
    · exact he.subset (⟨e, e', hne, hee, rfl⟩ : (T.endPoint e').proj.1 ∈ sharedEnds T)
    · rcases p with ⟨i, u⟩ | ⟨i, u⟩ <;> rfl
  obtain ⟨e₀, -, -, he₀, -⟩ := id hx
  have hxb : (𝓡∂ 2).IsBoundaryPoint x := he₀ ▸ T.isTangleBand.end_boundary e₀.1 e₀.2
  obtain ⟨Φ, ρ, C₁, hΦ, hρ, h0, hC₁, hC₁W, hxC, hout, hlp, hsep⟩ :=
    exists_slopeShift o T h hxb (hW x hx)
  obtain ⟨h', hsub⟩ := hasSeparableEnds_layerTangle h hΦ hρ h0 hC₁ hout hlp hsep
  set T₁ := layerTangle hΦ hρ h0 T fun e => hlp (T.endParam e)
  have hlt : (sharedEnds T₁).ncard < n := hn ▸
    ncard_lt_ncard ⟨fun y hy => (hsub hy).1, fun hs => (hsub (hs hx)).2 hxC⟩ (finite_sharedEnds T)
  obtain ⟨loop, arc, hT, C₂, hC₂, hC₂W, hd, hiso, hmove, hedge⟩ :=
    ih _ hlt T₁ h' (fun y hy => hW y (hsub hy).1) rfl
  refine ⟨loop, arc, hT, C₁ ∪ C₂, hC₁.union hC₂, union_subset hC₁W hC₂W, hd, fun state =>
    (isIsotopic_layerTangle hΦ hρ h0 T (fun e => hlp (T.endParam e)) state).trans _ _ _
      (hiso state), fun p => ?_, fun e => ?_⟩
  · have hproj : (T₁.pointAt p).proj = layerMap Φ ρ (T.pointAt p).proj := by
      rcases p with ⟨i, u⟩ | ⟨i, u⟩ <;> rfl
    obtain ⟨hm, hm'⟩ := hmove p
    rw [hproj] at hm hm'
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rw [mem_union, not_or] at hp
      have e1 : layerMap Φ ρ (T.pointAt p).proj = (T.pointAt p).proj :=
        Prod.ext (hout _ _ hp.1) rfl
      rw [e1] at hm
      exact hm hp.2
    · by_cases h2 : (layerMap Φ ρ (T.pointAt p).proj).1 ∈ C₂
      · exact .inr (hm' h2)
      · refine Eq.mpr (congrArg (fun z : F × ℝ => z.1 ∈ C₁ ∪ C₂) (hm h2)) ?_
        by_cases h1 : (T.pointAt p).proj.1 ∈ C₁
        · exact .inl (mem_of_fix_outside (hout _) h1)
        · exfalso
          have e1 : (layerMap Φ ρ (T.pointAt p).proj).1 = (T.pointAt p).proj.1 := hout _ _ h1
          exact hp.elim h1 fun h2' => h2 (e1.symm ▸ h2')
  · exact (sameBoundaryEdge_layerMap (fun z => hΦ.continuous.comp
      (continuous_id.prodMk continuous_const)) h0 (T.isTangleBand.end_boundary e.1 e.2)).trans
      (hedge e)

end Export

end
