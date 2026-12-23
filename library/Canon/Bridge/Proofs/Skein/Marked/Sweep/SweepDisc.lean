/-
The thickened disc across which an arc is swept.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.NullKnot
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Wall
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Profile
import Canon.Bridge.Proofs.Manifold.KnotTube
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.Marked.Models
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model

/-!
# The sweep disc

A null knot of an arc bounds a smooth thickened disc off the other components which continues,
below the two marks, along the segments down to the wall.

## Main results

* `Skein.MarkedBridge.exists_sweepDisc`
-/

noncomputable section

open Set Filter Function Metric Canon Canon.Skein Canon.Smoothing
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}
  {α : Canon.Skein.StatedTangle S.punctured} {i : Fin α.numArcs} {δ : ℝ} {x : α.End → ℝ × ℝ}
  {a b : ℝ} {P : ℝ → ℝ × ℝ} {ρ : ℝ → ℝ} {g : ℝ → S.carrier × ℝ} {G : ℂ → S.carrier × ℝ}

/-- Near a descending or ascending mark the strip over the wall curve is immersed. -/
theorem exists_markStrip (hs : IsStraightened π α δ x) (hk : IsNullKnot π α i δ x a b P ρ g G)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ t, 0 < deriv χ t) {t₀ : ℝ}
    (h₀ : χ t₀ ∈ Ioo a b) (hP : deriv P (χ t₀) ≠ 0) :
    ∃ d > 0, (∀ t ∈ Ioo (t₀ - d) (t₀ + d), χ t ∈ Ioo a b ∧
        ∀ r ∈ Ioo (-d) d, ρ (χ t) + r ∈ Ioo 0 δ) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞
        (fun p : ℝ × ℝ => wallMap π ((ρ (χ p.1) + p.2) / δ) (P (χ p.1)))
        (Ioo (t₀ - d) (t₀ + d) ×ˢ Ioo (-d) d) ∧
      ∀ p ∈ Ioo (t₀ - d) (t₀ + d) ×ˢ Ioo (-d) d, Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel
          (fun p : ℝ × ℝ => wallMap π ((ρ (χ p.1) + p.2) / δ) (P (χ p.1))) p) := by
  have hδ := hs.pos
  have hρ₀ := hk.depth_mem (χ t₀) ⟨(hk.lt_a.trans h₀.1).le, (h₀.2.trans hk.b_lt).le⟩
  have hc : Continuous fun p : ℝ × ℝ => ρ (χ p.1) + p.2 :=
    ((hk.contDiff_depth.comp hχ).continuous.comp continuous_fst).add continuous_snd
  have hdP : Continuous fun p : ℝ × ℝ => deriv P (χ p.1) :=
    ((hk.contDiff_wall.continuous_deriv (by simp)).comp hχ.continuous).comp continuous_fst
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1
    ((inter_mem (inter_mem ((hχ.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds h₀))
      (hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
        (show ρ (χ t₀) + 0 ∈ Ioo 0 δ from ⟨by linarith [hρ₀.1], by linarith [hρ₀.2]⟩))))
      (hdP.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hP))) :
      (fun p : ℝ × ℝ => χ p.1) ⁻¹' Ioo a b ∩ (fun p => ρ (χ p.1) + p.2) ⁻¹' Ioo 0 δ ∩
        (fun p => deriv P (χ p.1)) ⁻¹' {v | v ≠ 0} ∈ 𝓝 (t₀, (0 : ℝ)))
  have hbox : ∀ t r : ℝ, t ∈ Ioo (t₀ - d) (t₀ + d) → r ∈ Ioo (-d) d →
      (χ t ∈ Ioo a b ∧ ρ (χ t) + r ∈ Ioo 0 δ) ∧ deriv P (χ t) ≠ 0 := fun t r ht hr =>
    hball (show (t, r) ∈ ball (t₀, (0 : ℝ)) d by
      rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo, zero_sub, zero_add]
      exact ⟨ht, hr⟩)
  let c : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p =>
    collarPoint ((ρ (χ p.1) + p.2) / δ) (P (χ p.1))
  have hcs : ContDiff ℝ ∞ c := by
    have hP1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => P (χ p.1) :=
      (hk.contDiff_wall.comp hχ).comp contDiff_fst
    exact (hP1.fst.prodMk ((((hk.contDiff_depth.comp hχ).comp contDiff_fst).add
      contDiff_snd).div_const δ)).prodMk hP1.snd
  have hmem : ∀ p ∈ Ioo (t₀ - d) (t₀ + d) ×ˢ Ioo (-d) d, (c p).1.2 ∈ Ioo 0 1 := fun p hp => by
    obtain ⟨⟨-, h1, h2⟩, -⟩ := hbox p.1 p.2 hp.1 hp.2
    exact ⟨div_pos h1 hδ, (div_lt_one hδ).2 h2⟩
  have hmaps : MapsTo c (Ioo (t₀ - d) (t₀ + d) ×ˢ Ioo (-d) d) collarDomain := fun p hp =>
    collarPoint_mem ⟨(hmem p hp).1.le, (hmem p hp).2.trans one_lt_two⟩ _
  refine ⟨d, hd, fun t ht => ⟨(hbox t 0 ht ⟨by linarith, hd⟩).1.1,
    fun r hr => (hbox t r ht hr).1.2⟩,
    hs.isCollarStrip.contMDiffOn_collarMap.comp hcs.contMDiff.contMDiffOn hmaps, fun p hp => ?_⟩
  have hn : collarDomain ∈ 𝓝 (c p) := mem_of_superset
    ((isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)).mem_nhds (hmem p hp))
    fun q hq => ⟨⟨trivial, hq.1.le, hq.2.trans one_lt_two⟩, trivial⟩
  have hK : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel (collarMap π) (c p) :=
    ((hs.isCollarStrip.contMDiffOn_collarMap).contMDiffAt hn).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp p hK (hcs.contMDiff.mdifferentiableAt (by simp))
  have hKi : Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel (collarMap π) (c p)) := by
    rw [← mfderivWithin_of_mem_nhds hn]
    exact (hs.isCollarStrip.bijective_collarMap (mem_of_mem_nhds hn)).1
  show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (collarMap π ∘ c) p)
  rw [hcomp]
  suffices key : Injective (fderiv ℝ c p) by
    refine hKi.comp ?_
    rw [mfderiv_eq_fderiv]
    exact key
  -- the curve of the wall moves, and the second parameter moves only in depth
  have hχd : HasDerivAt χ (deriv χ p.1) p.1 :=
    (hχ.differentiable (by simp) _).hasDerivAt
  have hP' : HasDerivAt P (deriv P (χ p.1)) (χ p.1) :=
    (hk.contDiff_wall.differentiable (by simp) _).hasDerivAt
  have hρ' : HasDerivAt ρ (deriv ρ (χ p.1)) (χ p.1) :=
    (hk.contDiff_depth.differentiable (by simp) _).hasDerivAt
  have hQ := (hP'.scomp p.1 hχd).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))
  have hR := (((hρ'.comp p.1 hχd).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))).add
    (hasFDerivAt_snd (𝕜 := ℝ))).mul_const δ⁻¹
  have hc' := (hQ.fst.prodMk hR).prodMk hQ.snd
  have hc'' : HasFDerivAt c _ p := hc'.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [c, collarPoint, div_eq_mul_inv])
  rw [hc''.fderiv]
  intro v w hvw
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp, comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
    smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Prod.mk.injEq, Prod.smul_fst, Prod.smul_snd] at hvw
  obtain ⟨⟨h1, h2⟩, h3⟩ := hvw
  have hne : deriv P (χ p.1) ≠ 0 := (hbox p.1 p.2 hp.1 hp.2).2
  have hv1 : v.1 = w.1 := by
    by_contra hvw'
    apply hne
    have hs1 : (v.1 - w.1) * deriv χ p.1 ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 hvw') (hχ' _).ne'
    refine Prod.ext ?_ ?_
    · exact (mul_eq_zero.1 (show (v.1 - w.1) * deriv χ p.1 * (deriv P (χ p.1)).1 = 0 by
        linarith)).resolve_left hs1
    · exact (mul_eq_zero.1 (show (v.1 - w.1) * deriv χ p.1 * (deriv P (χ p.1)).2 = 0 by
        linarith)).resolve_left hs1
  refine Prod.ext hv1 ?_
  rw [hv1] at h2
  have := mul_left_cancel₀ (inv_ne_zero hδ.ne') h2
  linarith

/-- The interior of the thickened surface as a boundaryless manifold, with a section of its
inclusion which keeps curves and sheets smooth and immersed. -/
theorem exists_interiorLift {y₀ : S.carrier × ℝ} (h₀ : (𝓡∂ 2).IsInteriorPoint y₀.1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (_ : Canon.ManifoldOrientation (𝓡 3) N) (ι : N → S.carrier × ℝ)
      (inv : S.carrier × ℝ → N),
      IsLocalDiffeomorph (𝓡 3) thickeningModel ∞ ι ∧ Injective ι ∧
      (∀ y, (𝓡∂ 2).IsInteriorPoint (ι y).1) ∧
      (∀ y, (𝓡∂ 2).IsInteriorPoint y.1 → ι (inv y) = y) ∧
      (∀ {X : Type} [TopologicalSpace X] {f : X → S.carrier × ℝ} {s : Set X},
        ContinuousOn f s → (∀ z ∈ s, (𝓡∂ 2).IsInteriorPoint (f z).1) →
          ContinuousOn (inv ∘ f) s) ∧
      ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → S.carrier × ℝ}
        {s : Set W}, IsOpen s → ContMDiffOn 𝓘(ℝ, W) thickeningModel ∞ f s →
          (∀ z ∈ s, (𝓡∂ 2).IsInteriorPoint (f z).1) → ∀ z ∈ s,
            ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ (inv ∘ f) z ∧
              (Injective (mfderiv 𝓘(ℝ, W) thickeningModel f z) →
                Injective (mfderiv 𝓘(ℝ, W) (𝓡 3) (inv ∘ f) z)) := by
  obtain ⟨N, _, _, _, _, oN, ι, hι, hemb, hrange, -⟩ :=
    exists_interiorModel_of_equiv (I := thickeningModel) (F := S.carrier × ℝ)
      (ContinuousLinearEquiv.ofFinrankEq (by simp) :
        (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (thickenedOrientation (Manifold.Orientation.ofOther S.orientation)).toOther
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  have : SecondCountableTopology N := hemb.toIsEmbedding.secondCountableTopology
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hinjι : Injective ι := hemb.injective
  have hmem : ∀ y : S.carrier × ℝ, (𝓡∂ 2).IsInteriorPoint y.1 → y ∈ range ι := fun y hy => by
    rw [hrange, ModelWithCorners.interior_prod]
    exact ⟨hy, BoundarylessManifold.isInteriorPoint⟩
  have hint : ∀ y : N, (𝓡∂ 2).IsInteriorPoint (ι y).1 := fun y => by
    have h : ι y ∈ range ι := mem_range_self y
    rw [hrange, ModelWithCorners.interior_prod] at h
    exact h.1
  have hne : Nonempty N := ⟨(hmem _ h₀).choose⟩
  let inv : S.carrier × ℝ → N := invFun ι
  have hinv : ∀ y, (𝓡∂ 2).IsInteriorPoint y.1 → ι (inv y) = y := fun y hy =>
    invFun_eq (hmem y hy)
  have hcinv : ∀ {X : Type} [TopologicalSpace X] {f : X → S.carrier × ℝ} {s : Set X},
      ContinuousOn f s → (∀ z ∈ s, (𝓡∂ 2).IsInteriorPoint (f z).1) →
        ContinuousOn (inv ∘ f) s := fun {X} _ f s hf hi =>
    hemb.isEmbedding.isInducing.continuousOn_iff.2 (hf.congr fun z hz => hinv _ (hi z hz))
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oN, ι,
    inv, hι, hinjι, hint, hinv, hcinv, ?_⟩
  intro W _ _ f s ho hf hi z hz
  have he : ι ∘ inv ∘ f =ᶠ[𝓝 z] f :=
    eventually_of_mem (ho.mem_nhds hz) fun y hy => hinv _ (hi y hy)
  have hsm : ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ (inv ∘ f) z := (hι _).contMDiffAt_of_comp_o
    (((hcinv hf.continuousOn hi) z hz).continuousAt (ho.mem_nhds hz))
    ((hf.contMDiffAt (ho.mem_nhds hz)).congr_of_eventuallyEq he)
  refine ⟨hsm, fun hinj v w hvw => hinj ?_⟩
  rw [← he.mfderiv_eq, mfderiv_comp z (hι.mdifferentiable (by simp) _)
    (hsm.mdifferentiableAt (by simp))]
  exact congrArg (mfderiv (𝓡 3) thickeningModel ι ((inv ∘ f) z)) hvw

/-- **The sweep disc.**  Inside the unit disc the middle level misses the rest and the knot; near
the two marks it continues below the rim along the segments down to the wall. -/
theorem exists_sweepDisc (hs : IsStraightened π α δ x) (hk : IsNullKnot π α i δ x a b P ρ g G)
    {sA sB : ℝ} (hA : a < sA) (hAB : sA < sB) (hB : sB < b) (hA' : deriv P sA ≠ 0)
    (hB' : deriv P sB ≠ 0) :
    ∃ (χ : ℝ → ℝ) (κ d τ : ℝ) (e : ℂ × ℝ → S.carrier × ℝ),
      ContDiff ℝ ∞ χ ∧ (∀ t, 0 < deriv χ t) ∧ (∀ t, χ (t + 1) = χ t + (1 - δ / 2)) ∧
      χ (-1 / 4) = sA ∧ χ (1 / 4) = sB ∧ 0 < κ ∧ 0 < d ∧ d ≤ 1 / 8 ∧ 0 < τ ∧
      (∀ p ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) thickeningModel ∞ e p) ∧
      InjOn e (ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ) ∧
      (∀ p ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ, (𝓡∂ 2).IsInteriorPoint (e p).1) ∧
      (∀ t, e (turnPoint t, 0) = g (χ t)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, e (z, 0) ∉ otherSet α i ∧ e (z, 0) ∉ range g ∧
        ∀ u, u = sA ∨ u = sB → ∀ r ∈ Ico 0 (ρ u), e (z, 0) ≠ wallMap π (r / δ) (P u)) ∧
      ∀ t, |t - 1 / 4| < d ∨ |t + 1 / 4| < d → ∀ r ∈ Ico (2 / 3 : ℝ) (4 / 3),
        χ t ∈ Ioo a b ∧ ρ (χ t) + κ * (1 - r) ∈ Ioo 0 δ ∧
          e (r • turnPoint t, 0) = wallMap π ((ρ (χ t) + κ * (1 - r)) / δ) (P (χ t)) := by
  classical
  have hδ := hs.pos
  set T : ℝ := 1 - δ / 2 with hTdef
  have hT : 0 < T := by linarith [hs.lt_quarter]
  obtain ⟨φ, Φ, hφ, hφ', hφper, hφA, hφB, hΦc, hΦn, hΦr⟩ :=
    exists_markShift (a := (sA - δ / 2) / T) (b := (sB - δ / 2) / T)
      ((div_lt_div_iff_of_pos_right hT).2 (by linarith)) (by
        rw [div_add_one hT.ne', div_lt_div_iff_of_pos_right hT]
        linarith [hk.lt_a, hk.b_lt, hs.lt_quarter])
  set χ : ℝ → ℝ := fun t => δ / 2 + T * φ t
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.add (contDiff_const.mul hφ)
  have hχd : ∀ t, HasDerivAt χ (T * deriv φ t) t := fun t =>
    (((hφ.differentiable (by simp) t).hasDerivAt).const_mul T).const_add _
  have hχ' : ∀ t, 0 < deriv χ t := fun t => by
    rw [(hχd t).deriv]; exact mul_pos hT (hφ' t)
  have hχper : ∀ t, χ (t + 1) = χ t + T := fun t => by simp only [χ, hφper]; ring
  have hχk : ∀ (t : ℝ) (k : ℤ), χ (t + k) = χ t + k * T := fun t k => by
    have hq : Periodic (fun t => χ t - t * T) 1 := fun t => by simp only [hχper]; ring
    have := (hq.int_mul k) t
    simp only [mul_one] at this
    linarith
  have hχA : χ (-1 / 4) = sA := by simp only [χ, hφA]; field_simp; ring
  have hχB : χ (1 / 4) = sB := by simp only [χ, hφB]; field_simp; ring
  have hχmono : StrictMono χ := strictMono_of_deriv_pos hχ'
  have hχsurj : ∀ u, ∃ t, χ t = u := fun u => by
    set k := ⌊(u - χ 0) / T⌋
    have h1 := Int.floor_le ((u - χ 0) / T)
    have h2 := Int.lt_floor_add_one ((u - χ 0) / T)
    rw [le_div_iff₀ hT] at h1
    rw [div_lt_iff₀ hT] at h2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (k : ℝ) ≤ k + 1 by linarith)
      hχ.continuous.continuousOn (show u ∈ Icc (χ k) (χ (k + 1)) by
        rw [hχper, ← zero_add (k : ℝ), hχk]; constructor <;> nlinarith)
    exact ⟨t, ht⟩
  -- the two strips
  obtain ⟨dA, hdA, hAm, hAs, hAi⟩ := exists_markStrip hs hk hχ hχ' (t₀ := -1 / 4)
    (by rw [hχA]; exact ⟨hA, hAB.trans hB⟩) (by rw [hχA]; exact hA')
  obtain ⟨dB, hdB, hBm, hBs, hBi⟩ := exists_markStrip hs hk hχ hχ' (t₀ := 1 / 4)
    (by rw [hχB]; exact ⟨hA.trans hAB, hB⟩) (by rw [hχB]; exact hB')
  set d₁ : ℝ := min (min dA dB) (1 / 8) / 2 with hd₁def
  have hd₁ : 0 < d₁ := by positivity
  have hd₁A : d₁ < dA := by
    have := (min_le_left (min dA dB) (1 / 8)).trans (min_le_left dA dB); linarith
  have hd₁B : d₁ < dB := by
    have := (min_le_left (min dA dB) (1 / 8)).trans (min_le_right dA dB); linarith
  have hd₁8 : d₁ ≤ 1 / 16 := by
    have := min_le_right (min dA dB) (1 / 8 : ℝ); linarith
  let mark : Bool → ℝ := fun s => cond s (1 / 4) (-1 / 4)
  have hmA : mark false = -1 / 4 := rfl
  have hmB : mark true = 1 / 4 := rfl
  have hmark : ∀ s, χ (mark s) = cond s sB sA := fun s => by cases s <;> assumption
  have hIoo : ∀ s, ∀ t ∈ Ioo (mark s - d₁) (mark s + d₁),
      χ t ∈ Ioo a b ∧ ∀ r ∈ Ioo (-d₁) d₁, ρ (χ t) + r ∈ Ioo 0 δ := fun s t ht => by
    cases s
    · obtain ⟨h1, h2⟩ := hAm t ⟨by linarith [ht.1, hmA, hmB], by linarith [ht.2, hmA, hmB]⟩
      exact ⟨h1, fun r hr => h2 r ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
    · obtain ⟨h1, h2⟩ := hBm t ⟨by linarith [ht.1, hmA, hmB], by linarith [ht.2, hmA, hmB]⟩
      exact ⟨h1, fun r hr => h2 r ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  have hwallrim : ∀ s, ∀ t ∈ Ioo (mark s - d₁) (mark s + d₁),
      g (χ t) = wallMap π (ρ (χ t) / δ) (P (χ t)) := fun s t ht =>
    hk.eq_wall _ ⟨(hk.lt_a.trans (hIoo s t ht).1.1).le, ((hIoo s t ht).1.2.trans hk.b_lt).le⟩
  -- straightness of the given disc there
  have hstr : ∀ s, ∃ c > 0, ∃ d > 0, ∀ t ∈ Ioo (mark s - d₁) (mark s + d₁),
      ∀ r ∈ Icc (1 - d) 1, G (Φ (r • turnPoint t)) =
        wallMap π ((ρ (χ t) + c * (1 - r)) / δ) (P (χ t)) := fun s => by
    have hin : ∀ t ∈ Icc (mark s - d₁) (mark s + d₁), χ t ∈ Ioo a b := fun t ht => by
      cases s
      · exact (hAm t ⟨by linarith [ht.1, hmA, hmB], by linarith [ht.2, hmA, hmB]⟩).1
      · exact (hBm t ⟨by linarith [ht.1, hmA, hmB], by linarith [ht.2, hmA, hmB]⟩).1
    obtain ⟨c, hc, d, hd, h⟩ := hk.straight (χ (mark s - d₁)) (χ (mark s + d₁))
      (hin _ ⟨le_rfl, by linarith⟩).1 (hχmono.monotone (by linarith))
      (hin _ ⟨by linarith, le_rfl⟩).2
    refine ⟨c, hc, min d (1 / 2), lt_min hd (by norm_num), fun t ht r hr => ?_⟩
    have hr0 : 0 ≤ r := by linarith [hr.1, min_le_right d (1 / 2 : ℝ)]
    rw [hΦr r hr0 t, show φ t = (χ t - δ / 2) / T by simp only [χ]; field_simp; ring]
    exact h _ ⟨hχmono.monotone ht.1.le, hχmono.monotone ht.2.le⟩ r
      ⟨by linarith [hr.1, min_le_left d (1 / 2 : ℝ)], hr.2⟩
  choose cG hcG dG hdG hGs using hstr
  set d₀ : ℝ := min d₁ (min (dG false) (dG true)) with hd₀def
  have hd₀ : 0 < d₀ := lt_min hd₁ (lt_min (hdG _) (hdG _))
  have hd₀₁ : d₀ ≤ d₁ := min_le_left _ _
  have hd₀G : ∀ s, d₀ ≤ dG s := fun s => (min_le_right _ _).trans (by
    cases s
    · exact min_le_left _ _
    · exact min_le_right _ _)
  -- the interior as a manifold
  obtain ⟨N, _, _, _, _, _, oN, ι, inv, hι, hinjι, hint, hinv, hcinv, hsmooth⟩ :=
    exists_interiorLift (hk.interior 0 (mem_closedBall_self zero_le_one))
  -- the knot
  set gN : ℝ → N := inv ∘ fun t => g (χ t)
  have hTper : ∀ (u : ℝ) (k : ℤ), g (u + k * T) = g u := fun u k => by
    simpa using (hk.periodic.int_mul k) u
  have hrimG : ∀ t, g (χ t) = G (turnPoint (φ t)) := fun t => (hk.rim _).symm
  have hball1 : ∀ t, turnPoint t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_turnPoint t).le
  have hgint : ∀ t, (𝓡∂ 2).IsInteriorPoint (g (χ t)).1 := fun t => by
    rw [hrimG]; exact hk.interior _ (hball1 _)
  have hιg : ∀ t, ι (gN t) = g (χ t) := fun t => hinv _ (hgint t)
  have hgdiff : ∀ t, MDifferentiableAt 𝓘(ℝ) thickeningModel g (χ t) := fun t =>
    hk.contMDiff.mdifferentiableAt (by simp)
  have hgs : ∀ t, ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ gN t ∧
      Injective (mfderiv 𝓘(ℝ) (𝓡 3) gN t) := fun t => by
    obtain ⟨h1, h2⟩ := hsmooth isOpen_univ (hk.contMDiff.comp hχ.contMDiff).contMDiffOn
      (fun s _ => hgint s) t trivial
    refine ⟨h1, h2 ?_⟩
    rw [mfderiv_comp t (hgdiff t) (hχ.contMDiff.mdifferentiableAt (by simp))]
    refine (hk.immersed (χ t)).comp ?_
    have hinjχ : Injective (fderiv ℝ χ t) := fun v w h => by
      rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul] at h
      exact mul_right_cancel₀ (hχ' t).ne' h
    rw [mfderiv_eq_fderiv]
    exact hinjχ
  have hgi : ∀ t t', gN t = gN t' → ∃ k : ℤ, t = t' + k := fun t t' h => by
    obtain ⟨k, hkk⟩ := hk.injective (χ t) (χ t') (by rw [← hιg, h, hιg])
    exact ⟨k, hχmono.injective (by rw [hχk]; exact hkk)⟩
  have hgper : Periodic gN 1 := fun t => by
    refine hinjι ?_
    rw [hιg, hιg, hχper, ← one_mul T]
    exact_mod_cast hTper (χ t) 1
  -- the set to avoid
  let seg : Bool → Set (S.carrier × ℝ) := fun s =>
    (fun r => wallMap π (r / δ) (P (cond s sB sA))) '' Ico 0 (ρ (cond s sB sA))
  let cseg : Bool → ℝ → Set (S.carrier × ℝ) := fun s r₁ =>
    (fun r => wallMap π (r / δ) (P (cond s sB sA))) '' Icc 0 r₁
  have hsu : ∀ s, cond s sB sA ∈ Icc a b ∧ cond s sB sA ∈ Icc (1 - δ / 2) 1 := fun s => by
    have := hk.lt_a; have := hk.b_lt
    cases s <;> simp only [cond_true, cond_false, mem_Icc] <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hcseg : ∀ s, ∀ r₁ ≤ ρ (cond s sB sA), IsClosed (cseg s r₁) := fun s r₁ hr => by
    refine (isCompact_Icc.image_of_continuousOn ?_).isClosed
    have hρ := hk.depth_mem _ (hsu s).2
    refine ((hs.strip.continuousOn.comp (continuousOn_const.prodMk
      (continuousOn_id.div_const δ)) fun r hr' => ⟨trivial, div_nonneg hr'.1 hδ.le, ?_⟩).prodMk
        continuousOn_const)
    rw [id, div_lt_iff₀ hδ]
    linarith [hr'.2, hρ.2]
  set X : Set N := ι ⁻¹' (otherSet α i ∪ seg false ∪ seg true)
  have htop : ∀ s, wallMap π (ρ (cond s sB sA) / δ) (P (cond s sB sA)) = g (χ (mark s)) :=
    fun s => by rw [hmark]; exact (hk.eq_wall _ (hsu s).2).symm
  have hgnot : ∀ t, g (χ t) ∉ otherSet α i ∧ ∀ s, g (χ t) ∉ seg s := fun t => by
    rw [hrimG]
    refine ⟨hk.off _ (hball1 _), fun s => ?_⟩
    rintro ⟨r, hr, he⟩
    exact hk.off_segment _ (hball1 _) _ (hsu s).1 r hr he.symm
  have hsegcl : ∀ s, cseg s (ρ (cond s sB sA)) ⊆ seg s ∪ {g (χ (mark s))} := by
    rintro s _ ⟨r, hr, rfl⟩
    rcases hr.2.eq_or_lt with rfl | hlt
    · exact .inr (htop s)
    · exact .inl ⟨r, ⟨hr.1, hlt⟩, rfl⟩
  have hXclos : IsClosed (X ∪ range gN) := by
    have he : X ∪ range gN = ι ⁻¹' (otherSet α i ∪ cseg false (ρ sA) ∪ cseg true (ρ sB) ∪
        range fun t => g (χ t)) := by
      refine Subset.antisymm ?_ ?_
      · rintro y (((hy | ⟨r, hr, hy⟩) | ⟨r, hr, hy⟩) | ⟨t, rfl⟩)
        · exact .inl (.inl (.inl hy))
        · exact .inl (.inl (.inr ⟨r, ⟨hr.1, hr.2.le⟩, hy⟩))
        · exact .inl (.inr ⟨r, ⟨hr.1, hr.2.le⟩, hy⟩)
        · exact .inr ⟨t, (hιg t).symm⟩
      · rintro y (((hy | hy) | hy) | ⟨t, ht⟩)
        · exact .inl (.inl (.inl hy))
        · rcases hsegcl false hy with h | h
          · exact .inl (.inl (.inr h))
          · exact .inr ⟨mark false, hinjι (by rw [hιg]; exact h.symm)⟩
        · rcases hsegcl true hy with h | h
          · exact .inl (.inr h)
          · exact .inr ⟨mark true, hinjι (by rw [hιg]; exact h.symm)⟩
        · exact .inr ⟨t, hinjι (by rw [hιg]; exact ht)⟩
    rw [he]
    have hc : IsClosed (range fun t => g (χ t)) :=
      (Periodic.compact_of_continuous (f := fun t => g (χ t))
        (fun t => by simpa [hχper] using hTper (χ t) 1) one_ne_zero
        (hk.contMDiff.continuous.comp hχ.continuous)).isClosed
    exact ((((IsStraightened.isClosed_otherSet α i).union (hcseg false _ le_rfl)).union
      (hcseg true _ le_rfl)).union hc).preimage hι.contMDiff.continuous
  -- the strips as germs
  let θ : Bool → ℝ × ℝ → N := fun _ =>
    inv ∘ fun p : ℝ × ℝ => wallMap π ((ρ (χ p.1) + p.2) / δ) (P (χ p.1))
  have hbox : ∀ s, Ioo (mark s - d₀) (mark s + d₀) ×ˢ Ioo (-d₀) d₀ ⊆
      Ioo (mark s - d₁) (mark s + d₁) ×ˢ Ioo (-d₁) d₁ := fun s =>
    prod_mono (Ioo_subset_Ioo (by linarith) (by linarith))
      (Ioo_subset_Ioo (by linarith) hd₀₁)
  have hθint : ∀ s, ∀ p ∈ Ioo (mark s - d₁) (mark s + d₁) ×ˢ Ioo (-d₁) d₁,
      (𝓡∂ 2).IsInteriorPoint (wallMap π ((ρ (χ p.1) + p.2) / δ) (P (χ p.1))).1 :=
    fun s p hp => by
      obtain ⟨h1, h2⟩ := (hIoo s p.1 hp.1).2 p.2 hp.2
      exact hs.isInteriorPoint_wallMap ⟨div_pos h1 hδ, by rw [div_lt_iff₀ hδ]; linarith⟩ _
  have hθs : ∀ s, ∀ p ∈ Ioo (mark s - d₀) (mark s + d₀) ×ˢ Ioo (-d₀) d₀,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (θ s) p ∧
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (θ s) p) := fun s p hp => by
    cases s
    · have hsub : Ioo (-1 / 4 - d₁) (-1 / 4 + d₁) ×ˢ Ioo (-d₁) d₁ ⊆
          Ioo (-1 / 4 - dA) (-1 / 4 + dA) ×ˢ Ioo (-dA) dA :=
        prod_mono (Ioo_subset_Ioo (by linarith) (by linarith))
          (Ioo_subset_Ioo (by linarith) hd₁A.le)
      obtain ⟨h1, h2⟩ := hsmooth (isOpen_Ioo.prod isOpen_Ioo) (hAs.mono hsub) (hθint false) p
        (hbox false hp)
      exact ⟨h1, h2 (hAi p (hsub (hbox false hp)))⟩
    · have hsub : Ioo (1 / 4 - d₁) (1 / 4 + d₁) ×ˢ Ioo (-d₁) d₁ ⊆
          Ioo (1 / 4 - dB) (1 / 4 + dB) ×ˢ Ioo (-dB) dB :=
        prod_mono (Ioo_subset_Ioo (by linarith) (by linarith))
          (Ioo_subset_Ioo (by linarith) hd₁B.le)
      obtain ⟨h1, h2⟩ := hsmooth (isOpen_Ioo.prod isOpen_Ioo) (hBs.mono hsub) (hθint true) p
        (hbox true hp)
      exact ⟨h1, h2 (hBi p (hsub (hbox true hp)))⟩
  have hsub₁ : ∀ s, Ioo (mark s - d₀) (mark s + d₀) ⊆ Ioo (mark s - d₁) (mark s + d₁) :=
    fun s => Ioo_subset_Ioo (by linarith) (by linarith)
  have hθ0 : ∀ s, ∀ t ∈ Ioo (mark s - d₀) (mark s + d₀), θ s (t, 0) = gN t := fun s t ht => by
    simp only [θ, gN, comp_apply, add_zero, hwallrim s t (hsub₁ s ht)]
  have hGc : ContinuousOn (inv ∘ G ∘ Φ) (closedBall 0 1) := by
    refine hcinv (hk.continuousOn.comp hΦc.continuousOn fun z hz => ?_) fun z hz => ?_
    · rwa [mem_closedBall_zero_iff, hΦn, ← mem_closedBall_zero_iff]
    · exact hk.interior _ (by rwa [mem_closedBall_zero_iff, hΦn, ← mem_closedBall_zero_iff])
  have hΦball : ∀ z ∈ closedBall (0 : ℂ) 1, ι ((inv ∘ G ∘ Φ) z) = G (Φ z) := fun z hz =>
    hinv _ (hk.interior _ (by rwa [mem_closedBall_zero_iff, hΦn, ← mem_closedBall_zero_iff]))
  have hrim : ∀ t, (inv ∘ G ∘ Φ) (turnPoint t) = gN t := fun t => by
    have h := hΦr 1 zero_le_one t
    rw [one_smul, one_smul] at h
    simp only [gN, comp_apply, h, hrimG]
  obtain ⟨Ψ, n, G', c, d', hc, hcd, hd', hd'd, hΨper, hΨ0, hΨd, hΨi, hn, hnper, hn1, hXside,
      hgerm, hG', hG'rim, hG'X⟩ :=
    exists_knotTube (ι := Bool) oN (g := gN) (X := X) (fun t => (hgs t).1) hgper hgi
      (fun t => (hgs t).2) hGc hrim
      (fun z hz h => by
        obtain ⟨t, ht⟩ := h
        have := congrArg ι ht
        rw [hιg, hΦball z (ball_subset_closedBall hz)] at this
        exact hk.off_knot _ (by rwa [mem_ball_zero_iff, hΦn, ← mem_ball_zero_iff])
          ⟨χ t, this⟩)
      (fun z hz h => by
        have hz' : Φ z ∈ closedBall (0 : ℂ) 1 := by
          rwa [mem_closedBall_zero_iff, hΦn, ← mem_closedBall_zero_iff]
        rw [mem_preimage, hΦball z hz] at h
        rcases h with (h | ⟨r, hr, he⟩) | ⟨r, hr, he⟩
        · exact hk.off _ hz' h
        · exact hk.off_segment _ hz' _ (hsu false).1 r hr he.symm
        · exact hk.off_segment _ hz' _ (hsu true).1 r hr he.symm)
      (a := mark) (fun s s' k h => by
        cases s <;> cases s' <;> simp only [mark, cond_true, cond_false] at h ⊢
        · exfalso
          have h2 : (2 : ℝ) * k = -1 := by linarith
          have : (2 : ℤ) * k = -1 := by exact_mod_cast h2
          omega
        · exfalso
          have h2 : (2 : ℝ) * k = 1 := by linarith
          have : (2 : ℤ) * k = 1 := by exact_mod_cast h2
          omega)
      (θ := θ) (d := d₀) hd₀ (fun s p hp => (hθs s p hp).1.contMDiffWithinAt)
      (fun s p hp => (hθs s p hp).2) hθ0
      (fun s => ⟨cG s, hcG s, fun t ht r hr => by
        simp only [θ, comp_apply]
        rw [hGs s t (hsub₁ s ht) r ⟨by linarith [hr.1, hd₀G s], hr.2⟩]⟩)
      (fun t ht => by
        have hsub : X ⊆ ι ⁻¹' (otherSet α i ∪ cseg false (ρ sA) ∪ cseg true (ρ sB)) := by
          rintro y ((hy | ⟨r, hr, hy⟩) | ⟨r, hr, hy⟩)
          · exact .inl (.inl hy)
          · exact .inl (.inr ⟨r, ⟨hr.1, hr.2.le⟩, hy⟩)
          · exact .inr ⟨r, ⟨hr.1, hr.2.le⟩, hy⟩
        have hcl := closure_minimal hsub ((((IsStraightened.isClosed_otherSet α i).union
          (hcseg false _ le_rfl)).union (hcseg true _ le_rfl)).preimage
            hι.contMDiff.continuous) ht
        rw [mem_preimage, hιg] at hcl
        rcases hcl with (h | h) | h
        · exact absurd h (hgnot t).1
        · rcases hsegcl false h with h | h
          · exact absurd h ((hgnot t).2 false)
          · exact ⟨false, hgi _ _ (hinjι (by rw [hιg, hιg]; exact h))⟩
        · rcases hsegcl true h with h | h
          · exact absurd h ((hgnot t).2 true)
          · exact ⟨true, hgi _ _ (hinjι (by rw [hιg, hιg]; exact h))⟩)
      (fun s r hr => by
        set u := cond s sB sA
        have hu := hk.depth_mem u (hsu s).2
        set r' : ℝ := min r (ρ u) with hr'def
        have hr' : 0 < r' := lt_min hr hu.1
        have hbad : IsClosed (ι ⁻¹' (otherSet α i ∪ cseg (!s) (ρ (cond (!s) sB sA)) ∪
            cseg s (ρ u - r'))) :=
          ((((IsStraightened.isClosed_otherSet α i).union (hcseg _ _ le_rfl)).union
            (hcseg s _ (by linarith)))).preimage hι.contMDiff.continuous
        have hgood : gN (mark s) ∉ ι ⁻¹' (otherSet α i ∪ cseg (!s) (ρ (cond (!s) sB sA)) ∪
            cseg s (ρ u - r')) := by
          rw [mem_preimage, hιg]
          rintro ((h | h) | ⟨q, hq, h⟩)
          · exact (hgnot _).1 h
          · rcases hsegcl _ h with h | h
            · exact (hgnot _).2 _ h
            · obtain ⟨k, hk'⟩ :=
                hgi (mark s) (mark (!s)) (hinjι (by rw [hιg, hιg]; exact h))
              cases s <;> simp only [mark, Bool.not_true, Bool.not_false, cond_true,
                cond_false] at hk'
              · have h2 : (2 : ℝ) * k = -1 := by linarith
                have : (2 : ℤ) * k = -1 := by exact_mod_cast h2
                omega
              · have h2 : (2 : ℝ) * k = 1 := by linarith
                have : (2 : ℤ) * k = 1 := by exact_mod_cast h2
                omega
          · exact (hgnot (mark s)).2 s ⟨q, ⟨hq.1, by linarith [hq.2]⟩, h⟩
        filter_upwards [hbad.isOpen_compl.mem_nhds hgood] with y hy hyX
        have hy' : ι y ∈ seg s := by
          rcases hyX with (h | h) | h
          · exact absurd (Or.inl (Or.inl h)) hy
          · cases s
            · exact h
            · obtain ⟨q, hq, he⟩ := h
              exact absurd (Or.inl (Or.inr ⟨q, ⟨hq.1, hq.2.le⟩, he⟩)) hy
          · cases s
            · obtain ⟨q, hq, he⟩ := h
              exact absurd (Or.inl (Or.inr ⟨q, ⟨hq.1, hq.2.le⟩, he⟩)) hy
            · exact h
        obtain ⟨q, hq, he⟩ := hy'
        have hqlow : ρ u - r' < q := by
          by_contra! hle
          exact hy (Or.inr ⟨q, ⟨hq.1, hle⟩, he⟩)
        refine ⟨q - ρ u, ⟨by linarith [min_le_left r (ρ u)], by linarith [hq.2]⟩, hinjι ?_⟩
        simp only [θ, comp_apply]
        rw [hmark, show ρ u + (q - ρ u) = q by ring, ← he, hinv]
        have hyint := hint y
        rw [← he] at hyint
        exact hyint)
  obtain ⟨κ, μ, τ, eN, hκ, hκ2, -, hτ, -, hed, hei, heX, hform⟩ :=
    exists_tubeDisc hΨper hΨd hΨi hn hnper hn1
      (by simpa only [hΨ0] using hXclos) hXside hG' hG'rim hG'X
  refine ⟨χ, c * κ, min d₀ d', τ, ι ∘ eN, hχ, hχ', hχper, hχA, hχB, by positivity,
    lt_min hd₀ hd', ?_, hτ, fun p hp => (hed p hp).comp (K := thickeningModel)
      (P := S.carrier × ℝ) (hι _),
    fun p hp q hq h => hei hp hq (hinjι h), fun p _ => hint _, fun t => ?_, fun z hz => ?_,
    fun t ht r hr => ?_⟩
  · exact (min_le_left _ _).trans (by linarith)
  · have h := hform t 1 0 (by norm_num) (by norm_num) ⟨by linarith, hτ⟩
    rw [one_smul] at h
    show ι (eN (turnPoint t, 0)) = _
    rw [h, show (⟨κ * (1 - 1), μ * 0⟩ : ℂ) = 0 from Complex.ext (by simp) (by simp), zero_mul,
      hΨ0, hιg]
  · have h := heX (z, 0) ⟨hz, by linarith, hτ⟩
    refine ⟨fun h' => h (.inl (.inl (.inl h'))), fun ⟨u, hu⟩ => ?_, fun u hu q hq he => ?_⟩
    · obtain ⟨t, rfl⟩ := hχsurj u
      refine h (.inr ⟨t, ?_⟩)
      show Ψ (t, 0) = _
      rw [hΨ0]
      exact hinjι (by rw [hιg]; exact hu)
    · rcases hu with rfl | rfl
      · exact h (.inl (.inl (.inr ⟨q, hq, he.symm⟩)))
      · exact h (.inl (.inr ⟨q, hq, he.symm⟩))
  · obtain ⟨s, hts⟩ : ∃ s, t ∈ Ioo (mark s - min d₀ d') (mark s + min d₀ d') := by
      rcases ht with h | h <;> rw [abs_lt] at h
      · exact ⟨true, by simp only [mark, cond_true]; constructor <;> linarith⟩
      · exact ⟨false, by simp only [mark, cond_false]; constructor <;> linarith⟩
    have htd : t ∈ Ioo (mark s - d') (mark s + d') :=
      ⟨by linarith [hts.1, min_le_right d₀ d'], by linarith [hts.2, min_le_right d₀ d']⟩
    have ht₁ : t ∈ Ioo (mark s - d₁) (mark s + d₁) :=
      ⟨by linarith [hts.1, min_le_left d₀ d'], by linarith [hts.2, min_le_left d₀ d']⟩
    obtain ⟨hnt, hΨt⟩ := hgerm s t htd
    have hr1 : κ * (1 - r) ∈ Ioo (-1 : ℝ) 1 := by
      constructor <;> nlinarith [hr.1, hr.2]
    have hr2 : c * (κ * (1 - r)) ∈ Ioo (-d₁) d₁ := by
      constructor <;> linarith [mul_lt_mul_of_pos_left hr1.2 hc,
        mul_lt_mul_of_pos_left hr1.1 hc]
    refine ⟨(hIoo s t ht₁).1, by rw [mul_assoc]; exact (hIoo s t ht₁).2 _ hr2, ?_⟩
    show ι (eN (r • turnPoint t, 0)) = _
    rw [hform t r 0 hr.1 hr.2 ⟨by linarith, hτ⟩, hnt, mul_one,
      show (⟨κ * (1 - r), μ * 0⟩ : ℂ) = ((κ * (1 - r) : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp), hΨt _ hr1, mul_assoc]
    simp only [θ, comp_apply]
    exact hinv _ (hθint s (t, c * (κ * (1 - r))) ⟨ht₁, hr2⟩)

end Skein.MarkedBridge
