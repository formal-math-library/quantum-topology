/-
A band with a normal is untwisted.
-/
import Canon.Bridge.Proofs.Skein.Marked.Immersed
import Canon.Bridge.Proofs.Skein.Marked.Narrow
import Canon.Bridge.Proofs.Skein.Marked.Tube
import Canon.Bridge.Proofs.Skein.Marked.Winding
import Canon.Bridge.Proofs.Skein.Retraction
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Twist.Coordinates

/-!
# Bands with normals are untwisted

The core of a band is first given an immersed shadow.  In the coordinates about the core the
direction across the band then winds some number of times about it, with the same side at both
ends, and is unwound into kinks of the shadow; the band ends flat near its core, which is enough.

## Main results

* `Skein.MarkedBridge.isUntwistedBand_of_immersed`: bands with immersed core and one sign.
* `Skein.MarkedBridge.isUntwistedBand_of_isNormal`: bands with a normal.
-/

noncomputable section

open Set Filter Function Module Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- The differential of a mixture, taken back by a left inverse, of two maps at a point where
they agree. -/
theorem mfderivWithin_mix {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold J ∞ M] [NormedAddCommGroup X] [NormedSpace ℝ X] {j : M → X} {π : X → M}
    {W : Set X} {U : Set M} (hj : ContMDiff J 𝓘(ℝ, X) ∞ j) (hW : IsOpen W)
    (hπ : ContMDiffOn 𝓘(ℝ, X) J ∞ π W) (hU : IsOpen U) (hjU : j '' U ⊆ W)
    (hπj : ∀ x ∈ U, π (j x) = x) {κ : ℝ × ℝ → ℝ} {f₀ f₁ : ℝ × ℝ → M} {s : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hs : UniqueDiffWithinAt ℝ s p) (hκ : DifferentiableWithinAt ℝ κ s p)
    (h₀ : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J f₀ s p)
    (h₁ : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J f₁ s p) (he : f₁ p = f₀ p) (hp : f₀ p ∈ U)
    (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (fun q => π ((1 - κ q) • j (f₀ q) + κ q • j (f₁ q))) s p v : E) =
      (1 - κ p) • (show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f₀ s p v) +
        κ p • (show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f₁ s p v) := by
  let D₀ : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f₀ s p
  let D₁ : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f₁ s p
  let J' : E →L[ℝ] X := mfderiv J 𝓘(ℝ, X) j (f₀ p)
  have hjd : ∀ x, MDifferentiableAt J 𝓘(ℝ, X) j x := fun x => hj.mdifferentiableAt (by simp)
  have g₀ : HasFDerivWithinAt (fun q => j (f₀ q)) (J'.comp D₀) s p :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      ((hjd _).hasMFDerivAt.comp_hasMFDerivWithinAt p h₀.hasMFDerivWithinAt)
  have g₁ : HasFDerivWithinAt (fun q => j (f₁ q)) (J'.comp D₁) s p := by
    have := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      ((hjd (f₁ p)).hasMFDerivAt.comp_hasMFDerivWithinAt p h₁.hasMFDerivWithinAt)
    rw [he] at this
    exact this
  have hmix := ((hκ.hasFDerivWithinAt.const_sub 1).smul g₀).add (hκ.hasFDerivWithinAt.smul g₁)
  have hval : (1 - κ p) • j (f₀ p) + κ p • j (f₁ p) = j (f₀ p) := by
    rw [he, ← add_smul, sub_add_cancel, one_smul]
  have hπd : MDifferentiableAt 𝓘(ℝ, X) J π (j (f₀ p)) :=
    (hπ.contMDiffAt (hW.mem_nhds (hjU (mem_image_of_mem j hp)))).mdifferentiableAt (by simp)
  have hinv : ∀ w : E, (mfderiv 𝓘(ℝ, X) J π (j (f₀ p)) (J' w) : E) = w := by
    intro w
    have h := mfderiv_comp (f₀ p) hπd (hjd _)
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := π ∘ j) (f := id)
      (eventually_of_mem (hU.mem_nhds hp) hπj), mfderiv_id] at h
    exact (DFunLike.congr_fun h w).symm
  have hc := ((hval.symm ▸ hπd.hasMFDerivAt :
    HasMFDerivAt 𝓘(ℝ, X) J π ((1 - κ p) • j (f₀ p) + κ p • j (f₁ p))
      (mfderiv 𝓘(ℝ, X) J π (j (f₀ p))))).comp_hasMFDerivWithinAt p hmix.hasMFDerivWithinAt
  rw [show (fun q => π ((1 - κ q) • j (f₀ q) + κ q • j (f₁ q))) =
    π ∘ ((fun q => (1 - κ q) • j (f₀ q)) + fun q => κ q • j (f₁ q)) from rfl]
  refine (DFunLike.congr_fun
    (hc.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs)) v).trans ?_
  let L : X →L[ℝ] E := mfderiv 𝓘(ℝ, X) J π (j (f₀ p))
  have hL : ∀ w, L (J' w) = w := hinv
  show L _ = (1 - κ p) • D₀ v + κ p • D₁ v
  conv_rhs => rw [← hL ((1 - κ p) • D₀ v + κ p • D₁ v), map_add, map_smul, map_smul]
  congr 1
  show (1 - κ p) • J' (D₀ v) + (-(fderivWithin ℝ κ s p v)) • j (f₀ p) +
    (κ p • J' (D₁ v) + (fderivWithin ℝ κ s p v) • j (f₁ p)) = _
  rw [he]
  module

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {g : ℝ × ℝ → F × ℝ}

/-- Where the velocities have independent horizontal parts the shadow is immersive. -/
theorem injective_shadow_of_cross (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect)
    {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (h : SmoothDisc.cross (bandVel g p).1 (bandAcross g p).1 ≠ 0) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e := DFunLike.congr_fun (((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ))
    (g p)).comp_hasMFDerivWithinAt p ((hg p hp).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt).mfderivWithin
        (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt) v
  have e' : v.1 • (bandVel g p).1 + v.2 • (bandAcross g p).1 = 0 := by
    have := (congrArg Prod.fst (band_apply g p v)).symm
    exact this.trans (e.symm.trans hv)
  have h0 : v.1 * (bandVel g p).1 0 + v.2 * (bandAcross g p).1 0 = 0 := congrArg (· 0) e'
  have h1 : v.1 * (bandVel g p).1 1 + v.2 * (bandAcross g p).1 1 = 0 := congrArg (· 1) e'
  simp only [SmoothDisc.cross] at h
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right h) ((mul_eq_zero.1 ?_).resolve_right h)
  · linear_combination (bandAcross g p).1 1 * h0 - (bandAcross g p).1 0 * h1
  · linear_combination (bandVel g p).1 0 * h1 - (bandVel g p).1 1 * h0

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F]
  (o : ManifoldOrientation (𝓡∂ 2) F)

include o in
/-- A frame along a core with immersed shadow, and the coordinates `N` in it of the direction
across the band: a motion of the surface with coefficients `c` and the vertical.  The first
coordinate is positive at both ends, and where it is positive the shadow is immersive. -/
theorem exists_coreFrame (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσm : MapsTo σ (Icc 0 1) (Icc (-1) 1))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, shadowVelocity (fun u => (g (u, σ u)).1) t ≠ 0)
    (hsign : 0 < vol o (g (0, σ 0)).1 (bandVel g (0, σ 0)) (bandAcross g (0, σ 0)) (0, 1) *
      vol o (g (1, σ 1)).1 (bandVel g (1, σ 1)) (bandAcross g (1, σ 1)) (0, 1)) :
    ∃ (N₀ : ℕ) (P : (Fin N₀ → ℝ) × F → F) (c : ℝ → Fin N₀ → ℝ) (N : ℝ → ℂ) (α : ℝ → ℝ),
      IsMotion P ∧ ContDiff ℝ ∞ c ∧ ContDiffOn ℝ ∞ N (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, N t ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → 0 < (N t).re) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < (N t).re →
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => (g p).1) bandRect (t, σ t))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        arcVelocity (fun u => g (u, σ u)) t =
          bandVel g (t, σ t) + deriv σ t • bandAcross g (t, σ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, vol o (g (t, σ t)).1 (arcVelocity (fun u => g (u, σ u)) t)
        (pushVec P (g (t, σ t)).1 (c t), (0 : ℝ)) (0, 1) ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, bandAcross g (t, σ t) =
        α t • arcVelocity (fun u => g (u, σ u)) t +
          (N t).re • ((pushVec P (g (t, σ t)).1 (c t), (0 : ℝ)) : Vec3) +
          (N t).im • ((0, 1) : Vec3) := by
  classical
  obtain ⟨N₀, P, hP, hspan⟩ := exists_spanning_motion o
  set line : ℝ → ℝ × ℝ := fun t => (t, σ t)
  have hl : ContDiff ℝ ∞ line := contDiff_id.prodMk hσ
  have hm : MapsTo line (Icc 0 1) bandRect := fun t ht => ⟨ht, hσm ht⟩
  set γ : ℝ → F × ℝ := fun t => g (line t)
  have hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ γ (Icc 0 1) :=
    hg.smooth.comp hl.contMDiff.contMDiffOn hm
  set Av : ℝ → Vec3 := fun t => arcVelocity γ t
  set Ac : ℝ → Vec3 := fun t => bandAcross g (line t)
  set Up : Vec3 := (0, 1)
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, Av t = bandVel g (line t) + deriv σ t • Ac t := fun t ht => by
    simp only [Av, γ]
    have hd : derivWithin line (Icc 0 1) t = (1, deriv σ t) :=
      (((hasDerivAt_id t).prodMk ((hσ.differentiable (by simp)) t).hasDerivAt).hasDerivWithinAt
        ).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [arcVelocity_comp hg.smooth hl.contDiffOn hm ht, hd, one_smul]
  have hAv1 : ∀ t ∈ Icc (0 : ℝ) 1, (Av t).1 ≠ 0 := fun t ht => by
    have hx := ((contMDiff_fst.comp_contMDiffOn hγ) t ht).mdifferentiableWithinAt (n := ∞) (by simp)
    have hh' := (contMDiffOn_iff_contDiffOn.1
      (contMDiff_snd.comp_contMDiffOn hγ)).differentiableOn (by simp) t ht
    have e := arcVelocity_prodMk (x := fun u => (γ u).1) (h := fun u => (γ u).2) ht hx hh'
    rw [show Av t = arcVelocity (fun u => ((γ u).1, (γ u).2)) t from rfl, e]
    exact himm t ht
  have hends : ∀ b, line (endTime b) ∈ bandRect ∧ ((line (endTime b)).1 = 0 ∨
      (line (endTime b)).1 = 1) := fun b => by
    cases b
    exacts [⟨hm (left_mem_Icc.2 zero_le_one), .inl rfl⟩,
      ⟨hm (right_mem_Icc.2 zero_le_one), .inr rfl⟩]
  -- the direction in the surface
  set A : ℝ → FramedPoint F := fun t => ⟨γ t, Up⟩
  have hA : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ A (Icc 0 1) :=
    (contMDiffOn_up hg.smooth).comp hl.contMDiff.contMDiffOn hm
  obtain ⟨f, hf, -, hfpos⟩ := exists_acrossCoeff o hP hspan hA
    (fun t ht => ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => by
      rcases (hg.boundary_iff _ (hm (Ioo_subset_Icc_self ht))).1
        (TangleStack.mem_boundary_prod_real_iff.2 hb) with e | e
      exacts [ht.1.ne' e, ht.2.ne e])
    (fun b => TangleStack.mem_boundary_prod_real_iff.1
      ((hg.boundary_iff _ (hends b).1).2 (hends b).2))
    (fun b => by
      show (Av (endTime b)).1 0 ≠ 0
      rw [hvel _ (by cases b <;> simp [endTime])]
      simpa [Ac, (bandAcross_end hg hh (hends b).1 (hends b).2).1] using
        hgood _ (hends b).1 (hends b).2)
    (fun t ht => linearIndependent_vertical (hAv1 t ht) one_ne_zero)
    (fun _ => ⟨1, one_pos, rfl⟩)
  set r₀ := vol o (γ 0).1 (bandVel g (line 0)) (Ac 0) Up
  have hr₀ : r₀ ≠ 0 := left_ne_zero_of_mul hsign.ne'
  set c : ℝ → Fin N₀ → ℝ := fun t => r₀ • (f t).1
  have hc : ContDiff ℝ ∞ c := (contDiff_const (c := r₀)).smul hf.fst
  set n : ℝ → Vec3 := fun t => (pushVec P (γ t).1 (c t), (0 : ℝ))
  set q : ℝ → ℝ := fun t => vol o (γ t).1 (Av t) (pushVec P (γ t).1 (f t).1, (f t).2) Up
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, 0 < q t := fun t ht => hfpos t ht
  have hn : ∀ t, vol o (γ t).1 (Av t) (n t) Up = r₀ * q t := fun t => by
    simp only [n, q, c, Up, vol_up, map_smul, SmoothDisc.cross, PiLp.smul_apply, smul_eq_mul]
    ring
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, vol o (γ t).1 (Av t) (n t) Up ≠ 0 := fun t ht => by
    rw [hn]
    exact mul_ne_zero hr₀ (hq t ht).ne'
  have hfin : finrank ℝ Vec3 = 3 := by simp
  have hvol : ∀ t ∈ Icc (0 : ℝ) 1, spaceVolume hfin ![Av t, n t, Up] ≠ 0 := fun t ht => by
    have hli := linearIndependent_of_vol_ne_zero o (hne t ht)
    exact ((finBasisOfFinrankEq ℝ Vec3 hfin).is_basis_iff_det.1
      ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp [hfin])⟩).ne_zero
  set N : ℝ → ℂ := fun t => frameCoord hfin (Av t) (n t) Up (Ac t)
  choose! α hα using fun t ht => exists_eq_frameCoord (hvol t ht) (Ac t)
  have hN : ContDiffOn ℝ ∞ N (Icc 0 1) := contMDiffOn_iff_contDiffOn.1 fun t ht =>
    contMDiffWithinAt_frameCoord (J := thickeningModel) (γ := γ)
      ((contMDiffOn_arcVelocityField hγ) t ht)
      (((contMDiff_liftVec hP).comp_contMDiffOn (f := fun t => (γ t, (c t, (0 : ℝ))))
        (hγ.prodMk (hc.prodMk contDiff_const).contMDiff.contMDiffOn)) t ht)
      (hA t ht)
      (((contMDiffOn_bandDir_self hg.smooth (0, 1)).comp hl.contMDiff.contMDiffOn hm) t ht)
      (hvol t ht)
  have hN0 : ∀ t ∈ Icc (0 : ℝ) 1, N t ≠ 0 := fun t ht h0 => by
    have e := hα t ht
    rw [show frameCoord hfin (Av t) (n t) Up (Ac t) = 0 from h0, Complex.zero_re,
      Complex.zero_im, zero_smul, zero_smul, add_zero, add_zero, hvel t ht, smul_add,
      smul_smul] at e
    have h := LinearIndependent.pair_iff.1 (linearIndependent_bandVel_bandAcross hg (hm ht))
      (α t) (α t * deriv σ t - 1) (by
        rw [sub_smul, one_smul, ← add_sub_assoc]
        exact sub_eq_zero.2 e.symm)
    simpa [h.1] using h.2
  have hcross : ∀ t ∈ Icc (0 : ℝ) 1,
      vol o (γ t).1 (bandVel g (line t)) (Ac t) Up = (N t).re * (r₀ * q t) := fun t ht => by
    have e := hα t ht
    have hV : bandVel g (line t) = Av t - deriv σ t • Ac t := by
      rw [hvel t ht, add_sub_cancel_right]
    rw [← hn, hV]
    simp only [Up, vol_up]
    rw [e]
    simp [SmoothDisc.cross, N, Up]
    ring
  have hre0 : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → 0 < (N t).re := by
    intro t ht hte
    have h := hcross t ht
    rcases hte with rfl | rfl
    · have : (N 0).re * q 0 = 1 := mul_right_cancel₀ hr₀ (by
        rw [one_mul]
        exact (by ring : (N 0).re * q 0 * r₀ = (N 0).re * (r₀ * q 0)).trans h.symm)
      exact (pos_iff_pos_of_mul_pos (by rw [this]; exact one_pos)).2 (hq 0 ht)
    · change 0 < r₀ * vol o (γ 1).1 (bandVel g (line 1)) (Ac 1) Up at hsign
      rw [h] at hsign
      have : 0 < (N 1).re * (r₀ * r₀ * q 1) := by linarith
      exact (pos_iff_pos_of_mul_pos this).2 (mul_pos (mul_self_pos.2 hr₀) (hq 1 ht))
  refine ⟨N₀, P, c, N, α, hP, hc, hN, hN0, hre0, fun t ht h => ?_, hvel, hne, hα⟩
  refine injective_shadow_of_cross hg.smooth (hm ht) fun h0 => ?_
  have := hcross t ht
  simp only [Up, vol_up, Ac, line, h0, mul_zero] at this
  exact mul_ne_zero h.ne' (mul_ne_zero hr₀ (hq t ht).ne') this.symm

include o in
omit [T2Space F] [CompactSpace F] in
/-- A margin at the ends where the first coordinate is positive and the shadow is immersive. -/
theorem exists_endMargin (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {N : ℝ → ℂ} (hN : ContDiffOn ℝ ∞ N (Icc 0 1))
    (hre0 : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → 0 < (N t).re) :
    ∃ δ > (0 : ℝ), δ ≤ 1 / 20 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ≤ 8 * δ ∨ 1 - 8 * δ ≤ t → 0 < (N t).re) ∧
      ∀ p ∈ bandRect, p.1 ≤ δ ∨ 1 - δ ≤ p.1 →
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => (g p).1) bandRect p) := by
  obtain ⟨ε₁, hε₁, hflat₁⟩ := exists_pos_forall_injective_of_le (f := fun p => (g p).1)
    (contMDiff_fst.comp_contMDiffOn hg.smooth) (h := fun p => min p.1 (1 - p.1))
    (continuous_fst.min (continuous_const.sub continuous_fst)) fun p hp hle => by
      have he : p.1 = 0 ∨ p.1 = 1 := (min_le_iff.1 hle).imp (fun h => le_antisymm h hp.1.1)
        fun h => le_antisymm hp.1.2 (by linarith)
      have h := vol_end_ne_zero o hg hh hgood hp he
      rw [vol_up] at h
      exact injective_shadow_of_cross hg.smooth hp (right_ne_zero_of_mul h)
  obtain ⟨V₀, hV₀, hV₀eq⟩ := continuousOn_iff'.1
    (Complex.continuous_re.comp_continuousOn hN.continuousOn) (Ioi 0) isOpen_Ioi
  obtain ⟨ε₂, hε₂, hre'⟩ := exists_pos_forall_mem_of_le (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (h := fun t => min t (1 - t)) (continuous_id.min (continuous_const.sub continuous_id)) hV₀
    fun t ht hle => (hV₀eq.subset ⟨hre0 t ht ((min_le_iff.1 hle).imp
      (fun h => le_antisymm h ht.1) fun h => le_antisymm ht.2 (by linarith)), ht⟩).1
  obtain ⟨δ, hδ, hδ20, hδ₁, hδ₂⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 20 ∧ δ ≤ ε₁ ∧ 8 * δ ≤ ε₂ :=
    ⟨min (1 / 20) (min ε₁ (ε₂ / 8)), lt_min (by norm_num) (lt_min hε₁ (by linarith)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), by
        linarith [(min_le_right (1 / 20 : ℝ) (min ε₁ (ε₂ / 8))).trans (min_le_right _ _)]⟩
  have hre : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 8 * δ ∨ 1 - 8 * δ ≤ t → 0 < (N t).re := fun t ht h =>
    (hV₀eq.superset ⟨hre' t ht (min_le_iff.2 (h.imp (fun h => h.trans hδ₂)
      fun h => by linarith)), ht⟩).1
  exact ⟨δ, hδ, hδ20, hre, fun p hp h => hflat₁ p hp (min_le_iff.2 (h.imp (fun h => h.trans hδ₁)
    fun h => by linarith))⟩

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F] in
/-- The differential on the core of coordinates about an arc composed with a map affine across
the core. -/
theorem mfderivWithin_tube_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : V × F → F} {c : ℝ → V} {γ : ℝ → F × ℝ} (hP : IsMotion P) (hc : ContDiff ℝ ∞ c)
    (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ γ (Icc 0 1)) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {C₁ M₁ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hp : (t, σ t) ∈ bandRect) (hC : DifferentiableAt ℝ C₁ t)
    (hM : DifferentiableAt ℝ M₁ t) (hz : (C₁ t).1 ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel
        (fun q : ℝ × ℝ => tubeMap P c γ (C₁ q.1 + (q.2 - σ q.1) • M₁ q.1)) bandRect (t, σ t) ∧
      ∀ v : ℝ × ℝ, (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel
          (fun q : ℝ × ℝ => tubeMap P c γ (C₁ q.1 + (q.2 - σ q.1) • M₁ q.1)) bandRect (t, σ t) v :
            Vec3) =
        tubeDiff P c γ (C₁ t) (v.1 • deriv C₁ t + (v.2 - deriv σ t * v.1) • M₁ t) := by
  have hCd := HasFDerivAt.comp (g := C₁) (f := fun q : ℝ × ℝ => q.1) (t, σ t)
    hC.hasDerivAt.hasFDerivAt hasFDerivAt_fst
  have hMd : DifferentiableAt ℝ (fun q : ℝ × ℝ => M₁ q.1) (t, σ t) :=
    hM.comp (f := fun q : ℝ × ℝ => q.1) (t, σ t) differentiableAt_fst
  have hbd : HasFDerivAt (fun q : ℝ × ℝ => q.2 - σ q.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - deriv σ t • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, σ t) :=
    hasFDerivAt_snd.sub
      ((hσ.differentiable (by simp) t).hasDerivAt.comp_hasFDerivAt (t, σ t) hasFDerivAt_fst)
  have hinD := hCd.add (hbd.smul hMd.hasFDerivAt)
  have hnhds : tubeDom ∈ 𝓝 (C₁ t) := prod_mem_nhds (Icc_mem_nhds hz.1 hz.2) univ_mem
  have hT : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (tubeMap P c γ)
      (C₁ t + (σ t - σ t) • M₁ t) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (tubeMap P c γ)
        (C₁ t)) := by
    rw [sub_self, zero_smul, add_zero]
    exact (((contMDiffOn_tubeMap hP hc hγ).contMDiffAt hnhds).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hTw := hT.comp_hasMFDerivWithinAt (f := fun q : ℝ × ℝ => C₁ q.1 + (q.2 - σ q.1) • M₁ q.1)
    (t, σ t) hinD.hasMFDerivAt.hasMFDerivWithinAt (s := bandRect)
  refine ⟨hTw.mdifferentiableWithinAt, fun v => ?_⟩
  rw [tubeDiff, mfderivWithin_of_mem_nhds hnhds]
  refine (DFunLike.congr_fun
    (hTw.mfderivWithin (uniqueDiffOn_rect _ hp).uniqueMDiffWithinAt) v).trans ?_
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (tubeMap P c γ) (C₁ t)) ?_
  simp
  rfl

/-- A mixture of two images of a vector in the coordinates of a frame. -/
theorem mix_combination (k s a x y : ℝ) (v : ℝ × ℝ) (A B C : Vec3) :
    (1 - k) • (v.1 • (A - s • (a • A + x • B + y • C)) + v.2 • (a • A + x • B + y • C)) +
        k • (v.1 • A + ((v.2 - s * v.1) * x) • B + ((v.2 - s * v.1) * y) • C) =
      (v.1 + (v.2 - s * v.1) * ((1 - k) * a)) • A + ((v.2 - s * v.1) * x) • B +
        ((v.2 - s * v.1) * y) • C := by
  module

/-- A sheared combination of two plane vectors with nonzero determinant vanishes only at zero. -/
theorem eq_zero_of_shear {s r a₁ a₂ m₁ m₂ : ℝ} {v : ℝ × ℝ} (hd : a₁ * m₂ - a₂ * m₁ ≠ 0)
    (h₁ : (v.1 + (v.2 - s * v.1) * r) * a₁ + (v.2 - s * v.1) * m₁ = 0)
    (h₂ : (v.1 + (v.2 - s * v.1) * r) * a₂ + (v.2 - s * v.1) * m₂ = 0) : v = 0 := by
  have ha : v.1 + (v.2 - s * v.1) * r = 0 := (mul_eq_zero.1 (by
    linear_combination m₂ * h₁ - m₁ * h₂ :
    (v.1 + (v.2 - s * v.1) * r) * (a₁ * m₂ - a₂ * m₁) = 0)).resolve_right hd
  have hb : v.2 - s * v.1 = 0 := (mul_eq_zero.1 (by
    linear_combination a₁ * h₂ - a₂ * h₁ :
    (v.2 - s * v.1) * (a₁ * m₂ - a₂ * m₁) = 0)).resolve_right hd
  rw [hb, zero_mul, add_zero] at ha
  exact Prod.ext ha (by simpa [ha] using hb)

include o in
/-- **A band whose core has immersed shadow and whose ends have one sign is untwisted.** -/
theorem isUntwistedBand_of_immersed (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσm : MapsTo σ (Icc 0 1) (Icc (-1) 1))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, shadowVelocity (fun u => (g (u, σ u)).1) t ≠ 0)
    (hsign : 0 < vol o (g (0, σ 0)).1 (bandVel g (0, σ 0)) (bandAcross g (0, σ 0)) (0, 1) *
      vol o (g (1, σ 1)).1 (bandVel g (1, σ 1)) (bandAcross g (1, σ 1)) (0, 1)) :
    IsUntwistedBand (𝓡∂ 2) g := by
  classical
  obtain ⟨N₀, P, c, N, α, hP, hc, hN, hN0, hre0, hflat₀, hvel, hne, hα⟩ :=
    exists_coreFrame o hg hh hgood hσ hσm himm hsign
  set line : ℝ → ℝ × ℝ := fun t => (t, σ t)
  have hl : ContDiff ℝ ∞ line := contDiff_id.prodMk hσ
  have hm : MapsTo line (Icc 0 1) bandRect := fun t ht => ⟨ht, hσm ht⟩
  set γ : ℝ → F × ℝ := fun t => g (line t)
  have hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ γ (Icc 0 1) :=
    hg.smooth.comp hl.contMDiff.contMDiffOn hm
  set Av : ℝ → Vec3 := fun t => arcVelocity γ t
  set n : ℝ → Vec3 := fun t => (pushVec P (γ t).1 (c t), (0 : ℝ))
  set Up : Vec3 := (0, 1)
  -- the tube
  obtain ⟨η₀, hη₀, htimm, htinj⟩ := exists_tubeWidth hP hc hγ o
    (fun s hs t ht e => congrArg Prod.fst (hg.injOn (hm hs) (hm ht) e)) hne
  -- the margin at the ends
  obtain ⟨δ, hδ, hδ20, hre, hflat₁⟩ := exists_endMargin o hg hh hgood hN hre0
  -- the middle and what is kept out of it
  set mid : Set ℝ := Icc (2 * δ) (1 - 2 * δ)
  have hmidI : mid ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set strip : Set (ℝ × ℝ) := bandRect ∩ {p | p.1 ≤ δ ∨ 1 - δ ≤ p.1}
  have hstrip : IsCompact (g '' strip) := ((isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst))).image_of_continuousOn
        (hg.smooth.continuousOn.mono inter_subset_left)
  have hint : ∀ p ∈ bandRect, ¬(p.1 = 0 ∨ p.1 = 1) → (𝓡∂ 2).IsInteriorPoint (g p).1 :=
    fun p hp h => ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb =>
      h ((hg.boundary_iff p hp).1 (TangleStack.mem_boundary_prod_real_iff.2 hb))
  have : Nonempty (F × ℝ) := ⟨γ 0⟩
  obtain ⟨K, j, π, W, U, hj, hU, hKU, hW, hjU, -, -, hπ, hπj⟩ :=
    Skein.OtherBridge.exists_embedding_retraction (I := thickeningModel) (K := γ '' mid)
      (isCompact_Icc.image_of_continuousOn
        (hγ.continuousOn.mono fun t ht => Ioo_subset_Icc_self (hmidI ht))) (by
      rintro _ ⟨t, ht, rfl⟩
      refine (thickeningModel.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
      rcases (hg.boundary_iff _ (hm (Ioo_subset_Icc_self (hmidI ht)))).1 hb with e | e
      exacts [(hmidI ht).1.ne' e, (hmidI ht).2.ne e])
  set W₀ : Set (F × ℝ) := (U ∩ Prod.fst ⁻¹' {x | (𝓡∂ 2).IsInteriorPoint x}) ∩ (g '' strip)ᶜ
  have hW₀ : IsOpen W₀ := (hU.inter (((𝓡∂ 2).isOpen_interior (M := F) (n := ∞)
    (by simp)).preimage continuous_fst)).inter hstrip.isClosed.isOpen_compl
  set ker : Set ℝ := Icc (8 * δ) (1 - 8 * δ)
  have hker : ker ⊆ mid := Icc_subset_Icc (by linarith) (by linarith)
  have hkerI : ∀ t ∈ ker, t ∈ Icc (0 : ℝ) 1 := fun t ht => Ioo_subset_Icc_self (hmidI (hker ht))
  have hγW₀ : ∀ t ∈ ker, γ t ∈ W₀ := by
    refine fun t ht => ⟨⟨hKU ⟨t, hker ht, rfl⟩, hint _ (hm (hkerI t ht)) ?_⟩, ?_⟩
    · rintro (e | e)
      exacts [(hmidI (hker ht)).1.ne' e, (hmidI (hker ht)).2.ne e]
    · rintro ⟨p, ⟨hp, hp'⟩, e⟩
      have e' : p.1 = t := congrArg Prod.fst (hg.injOn hp (hm (hkerI t ht)) e)
      rcases hp' with h | h <;> linarith [ht.1, ht.2]
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), ∀ t ∈ ker, tubeMap P c γ (t, y) ∈ W₀ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hd : tubeDom ∈ 𝓝 ((t, (0 : ℝ × ℝ))) :=
      prod_mem_nhds (Icc_mem_nhds (hmidI (hker ht)).1 (hmidI (hker ht)).2) univ_mem
    have hc' : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => tubeMap P c γ (z.2, z.1)) (0, t) :=
      ContinuousAt.comp (g := tubeMap P c γ) (f := fun z : (ℝ × ℝ) × ℝ => (z.2, z.1))
        ((contMDiffOn_tubeMap hP hc hγ).continuousOn.continuousAt hd)
        (continuous_snd.prodMk continuous_fst).continuousAt
    refine hc'.preimage_mem_nhds (hW₀.mem_nhds ?_)
    show tubeMap P c γ (t, 0, 0) ∈ W₀
    rw [tubeMap_zero hP]
    exact hγW₀ t ht
  obtain ⟨η₁, hη₁, hη₁W⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨C, M, hC, hM, hCline, hMline, hCin, hCnear, hCinj, hLI, hdet⟩ :=
    exists_unwinding hN hN0 hδ hδ20 (lt_min hη₀ hη₁) hre
  have hC01 : ∀ v, ∀ t ∈ Icc (0 : ℝ) 1, C (v, t) ∈ tubeDom := by
    refine fun v t ht => ⟨?_, trivial⟩
    by_cases h : t ∈ Ioo (8 * δ) (1 - 8 * δ)
    · exact hkerI _ (Ioo_subset_Icc_self (hCin v t h))
    · rw [hCline v t (.inr h)]
      exact ht
  have hCmid : ∀ v, ∀ t ∈ mid, (C (v, t)).1 ∈ Ioo (0 : ℝ) 1 := fun v t ht => by
    by_cases h : t ∈ Ioo (8 * δ) (1 - 8 * δ)
    · exact hmidI (hker (Ioo_subset_Icc_self (hCin v t h)))
    · rw [hCline v t (.inr h)]
      exact hmidI ht
  have hCW₀ : ∀ v t, t ∈ Ioo (8 * δ) (1 - 8 * δ) → tubeMap P c γ (C (v, t)) ∈ W₀ := by
    intro v t ht
    have h := hCnear v t
    refine hη₁W (y := (C (v, t)).2) ?_ _ (Ioo_subset_Icc_self (hCin v t ht))
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (h.1.trans_le (min_le_right _ _)) (h.2.trans_le (min_le_right _ _))
  have hCbox : ∀ v, ∀ t ∈ Icc (0 : ℝ) 1, C (v, t) ∈ tubeDom ∧ |(C (v, t)).2.1| ≤ η₀ ∧
      |(C (v, t)).2.2| ≤ η₀ := fun v t ht => ⟨hC01 v t ht,
    ((hCnear v t).1.trans_le (min_le_left _ _)).le, ((hCnear v t).2.trans_le (min_le_left _ _)).le⟩
  -- the family
  set ψ := plateau δ (2 * δ)
  set κ : ℝ → ℝ → ℝ := fun v t => Real.smoothTransition (4 * v) * plateau (3 * δ) (4 * δ) t
  set inner : ℝ → ℝ × ℝ → ℝ × ℝ × ℝ := fun v p =>
    C (v, p.1) + (p.2 - σ p.1) • M (v, p.1)
  set T : ℝ → ℝ × ℝ → F × ℝ := fun v p => tubeMap P c γ (inner v p)
  set mixv : ℝ → ℝ × ℝ → (Fin K → Vec3 × ℝ) := fun v p =>
    (1 - κ v p.1) • j (g p) + κ v p.1 • j (T v p)
  set G : ℝ → ℝ × ℝ → F × ℝ := fun u p =>
    if p.1 ∈ Ioo (2 * δ) (1 - 2 * δ) then π (mixv (Real.smoothTransition u) p) else g p with hGdef
  set Good : ℝ → ℝ × ℝ → Prop := fun v p =>
    g p ∈ U ∧ mixv v p ∈ W ∧ (inner v p).1 ∈ Ioo (0 : ℝ) 1
  set O : Set (ℝ × ℝ) :=
    interior {p | p ∈ bandRect → p.1 ∈ mid → ∀ v ∈ Icc (0 : ℝ) 1, Good v p}
  have hvI : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hgood' : ∀ p ∈ bandRect ∩ O, p.1 ∈ mid → ∀ u, Good (Real.smoothTransition u) p :=
    fun p hp hpm u => interior_subset hp.2 hp.1 hpm _ (hvI u)
  have hκ0 : ∀ v t, t ≤ 3 * δ ∨ 1 - 3 * δ ≤ t → κ v t = 0 := fun v t h => by
    simp only [κ, (plateau_eq_zero_iff (show 3 * δ < 4 * δ by linarith)).2 h, mul_zero]
  have hκ1 : ∀ v t, 1 / 4 ≤ v → t ∈ Icc (4 * δ) (1 - 4 * δ) → κ v t = 1 := fun v t hv ht => by
    simp only [κ, plateau_eq_one (show 3 * δ < 4 * δ by linarith) ht.1 ht.2,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * v by linarith), one_mul]
  have hTline : ∀ v t, T v (line t) = tubeMap P c γ (C (v, t)) := fun v t => by
    simp [T, inner, line]
  -- values on the line
  have hval : ∀ v, ∀ t ∈ mid, g (line t) ∈ U ∧
      (v ≤ 1 / 2 ∨ t ∉ Ioo (8 * δ) (1 - 8 * δ) → T v (line t) = g (line t)) ∧
      T v (line t) ∈ U ∧ mixv v (line t) = j (T v (line t)) := by
    intro v t ht
    have hgU : g (line t) ∈ U := hKU ⟨t, ht, rfl⟩
    have hst : v ≤ 1 / 2 ∨ t ∉ Ioo (8 * δ) (1 - 8 * δ) → T v (line t) = g (line t) := fun h => by
      rw [hTline, hCline v t h, tubeMap_zero hP]
    refine ⟨hgU, hst, ?_, ?_⟩
    all_goals by_cases h : v ≤ 1 / 2 ∨ t ∉ Ioo (8 * δ) (1 - 8 * δ)
    · rw [hst h]; exact hgU
    · rw [hTline]
      exact (hCW₀ v t (not_not.1 fun h' => h (.inr h'))).1.1
    · simp only [mixv, hst h, ← add_smul, sub_add_cancel, one_smul]
    · obtain ⟨hv, ht'⟩ := not_or.1 h
      rw [not_not] at ht'
      simp [mixv, line, hκ1 v t (by linarith) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩]
  have hmid_nhds : ∀ p : ℝ × ℝ, p.1 ∉ mid → p ∈ O := fun p hp =>
    mem_interior_iff_mem_nhds.2 (mem_of_superset
      ((isClosed_Icc.isOpen_compl.preimage continuous_fst).mem_nhds hp) fun z hz _ h => absurd h hz)
  have hψz : ∀ t, ψ t = 0 ↔ t ≤ δ ∨ 1 - δ ≤ t := fun t =>
    plateau_eq_zero_iff (show δ < 2 * δ by linarith)
  have hψmid : ∀ t, ψ t = 0 → t ∉ mid := fun t h hm' => by
    rcases (hψz t).1 h with h' | h' <;> linarith [hm'.1, hm'.2]
  have hsmall : ∀ {t : ℝ}, t ∈ mid → t ∈ Icc (0 : ℝ) 1 := fun ht => Ioo_subset_Icc_self (hmidI ht)
  set S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (bandRect ∩ Prod.fst ⁻¹' mid)
  have hinner : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => inner (φ z.1) z.2) S := fun φ hφ => by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (φ z.1, z.2.1) :=
      (hφ.comp contDiff_fst).prodMk contDiff_snd.fst
    exact (hC.comp h1).contDiffOn.add
      ((contDiff_snd.snd.sub (hσ.comp contDiff_snd.fst)).contDiffOn.smul
        (hM.comp h1.contDiffOn fun z hz => ⟨trivial, hz.2.1.1⟩))
  have hκs : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => κ (φ z.1) z.2.1 := fun φ hφ =>
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (hφ.comp contDiff_fst))).mul
      ((contDiff_plateau _ _).comp contDiff_snd.fst)
  have hjg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Fin K → Vec3 × ℝ) ∞
      (fun z : ℝ × ℝ × ℝ => j (g z.2)) S :=
    (hj.comp_contMDiffOn hg.smooth).comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2.1
  have hcore : ∀ p ∈ bandRect, p.2 = σ p.1 ∨ ψ p.1 = 0 → p ∈ O := by
    rintro p hp hz
    by_cases hpm : p.1 ∈ mid
    swap
    · exact hmid_nhds p hpm
    have hpl : p = line p.1 := Prod.ext rfl (hz.resolve_right fun h => hψmid _ h hpm)
    refine mem_interior_iff_mem_nhds.2 ?_
    suffices key : ∀ᶠ z in 𝓝 p, ∀ v ∈ Icc (0 : ℝ) 1, z ∈ bandRect → z.1 ∈ mid → Good v z from
      mem_of_superset key fun z hz h1 h2 v hv => hz v hv h1 h2
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun v _ => ?_
    have hsw : Tendsto (fun z : (ℝ × ℝ) × ℝ => (z.2, z.1)) (𝓝 (p, v)) (𝓝 (v, p)) :=
      (continuous_snd.prodMk continuous_fst).tendsto _
    suffices key : ∀ᶠ z in 𝓝[S] (v, p), Good z.1 z.2 from
      (hsw.eventually (eventually_nhdsWithin_iff.1 key)).mono fun z hz h1 h2 =>
        hz ⟨trivial, h1, h2⟩
    have hvS : (v, p) ∈ S := ⟨trivial, hp, hpm⟩
    obtain ⟨hgU, -, hTU, hmx⟩ := hval v p.1 hpm
    rw [← hpl] at hgU hTU hmx
    have hi : inner v p = C (v, p.1) := by
      rw [hpl]
      simp [inner, line]
    have e1 : ∀ᶠ z in 𝓝[S] (v, p), g z.2 ∈ U :=
      (hg.smooth.continuousOn.comp continuousOn_snd (fun z hz => hz.2.1) (v, p) hvS).eventually_mem
        (hU.mem_nhds hgU)
    have hc3 := ((hinner (fun v => v) contDiff_id).continuousOn) (v, p) hvS
    have e3 : ∀ᶠ z in 𝓝[S] (v, p), (inner z.1 z.2).1 ∈ Ioo (0 : ℝ) 1 :=
      (continuous_fst.continuousAt.comp_continuousWithinAt hc3).eventually_mem
        (isOpen_Ioo.mem_nhds (by show (inner v p).1 ∈ _; rw [hi]; exact hCmid v p.1 hpm))
    have hTc : ContinuousWithinAt (fun z : ℝ × ℝ × ℝ => T z.1 z.2) S (v, p) := by
      refine ContinuousAt.comp_continuousWithinAt (g := tubeMap P c γ) ?_ hc3
      have hmem : (inner v p).1 ∈ Ioo (0 : ℝ) 1 := by rw [hi]; exact hCmid v p.1 hpm
      exact (contMDiffOn_tubeMap hP hc hγ).continuousOn.continuousAt
        (prod_mem_nhds (Icc_mem_nhds hmem.1 hmem.2) univ_mem)
    have hk := ((hκs (fun v => v) contDiff_id).continuous).continuousWithinAt (s := S) (x := (v, p))
    have e2 : ∀ᶠ z in 𝓝[S] (v, p), mixv z.1 z.2 ∈ W :=
      ((continuousWithinAt_const.sub hk).smul (hjg.continuousOn _ hvS) |>.add
        (hk.smul (hj.continuous.continuousAt.comp_continuousWithinAt hTc))).eventually_mem
          (hW.mem_nhds (by
            show mixv v p ∈ W
            rw [hmx]
            exact hjU (mem_image_of_mem j hTU)))
    filter_upwards [e1, e2, e3] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hrest : ∀ u, ∀ p ∈ bandRect ∩ O, p.1 < 3 * δ ∨ 1 - 3 * δ < p.1 → G u p = g p := by
    intro u p hp h
    by_cases hA' : p.1 ∈ Ioo (2 * δ) (1 - 2 * δ)
    · simp only [G, if_pos hA', mixv, hκ0 _ _ (h.imp le_of_lt le_of_lt), sub_zero, one_smul,
        zero_smul, add_zero]
      exact hπj _ (hgood' p hp (Ioo_subset_Icc_self hA') u).1
    · simp only [G, if_neg hA']
  have hout : ∀ u, ∀ p ∈ bandRect ∩ O, p.1 ∉ Ioo (2 * δ) (1 - 2 * δ) →
      G u =ᶠ[𝓝[bandRect] p] g := by
    intro u p hp h
    have hs : p.1 < 3 * δ ∨ 1 - 3 * δ < p.1 := by
      rcases not_and_or.1 h with h | h
      · exact .inl (by linarith [not_lt.1 h])
      · exact .inr (by linarith [not_lt.1 h])
    have ho : IsOpen {z : ℝ × ℝ | z.1 < 3 * δ ∨ 1 - 3 * δ < z.1} :=
      (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const continuous_fst)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((ho.inter isOpen_interior).mem_nhds ⟨hs, hp.2⟩)] with z hz hz'
    exact hrest u z ⟨hz, hz'.2⟩ hz'.1
  have hψA : ∀ t, ψ t = 0 → t ∉ Ioo (2 * δ) (1 - 2 * δ) := fun t h h' =>
    hψmid t h (Ioo_subset_Icc_self h')
  have hendψ : ∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 → ψ p.1 = 0 := fun p h => (hψz _).2 <| by
    rcases h with h | h <;> rw [h]
    exacts [.inl hδ.le, .inr (by linarith)]
  have hGout : ∀ u p, p.1 ∉ Ioo (2 * δ) (1 - 2 * δ) → G u p = g p := fun u p h => if_neg h
  -- smoothness
  set S' : Set (ℝ × ℝ × ℝ) := univ ×ˢ (bandRect ∩ O)
  have hGs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => G z.1 z.2) S' := by
    rintro ⟨u, p⟩ ⟨-, hp, hpO⟩
    by_cases hA' : p.1 ∈ Ioo (2 * δ) (1 - 2 * δ)
    · have hoA : IsOpen {z : ℝ × ℝ × ℝ | z.2.1 ∈ Ioo (2 * δ) (1 - 2 * δ)} :=
        isOpen_Ioo.preimage continuous_snd.fst
      set SA : Set (ℝ × ℝ × ℝ) := S' ∩ {z | z.2.1 ∈ Ioo (2 * δ) (1 - 2 * δ)}
      have hsub : SA ⊆ S := fun z hz => ⟨trivial, hz.1.2.1, Ioo_subset_Icc_self hz.2⟩
      have hGd' : ∀ z ∈ SA, Good (Real.smoothTransition z.1) z.2 := fun z hz =>
        hgood' z.2 hz.1.2 (Ioo_subset_Icc_self hz.2) z.1
      have hTs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
          (fun z : ℝ × ℝ × ℝ => T (Real.smoothTransition z.1) z.2) SA :=
        (contMDiffOn_tubeMap hP hc hγ).comp
          ((hinner _ Real.smoothTransition.contDiff).mono hsub).contMDiffOn
          fun z hz => ⟨Ioo_subset_Icc_self (hGd' z hz).2.2, trivial⟩
      have hks := ((hκs _ Real.smoothTransition.contDiff).contMDiff.contMDiffOn (s := SA))
      have hmix : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Fin K → Vec3 × ℝ) ∞
          (fun z : ℝ × ℝ × ℝ => mixv (Real.smoothTransition z.1) z.2) SA :=
        ((contMDiffOn_const.sub hks).smul (hjg.mono hsub)).add
          (hks.smul (hj.comp_contMDiffOn hTs))
      have hall : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
          (fun z : ℝ × ℝ × ℝ => π (mixv (Real.smoothTransition z.1) z.2)) SA :=
        hπ.comp hmix fun z hz => (hGd' z hz).2.1
      refine (((hall _ ⟨⟨trivial, hp, hpO⟩, hA'⟩).congr_of_eventuallyEq ?_
        (if_pos hA')).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hoA.mem_nhds hA'))))
      exact eventually_nhdsWithin_of_forall fun z hz => if_pos hz.2
    · have hg' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => g z.2) S' :=
        hg.smooth.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2.1
      refine (hg' (u, p) ⟨trivial, hp, hpO⟩).congr_of_eventuallyEq ?_ (hGout u p hA')
      have ho : IsOpen {z : ℝ × ℝ × ℝ | z.2.1 < 3 * δ ∨ 1 - 3 * δ < z.2.1} :=
        (isOpen_lt continuous_snd.fst continuous_const).union
          (isOpen_lt continuous_const continuous_snd.fst)
      have hs : p.1 < 3 * δ ∨ 1 - 3 * δ < p.1 := by
        rcases not_and_or.1 hA' with h | h
        · exact .inl (by linarith [not_lt.1 h])
        · exact .inr (by linarith [not_lt.1 h])
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hs)]
        with z hz hz'
      exact hrest z.1 z.2 hz.2 hz'
  -- the differential on the line
  have hD : ∀ u, ∀ t ∈ Ioo (2 * δ) (1 - 2 * δ), ∃ r : ℝ, ∀ v : ℝ × ℝ,
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (G u) bandRect (line t) v : Vec3) =
        tubeDiff P c γ (C (Real.smoothTransition u, t))
          ((v.1 + (v.2 - deriv σ t * v.1) * r) •
              deriv (fun s => C (Real.smoothTransition u, s)) t +
            (v.2 - deriv σ t * v.1) • M (Real.smoothTransition u, t)) := by
    intro u t ht
    set v₀ := Real.smoothTransition u
    have htm : t ∈ mid := Ioo_subset_Icc_self ht
    have ht1 := hsmall htm
    have hp := hm ht1
    have hpO : line t ∈ O := hcore _ hp (.inl rfl)
    obtain ⟨hgU, hst, hTU, hmx⟩ := hval v₀ t htm
    -- the inner map
    have hi : inner v₀ (line t) = C (v₀, t) := by simp [inner, line]
    obtain ⟨hTd', hDT'⟩ := mfderivWithin_tube_line (σ := σ) hP hc hγ hσ (C₁ := fun s => C (v₀, s))
      (M₁ := fun s => M (v₀, s)) hp
      ((hC.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t)
      (((hM.contDiffAt (prod_mem_nhds univ_mem (Icc_mem_nhds (hmidI htm).1 (hmidI htm).2))
        ).differentiableAt (by simp)).comp (f := fun s : ℝ => (v₀, s)) t
          ((differentiableAt_const v₀).prodMk differentiableAt_id))
      (hi ▸ (hgood' _ ⟨hp, hpO⟩ htm u).2.2)
    have hTd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (T v₀) bandRect (line t) := hTd'
    have hDT : ∀ v : ℝ × ℝ,
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (T v₀) bandRect (line t) v : Vec3) =
          tubeDiff P c γ (C (v₀, t)) (v.1 • deriv (fun s => C (v₀, s)) t +
            (v.2 - deriv σ t * v.1) • M (v₀, t)) := hDT'
    have hGeq : G u =ᶠ[𝓝[bandRect] line t] fun q => π (mixv v₀ q) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioo.preimage continuous_fst).mem_nhds (show (line t).1 ∈ _ from ht))] with q hq
      exact if_pos hq
    by_cases hX : 1 / 4 < v₀ ∧ t ∈ Ioo (5 * δ) (1 - 5 * δ)
    · refine ⟨0, fun v => ?_⟩
      have hGT : G u =ᶠ[𝓝[bandRect] line t] T v₀ := by
        filter_upwards [hGeq, hTd.continuousWithinAt (hU.mem_nhds hTU),
          mem_nhdsWithin_of_mem_nhds ((isOpen_Ioo.preimage continuous_fst).mem_nhds
            (show (line t).1 ∈ Ioo (5 * δ) (1 - 5 * δ) from hX.2))] with q h1 h2 h3
        rw [h1]
        simp only [mixv, hκ1 v₀ q.1 hX.1.le ⟨by linarith [h3.1], by linarith [h3.2]⟩, sub_self,
          zero_smul, one_smul, zero_add]
        exact hπj _ h2
      rw [hGT.mfderivWithin_eq (hGT.eq_of_nhdsWithin hp)]
      refine (hDT v).trans ?_
      rw [mul_zero, add_zero]
    · -- the line has not moved here
      have hY : v₀ ≤ 1 / 4 ∨ t ∉ Ioo (5 * δ) (1 - 5 * δ) := (not_and_or.1 hX).imp_left not_lt.1
      have hY' : v₀ ≤ 1 / 2 ∨ t ∉ Icc (8 * δ) (1 - 8 * δ) :=
        hY.imp (fun h => by linarith) fun h h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩
      have hCt : C (v₀, t) = (t, 0, 0) :=
        hCline v₀ t (hY'.imp_right fun h h' => h (Ioo_subset_Icc_self h'))
      have hC' : deriv (fun s => C (v₀, s)) t = (1, 0, 0) := by
        have he : (fun s => C (v₀, s)) =ᶠ[𝓝 t] fun s => (s, 0, 0) := by
          rcases hY' with h | h
          · exact Eventually.of_forall fun s => hCline v₀ s (.inl h)
          · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with s hs
            exact hCline v₀ s (.inr fun h' => hs (Ioo_subset_Icc_self h'))
        rw [he.deriv_eq]
        exact ((hasDerivAt_id t).prodMk
          ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ)))).deriv
      have hM' : M (v₀, t) = (0, (N t).re, (N t).im) := hMline v₀ t ht1 hY
      refine ⟨(1 - κ v₀ t) * α t, fun v => ?_⟩
      rw [hGeq.mfderivWithin_eq (hGeq.eq_of_nhdsWithin hp)]
      refine (mfderivWithin_mix hj hW hπ hU hjU hπj (κ := fun q => κ v₀ q.1)
        (uniqueDiffOn_rect _ hp)
        ((((hκs (fun _ => v₀) contDiff_const).comp
          ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable (by simp)
            ).differentiableAt.differentiableWithinAt)
        ((hg.smooth _ hp).mdifferentiableWithinAt (by simp)) hTd
        (hst (hY'.imp_right fun h h' => h (Ioo_subset_Icc_self h'))) hgU v).trans ?_
      have hw : ∀ a b : ℝ, a • ((1, 0, 0) : ℝ × ℝ × ℝ) + b • ((0, (N t).re, (N t).im) : ℝ × ℝ × ℝ) =
          (a, b * (N t).re, b * (N t).im) := fun a b => by simp
      rw [hDT v, band_apply g (line t) v, hC', hM', hCt, hw, hw, tubeDiff_zero hP hc hγ ht1,
        tubeDiff_zero hP hc hγ ht1, hvel t ht1 |> eq_sub_of_add_eq ∘ Eq.symm]
      have e : bandAcross g (t, σ t) = α t • Av t + (N t).re • n t + (N t).im • Up := hα t ht1
      simp only [show line t = (t, σ t) from rfl, e, Av, n, Up]
      exact mix_combination _ _ _ _ _ _ _ _ _
  -- the conditions
  have hGd : ∀ u, ∀ p ∈ bandRect, p.2 = σ p.1 ∨ ψ p.1 = 0 →
      p.1 ∉ Ioo (2 * δ) (1 - 2 * δ) →
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (G u) bandRect p =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p := fun u p hp hz h =>
    (hout u p ⟨hp, hcore p hp hz⟩ h).mfderivWithin_eq (hGout u p h)
  have hGline : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1,
      G u (line t) = tubeMap P c γ (C (Real.smoothTransition u, t)) := by
    intro u t ht
    by_cases hA' : t ∈ Ioo (2 * δ) (1 - 2 * δ)
    · obtain ⟨-, -, hTU, hmx⟩ := hval (Real.smoothTransition u) t (Ioo_subset_Icc_self hA')
      rw [← hTline]
      exact (if_pos hA').trans ((congrArg π hmx).trans (hπj _ hTU))
    · rw [hGout u _ hA', hCline _ t (.inr fun h => hA' ⟨by linarith [h.1], by linarith [h.2]⟩),
        tubeMap_zero hP]
  have hzline : ∀ {p : ℝ × ℝ}, p ∈ bandRect → p.2 = σ p.1 ∨ ψ p.1 = 0 →
      p.1 ∈ Ioo (2 * δ) (1 - 2 * δ) → p = line p.1 := fun {p} _ hz hA' =>
    Prod.ext rfl (hz.resolve_right fun h => hψA _ h hA')
  refine isUntwistedBand_of_core_family hg hσ hσm (contDiff_plateau δ (2 * δ))
    (fun t => (plateau_mem _ _ t).1) (hendψ (0, 0) (.inl rfl)) (hendψ (1, 0) (.inr rfl))
    (G := G) isOpen_interior hcore hGs (fun p hp => ?_)
    (fun u p _ he => hGout u p (hψA _ (hendψ p he))) (fun u _ p hp hz => ?_) (fun u _ => ?_)
    (fun u _ p hp hz hb => ?_) (fun u _ p hp he => ?_) (fun p hp hz => ?_)
  · by_cases hA' : p.1 ∈ Ioo (2 * δ) (1 - 2 * δ)
    · have hκ : κ 0 p.1 = 0 := by simp [κ]
      simp only [G, if_pos hA', mixv, Real.smoothTransition.zero, hκ, sub_zero, one_smul,
        zero_smul, add_zero]
      exact hπj _ (hgood' p hp (Ioo_subset_Icc_self hA') 0).1
    · exact hGout 0 p hA'
  · by_cases hA' : p.1 ∈ Ioo (2 * δ) (1 - 2 * δ)
    · rw [hzline hp hz hA']
      obtain ⟨r, hr⟩ := hD u p.1 hA'
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have e := (hr v).symm.trans hv
      obtain ⟨hd, h1, h2⟩ := hCbox (Real.smoothTransition u) p.1 hp.1
      have e' := htimm _ hd h1 h2 (e.trans (map_zero _).symm)
      obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 (hLI _ p.1 hp.1) _ _ e'
      rw [hb, zero_mul, add_zero] at ha
      refine Prod.ext ha ?_
      show v.2 = (0 : ℝ)
      simpa [ha] using hb
    · rw [hGd u p hp hz hA']
      exact hg.immersion p hp
  · rintro p ⟨hp, hzp⟩ z ⟨hz, hzz⟩ e
    -- a point away from the kinks has the value of the band
    have key : ∀ {p : ℝ × ℝ}, p ∈ bandRect → (p.2 = σ p.1 ∨ ψ p.1 = 0) →
        ¬(p.2 = σ p.1) → G u p = g p ∧ p ∈ strip := fun {p} hp hz hne =>
      ⟨hGout u p (hψA _ (hz.resolve_left hne)), hp, (hψz _).1 (hz.resolve_left hne)⟩
    have cmp : ∀ {p z : ℝ × ℝ}, p ∈ bandRect → z ∈ bandRect → p.2 = σ p.1 →
        (G u z = g z ∧ z ∈ strip) → G u p = G u z → p = z := by
      intro p z hp hz hl' hzs e
      have hpl : p = line p.1 := Prod.ext rfl hl'
      rw [hpl, hGline u p.1 hp.1, hzs.1] at e
      by_cases hk : p.1 ∈ Ioo (8 * δ) (1 - 8 * δ)
      · exact absurd ⟨z, hzs.2, e.symm⟩ (hCW₀ _ p.1 hk).2
      · rw [hCline _ _ (.inr hk), tubeMap_zero hP] at e
        exact hpl.trans (hg.injOn (hm hp.1) hz e)
    by_cases h₁ : p.2 = σ p.1
    · by_cases h₂ : z.2 = σ z.1
      · have hpl : p = line p.1 := Prod.ext rfl h₁
        have hzl : z = line z.1 := Prod.ext rfl h₂
        rw [hpl, hzl, hGline u _ hp.1, hGline u _ hz.1] at e
        have := hCinj _ (htinj (hCbox _ _ hp.1) (hCbox _ _ hz.1) e)
        rw [hpl, hzl, this]
      · exact cmp hp hz h₁ (key hz hzz h₂) e
    · by_cases h₂ : z.2 = σ z.1
      · exact (cmp hz hp h₂ (key hp hzp h₁) e.symm).symm
      · exact hg.injOn hp hz ((key hp hzp h₁).1.symm.trans (e.trans (key hz hzz h₂).1))
  · by_cases hA' : p.1 ∈ Ioo (2 * δ) (1 - 2 * δ)
    · exfalso
      rw [hzline hp hz hA', hGline u p.1 hp.1] at hb
      have hi : (𝓡∂ 2).IsInteriorPoint (tubeMap P c γ (C (Real.smoothTransition u, p.1))).1 := by
        by_cases hk : p.1 ∈ Ioo (8 * δ) (1 - 8 * δ)
        · exact (hCW₀ _ p.1 hk).1.2
        · rw [hCline _ _ (.inr hk), tubeMap_zero hP]
          refine hint _ (hm hp.1) ?_
          rintro (h | h) <;> change p.1 = _ at h <;> linarith [hA'.1, hA'.2]
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
        (TangleStack.mem_boundary_prod_real_iff.1 hb) hi
    · rw [hGout u p hA'] at hb
      exact (hg.boundary_iff p hp).1 hb
  · have h := hψA _ (hendψ p he)
    rw [show bandVel (G u) p = bandVel g p from
      DFunLike.congr_fun (hGd u p hp (.inr (hendψ p he)) h) _]
    exact hgood p hp he
  · by_cases hA' : p.1 ∈ Ioo (2 * δ) (1 - 2 * δ)
    · have hpO := hcore p hp hz
      rw [hzline hp hz hA']
      obtain ⟨r, hr⟩ := hD 1 p.1 hA'
      rw [Real.smoothTransition.one] at hr
      have hGd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (G 1) bandRect p := by
        have h := ((hGs.comp (f := fun q : ℝ × ℝ => ((1 : ℝ), q))
          (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
          (fun q hq => (⟨trivial, hq⟩ : ((1 : ℝ), q) ∈ S'))) p ⟨hp, hpO⟩).mdifferentiableWithinAt
            (n := ∞) (by simp)
        exact h.mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hpO)))
      rw [hzline hp hz hA'] at hGd1
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have e := DFunLike.congr_fun (((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ))
        (G 1 (line p.1))).comp_hasMFDerivWithinAt (line p.1) hGd1.hasMFDerivWithinAt).mfderivWithin
          (uniqueDiffOn_rect _ (hm hp.1)).uniqueMDiffWithinAt) v
      have e' :
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (G 1) bandRect (line p.1) v : Vec3).1 = 0 :=
        e.symm.trans hv
      rw [hr v] at e'
      obtain ⟨hd, h1, h2⟩ := hCbox 1 p.1 hp.1
      obtain ⟨hw1, hw2⟩ := eq_zero_of_tubeDiff_fst hP hc hγ hd (htimm _ hd h1 h2) e'
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hw1 hw2
      exact eq_zero_of_shear (hdet p.1 hp.1) hw1 hw2
    · have he := hout 1 p ⟨hp, hcore p hp hz⟩ hA'
      show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Prod.fst ∘ G 1) bandRect p)
      rw [Filter.EventuallyEq.mfderivWithin_eq (he.fun_comp Prod.fst)
        (congrArg Prod.fst (hGout 1 p hA'))]
      rcases hz with hz | hz
      · rw [show p = line p.1 from Prod.ext rfl hz]
        refine hflat₀ p.1 hp.1 (hre p.1 hp.1 ?_)
        simp only [mem_Ioo, not_and_or, not_lt] at hA'
        exact hA'.imp (fun h => by linarith) fun h => by linarith
      · exact hflat₁ p hp ((hψz _).1 hz)

include o in
/-- **A band with a normal is untwisted.** -/
theorem isUntwistedBand_of_isNormal
    (hg : IsBandSystem thickeningModel (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) ![g])
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {s₀ s₁ : ℝ} (h₀ : s₀ ∈ Icc (-1 : ℝ) 1) (h₁ : s₁ ∈ Icc (-1 : ℝ) 1)
    {w : ℝ → Vec3} (hw : IsNormal g (levelLine s₀ s₁) w) : IsUntwistedBand (𝓡∂ 2) g := by
  have hR : IsRectBand (𝓡∂ 2) g := isBandSystem_single_iff.1 hg
  set σ := levelLine s₀ s₁
  have hσ : ContDiff ℝ ∞ σ :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have hσm : MapsTo σ (Icc 0 1) (Icc (-1) 1) := fun t ht =>
    (convex_Icc (-1 : ℝ) 1) h₀ h₁ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  obtain ⟨G, hGs, hGb, hG0, hGe, hGi⟩ := exists_immersed_deformation hR hh hgood hσ hσm
  have hval : ∀ u, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G u p = g p := fun u p hp he =>
    (hGe u p hp he).eq_of_nhdsWithin hp
  have hder : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (G 1) bandRect p =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p := fun p hp he =>
    (hGe 1 p hp he).mfderivWithin_eq (hval 1 p hp he)
  have hvel : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      bandVel (G 1) p = bandVel g p ∧ bandAcross (G 1) p = bandAcross g p := fun p hp he =>
    ⟨DFunLike.congr_fun (hder p hp he) _, DFunLike.congr_fun (hder p hp he) _⟩
  refine isUntwistedBand_of_deformation hGs (fun u _ => hGb u) (fun u _ => hval u)
    (fun p _ => hG0 p) (isUntwistedBand_of_immersed o (hGb 1) (fun p hp q hq e he => ?_)
      (fun p hp he => ?_) hσ hσm hGi ?_)
  · rw [hval 1 p hp he, hval 1 q hq (e ▸ he)]
    exact hh p hp q hq e he
  · rw [(hvel p hp he).1]
    exact hgood p hp he
  · have hp₀ : (0, σ 0) ∈ bandRect := ⟨left_mem_Icc.2 zero_le_one, hσm (by simp)⟩
    have hp₁ : (1, σ 1) ∈ bandRect := ⟨right_mem_Icc.2 zero_le_one, hσm (by simp)⟩
    rw [hval 1 _ hp₀ (.inl rfl), hval 1 _ hp₁ (.inr rfl), (hvel _ hp₀ (.inl rfl)).1,
      (hvel _ hp₀ (.inl rfl)).2, (hvel _ hp₁ (.inr rfl)).1, (hvel _ hp₁ (.inr rfl)).2]
    exact vol_up_mul_pos_of_isNormal o hR hh hgood hσ.contDiffOn hσm hw

end Skein.MarkedBridge
