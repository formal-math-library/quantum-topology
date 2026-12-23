/-
Tubes of a band sum and of its pushed image.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.FingerLinking
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.Framings
import Canon.Lemmas.BordismPresentation.Generation.Handle.DiscSquash
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes

/-!
# Tubes that differ by the push

A framed link with the band sum, the far edge and spectators has tubes whose part about the far
edge is the tube of the window up to radius `6/5` and whose other parts lie where the push is
regular.  Pushing these gives tubes of the link with the finger in place of the band sum.

## Main results

* `Kirby.SlideHandlebody.SlideWindow.exists_pushedTubes`: the two families of tubes.
-/

noncomputable section

open Set Function Filter Metric Canon Canon.Skein.Slide Real
open scoped ContDiff Topology Manifold

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The velocity of a map of a solid torus across the core in the real direction. -/
theorem hasDerivAt_slice {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t, 0)) :
    HasDerivAt (fun x : ℝ => f (t, (x : ℂ))) (fderiv ℝ f (t, 0) (0, 1)) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)

/-- The plane is squashed into the disc of radius `9/5`, the disc of radius `6/5` being fixed. -/
theorem exists_scaledSquash :
    ∃ s : ℂ → ℂ, ContDiff ℝ ∞ s ∧ Injective s ∧ (∀ z, Injective (fderiv ℝ s z)) ∧
      (∀ z, ‖s z‖ < 9 / 5) ∧ ∀ z, ‖z‖ ≤ 6 / 5 → s z = z := by
  obtain ⟨r, hr, hri, hrn, hr1⟩ :=
    BordismPresentation.Handle.exists_squash ℂ (ρ := 2) one_lt_two
  have hrs : ContDiff ℝ ∞ r := hr.contMDiff.contDiff
  have hrd : ∀ z, Injective (fderiv ℝ r z) := fun z => by
    have h := ((hr z).mfderivToContinuousLinearEquiv (by simp)).injective
    rw [show ((hr z).mfderivToContinuousLinearEquiv (by simp) : _ → _) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r z from rfl, mfderiv_eq_fderiv] at h
    exact h
  set A : ℂ →L[ℝ] ℂ := (5 / 6 : ℝ) • ContinuousLinearMap.id ℝ ℂ
  set B : ℂ →L[ℝ] ℂ := (6 / 5 : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hA : Injective A := smul_right_injective ℂ (by norm_num : (5 / 6 : ℝ) ≠ 0)
  have hB : Injective B := smul_right_injective ℂ (by norm_num : (6 / 5 : ℝ) ≠ 0)
  refine ⟨fun z => B (r (A z)), B.contDiff.comp (hrs.comp A.contDiff),
    hB.comp (hri.comp hA), fun z => ?_, fun z => ?_, fun z hz => ?_⟩
  · rw [show (fun z => B (r (A z))) = B ∘ r ∘ A from rfl,
      ((B.hasFDerivAt.comp z (((hrs.differentiable (by simp) _).hasFDerivAt).comp z
      A.hasFDerivAt))).fderiv]
    exact hB.comp ((hrd _).comp hA)
  · have h := hrn (A z)
    have h' : ‖r (A z)‖ < 3 / 2 := by nlinarith [norm_nonneg (r (A z))]
    show ‖(6 / 5 : ℝ) • r (A z)‖ < 9 / 5
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  · have hA' : ‖A z‖ ≤ 1 := by
      show ‖(5 / 6 : ℝ) • z‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    show B (r (A z)) = z
    rw [hr1 _ hA']
    show (6 / 5 : ℝ) • (5 / 6 : ℝ) • z = z
    rw [smul_smul]
    norm_num

namespace SlideWindow

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {D : SlideData S} (C : SlideWindow D)

/-- Across its core the tube of the window runs up the annulus. -/
theorem tube_vector (t : ℝ) :
    fderiv ℝ C.tube (t, 0) (0, 1) = (deriv C.g 0 / 2) • D.vb (C.rho.toFun t) := by
  have h1 := hasDerivAt_slice (f := C.tube) (t := t) (C.hasFDerivAt_tube _).differentiableAt
  have e : (fun x : ℝ => C.tube (t, (x : ℂ))) =
      fun x : ℝ => D.b (C.rho.toFun t) - (D.width - C.g (x / 2)) • D.vb (C.rho.toFun t) :=
    funext fun x => by simp [tube, slabHeight, C.annulus_G]
  rw [e] at h1
  have hg : HasDerivAt (fun x : ℝ => C.g (x / 2)) (deriv C.g 0 / 2) 0 := by
    have := (C.smooth_g.differentiable (by simp) 0).hasDerivAt.comp_of_eq (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).div_const 2) (by simp)
    rw [Function.comp_def, mul_one_div] at this
    exact this
  have h2 := ((hg.const_sub D.width).smul_const (D.vb (C.rho.toFun t))).const_sub
    (D.b (C.rho.toFun t))
  rw [neg_smul, neg_neg] at h2
  exact h1.unique h2

variable {I : DiscIsotopy} {R : ℝ} (hR : ∀ q ∈ I.support, coordRadius q < R) (h2R : 2 ≤ R)

include hR h2R in
/-- Good points and their images keep off the solid torus of radius `9/5`. -/
theorem goodSet_ne_tube {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ C.goodSet I R) (t : ℝ) {z : ℂ}
    (hz : ‖z‖ < 9 / 5) : p ≠ C.tube (t, z) ∧ C.spacePush I p ≠ C.tube (t, z) := by
  rcases hp with hp | ⟨q, hq, rfl⟩
  · have h : p ≠ C.tube (t, z) := fun e =>
      hp (e ▸ C.tube_mem_image (show ‖((t, z) : ℝ × ℂ).2‖ ≤ R by linarith))
    exact ⟨h, by rwa [C.spacePush_of_notMem_image hR hp]⟩
  · have key : ∀ q : ℂ × ℝ, 9 / 5 < coordRadius q → C.cyl q ≠ C.tube (t, z) := fun q hq e => by
      rw [coordRadius_eq, (C.isSmoothTubeMap_tube.eq_imp _ _ e).1] at hq
      linarith
    exact ⟨key q hq.1, (C.spacePush_cyl (goodCoords_ne_zero hq).1).symm ▸ key _ hq.2⟩

/-- **The tubes.** A framed link through the band sum, the far edge and spectators has tubes that
differ from tubes of the link with the finger for the band sum by a push across the discs. -/
theorem exists_pushedTubes (M : SpatialFramedLink) {i j : Fin M.numComponents} (hij : i ≠ j)
    (hMi : M.curve i = D.sumCurve (windowCap C.eps) (windowCap C.eps))
    (hMiv : M.framing i = C.acrossFraming)
    (hMj : M.curve j = fun t => C.tube (t, 0))
    (hMjv : M.framing j = fun t => D.vb (C.rho.toFun t))
    (hspec : ∀ k, k ≠ i → k ≠ j → range (M.curve k) ⊆ S) :
    ∃ (w : ℝ → EuclideanSpace ℝ (Fin 3))
      (hP : SpatialFramedLink.FitsAt M i C.fingerCurve w) (I : DiscIsotopy)
      (τ τ' : Fin M.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
      M.toLink.HasTubeFramings τ M.framingNumber ∧
      (SpatialFramedLink.replace hP).toLink.HasTubeFramings τ'
        (SpatialFramedLink.replace hP).framingNumber ∧
      (∀ k, HasPushOffLinking C.fingerCurve C.fingerFraming k →
        (SpatialFramedLink.replace hP).framingNumber i = k) ∧
      (∀ t z, ‖z‖ ≤ 6 / 5 → τ j (t, z) = C.tube (t, z) ∧ τ' j (t, z) = C.tube (t, z)) ∧
      ∀ k, k ≠ j → ∀ t z,
        ((∀ u w, C.tube (u, w) ≠ τ k (t, z)) ∧ τ' k (t, z) = τ k (t, z)) ∨
        ∃ (u : ℝ) (w : ℂ) (u' : ℝ) (w' : ℂ), 6 / 5 < ‖w‖ ∧ C.tube (u, w) = τ k (t, z) ∧
          6 / 5 < ‖w'‖ ∧ τ' k (t, z) = C.tube (u', w') ∧
          I.push (Complex.exp ((2 * π * u : ℝ) * Complex.I), w) =
            (Complex.exp ((2 * π * u' : ℝ) * Complex.I), w') := by
  obtain ⟨F, I, -, hF, hzero, hkeep, hfix, hshear⟩ := C.exists_sumShear
  obtain ⟨R, h2R, hR⟩ := exists_radius (I := I)
  set γ := D.sumCurve (windowCap C.eps) (windowCap C.eps) with hγdef
  set Φ := C.spacePush I
  obtain ⟨hw, hwk⟩ := C.pushedFraming_props hF hzero hkeep hfix hshear hR
  set w : ℝ → E3 := fun t => fderiv ℝ Φ (γ t) (C.acrossFraming t)
  -- the finger fits
  obtain ⟨H, W, α, -, -, hHl, -, hH1, -, -, hHS, hHfar⟩ := C.exists_fingerMotion
  have hP : SpatialFramedLink.FitsAt M i C.fingerCurve w :=
    { smooth := hH1 ▸ (hHl 1).smooth
      periodic := hH1 ▸ (hHl 1).periodic
      deriv_ne_zero := hH1 ▸ (hHl 1).deriv_ne_zero
      eq_imp := hH1 ▸ (hHl 1).eq_imp
      ne_curve := fun k hk s t e => by
        rw [← hH1] at e
        rcases eq_or_ne k j with rfl | hkj
        · rw [hMj] at e
          exact hHfar 1 s (C.rho.toFun t) (e.trans (C.tube_core t))
        · exact hHS 1 s (e ▸ hspec k hk hkj (mem_range_self t))
      isFraming := hw }
  set P := SpatialFramedLink.replace hP
  -- the push at the cores
  have hfar : ∀ k, k ≠ i → k ≠ j → ∀ t,
      M.curve k t ∉ C.tube '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R) := fun k hki hkj t h => by
    obtain ⟨p, -, hp⟩ := h
    exact C.tube_notMem p (.inl (hp ▸ hspec k hki hkj (mem_range_self t)))
  have hsum : ∀ t, γ t ∈ C.goodSet I R ∧ Φ (γ t) = C.fingerCurve t := fun t => by
    have hfr : C.fingerCurve (Int.fract t) = C.fingerCurve t := by
      simpa [Int.self_sub_floor] using
        (hH1 ▸ (hHl 1).periodic : Periodic C.fingerCurve 1).sub_int_mul_eq ⌊t⌋ (x := t)
    have hs : γ (Int.fract t) = γ t := by
      simpa [Int.self_sub_floor] using
        ((D.periodic_sumCurve (c := windowCap C.eps) (d := windowCap C.eps)).sub_int_mul_eq
          ⌊t⌋ (x := t))
    obtain ⟨h1, h2⟩ := C.spacePush_sum hF hshear hR
      (t := Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    rw [← hγdef, hs] at h1
    rw [← hγdef, hs, hfr] at h2
    exact ⟨h1, h2⟩
  have hcore : ∀ k, k ≠ j → ∀ t, M.curve k t ∈ C.goodSet I R ∧
      Φ (M.curve k t) = P.curve k t := fun k hk t => by
    rcases eq_or_ne k i with rfl | hki
    · rw [show P.curve k = C.fingerCurve from SpatialFramedLink.replace_curve_self hP, hMi]
      exact hsum t
    · rw [show P.curve k = M.curve k from SpatialFramedLink.replace_curve_of_ne hP hki]
      exact ⟨.inl (hfar k hki hk t), C.spacePush_of_notMem_image hR (hfar k hki hk t)⟩
  -- the tubes
  obtain ⟨τ₀, c, hc, hτ₀, hvec⟩ := M.exists_hasTubeFramings_along
  have hC : IsClosed (C.goodSet I R)ᶜ := C.isOpen_goodSet.isClosed_compl
  have hrad : ∀ k, ∃ δ > 0, k ≠ j → ∀ t z, ‖z‖ < δ → τ₀ k (t, z) ∈ C.goodSet I R := fun k => by
    by_cases hk : k = j
    · exact ⟨1, one_pos, fun h => absurd hk h⟩
    · obtain ⟨δ, hδ, h⟩ := hτ₀.1.exists_thin k hC fun t => not_not.2 (hcore k hk t).1
      exact ⟨δ, hδ, fun _ t z hz => not_not.1 (h t z hz)⟩
  choose δ hδ hgood using hrad
  set σ : Fin M.numComponents → ℝ × ℂ → E3 := fun k p => τ₀ k (p.1, squeeze (δ k) p.2)
  have hσ : M.toLink.HasTubeFramings σ M.framingNumber := hτ₀.shrink hδ
  have hσg : ∀ k, k ≠ j → ∀ p, σ k p ∈ C.goodSet I R := fun k hk p =>
    hgood k hk _ _ (norm_squeeze_lt (hδ k) _)
  have hσv : ∀ k t, Link.tubeVector σ k t = (δ k * c) • M.framing k t := fun k t =>
    (hτ₀.1.tubeVector_shrink hδ k t).trans (by rw [hvec, smul_smul])
  obtain ⟨s, hs, hsi, hsd, hsn, hs1⟩ := exists_scaledSquash
  set Tj : ℝ × ℂ → E3 := fun p => C.tube (p.1, s p.2)
  have hsp : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, s p.2) :=
    contDiff_fst.prodMk (hs.comp contDiff_snd)
  have hTs : ContDiff ℝ ∞ Tj := C.isSmoothTubeMap_tube.smooth.comp hsp
  have hTne : ∀ k, k ≠ j → ∀ p q, σ k p ≠ Tj q ∧ Φ (σ k p) ≠ Tj q := fun k hk p q =>
    C.goodSet_ne_tube hR h2R (hσg k hk p) q.1 (hsn q.2)
  have hTd : ∀ p, Bijective (fderiv ℝ Tj p) := fun p => by
    have hd := (hs.differentiable (by simp) p.2).hasFDerivAt
    have h : HasFDerivAt (fun p : ℝ × ℂ => (p.1, s p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((fderiv ℝ s p.2).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
      hasFDerivAt_fst.prodMk (hd.comp p hasFDerivAt_snd)
    rw [show Tj = C.tube ∘ fun p : ℝ × ℂ => (p.1, s p.2) from rfl,
      ((C.isSmoothTubeMap_tube.smooth.differentiable (by simp) _).hasFDerivAt.comp p h).fderiv]
    refine (C.isSmoothTubeMap_tube.deriv_bijective _).comp ?_
    have hinj : Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((fderiv ℝ s p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))) := fun a b e => by
      change ((a.1, fderiv ℝ s p.2 a.2) : ℝ × ℂ) = (b.1, fderiv ℝ s p.2 b.2) at e
      exact Prod.ext (congrArg Prod.fst e :) (hsd _ (congrArg Prod.snd e :))
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hTeq : ∀ p q, Tj p = Tj q → p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := fun p q e => by
    obtain ⟨h1, h2⟩ := C.isSmoothTubeMap_tube.eq_imp _ _ e
    exact ⟨hsi h1, h2⟩
  have hs0 : s 0 = 0 := hs1 0 (by norm_num)
  have hTv : ∀ t, fderiv ℝ Tj (t, 0) (0, 1) = (deriv C.g 0 / 2) • D.vb (C.rho.toFun t) :=
    fun t => by
      have hev : Tj =ᶠ[𝓝 (t, 0)] C.tube := by
        filter_upwards [(continuous_snd.norm.tendsto' ((t, 0) : ℝ × ℂ) 0 (by simp)).eventually
          (eventually_le_nhds (show (0 : ℝ) < 6 / 5 by norm_num))] with p hp
        simp [Tj, hs1 p.2 hp]
      rw [hev.fderiv_eq, C.tube_vector]
  set τ : Fin M.numComponents → ℝ × ℂ → E3 := fun k => if k = j then Tj else σ k
  set τ' : Fin M.numComponents → ℝ × ℂ → E3 := fun k => if k = j then Tj else fun p => Φ (σ k p)
  have hτj : τ j = Tj ∧ τ' j = Tj := ⟨if_pos rfl, if_pos rfl⟩
  have hτk : ∀ k, k ≠ j → τ k = σ k ∧ τ' k = fun p => Φ (σ k p) := fun k hk =>
    ⟨if_neg hk, if_neg hk⟩
  have hΦσ : ∀ k, k ≠ j → ∀ p, HasFDerivAt (fun p => Φ (σ k p))
      ((fderiv ℝ Φ (σ k p)).comp (fderiv ℝ (σ k) p)) p := fun k hk p =>
    ((C.contDiffAt_spacePush hR (hσg k hk p)).1.differentiableAt (by simp)).hasFDerivAt.comp p
      ((hσ.1.smooth k).differentiable (by simp) p).hasFDerivAt
  have hopen : M.toLink.IsOpenTubeFamily τ :=
    { smooth := fun k => by
        rcases eq_or_ne k j with rfl | hk
        exacts [hτj.1 ▸ hTs, (hτk k hk).1 ▸ hσ.1.smooth k]
      periodic := fun k t z => by
        rcases eq_or_ne k j with rfl | hk
        · rw [hτj.1]; exact C.isSmoothTubeMap_tube.periodic t _
        · rw [(hτk k hk).1]; exact hσ.1.periodic k t z
      deriv_bijective := fun k => by
        rcases eq_or_ne k j with rfl | hk
        exacts [hτj.1 ▸ hTd, (hτk k hk).1 ▸ hσ.1.deriv_bijective k]
      eq_imp := fun k l p q e => by
        rcases eq_or_ne k j with rfl | hk <;> rcases eq_or_ne l k with rfl | hl
        · rw [hτj.1] at e; exact ⟨rfl, hTeq p q e⟩
        · rw [hτj.1, (hτk l hl).1] at e; exact absurd e.symm (hTne l hl q p).1
        · rw [(hτk l hk).1] at e; exact hσ.1.eq_imp l l p q e
        · rcases eq_or_ne l j with rfl | hlj
          · rw [hτj.1, (hτk k hk).1] at e; exact absurd e (hTne k hk p q).1
          · rw [(hτk k hk).1, (hτk l hlj).1] at e; exact hσ.1.eq_imp k l p q e
      core := fun k t => by
        rcases eq_or_ne k j with rfl | hk
        · simp only [hτj.1, Tj, hs0, hMj]
        · rw [(hτk k hk).1]; exact hσ.1.core k t }
  have hopen' : P.toLink.IsOpenTubeFamily τ' :=
    { smooth := fun (k : Fin M.numComponents) => by
        rcases eq_or_ne k j with rfl | hk
        · exact hτj.2 ▸ hTs
        · rw [(hτk k hk).2]
          exact contDiff_iff_contDiffAt.2 fun p =>
            (C.contDiffAt_spacePush hR (hσg k hk p)).1.comp p (hσ.1.smooth k).contDiffAt
      periodic := fun (k : Fin M.numComponents) t z => by
        rcases eq_or_ne k j with rfl | hk
        · rw [hτj.2]; exact C.isSmoothTubeMap_tube.periodic t _
        · rw [(hτk k hk).2]; exact congrArg Φ (hσ.1.periodic k t z)
      deriv_bijective := fun (k : Fin M.numComponents) p => by
        rcases eq_or_ne k j with rfl | hk
        · exact hτj.2 ▸ hTd p
        · rw [(hτk k hk).2, (hΦσ k hk p).fderiv]
          exact (C.contDiffAt_spacePush hR (hσg k hk p)).2.comp (hσ.1.deriv_bijective k p)
      eq_imp := fun (k l : Fin M.numComponents) p q e => by
        rcases eq_or_ne k j with rfl | hk <;> rcases eq_or_ne l k with rfl | hl
        · rw [hτj.2] at e; exact ⟨rfl, hTeq p q e⟩
        · rw [hτj.2, (hτk l hl).2] at e; exact absurd e.symm (hTne l hl q p).2
        · rw [(hτk l hk).2] at e
          exact hσ.1.eq_imp l l p q (C.injOn_spacePush hR (hσg l hk p) (hσg l hk q) e)
        · rcases eq_or_ne l j with rfl | hlj
          · rw [hτj.2, (hτk k hk).2] at e; exact absurd e (hTne k hk p q).2
          · rw [(hτk k hk).2, (hτk l hlj).2] at e
            exact hσ.1.eq_imp k l p q (C.injOn_spacePush hR (hσg k hk p) (hσg l hlj q) e)
      core := fun (k : Fin M.numComponents) t => by
        rcases eq_or_ne k j with rfl | hk
        · show τ' k (t, 0) = P.curve k t
          rw [show P.curve k = M.curve k from SpatialFramedLink.replace_curve_of_ne hP hij.symm,
            hτj.2]
          simp only [Tj, hs0, hMj]
        · rw [(hτk k hk).2]
          exact (congrArg Φ (hσ.1.core k t)).trans (hcore k hk t).2 }
  -- their framings
  have hg' : 0 < deriv C.g 0 / 2 := by linarith [C.deriv_g 0]
  have hjvec : ∀ t, fderiv ℝ Tj (t, 0) (0, 1) = (deriv C.g 0 / 2) • M.framing j t := fun t => by
    rw [hTv, hMjv]
  have hfrM : M.toLink.HasTubeFramings τ M.framingNumber :=
    Link.hasTubeFramings_of_hasPushOffLinking hopen fun k => by
      rcases eq_or_ne k j with rfl | hk
      · rw [show Link.tubeVector τ k = fun t => (deriv C.g 0 / 2) • M.framing k t from
          funext fun t => by rw [Link.tubeVector, hτj.1, hjvec]]
        exact (M.hasPushOffLinking_framingNumber k).smul_pos hg'
      · rw [show Link.tubeVector τ k = fun t => (δ k * c) • M.framing k t from
          funext fun t => by rw [Link.tubeVector, (hτk k hk).1]; exact hσv k t]
        exact (M.hasPushOffLinking_framingNumber k).smul_pos (mul_pos (hδ k) hc)
  have hfrP : P.toLink.HasTubeFramings τ' P.framingNumber :=
    Link.hasTubeFramings_of_hasPushOffLinking hopen' fun (k : Fin M.numComponents) => by
      rcases eq_or_ne k j with rfl | hk
      · rw [show Link.tubeVector (L := P.toLink) τ' k =
            fun t => (deriv C.g 0 / 2) • P.framing k t from funext fun t => by
          show fderiv ℝ (τ' k) (t, 0) (0, 1) = _
          rw [hτj.2, hjvec,
            show P.framing k = M.framing k from SpatialFramedLink.replace_framing_of_ne hP hij.symm]]
        exact (P.hasPushOffLinking_framingNumber k).smul_pos hg'
      · rw [show Link.tubeVector (L := P.toLink) τ' k = fun t => (δ k * c) • P.framing k t from
          funext fun t => by
            show fderiv ℝ (τ' k) (t, 0) (0, 1) = _
            rw [(hτk k hk).2, (hΦσ k hk (t, 0)).fderiv]
            show fderiv ℝ Φ (σ k (t, 0)) (Link.tubeVector σ k t) = _
            rw [hσv, map_smul, hσ.1.core k t]
            congr 1
            rcases eq_or_ne k i with rfl | hki
            · rw [show P.framing k = w from SpatialFramedLink.replace_framing_self hP, hMi, hMiv]
            · have hev : Φ =ᶠ[𝓝 (M.curve k t)] id := by
                filter_upwards [C.isCompact_piece.isClosed.isOpen_compl.mem_nhds
                  (hfar k hki hk t)] with x hx
                exact C.spacePush_of_notMem_image hR hx
              rw [hev.fderiv_eq, fderiv_id,
                show P.framing k = M.framing k from SpatialFramedLink.replace_framing_of_ne hP hki]
              rfl]
        exact (P.hasPushOffLinking_framingNumber k).smul_pos (mul_pos (hδ k) hc)
  refine ⟨w, hP, I, τ, τ', hfrM, hfrP, fun k hk => ?_, fun t z hz => ?_, fun k hk t z => ?_⟩
  · refine P.framingNumber_eq_of_hasPushOffLinking i ?_
    rw [show P.curve i = C.fingerCurve from SpatialFramedLink.replace_curve_self hP,
      show P.framing i = w from SpatialFramedLink.replace_framing_self hP]
    exact hwk k hk
  · simp only [hτj.1, hτj.2, Tj, hs1 z hz, and_self]
  · simp only [(hτk k hk).1, (hτk k hk).2]
    have hg := hσg k hk (t, z)
    by_cases hr : ∀ u v, C.tube (u, v) ≠ σ k (t, z)
    · exact .inl ⟨hr, C.spacePush_of_notMem fun q _ => hr _ _⟩
    push Not at hr
    obtain ⟨u, v, e⟩ := hr
    have hv : 6 / 5 < ‖v‖ := by
      by_contra h
      exact (C.goodSet_ne_tube hR h2R hg u (z := v) (by linarith [not_lt.1 h])).1 e.symm
    obtain ⟨u', v', hv', he, hpush⟩ := C.push_of_mem hR hv (e ▸ hg)
    exact .inr ⟨u, v, u', v', hv, e, hv', by rw [← e]; exact he, hpush⟩

end SlideWindow

end Kirby.SlideHandlebody

end
