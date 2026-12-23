/-
A surgery presentation gives a surgery gluing in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.PresentationLink
import Canon.Bridge.Proofs.Knot.SphereCarrier
import Canon.Bridge.Proofs.Surgery.SphereFrames
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# The gluing of a surgery presentation

The tube of a surgery presentation, thinned to miss the pole and read in space, realises the
framing numbers of the annuli; the surgery map and the new solid tori, with the coordinates
along them changed, are a surgery gluing along it.  The linking matrix of the presentation has
the inertia of the linking matrix of the annuli.

## Main results

* `CGP.IsSurgeryPresentation.exists_gluing`
* `CGP.IsSurgeryPresentation.inertia_eq`
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot

variable {n : ℕ}

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Each parametrization of a tube is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_apply (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) p := by
  refine Canon.isLocalDiffeomorphAt_of_injOn (U := Ioo (p.1 - π) (p.1 + π) ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ) (T.contMDiff_self i).contMDiffOn (fun a ha b hb hab => ?_)
    (fun y _ => T.mfderiv_self_bijective i y)
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, mem_univ _⟩
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨-, rfl, k, hk⟩ := T.injective hab
  have ha' : a₁ ∈ Ioo (p.1 - π) (p.1 + π) := ha.1
  have hb' : b₁ ∈ Ioo (p.1 - π) (p.1 + π) := hb.1
  rcases lt_trichotomy k 0 with hk' | rfl | hk'
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [ha'.1, hb'.2, Real.pi_pos]
  · simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hk
    rw [hk]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    nlinarith [ha'.2, hb'.1, Real.pi_pos]

end Tube

end Knot

namespace CGP

open Metric

/-- The change of coordinates on a new solid torus: the core runs backwards with period one and
the discs turn `s` times along it. -/
private def coreChange (s : ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (-(2 * π) * p.1, Complex.exp (((2 * π * s * p.1 : ℝ) : ℂ) * Complex.I) * p.2)

/-- The inverse of the change of coordinates. -/
private def coreBack (s : ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (-(2 * π)⁻¹ * p.1, Complex.exp (((s * p.1 : ℝ) : ℂ) * Complex.I) * p.2)

/-- The change of coordinates on a new solid torus is a diffeomorphism. -/
private theorem isLocalDiffeomorphAt_coreChange (s : ℤ) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (coreChange s) p := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have h1 : ∀ q, coreBack s (coreChange s q) = q := fun q => by
    refine Prod.ext ?_ ?_
    · show -(2 * π)⁻¹ * (-(2 * π) * q.1) = q.1
      rw [← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hπ, one_mul]
    · show Complex.exp _ * (Complex.exp _ * q.2) = q.2
      rw [← mul_assoc, ← Complex.exp_add]
      simp only [coreChange]
      push_cast
      ring_nf
      simp
  have h2 : ∀ q, coreChange s (coreBack s q) = q := fun q => by
    refine Prod.ext ?_ ?_
    · show -(2 * π) * (-(2 * π)⁻¹ * q.1) = q.1
      rw [← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hπ, one_mul]
    · show Complex.exp _ * (Complex.exp _ * q.2) = q.2
      rw [← mul_assoc, ← Complex.exp_add]
      simp only [coreBack]
      push_cast
      field_simp
      ring_nf
      simp
  have hA : ContDiff ℝ ∞ (coreChange s) :=
    (contDiff_const.mul contDiff_fst).prodMk (((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_fst)).mul contDiff_const).cexp.mul contDiff_snd)
  have hB : ContDiff ℝ ∞ (coreBack s) :=
    (contDiff_const.mul contDiff_fst).prodMk (((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_fst)).mul contDiff_const).cexp.mul contDiff_snd)
  let Φ : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
    { toFun := coreChange s
      invFun := coreBack s
      left_inv := h1
      right_inv := h2
      contMDiff_toFun := hA.contMDiff
      contMDiff_invFun := hB.contMDiff }
  exact Φ.isLocalDiffeomorph p

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}

/-- A thinned disc coordinate that is real and small. -/
private theorem radialShrink_ofReal (k x : ℝ) :
    Knot.radialShrink k (x : ℂ) = (((√(1 + k * x ^ 2))⁻¹ * x : ℝ) : ℂ) := by
  rw [Knot.radialShrink, Complex.normSq_ofReal, Complex.real_smul, pow_two]
  push_cast
  rfl

/-- The framing numbers of the annuli are the linking numbers of the core pairs of the tube, and
a thinned tube, read in space, has them as framings. -/
theorem IsSurgeryPresentation.exists_tubeFraming (h : IsSurgeryPresentation Tb φ Λ κ T) :
    ∃ (k : Fin n → ℝ) (_ : ∀ i, 0 ≤ k i)
      (τ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.HasTubeFramings τ
        (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framingNumber ∧
      (∀ i t z, Knot.stereoInv (τ i (t, z)) =
        Tb i (2 * π * t, Knot.radialShrink (k i) z)) ∧
      ∀ i, (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framingNumber i =
        (Tb.corePair i).sphereLinkingNumber 0 1 := by
  let F : Canon.SpatialFramedLink := Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1
  let K := Knot.Link.ofPeriodOne F.toLink (Equiv.refl (Fin n))
  have hLK : L = K.toSphere := h.link_eq
  obtain ⟨k, hk, hav⟩ := Tb.exists_squeeze_notMem (C := {Knot.spherePole}) isClosed_singleton
    fun i t ht => by
      rw [hLK, Knot.Link.toSphere_apply] at ht
      exact Knot.stereoInv_ne_spherePole _ ht
  let T' : Knot.Tube K.toSphere :=
    (Tb.squeeze k hk).copy K.toSphere fun i t => by rw [← hLK]
  obtain ⟨S, hS⟩ := Knot.Tube.exists_toSphere_eq T' hav
  have hstereo : ∀ i t z, Knot.stereoInv (S.toPeriodOne i (t, z)) =
      Tb i (2 * π * t, Knot.radialShrink (k i) z) := fun i t z => by
    show S.toSphere i (2 * π * t, z) = _
    rw [hS]
    rfl
  have hcore : ∀ i t, S.toPeriodOne i (t, 0) = F.curve i t := fun i t =>
    (S.isOpenTubeFamily_toPeriodOne.core i t).trans <| by
      show F.curve i ((2 * π)⁻¹ * (2 * π * t)) = _
      rw [inv_mul_cancel_left₀ (by positivity)]
  have hOT : F.toLink.IsOpenTubeFamily S.toPeriodOne :=
    { smooth := S.isOpenTubeFamily_toPeriodOne.smooth
      periodic := S.isOpenTubeFamily_toPeriodOne.periodic
      deriv_bijective := S.isOpenTubeFamily_toPeriodOne.deriv_bijective
      eq_imp := S.isOpenTubeFamily_toPeriodOne.eq_imp
      core := hcore }
  have hlk : ∀ i, (S.corePair i).linkingNumber 0 1 =
      (Tb.corePair i).sphereLinkingNumber 0 1 := fun i => by
    rw [← Knot.Tube.sphereLinkingNumber_corePair_toSphere, hS]
    exact ((Tb.corePair_squeeze_isotopicB k hk i).sphereLinkingNumber_eq 0 1).symm
  have hTF : F.toLink.HasTubeFramings S.toPeriodOne
      fun i => (Tb.corePair i).sphereLinkingNumber 0 1 := by
    refine ⟨hOT, fun i => ?_⟩
    have hc : K.toPeriodOne.curve i = F.curve i := funext fun t => by
      show F.curve i ((2 * π)⁻¹ * (2 * π * t)) = _
      rw [inv_mul_cancel_left₀ (by positivity)]
    have := ((S.hasTubeFramings_toPeriodOne_iff _).2 hlk).2 i
    rwa [hc] at this
  have hfn : ∀ i, F.framingNumber i = (Tb.corePair i).sphereLinkingNumber 0 1 := fun i => by
    obtain ⟨ε, hε, hband⟩ := h.exists_band i
    have htv : ∀ t, Canon.Link.tubeVector (L := F.toLink) S.toPeriodOne i t =
        ε • F.framing i t := fun t => by
      have h1 : HasDerivWithinAt (fun x : ℝ => S.toPeriodOne i (t, (x : ℂ)))
          (Canon.Link.tubeVector (L := F.toLink) S.toPeriodOne i t) (Icc 0 1) 0 := by
        have := ((hOT.smooth i).differentiable (by simp) (t, ((0 : ℝ) : ℂ))).hasFDerivAt
          |>.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) t).prodMk
            (hasDerivAt_id (0 : ℝ)).ofReal_comp)
        simpa [Canon.Link.tubeVector, Function.comp_def] using this.hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun x : ℝ => S.toPeriodOne i (t, (x : ℂ)))
          (ε • F.framing i t) (Icc 0 1) 0 := by
        have ha : HasDerivAt (fun x : ℝ => ((√(1 + k i * x ^ 2))⁻¹ * x * ε)) ε 0 := by
          have hc : DifferentiableAt ℝ (fun x : ℝ => (√(1 + k i * x ^ 2))⁻¹) 0 :=
            (((differentiableAt_id.pow 2).const_mul (k i)).const_add 1 |>.sqrt (by simp)).inv
              (by simp)
          simpa using ((hc.hasDerivAt.fun_mul (hasDerivAt_id (0 : ℝ))).mul_const ε)
        refine (((ha.smul_const (F.framing i t)).const_add (F.curve i t)).hasDerivWithinAt
          ).congr_of_mem (fun x hx => ?_) ⟨le_rfl, zero_le_one⟩
        apply Knot.stereoInv_injective
        refine (hstereo i t _).trans ?_
        rw [radialShrink_ofReal]
        refine hband t _ ⟨mul_nonneg (by positivity) hx.1, ?_⟩
        refine le_trans (mul_le_of_le_one_left hx.1 (inv_le_one_of_one_le₀ ?_)) hx.2
        exact Real.one_le_sqrt.2 (le_add_of_nonneg_right (mul_nonneg (hk i) (sq_nonneg x)))
      exact (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ h1 h2
    refine Canon.SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking F i ?_
    have hP := hTF.hasPushOffLinking i
    have hmap : Filter.Tendsto (fun x : ℝ => ε⁻¹ * x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact Filter.Tendsto.mono_left ((continuous_const.mul continuous_id).tendsto' 0 0
          (mul_zero _)) nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos (inv_pos.2 hε) hx
    refine (hmap.eventually hP).mono fun x hx => ?_
    rw [← hx]
    congr 1
    funext t
    rw [htv, smul_smul, mul_right_comm, inv_mul_cancel₀ hε.ne', one_mul]
  refine ⟨k, hk, S.toPeriodOne, ?_, hstereo, hfn⟩
  have : (fun i => (Tb.corePair i).sphereLinkingNumber 0 1) = F.framingNumber :=
    funext fun i => (hfn i).symm
  exact this.subst (motive := fun f => F.toLink.HasTubeFramings S.toPeriodOne f) hTF

/-- **A surgery presentation gives a surgery gluing** along tubes that realise the framing
numbers of its annuli, with the surgery map as the map of the exterior. -/
theorem IsSurgeryPresentation.exists_gluing (h : IsSurgeryPresentation Tb φ Λ κ T) :
    ∃ (τ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (σ : Fin n → ℝ × ℂ → M),
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.HasTubeFramings τ
        (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framingNumber ∧
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.IsSurgeryGluing o.toOther τ φ σ := by
  obtain ⟨k, hk, τ, hτ, hstereo, -⟩ := h.exists_tubeFraming
  let F : Canon.SpatialFramedLink := Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1
  obtain ⟨hT2, -, hh, r, s, hemb, hsm, ⟨oU, hoU, hoU'⟩, hhs, hho, hcov, hdet, hglue, -,
    hcore⟩ := h.1
  have hbij : ∀ i x, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (hh i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K, U, hU⟩ := Manifold3.SurgeryData.exists_tube hemb.isEmbedding hhs hbij hdet hglue
  have hr : ∀ i, r i = -1 := fun i => by
    have := hdet i
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul, zero_sub] at this
    omega
  -- the sphere image is the link of the presentation
  have himg : F.toLink.sphereImage = L.carrier := by
    rw [h.link_eq]
    exact Knot.sphereImage_eq_carrier_ofPeriodOne F.toLink (Equiv.refl (Fin n))
  have hout : ∀ q, q ∉ F.toLink.sphereImage → q ∈ L.complement := fun q hq =>
    show q ∈ L.carrierᶜ by rwa [← himg]
  have hat : ∀ q ∈ L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ q := fun q hq =>
    (contMDiffAt_subtype_iff (U := L.complement) (x := ⟨q, hq⟩)).1 (hsm _)
  have hpres : ∀ q ∈ L.complement,
      (Manifold.sphereOrientation 3).PreservesAt o φ q := fun q hq =>
    Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : L.complement → _))
      (hoU ⟨q, hq⟩) (hoU' ⟨q, hq⟩) ((hat q hq).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  have : Nonempty Canon.SphereThree := ⟨Knot.spherePole⟩
  let σ : Fin n → ℝ × ℂ → M := fun i p =>
    U.squeeze k hk i (coreChange (s i) p)
  refine ⟨τ, σ, hτ,
    { tubes := hτ.1
      exterior_localDiffeomorph := fun q hq => Canon.isLocalDiffeomorphAt_of_injOn
        L.complement.isOpen (fun y hy => (hat y hy).contMDiffWithinAt) h.1.injOn
        (fun y hy => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hpres y hy))
        (hout q hq)
      exterior_injective := fun q hq q' hq' => h.1.injOn (hout q hq) (hout q' hq')
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := fun (i : Fin n) p => (isLocalDiffeomorphAt_coreChange (s i) p).comp
        (hg := (U.squeeze k hk).isLocalDiffeomorphAt_apply i _)
      solid_periodic := fun (i : Fin n) t z => ?_
      gluing := fun (i : Fin n) t u ρ hρ => ?_
      core_eq_imp := fun (i j : Fin n) a b e => ?_
      core_notMem := fun (i : Fin n) t => ?_
      cover := fun x => ?_ }⟩
  · have hq : Knot.stereoInv x ∈ L.complement := hout _ fun hm => hx <| by
      rw [← Knot.toSphereThree_eq_stereoInv] at hm
      exact Canon.toSphereThree_injective.mem_set_image.1 hm
    exact o.isPositiveFrame_of_preservesAt_stereoInv
      ((hat _ hq).mdifferentiableAt (by simp)) (hpres _ hq)
  · show U.squeeze k hk i (-(2 * π) * (t + 1), _) = U.squeeze k hk i (-(2 * π) * t, _)
    have e : Complex.exp (((2 * π * s i * (t + 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * π * s i * t : ℝ) : ℂ) * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨s i, by push_cast; ring⟩
    simp only [e]
    rw [show -(2 * π) * (t + 1) = -(2 * π) * t - 2 * π by ring]
    conv_rhs => rw [show -(2 * π) * t = -(2 * π) * t - 2 * π + 2 * π by ring]
    exact ((U.squeeze k hk).periodic i _ _).symm
  · have hnn : 0 < 1 + k i * ρ ^ 2 := by have := hk i; positivity
    set ρ' : ℝ := (√(1 + k i * ρ ^ 2))⁻¹ * ρ
    have hρ' : 0 < ρ' := mul_pos (inv_pos.2 (Real.sqrt_pos.2 hnn)) hρ
    have hshr : ∀ z : ℂ, Complex.normSq z = 1 →
        Knot.radialShrink (k i) ((ρ : ℂ) * z) = (ρ' : ℂ) * z := fun z hz => by
      rw [Knot.radialShrink, map_mul, Complex.normSq_ofReal, hz, mul_one, Complex.real_smul,
        ← pow_two]
      simp only [ρ']
      push_cast
      ring
    have hunit : ∀ v, Complex.normSq (Canon.unitPoint v) = 1 := fun v => Circle.normSq_coe _
    have hexp : ∀ v, Canon.unitPoint v = Complex.exp (((2 * π * v : ℝ) : ℂ) * Complex.I) :=
      fun v => Circle.coe_exp _
    have hy : Tb i (2 * π * u, (ρ' : ℂ) * Canon.unitPoint t) ∈ L.complement := by
      rw [L.mem_complement]
      intro j a e
      rw [← Tb.core j a] at e
      have := (Tb.injective e).2.1
      rw [eq_comm, mul_eq_zero] at this
      rcases this with h' | h'
      · exact hρ'.ne' (by exact_mod_cast h')
      · exact Circle.coe_ne_zero _ h'
    have hg := hglue i ⟨_, hy⟩ (-(2 * π) * t) (Real.log ρ') (2 * π * u + 2 * π * s i * t) (by
      simp only [Pi.zero_apply, Pi.one_apply, hr, Int.cast_one, Int.cast_zero, Int.cast_neg,
        one_mul, zero_mul, zero_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ',
        hexp]
      congr 1
      refine Prod.ext ?_ ?_
      · simp only
        ring
      · simp only
        push_cast
        ring_nf)
    have hz : Complex.normSq
        (Complex.exp (((2 * π * s i * t : ℝ) : ℂ) * Complex.I) * Canon.unitPoint u) = 1 := by
      rw [map_mul, hunit, mul_one, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
        one_pow]
    show U.squeeze k hk i (-(2 * π) * t, Complex.exp (((2 * π * s i * t : ℝ) : ℂ) * Complex.I) *
      ((ρ : ℂ) * Canon.unitPoint u)) = φ (Canon.toSphereThree (τ i (u, ρ * Canon.unitPoint t)))
    rw [Knot.toSphereThree_eq_stereoInv, hstereo, hshr _ (hunit t), mul_left_comm,
      Knot.Tube.squeeze_apply, hshr _ hz, hU]
    refine Eq.trans ?_ hg.symm
    congr 2
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ', hexp, ← Complex.exp_add]
    push_cast
    ring_nf
  · simp only [σ, coreChange, mul_zero, Knot.Tube.squeeze_apply, Knot.radialShrink_zero] at e
    obtain ⟨hij, -, m, hm⟩ := U.injective e
    refine ⟨hij, m, ?_⟩
    have hπ : (2 * π) ≠ 0 := by positivity
    apply mul_left_cancel₀ hπ
    linear_combination hm
  · simp only [σ, coreChange, mul_zero, Knot.Tube.squeeze_apply, Knot.radialShrink_zero, hU]
    rintro ⟨q, hq, e⟩
    exact hcore i _ ⟨⟨q, hout q hq⟩, e⟩
  · rcases (hcov.symm ▸ mem_univ x : x ∈ _ ∪ _) with ⟨⟨y, hy⟩, rfl⟩ | hx
    · exact Or.inl ⟨y, fun hm => (show y ∈ L.carrierᶜ from hy) (himg ▸ hm), rfl⟩
    · obtain ⟨i, ⟨a, z⟩, rfl⟩ := mem_iUnion.1 hx
      by_cases hz : z = 0
      · subst hz
        refine Or.inr ⟨i, -(2 * π)⁻¹ * a, ?_⟩
        simp only [σ, coreChange, mul_zero, Knot.Tube.squeeze_apply, Knot.radialShrink_zero, hU]
        congr 2
        field_simp
      · obtain ⟨y, _, _, hy, -, -⟩ :=
          Manifold3.SurgeryData.exists_tube_eq hglue i (x := (a, z)) hz
        exact Or.inl ⟨y, fun hm => (show y.1 ∈ L.carrierᶜ from y.2) (himg ▸ hm), hy.symm⟩

/-- **The inertia of the linking matrix of a presentation** is that of the linking matrix of
its annuli. -/
theorem IsSurgeryPresentation.inertia_eq (h : IsSurgeryPresentation Tb φ Λ κ T) :
    ((L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).posInertia = (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).sigmaPos ∧
      ((L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).negInertia = (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).sigmaNeg := by
  obtain ⟨-, -, -, -, -, hfn⟩ := h.exists_tubeFraming
  have hf : (fun i => (Tb.corePair i).sphereLinkingNumber 0 1) = fun i =>
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framingNumber i :=
    funext fun i => (hfn i).symm
  have hm : L.linkingMatrix (fun i => (Tb.corePair i).sphereLinkingNumber 0 1) =
      (Knot.IntFramedLink.ofPeriodOne (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1)
        (Equiv.refl (Fin n))).toSphere.toLink.linkingMatrix
        (Knot.IntFramedLink.ofPeriodOne (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1)
          (Equiv.refl (Fin n))).toSphere.framing := by
    rw [hf]
    exact congrArg (fun L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n =>
      L'.linkingMatrix fun i => (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framingNumber i)
      h.link_eq
  rw [hm]
  exact ⟨Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne _ _,
    Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne _ _⟩

end CGP
