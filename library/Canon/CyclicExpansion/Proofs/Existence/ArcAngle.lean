import Canon.CyclicExpansion.Proofs.Existence.SaddleArcs
import Canon.CyclicExpansion.Proofs.Existence.WindingLift
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.ChartGerm
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# One arc of a curve system wound once

An arc of a curve system in a window carries an angle which falls by one turn where the parameter
of the arc passes from `21 / 50` to `12 / 25`. Read in the parameter of its curve, this angle is
that of a curve winding once, forwards or backwards as the two parameters run against each other
or together, and the weight of the curve is that of one turn backwards between the colours beside
the arc.

## Main results

* `Canon.CurveSystem.exists_arcAngle`: the angle along the curve and its weight.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A smooth step between two values which differ by an integer, repeated with period one. -/
theorem exists_periodic_step {lo hi : ℝ} (hlh : lo ≤ hi) (hlen : hi < lo + 1) {G : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) {x₀ : ℝ} {b : ℤ} (h₀ : ∀ t ≤ lo, G t = x₀)
    (h₁ : ∀ t, hi ≤ t → G t = x₀ + b) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ (t + 1) = θ t + b) ∧
      ∀ s ∈ Icc (hi - 1) (lo + 1), ∀ k : ℤ, θ (s + k) = G s + b * k := by
  set a := (lo + hi) / 2 - 1 / 2 with ha
  set θ : ℝ → ℝ := fun t => G (t - ⌊t - a⌋) + b * ⌊t - a⌋
  have hkey : ∀ s ∈ Icc (hi - 1) (lo + 1), ∀ k : ℤ, θ (s + k) = G s + b * k := by
    intro s hs k
    have hfl : ⌊s + k - a⌋ = ⌊s - a⌋ + k := by
      rw [show s + k - a = s - a + (k : ℝ) by ring, Int.floor_add_intCast]
    change G (s + k - ⌊s + k - a⌋) + b * ⌊s + k - a⌋ = _
    rw [hfl, Int.cast_add, show s + k - ((⌊s - a⌋ : ℝ) + k) = s - ⌊s - a⌋ by ring]
    rcases lt_or_ge s a with h | h
    · have hj : ⌊s - a⌋ = -1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
      rw [hj, h₁ _ (by push_cast; linarith [hs.1]), h₀ s (by linarith)]
      push_cast
      ring
    rcases lt_or_ge s (a + 1) with h' | h'
    · have hj : ⌊s - a⌋ = 0 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hj]
      simp
    · have hj : ⌊s - a⌋ = 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith [hs.2]⟩
      rw [hj, h₀ _ (by push_cast; linarith [hs.2]), h₁ s (by linarith)]
      push_cast
      ring
  refine ⟨θ, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, hkey⟩
  · refine ContDiffAt.congr_of_eventuallyEq
      (f := fun s => G (s - ⌊t - a⌋) + b * ⌊t - a⌋) ?_ ?_
    · exact ((hG.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
    · have hm : t ∈ Ioo (hi - 1 + ⌊t - a⌋) (lo + 1 + ⌊t - a⌋) :=
        ⟨by linarith [Int.floor_le (t - a)], by linarith [Int.lt_floor_add_one (t - a)]⟩
      filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs
      have := hkey (s - ⌊t - a⌋) ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⌊t - a⌋
      rwa [sub_add_cancel] at this
  · change G (t + 1 - ⌊t + 1 - a⌋) + b * ⌊t + 1 - a⌋ = G (t - ⌊t - a⌋) + b * ⌊t - a⌋ + b
    rw [show t + 1 - a = t - a + 1 by ring, Int.floor_add_one, Int.cast_add, Int.cast_one,
      show t + 1 - ((⌊t - a⌋ : ℝ) + 1) = t - ⌊t - a⌋ by ring]
    ring

/-- An injective continuous line in the line is a strictly monotone open embedding. -/
theorem isOpenEmbedding_of_continuous_injective {ν : ℝ → ℝ} (hν : Continuous ν)
    (hinj : Injective ν) : IsOpenEmbedding ν := by
  have key : ∀ f : ℝ → ℝ, Continuous f → StrictMono f → IsOpenEmbedding f := fun f hf hm => by
    refine ⟨hm.isEmbedding_of_ordConnected (isPreconnected_range hf).ordConnected, ?_⟩
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨u, rfl⟩
    refine mem_of_superset (Ioo_mem_nhds (hm (sub_one_lt u)) (hm (lt_add_one u)))
      (Ioo_subset_Icc_self.trans ((intermediate_value_Icc (by linarith) hf.continuousOn).trans
        (image_subset_range _ _)))
  rcases hν.strictMono_of_inj hinj with h | h
  · exact key ν hν h
  · simpa [Function.comp_def] using
      (Homeomorph.neg ℝ).isOpenEmbedding.comp (key _ hν.neg h.neg)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

namespace SimpleClosedCurve

variable [T2Space X]

/-- A line on a closed curve is read in the parameter of the curve. -/
theorem exists_continuous_lift (c : SimpleClosedCurve (𝓡 2) X) {f : ℝ → X} (hf : Continuous f)
    (hsub : Set.range f ⊆ c.range) : ∃ ν : ℝ → ℝ, Continuous ν ∧ ∀ u, c (ν u) = f u := by
  set G : AddCircle (1 : ℝ) → X := c.periodic.lift
  have hGc : Continuous G := c.contMDiff_toFun.continuous.quotient_liftOn' _
  have hGi : Injective G := fun a b => by
    induction a using QuotientAddGroup.induction_on with
    | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      intro hab
      obtain ⟨k, hk⟩ := c.injective_mod a b hab
      exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨k, by rw [hk, zsmul_one]; ring⟩)
  have hmem : ∀ u, f u ∈ Set.range G := fun u => by
    obtain ⟨t, ht⟩ := hsub ⟨u, rfl⟩
    exact ⟨(t : AddCircle (1 : ℝ)), ht⟩
  choose g hg using hmem
  have hgc : Continuous g := (hGc.isClosedEmbedding hGi).isEmbedding.continuous_iff.2 (by
    rw [show G ∘ g = f from funext hg]; exact hf)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨g, hgc⟩ 0 a ha
  refine ⟨F, F.continuous, fun u => ?_⟩
  rw [← hg u, show g u = ((F u : ℝ) : AddCircle (1 : ℝ)) from (congrFun hF u).symm]
  rfl

end SimpleClosedCurve

/-- A connected line on the curves lies on one of them. -/
theorem CurveSystem.exists_range_subset [T2Space X] (C : CurveSystem X) {f : ℝ → X}
    (hf : Continuous f) (hsub : range f ⊆ C.support) : ∃ i, range f ⊆ (C.curve i).range := by
  have hc : ∀ i, IsClosed (f ⁻¹' (C.curve i).range) := fun i =>
    (C.curve i).isCompact_range.isClosed.preimage hf
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub ⟨0, rfl⟩)
  refine ⟨i, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hcompl : (f ⁻¹' (C.curve i).range)ᶜ = ⋃ j : {j // j ≠ i}, f ⁻¹' (C.curve j).range := by
    ext v
    simp only [mem_compl_iff, mem_preimage, mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨⟨j, hj⟩, h⟩ h' => disjoint_left.1 (C.disjoint hj) h h'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub ⟨v, rfl⟩)
    exact ⟨⟨j, fun e => h (e ▸ hj)⟩, hj⟩
  have hopen : IsOpen (f ⁻¹' (C.curve i).range) :=
    isClosed_compl_iff.1 (hcompl ▸ isClosed_iUnion_of_finite fun j => hc j)
  change u ∈ f ⁻¹' (C.curve i).range
  rw [IsClopen.eq_univ ⟨hc i, hopen⟩ ⟨0, hi⟩]
  trivial

section Window

variable [IsManifold (𝓡 2) ∞ X] {o : ManifoldOrientation (𝓡 2) X} {w : ℝ × ℝ → X}

/-- The inverse of a positive window is smooth at each of its points. -/
theorem contMDiffAt_invFun_window (hwo : IsOpenEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o w) (p : ℝ × ℝ) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (invFun w) (w p) := by
  have h := (map_nhds_and_contMDiffAt_invFunOn isOpen_univ hws.contMDiffOn
    hwo.injective.injOn (mem_univ p) (hwp p).bijective).2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hwo.isOpen_range.mem_nhds ⟨p, rfl⟩] with y ⟨q, hq⟩
  rw [← hq, leftInverse_invFun hwo.injective]
  exact (hwo.injective.injOn.leftInvOn_invFunOn (mem_univ q)).symm

/-- Where an arc of the window runs on a curve, its parameter depends smoothly on that of the
curve, with derivative other than zero, and the velocities agree in the window. -/
theorem exists_arc_parameter (hwo : IsOpenEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o w) {γ : ℝ → ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) (himm : ∀ u, deriv γ u ≠ 0) (c : SimpleClosedCurve (𝓡 2) X)
    {ν : ℝ → ℝ} (hν : Continuous ν) (hinj : Injective ν) (hcν : ∀ u, c (ν u) = w (γ u)) (u : ℝ) :
    ContDiffAt ℝ ∞ (invFun ν) (ν u) ∧ deriv (invFun ν) (ν u) ≠ 0 ∧
      (∀ᶠ s in 𝓝 (ν u), invFun w (c s) = γ (invFun ν s)) ∧
      deriv (fun s => invFun w (c s)) (ν u) = deriv (invFun ν) (ν u) • deriv γ u := by
  have hoe := isOpenEmbedding_of_continuous_injective hν hinj
  set g : ℝ → ℂ := fun u => Complex.equivRealProdCLM.symm (γ u)
  have hg : ContDiff ℝ ∞ g := Complex.equivRealProdCLM.symm.contDiff.comp hγ
  have hgd : deriv g u ≠ 0 := by
    have h := ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt u
      (hγ.differentiable (by simp) u).hasDerivAt).deriv
    intro h0
    refine himm u (Complex.equivRealProdCLM.symm.injective ?_)
    rw [map_zero, ← h0]
    exact h.symm
  obtain ⟨U, hU, τ, hτ, hinv⟩ := exists_local_inverse hg hgd
  have heq : ∀ᶠ s in 𝓝 (ν u), invFun w (c s) = γ (invFun ν s) ∧
      invFun ν s = τ (Complex.equivRealProdCLM.symm (invFun w (c s))) := by
    rw [← hoe.map_nhds_eq, eventually_map]
    filter_upwards [hinv] with v hv
    rw [hcν, leftInverse_invFun hwo.injective, leftInverse_invFun hinj]
    exact ⟨rfl, hv.2.symm⟩
  have hwc : ContDiffAt ℝ ∞ (fun s => invFun w (c s)) (ν u) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact ContMDiffAt.comp (ν u) (by rw [hcν]; exact contMDiffAt_invFun_window hwo hws hwp _)
      c.contMDiff_toFun.contMDiffAt
  have hμ : ContDiffAt ℝ ∞ (invFun ν) (ν u) := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ (heq.mono fun s hs => hs.2)
    refine ContDiffAt.comp (ν u) ?_
      (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (ν u) hwc)
    show ContDiffAt ℝ ∞ τ (Complex.equivRealProdCLM.symm (invFun w (c (ν u))))
    rw [hcν, leftInverse_invFun hwo.injective]
    exact hτ.contDiffAt hU
  have hd : deriv (fun s => invFun w (c s)) (ν u) = deriv (invFun ν) (ν u) • deriv γ u := by
    have he : (fun s => invFun w (c s)) =ᶠ[𝓝 (ν u)] γ ∘ invFun ν := heq.mono fun s hs => hs.1
    rw [he.deriv_eq]
    have h := (hγ.differentiable (by simp) (invFun ν (ν u))).hasDerivAt.scomp (ν u)
      (hμ.differentiableAt (by simp)).hasDerivAt
    rw [leftInverse_invFun hinj] at h
    exact h.deriv
  refine ⟨hμ, fun h0 => c.immersion (ν u) ?_, heq.mono fun s hs => hs.1, hd⟩
  have hev : c.toFun =ᶠ[𝓝 (ν u)] w ∘ fun s => invFun w (c s) := by
    filter_upwards [c.contMDiff_toFun.continuous.continuousAt
      (hwo.isOpen_range.mem_nhds ⟨γ u, (hcν u).symm⟩)] with s hs
    exact (invFun_eq hs).symm
  rw [hev.mfderiv_eq, mfderiv_comp_of_eq (hws.mdifferentiableAt (by simp))
    (hwc.differentiableAt (by simp)).mdifferentiableAt rfl]
  have hz : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s => invFun w (c s)) (ν u) (1 : ℝ) = 0 := by
    rw [mfderiv_eq_fderiv]
    change deriv (fun s => invFun w (c s)) (ν u) = 0
    rw [hd, h0, zero_smul]
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w (invFun w (c (ν u)))) hz).trans
    (ContinuousLinearMap.map_zero _)

/-- A positive map of the plane carries the normals of its first axis to the side of the normals
of the image, or to the other side where it turns the axis round. -/
theorem eventually_exists_preimage_normal {Q : ℝ × ℝ → ℝ × ℝ} {z v : ℝ × ℝ} {m : ℝ}
    (hQ : ContDiffAt ℝ ∞ Q z) (hz : z.2 = 0)
    (hpos : 0 < (fderiv ℝ Q z (1, 0)).1 * (fderiv ℝ Q z (0, 1)).2
      - (fderiv ℝ Q z (0, 1)).1 * (fderiv ℝ Q z (1, 0)).2)
    (hv : fderiv ℝ Q z (1, 0) = m • v) (hm : m ≠ 0) {P : ℝ × ℝ → Prop} (hP : ∀ᶠ q in 𝓝 z, P q) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∃ q, P q ∧ Q q = Q z + h • (-v.2, v.1) ∧ 0 < m * q.2 ∧ |q.2| < 1) ∧
      ∃ q, P q ∧ Q q = Q z - h • (-v.2, v.1) ∧ m * q.2 < 0 ∧ |q.2| < 1 := by
  set D := fderiv ℝ Q z
  set y := D (0, 1)
  have hlin : ∀ q : ℝ × ℝ, D q = q.1 • (m • v) + q.2 • y := fun q => by
    rw [← hv, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  set Δ := v.1 * y.2 - y.1 * v.2
  rw [hv] at hpos
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hpos
  have hΔ : 0 < m * Δ := by
    change 0 < m * (v.1 * y.2 - y.1 * v.2)
    linarith [hpos]
  have hinj : Injective D := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [hlin] at hq
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hq2 : q.2 * (m * Δ) = 0 := by
      change q.2 * (m * (v.1 * y.2 - y.1 * v.2)) = 0
      linear_combination (m * v.1) * h2 - (m * v.2) * h1
    have hq1 : q.1 * (m * Δ) = 0 := by
      change q.1 * (m * (v.1 * y.2 - y.1 * v.2)) = 0
      linear_combination y.2 * h1 - y.1 * h2
    exact Prod.ext ((mul_eq_zero.1 hq1).resolve_right hΔ.ne')
      ((mul_eq_zero.1 hq2).resolve_right hΔ.ne')
  let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  have hL : HasFDerivAt Q (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) z := (hQ.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hQ.hasStrictFDerivAt' hL hn
  set n : ℝ × ℝ := (-v.2, v.1)
  have hn2 : 0 < m * (L.symm n).2 := by
    have e : D (L.symm n) = n := L.apply_symm_apply n
    rw [hlin] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, n] at e1 e2
    have hv2 : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      by_contra h
      have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      simp [h1, h2] at hpos
    have key : (m * (L.symm n).2) * (m * Δ) = m ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
      change (m * (L.symm n).2) * (m * (v.1 * y.2 - y.1 * v.2)) = _
      linear_combination (m ^ 2 * v.1) * e2 - (m ^ 2 * v.2) * e1
    exact (mul_pos_iff_of_pos_right hΔ).1 (key ▸ mul_pos (sq_pos_iff.2 hm) hv2)
  set R := hs.localInverse Q (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) z
  have hR0 : R (Q z) = z := hs.localInverse_apply_image
  have hline : HasDerivAt (fun h : ℝ => R (Q z + h • n)) (L.symm n) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => Q z + h • n) n 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add (Q z)
    exact (hs.to_localInverse.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have hcomp : HasDerivAt (fun h : ℝ => m * (R (Q z + h • n)).2) (m * (L.symm n).2) 0 :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hline).const_mul m)
  have hsl := hasDerivAt_iff_tendsto_slope.1 hcomp
  have hzero : m * (R (Q z + (0 : ℝ) • n)).2 = 0 := by simp [hR0, hz]
  have hsign : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 < h * (m * (R (Q z + h • n)).2) := by
    filter_upwards [hsl.eventually (lt_mem_nhds hn2), self_mem_nhdsWithin] with h hh hne
    rw [slope_def_field, hzero, sub_zero, sub_zero] at hh
    have : 0 < h ^ 2 := sq_pos_iff.2 hne
    calc (0 : ℝ) < h ^ 2 * (m * (R (Q z + h • n)).2 / h) := mul_pos this hh
      _ = h * (m * (R (Q z + h • n)).2) := by field_simp
  have hgood : ∀ᶠ h in 𝓝 (0 : ℝ), P (R (Q z + h • n)) ∧
      Q (R (Q z + h • n)) = Q z + h • n ∧ |(R (Q z + h • n)).2| < 1 := by
    have ht : Tendsto (fun h : ℝ => R (Q z + h • n)) (𝓝 0) (𝓝 z) := by
      simpa [hR0] using hline.continuousAt.tendsto
    have ht' : Tendsto (fun h : ℝ => Q z + h • n) (𝓝 0) (𝓝 (Q z)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
    refine (ht.eventually hP).and ((ht'.eventually hs.eventually_right_inverse).and
      (ht.eventually (p := fun q : ℝ × ℝ => |q.2| < 1) ?_))
    exact (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simp [hz])
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => neg_ne_zero.2 hh.ne')
  filter_upwards [(nhdsGT_le_nhdsNE 0) hsign, hneg.eventually hsign, self_mem_nhdsWithin,
    nhdsWithin_le_nhds hgood, hneg.eventually (nhdsWithin_le_nhds hgood)]
    with h hp hq hpos' ⟨hP1, hQ1, hb1⟩ ⟨hP2, hQ2, hb2⟩
  refine ⟨⟨_, hP1, hQ1, (mul_pos_iff_of_pos_left hpos').1 hp, hb1⟩, ⟨_, hP2, ?_, ?_, hb2⟩⟩
  · rw [hQ2, neg_smul, sub_eq_add_neg]
  · exact neg_pos.1 ((mul_pos_iff_of_pos_left hpos').1 (by rwa [neg_mul, ← mul_neg] at hq))

open Floer.Heegaard.Nice (pairEquiv) in
/-- The colours beside a curve are those beside an arc of a window, exchanged where the curve runs
against the arc. -/
theorem CurveSystem.IsSideColours.eq_of_arc {C : CurveSystem X} {σ : X → ℤ}
    (hwo : IsOpenEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o w)
    {i : Fin C.numCurves} {l r : ℤ} (hlr : C.IsSideColours o σ i l r) {t m : ℝ} {x v : ℝ × ℝ}
    (hx : C.curve i t = w x) (hv : deriv (fun s => invFun w (C.curve i s)) t = m • v) (hm : m ≠ 0)
    {l₀ r₀ : ℤ} (hside : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      σ (w (x + h • (-v.2, v.1))) = l₀ ∧ σ (w (x - h • (-v.2, v.1))) = r₀) :
    (0 < m → l = l₀ ∧ r = r₀) ∧ (m < 0 → l = r₀ ∧ r = l₀) := by
  obtain ⟨e, hes, hepos, heax, hσ⟩ := hlr
  set e₂ : ℝ × ℝ → X := fun q => e (pairEquiv.symm q)
  set Q : ℝ × ℝ → ℝ × ℝ := fun q => invFun w (e₂ q)
  have hax : ∀ s : ℝ, e₂ (s, 0) = C.curve i s := fun s => by
    rw [← heax]
    change e (pairEquiv.symm (s, 0)) = _
    congr 1
  set z : EuclideanSpace ℝ (Fin 2) := pairEquiv.symm (t, 0)
  have hz : e z = w x := (hax t).trans hx
  set q₀ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := invFun w ∘ e
  have hq₀ : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ q₀ z :=
    ContMDiffAt.comp z (by rw [hz]; exact contMDiffAt_invFun_window hwo hws hwp x) hes.contMDiffAt
  have hq₀d : ContDiffAt ℝ ∞ q₀ z := contMDiffAt_iff_contDiffAt.1 hq₀
  have hq₀z : q₀ z = x := by
    change invFun w (e z) = x
    rw [hz, leftInverse_invFun hwo.injective]
  have hpres : PreservesOrientationAt (standardOrientation 2)
      Skein.Torus.planeManifoldOrientation q₀ z := by
    refine PreservesOrientationAt.of_comp_left (g := w) (o'' := o) (hwp _)
      ((hepos z).congr ?_) (hws.mdifferentiableAt (by simp)) (hq₀.mdifferentiableAt (by simp))
    filter_upwards [hes.continuous.continuousAt (hwo.isOpen_range.mem_nhds ⟨x, hz.symm⟩)] with p hp
    exact invFun_eq hp
  have hQc : ContDiffAt ℝ ∞ Q (t, 0) :=
    ContDiffAt.comp (g := q₀) (f := ⇑pairEquiv.symm) (t, 0) hq₀d
      pairEquiv.symm.contDiff.contDiffAt
  have hQd : fderiv ℝ Q (t, 0) =
      (fderiv ℝ q₀ z).comp (pairEquiv.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (HasFDerivAt.comp (f := ⇑pairEquiv.symm) (g := q₀) (t, 0)
      (hq₀d.differentiableAt (by simp)).hasFDerivAt
      (pairEquiv.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt).fderiv
  have hdet : 0 < (fderiv ℝ Q (t, 0) (1, 0)).1 * (fderiv ℝ Q (t, 0) (0, 1)).2
      - (fderiv ℝ Q (t, 0) (0, 1)).1 * (fderiv ℝ Q (t, 0) (1, 0)).2 := by
    have h₁ : PreservesOrientation (fderiv ℝ q₀ z).toLinearMap (euclideanOrientation 2)
        Skein.Torus.planeOrientation := by
      have h := hpres
      unfold PreservesOrientationAt differential at h
      rw [mfderiv_eq_fderiv] at h
      exact h
    have h₂ : PreservesOrientation pairEquiv.symm.toLinearEquiv.toLinearMap
        Skein.Torus.planeOrientation (euclideanOrientation 2) := by
      rw [← Floer.Heegaard.Nice.pairOrientation_eq]
      exact (preservesOrientation_push pairEquiv.toLinearEquiv (euclideanOrientation 2)).symm
        fun y => pairEquiv.apply_symm_apply y
    have h₃ : PreservesOrientation (fderiv ℝ Q (t, 0)).toLinearMap Skein.Torus.planeOrientation
        Skein.Torus.planeOrientation := by
      rw [hQd]
      exact h₂.comp h₁
    rw [preservesOrientation_self_iff_det_pos,
      ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two] at h₃
    simpa [LinearMap.toMatrix_apply] using h₃
  have hQv : fderiv ℝ Q (t, 0) (1, 0) = m • v := by
    rw [← hv]
    have h := ((hQc.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
    refine h.deriv.symm.trans ?_
    congr 1
    funext s
    exact congrArg (invFun w) (hax s)
  have hP : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℝ), e₂ q ∈ range w :=
    (hes.continuous.comp pairEquiv.symm.continuous).continuousAt
      (hwo.isOpen_range.mem_nhds ⟨x, hz.symm⟩)
  have hsl : ∀ q : ℝ × ℝ, 0 < q.2 → q.2 < 1 → σ (e₂ q) = l := fun q h1 h2 =>
    (hσ (pairEquiv.symm q) (by simp [h1, h2])).1
  have hsr : ∀ q : ℝ × ℝ, q.2 < 0 → -1 < q.2 → σ (e₂ q) = r := fun q h1 h2 => by
    have h := (hσ (pairEquiv.symm (q.1, -q.2)) (by simp [h1]; linarith)).2
    rw [← h]
    change σ (e (pairEquiv.symm q)) = _
    congr 2
    ext j
    fin_cases j <;> simp
  obtain ⟨h, ⟨⟨q, hq, hQq, hsq, hbq⟩, ⟨q', hq', hQq', hsq', hbq'⟩⟩, hl, hr⟩ :=
    ((eventually_exists_preimage_normal hQc rfl hdet hQv hm hP).and hside).exists
  have hQ0 : Q (t, 0) = x := hq₀z
  rw [hQ0] at hQq hQq'
  rw [← hQq, show w (Q q) = e₂ q from invFun_eq hq] at hl
  rw [← hQq', show w (Q q') = e₂ q' from invFun_eq hq'] at hr
  rw [abs_lt] at hbq hbq'
  constructor
  · intro hm0
    have h1 : 0 < q.2 := (mul_pos_iff_of_pos_left hm0).1 hsq
    have h2 : q'.2 < 0 := neg_pos.1 ((mul_pos_iff_of_pos_left hm0).1 (by linarith))
    exact ⟨(hsl q h1 hbq.2).symm.trans hl, (hsr q' h2 hbq'.1).symm.trans hr⟩
  · intro hm0
    have h1 : q.2 < 0 := by nlinarith
    have h2 : 0 < q'.2 := by nlinarith
    exact ⟨(hsl q' h2 hbq'.2).symm.trans hr, (hsr q h1 hbq.1).symm.trans hl⟩

namespace CurveSystem

variable [T2Space X]

/-- One arc of a curve system in a window, wound once where its parameter passes from `21 / 50`
to `12 / 25`: the angle in the parameter of the curve, its winding and the weight of the curve. -/
theorem exists_arcAngle {C : CurveSystem X} {σ : X → ℤ} (hwo : IsOpenEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o w) {γ : ℝ → ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hinj : Injective γ) (himm : ∀ u, deriv γ u ≠ 0)
    (hsub : range (w ∘ γ) ⊆ C.support) {u₀ : ℝ} {l₀ r₀ : ℤ}
    (hside : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      σ (w (γ u₀ + h • (-(deriv γ u₀).2, (deriv γ u₀).1))) = l₀ ∧
      σ (w (γ u₀ - h • (-(deriv γ u₀).2, (deriv γ u₀).1))) = r₀) :
    ∃ (i : Fin C.numCurves) (θ : ℝ → ℝ) (b : ℤ),
      ContDiff ℝ ∞ θ ∧ (∀ t, θ (t + 1) = θ t + b) ∧
      range (w ∘ γ) ⊆ (C.curve i).range ∧
      (∀ t u, C.curve i t = w (γ u) → ∃ k : ℤ, θ t = Saddle.windStep 1 u + k) ∧
      (∀ t, C.curve i t ∉ range (w ∘ γ) → ∃ k : ℤ, θ t = k) ∧
      ∀ (A : ℂˣ) l r, C.IsSideColours o σ i l r →
        windingPhase A b l r = windingPhase A (-1) l₀ r₀ := by
  obtain ⟨i, hi⟩ := C.exists_range_subset (hws.continuous.comp hγ.continuous) hsub
  obtain ⟨ν, hνc, hcν⟩ :=
    (C.curve i).exists_continuous_lift (hws.continuous.comp hγ.continuous) hi
  replace hcν : ∀ u, C.curve i (ν u) = w (γ u) := hcν
  have hmod : ∀ a c : ℝ, ∀ k : ℤ, ν a = ν c + k → a = c := fun a c k e => hinj (hwo.injective (by
    rw [← hcν a, ← hcν c, e]
    simpa using (C.curve i).periodic.int_mul k (ν c)))
  have hνi : Injective ν := fun a c e => hmod a c 0 (by simpa using e)
  set μ := invFun ν
  have hμν : ∀ u, μ (ν u) = u := leftInverse_invFun hνi
  have hJ : OrdConnected (range ν) := (isPreconnected_range hνc).ordConnected
  have hJo : IsOpen (range ν) := (isOpenEmbedding_of_continuous_injective hνc hνi).isOpen_range
  have hlen : ∀ a c, ν a - ν c < 1 := fun a c => by
    by_contra h
    obtain ⟨d, hd⟩ := hJ.out ⟨c, rfl⟩ ⟨a, rfl⟩
      (show ν c + 1 ∈ Icc (ν c) (ν a) from ⟨by linarith, by linarith⟩)
    have := hmod d c 1 (by simpa using hd)
    subst this
    linarith
  have hpar := exists_arc_parameter hwo hws hwp hγ himm (C.curve i) hνc hνi hcν
  have hside' := fun l r (h : C.IsSideColours o σ i l r) =>
    (h.eq_of_arc hwo hws hwp (hcν u₀) (hpar u₀).2.2.2 (hpar u₀).2.1 hside)
  -- the ends of the step and the values there
  obtain ⟨lo, hi', x₀, b, hlh, hlo, hhi, hstep₀, hstep₁, hphase⟩ :
      ∃ (lo hi' : ℝ) (x₀ b : ℤ), lo ≤ hi' ∧ lo ∈ range ν ∧ hi' ∈ range ν ∧
        (∀ u, ν u ≤ lo → Saddle.windStep 1 u = x₀) ∧
        (∀ u, hi' ≤ ν u → Saddle.windStep 1 u = x₀ + b) ∧
        ∀ (A : ℂˣ) l r, C.IsSideColours o σ i l r →
          windingPhase A b l r = windingPhase A (-1) l₀ r₀ := by
    have hone : ∀ u : ℝ, u ≤ 21 / 50 → Saddle.windStep 1 u = 1 := fun u hu => by
      rw [Saddle.windStep, one_mul, Saddle.ramp_eq_zero (by norm_num) hu, sub_zero]
    have hzero : ∀ u : ℝ, 12 / 25 ≤ u → Saddle.windStep 1 u = 0 := fun u hu => by
      rw [Saddle.windStep, one_mul, Saddle.ramp_eq_one (by norm_num) hu, sub_self]
    have hJμ : ∀ s ∈ range ν, ν (μ s) = s := fun s hs => invFun_eq hs
    rcases hνc.strictMono_of_inj hνi with hmono | hmono
    · have hμ0 : 0 < deriv μ (ν u₀) := lt_of_le_of_ne' (by
        rw [← derivWithin_of_isOpen hJo ⟨u₀, rfl⟩]
        exact MonotoneOn.derivWithin_nonneg fun a ha c hc hac => hmono.le_iff_le.1
          (by rwa [hJμ a ha, hJμ c hc])) (hpar u₀).2.1
      refine ⟨ν (21 / 50), ν (12 / 25), 1, -1, hmono.monotone (by norm_num), ⟨_, rfl⟩, ⟨_, rfl⟩,
        fun u hu => by rw [hone u (hmono.le_iff_le.1 hu)]; simp,
        fun u hu => by rw [hzero u (hmono.le_iff_le.1 hu)]; simp, fun A l r h => ?_⟩
      obtain ⟨rfl, rfl⟩ := (hside' l r h).1 hμ0
      rfl
    · have hμ0 : deriv μ (ν u₀) < 0 := lt_of_le_of_ne (by
        rw [← derivWithin_of_isOpen hJo ⟨u₀, rfl⟩]
        exact AntitoneOn.derivWithin_nonpos fun a ha c hc hac => hmono.le_iff_ge.1
          (by rwa [hJμ a ha, hJμ c hc])) (hpar u₀).2.1
      refine ⟨ν (12 / 25), ν (21 / 50), 0, 1, hmono.antitone (by norm_num), ⟨_, rfl⟩, ⟨_, rfl⟩,
        fun u hu => by rw [hzero u (hmono.le_iff_ge.1 hu)]; simp,
        fun u hu => by rw [hone u (hmono.le_iff_ge.1 hu)]; simp, fun A l r h => ?_⟩
      obtain ⟨rfl, rfl⟩ := (hside' l r h).2 hμ0
      rw [windingPhase, windingPhase, zpow_one, zpow_neg_one, inv_neg, inv_one,
        show (1 : ℤ) * (l * l - r * r) = -1 * (r * r - l * l) by ring]
  obtain ⟨ua, rfl⟩ := hlo
  obtain ⟨uc, rfl⟩ := hhi
  classical
  set G : ℝ → ℝ := fun s =>
    if s ∈ range ν then Saddle.windStep 1 (μ s) else if s ≤ ν ua then x₀ else x₀ + b
  have hGν : ∀ u, G (ν u) = Saddle.windStep 1 u := fun u => by
    change (if ν u ∈ range ν then _ else _) = _
    rw [if_pos ⟨u, rfl⟩, hμν]
  have hG₀ : ∀ s ≤ ν ua, G s = x₀ := fun s hs => by
    by_cases h : s ∈ range ν
    · obtain ⟨u, rfl⟩ := h
      rw [hGν, hstep₀ u hs]
    · change (if s ∈ range ν then _ else _) = _
      rw [if_neg h, if_pos hs]
  have hG₁ : ∀ s, ν uc ≤ s → G s = x₀ + b := fun s hs => by
    by_cases h : s ∈ range ν
    · obtain ⟨u, rfl⟩ := h
      rw [hGν, hstep₁ u hs]
    · change (if s ∈ range ν then _ else _) = _
      rw [if_neg h, if_neg fun h' => h ⟨ua, le_antisymm (hlh.trans hs) h'⟩]
  have hGs : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun s => by
    by_cases hs : s ∈ range ν
    · obtain ⟨u, rfl⟩ := hs
      refine ((Saddle.contDiff_windStep 1).contDiffAt.comp (ν u)
        (hpar u).1).congr_of_eventuallyEq ?_
      filter_upwards [hJo.mem_nhds ⟨u, rfl⟩] with s hs
      exact if_pos hs
    rcases lt_or_ge s (ν ua) with h | h
    · refine (contDiffAt_const (c := (x₀ : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with t ht using hG₀ t ht.le
    · have h' : ν uc < s := lt_of_not_ge fun h' => hs (hJ.out ⟨ua, rfl⟩ ⟨uc, rfl⟩ ⟨h, h'⟩)
      refine (contDiffAt_const (c := (x₀ : ℝ) + b)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h'] with t ht using hG₁ t ht.le
  obtain ⟨θ, hθ, hθ₁, hθk⟩ :=
    exists_periodic_step hlh (by linarith [hlen uc ua]) hGs hG₀ hG₁
  refine ⟨i, θ, b, hθ, hθ₁, hi, fun t u htu => ?_, fun t ht => ?_, hphase⟩
  · obtain ⟨k, rfl⟩ := (C.curve i).injective_mod (ν u) t ((hcν u).trans htu.symm)
    refine ⟨b * k, ?_⟩
    rw [hθk _ ⟨by linarith [hlen uc u], by linarith [hlen u ua]⟩, hGν]
    push_cast
    rfl
  · have hl := Int.floor_le (t - (ν uc - 1))
    have hr := Int.lt_floor_add_one (t - (ν uc - 1))
    set k := ⌊t - (ν uc - 1)⌋
    refine ⟨x₀ + b * k, ?_⟩
    have hnot : t - k ∉ range ν := by
      rintro ⟨u, hu⟩
      refine ht ⟨u, ?_⟩
      change w (γ u) = _
      rw [← hcν, hu]
      simpa using (C.curve i).periodic.sub_int_mul_eq (x := t) k
    have hlt : t - k ≤ ν ua := le_of_lt <| lt_of_not_ge fun h =>
      hnot (hJ.out ⟨ua, rfl⟩ ⟨uc, rfl⟩ ⟨h, by linarith⟩)
    have := hθk (t - k) ⟨by linarith, by linarith [hlen ua ua]⟩ k
    rw [sub_add_cancel, hG₀ _ hlt] at this
    rw [this]
    push_cast
    ring

end CurveSystem

end Window

end Canon

end
