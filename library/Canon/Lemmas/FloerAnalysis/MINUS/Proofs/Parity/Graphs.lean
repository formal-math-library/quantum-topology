/-
Graphs over the core of a band and their genericity.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Laws
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height

/-!
# Graphs in a band

A periodic function gives a graph over the core of a band, the core of the sheared band.  In the
affine family of graphs of `f + R • w`, where `w` has simple zeros, almost every member is
transverse to a given curve (Sard in dimension one), and misses given points off the zeros of `w`.
At a point of the core the turn of three lines is the sign of the product of their three
determinants in the coordinates of the band.

## Main definitions

* `FloerAnalysis.MinusParity.wave p`: a periodic function with simple zeros at `0` and `p`.
* `FloerAnalysis.MinusParity.bandFun e φ`: a periodic function of the band coordinates on the
  surface.
* `FloerAnalysis.MinusParity.shearBand e f a`: the band sheared by `f` and shifted by `a`.
* `FloerAnalysis.MinusParity.graph he f hf hper`: the graph of `f`.

## Main results

* `FloerAnalysis.MinusParity.volume_not_isTransverse_graph`: genericity in an affine family.
* `FloerAnalysis.MinusParity.area_apply`, `area_ne_zero`: the area in band coordinates.
-/

noncomputable section

open Set Function Filter Topology Canon MeasureTheory
open scoped Manifold ContDiff Real

namespace FloerAnalysis.MinusParity

/-! ### The wave -/

/-- A periodic function with simple zeros at `0` and at `p`. -/
def wave (p t : ℝ) : ℝ := Real.sin (π * t) * Real.sin (π * (t - p))

/-- The wave is smooth. -/
theorem contDiff_wave (p : ℝ) : ContDiff ℝ ∞ (wave p) :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- The wave has period one. -/
theorem periodic_wave (p : ℝ) : Periodic (wave p) 1 := fun t => by
  simp only [wave]
  rw [show π * (t + 1) = π * t + π by ring, show π * (t + 1 - p) = π * (t - p) + π by ring,
    Real.sin_add_pi, Real.sin_add_pi, neg_mul_neg]

/-- The wave vanishes at zero. -/
@[simp] theorem wave_zero (p : ℝ) : wave p 0 = 0 := by simp [wave]

/-- The wave vanishes at its second zero. -/
@[simp] theorem wave_self (p : ℝ) : wave p p = 0 := by simp [wave]

/-- The derivative of the wave. -/
theorem hasDerivAt_wave (p t : ℝ) :
    HasDerivAt (wave p) (π * Real.cos (π * t) * Real.sin (π * (t - p)) +
      Real.sin (π * t) * (π * Real.cos (π * (t - p)))) t := by
  have h1 : HasDerivAt (fun u => Real.sin (π * u)) (Real.cos (π * t) * π) t := by
    simpa using ((hasDerivAt_id t).const_mul π).sin
  have h2 : HasDerivAt (fun u => Real.sin (π * (u - p))) (Real.cos (π * (t - p)) * π) t := by
    simpa using (((hasDerivAt_id t).sub_const p).const_mul π).sin
  exact (h1.mul h2).congr_deriv (by ring)

/-- In a period the wave vanishes only at `0` and `p`. -/
theorem wave_eq_zero_iff {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    wave p t = 0 ↔ t = 0 ∨ t = p := by
  refine ⟨fun h => ?_, fun h => by rcases h with rfl | rfl <;> simp⟩
  rcases mul_eq_zero.1 h with h | h
  · left
    by_contra hne
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_le_of_ne ht.1 (Ne.symm hne)))
      (mul_lt_of_lt_one_right Real.pi_pos ht.2)).ne' h
  · right
    rcases lt_trichotomy t p with hlt | heq | hgt
    · exact absurd h (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, ht.1, hp.2])).ne
    · exact heq
    · exact absurd h (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.2 hgt))
        (mul_lt_of_lt_one_right Real.pi_pos (by linarith [hp.1, ht.2]))).ne'

/-- The zeros of the wave are simple. -/
theorem deriv_wave_ne_zero {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (h : wave p t = 0) :
    deriv (wave p) t ≠ 0 := by
  rw [(hasDerivAt_wave p t).deriv]
  have hsp : Real.sin (π * p) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp.1)
      (mul_lt_of_lt_one_right Real.pi_pos hp.2)).ne'
  rcases mul_eq_zero.1 h with h | h
  · have hc : Real.cos (π * t) ≠ 0 := fun hc => by
      simpa [h, hc] using Real.sin_sq_add_cos_sq (π * t)
    simp only [h, zero_mul, add_zero, mul_sub, Real.sin_sub, zero_sub]
    exact mul_ne_zero (mul_ne_zero Real.pi_ne_zero hc) (neg_ne_zero.2 (mul_ne_zero hc hsp))
  · have hc : Real.cos (π * (t - p)) ≠ 0 := fun hc => by
      simpa [h, hc] using Real.sin_sq_add_cos_sq (π * (t - p))
    simp only [h, mul_zero, zero_add]
    rw [show π * t = π * (t - p) + π * p by ring, Real.sin_add, h, zero_mul, zero_add]
    exact mul_ne_zero (mul_ne_zero hc hsp) (mul_ne_zero Real.pi_ne_zero hc)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {e : ℝ × ℝ → F}

/-! ### Periodic functions of the band coordinates on the surface -/

/-- A function of the band coordinates, read on the surface; `0` off the band. -/
def bandFun (e : ℝ × ℝ → F) (φ : ℝ × ℝ → ℝ) : F → ℝ := extend e φ 0

variable (he : IsAnnularBand (𝓡 2) e)
include he

/-- A periodic function of the band coordinates takes its values on the surface. -/
theorem bandFun_apply {φ : ℝ × ℝ → ℝ} (hφ : ∀ s, Periodic (fun x => φ (x, s)) 1) (q : ℝ × ℝ) :
    bandFun e φ (e q) = φ q := by
  refine FactorsThrough.extend_apply (fun a b hab => ?_) _ q
  obtain ⟨h2, m, h1⟩ := he.injective_mod a b hab
  rw [show b = (a.1 + m, a.2) from Prod.ext h1 h2.symm]
  simpa using ((hφ a.2).int_mul m a.1).symm

variable [IsManifold (𝓡 2) ∞ F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A smooth periodic function of the band coordinates is smooth on the band. -/
theorem contMDiffAt_bandFun {φ : ℝ × ℝ → ℝ} (hs : ContDiff ℝ ∞ φ)
    (hφ : ∀ s, Periodic (fun x => φ (x, s)) 1) (q : ℝ × ℝ) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (bandFun e φ) (e q) := by
  have hl := he.isLocalDiffeomorph q
  refine ((hs.contMDiff.contMDiffAt).comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with x hx
  conv_lhs => rw [← hl.localInverse_right_inv hx]
  exact bandFun_apply he hφ _

omit [IsManifold (𝓡 2) ∞ F] in
/-- At a point of a band the velocity of a curve is the image of a vector of the coordinates,
which computes the derivative along the curve of every function of the coordinates. -/
theorem exists_velocity_lift (g : SimpleClosedCurve (𝓡 2) F) {u : ℝ} {q : ℝ × ℝ} (hq : e q = g u) :
    ∃ z : ℝ × ℝ, z ≠ 0 ∧ g.velocity u = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q z ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ s, Periodic (fun x => φ (x, s)) 1) →
        HasDerivAt (fun r => bandFun e φ (g r)) (fderiv ℝ φ q z) u := by
  obtain ⟨z, hz⟩ := (he.bijective_mfderiv q).2 (g.velocity u)
  refine ⟨z, fun h => g.immersion u ?_, hz.symm, fun φ hs hφ => ?_⟩
  · exact hz.symm.trans (h ▸ map_zero _)
  have hb := (contMDiffAt_bandFun he hs hφ q).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (bandFun e φ ∘ e) q = fderiv ℝ φ q := by
    rw [show bandFun e φ ∘ e = φ from funext (bandFun_apply he hφ), mfderiv_eq_fderiv]
  rw [mfderiv_comp q hb (he.contMDiff.mdifferentiableAt (by simp))] at hcomp
  have hc := mfderiv_comp (I' := 𝓡 2) u (g := bandFun e φ) (f := g.toFun) (hq ▸ hb)
    (g.contMDiff_toFun.mdifferentiableAt (by simp))
  have hd : DifferentiableAt ℝ (fun r => bandFun e φ (g r)) u :=
    mdifferentiableAt_iff_differentiableAt.1
      (((hq ▸ hb : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (bandFun e φ) (g u))).comp u
        (g.contMDiff_toFun.mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv] at hc
  refine hd.hasDerivAt.congr_deriv ((congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hc).trans ?_)
  change mfderiv (𝓡 2) 𝓘(ℝ) (bandFun e φ) (g u) (g.velocity u) = _
  rw [← hz, ← hq]
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L z) hcomp

omit [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of a parallel. -/
theorem velocity_parallel (s t : ℝ) :
    (he.parallel s).velocity t = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, s) (1, 0) := by
  have hd : HasFDerivAt (fun x : ℝ => (x, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const s t)
  have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) t (g := e) (f := fun x : ℝ => (x, s))
    (he.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hd.fderiv] at hc
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) hc

/-! ### Sheared bands and graphs -/

omit he [IsManifold (𝓡 2) ∞ F] in
/-- The band shifted by `a` along itself and sheared by `f`. -/
def shearBand (e : ℝ × ℝ → F) (f : ℝ → ℝ) (a : ℝ) : ℝ × ℝ → F :=
  fun q => e (q.1 + a, q.2 + f (q.1 + a))

omit [IsManifold (𝓡 2) ∞ F] in
/-- The differential of a sheared band. -/
theorem mfderiv_shearBand {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (q z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (shearBand e f a) q z =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (q.1 + a, q.2 + f (q.1 + a))
        (z.1, z.2 + deriv f (q.1 + a) * z.1) := by
  have h1 : HasFDerivAt (fun r : ℝ × ℝ => r.1 + a) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.add_const a
  have hd : HasFDerivAt (fun r : ℝ × ℝ => (r.1 + a, r.2 + f (r.1 + a)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ +
        deriv f (q.1 + a) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    h1.prodMk (hasFDerivAt_snd.add
      (((hf.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt q h1))
  have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q (g := e)
    (f := fun r : ℝ × ℝ => (r.1 + a, r.2 + f (r.1 + a)))
    (he.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hd.fderiv] at hc
  refine (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L z) hc).trans ?_
  rfl

omit [IsManifold (𝓡 2) ∞ F] in
/-- A sheared band is a band. -/
theorem isAnnularBand_shearBand {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1) (a : ℝ) :
    IsAnnularBand (𝓡 2) (shearBand e f a) where
  contMDiff := he.contMDiff.comp ((contDiff_fst.add contDiff_const).prodMk
    (contDiff_snd.add (hf.comp (contDiff_fst.add contDiff_const)))).contMDiff
  periodic x s := by
    simp only [shearBand]
    rw [show x + 1 + a = x + a + 1 by ring, he.periodic, hper]
  injective_mod p q h := by
    obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ h
    have hm : q.1 = p.1 + m := by simp only at h1; linarith
    have hf' : f (q.1 + a) = f (p.1 + a) := by
      rw [hm, show p.1 + m + a = p.1 + a + m by ring]
      simpa using hper.int_mul m (p.1 + a)
    exact ⟨by simp only at h2; linarith, m, hm⟩
  bijective_mfderiv q := by
    have h : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (shearBand e f a) q) =
        ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (q.1 + a, q.2 + f (q.1 + a))) ∘
          fun z : ℝ × ℝ => (z.1, z.2 + deriv f (q.1 + a) * z.1) :=
      funext fun z => mfderiv_shearBand he hf a q z
    rw [h]
    refine (he.bijective_mfderiv _).comp (bijective_iff_has_inverse.2
      ⟨fun z : ℝ × ℝ => (z.1, z.2 - deriv f (q.1 + a) * z.1), fun z : ℝ × ℝ => ?_,
        fun z : ℝ × ℝ => ?_⟩) <;>
    exact Prod.ext rfl (by simp)

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] he in
/-- Shearing does not leave the band. -/
theorem range_shearBand_subset (e : ℝ × ℝ → F) (f : ℝ → ℝ) (a : ℝ) :
    range (shearBand e f a) ⊆ range e :=
  range_subset_iff.2 fun _ => ⟨_, rfl⟩

/-- The graph of a periodic function over the core. -/
def graph {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1) : SimpleClosedCurve (𝓡 2) F :=
  (isAnnularBand_shearBand he hf hper 0).parallel 0

omit [IsManifold (𝓡 2) ∞ F] in
/-- The points of a graph. -/
theorem graph_apply {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1) (t : ℝ) :
    graph he hf hper t = e (t, f t) := by
  show shearBand e f 0 (t, 0) = _
  simp [shearBand]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of a graph. -/
theorem velocity_graph {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1) (t : ℝ) :
    (graph he hf hper).velocity t = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, f t) (1, deriv f t) := by
  rw [graph, velocity_parallel, mfderiv_shearBand he hf]
  simp only [zero_add, add_zero, mul_one]
  rw [show (t + 0, 0 + f (t + 0)) = (t, f t) by simp]

omit [IsManifold (𝓡 2) ∞ F] in
/-- Almost every member of an affine family of graphs, the direction having simple zeros, is
transverse to a curve, and misses any countable set off the zeros of the direction. -/
theorem volume_not_isTransverse_graph {f w : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfp : Periodic f 1)
    (hw : ContDiff ℝ ∞ w) (hwp : Periodic w 1) (hw0 : ∀ t, w t = 0 → deriv w t ≠ 0)
    (hR : ∀ R : ℝ, ContDiff ℝ ∞ fun t => f t + R * w t)
    (hRp : ∀ R : ℝ, Periodic (fun t => f t + R * w t) 1)
    (g : SimpleClosedCurve (𝓡 2) F) :
    volume {R | ¬ (graph he (hR R) (hRp R)).IsTransverse g} = 0 := by
  set N : ℝ → ℝ := fun u => bandFun e (fun q => q.2 - f q.1) (g u) with hN
  set W : ℝ → ℝ := fun u => bandFun e (fun q => w q.1) (g u) with hW
  have hNs : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 - f q.1 := contDiff_snd.sub (hf.comp contDiff_fst)
  have hWs : ContDiff ℝ ∞ fun q : ℝ × ℝ => w q.1 := hw.comp contDiff_fst
  have hNp : ∀ s, Periodic (fun x => ((fun q : ℝ × ℝ => q.2 - f q.1) (x, s))) 1 := fun s x => by
    simp only; rw [hfp x]
  have hWp : ∀ s, Periodic (fun x => ((fun q : ℝ × ℝ => w q.1) (x, s))) 1 := fun s x => hwp x
  set S := {u | g u ∈ range e} with hS
  -- the parameters of the graphs through the zeros of the direction
  set T := {u ∈ S | W u = 0 ∧ deriv W u ≠ 0} with hT
  have hTc : T.Countable := by
    have hd : DiscreteTopology T := by
      refine discreteTopology_subtype_iff.2 fun u hu => ?_
      obtain ⟨q, hq⟩ := hu.1
      obtain ⟨z, -, -, hz⟩ := exists_velocity_lift he g hq
      have hev := (hz _ hWs hWp).eventually_ne (c := 0)
        (by rw [← (hz _ hWs hWp).deriv]; exact hu.2.2)
      rw [← disjoint_iff, disjoint_principal_right]
      filter_upwards [hev] with v hv hvT using hv hvT.2.1
    exact countable_coe_iff.1 countable_of_Lindelof_of_discrete
  refine measure_mono_null (t := (fun u => N u / W u) '' {u ∈ S | W u ≠ 0 ∧
      deriv (fun v => N v / W v) u = 0} ∪ (fun u => deriv N u / deriv W u) '' T) (fun R hbad => ?_)
    (measure_union_null ?_ ((hTc.image _).measure_zero _))
  · rw [mem_ofPred_eq, graph, IsAnnularBand.isTransverse_parallel_iff] at hbad
    push Not at hbad
    obtain ⟨u, hu, h0, h1⟩ := hbad
    obtain ⟨q', hq'⟩ := hu
    have hq : e (q'.1 + 0, q'.2 + (f (q'.1 + 0) + R * w (q'.1 + 0))) = g u := hq'
    obtain ⟨z, -, -, hz⟩ := exists_velocity_lift he g hq
    have hNd : HasDerivAt N _ u := hz _ hNs hNp
    have hWd : HasDerivAt W _ u := hz _ hWs hWp
    have hu' : g u ∈ range e := ⟨_, hq⟩
    -- the height over the graph along the curve
    have hh : ∀ᶠ v in 𝓝 u, bandHeight (shearBand e (fun t => f t + R * w t) 0) (g v) =
        N v - R * W v := by
      filter_upwards [g.contMDiff_toFun.continuous.continuousAt.eventually
        ((isAnnularBand_shearBand he (hR R) (hRp R) 0).isOpen_range.mem_nhds ⟨q', hq'⟩)]
        with v ⟨p, hp⟩
      show bandHeight _ (g.toFun v) = bandFun e _ (g.toFun v) - R * bandFun e _ (g.toFun v)
      rw [← hp, (isAnnularBand_shearBand he (hR R) (hRp R) 0).bandHeight_apply, shearBand,
        bandFun_apply he hNp, bandFun_apply he hWp]
      simp only [add_zero]
      ring
    rw [hh.self_of_nhds] at h0
    have hd : deriv N u - R * deriv W u = 0 := by
      rw [← h1, EventuallyEq.deriv_eq hh, hNd.deriv, hWd.deriv]
      exact (hNd.sub (hWd.const_mul R)).deriv.symm
    by_cases hW0 : W u = 0
    · have hW1 : deriv W u ≠ 0 := fun hW1 => by
        -- otherwise the velocity of the curve vanishes
        have hN1 : deriv N u = 0 := by rw [hW1, mul_zero, sub_zero] at hd; exact hd
        obtain ⟨z', hz'0, -, hz'⟩ := exists_velocity_lift he g hq
        have eN : deriv N u = _ := (hz' _ hNs hNp).deriv
        have eW : deriv W u = _ := (hz' _ hWs hWp).deriv
        set q : ℝ × ℝ := (q'.1 + 0, q'.2 + (f (q'.1 + 0) + R * w (q'.1 + 0))) with hqdef
        have hwd : HasFDerivAt (fun r : ℝ × ℝ => w r.1)
            (deriv w q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
          (hw.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst
        have hfd : HasFDerivAt (fun r : ℝ × ℝ => r.2 - f r.1)
            (ContinuousLinearMap.snd ℝ ℝ ℝ - deriv f q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
          hasFDerivAt_snd.sub
            ((hf.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst)
        rw [hfd.fderiv, hN1] at eN
        rw [hwd.fderiv, hW1] at eW
        simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd',
          smul_eq_mul] at eN eW
        have hwq : w q.1 = 0 := by
          have h' : bandFun e (fun r => w r.1) (g.toFun u) = 0 := hW0
          rwa [← hq, bandFun_apply he hWp] at h'
        have hz1 : z'.1 = 0 := (mul_eq_zero.1 eW.symm).resolve_left (hw0 _ hwq)
        rw [hz1, mul_zero, sub_zero] at eN
        exact hz'0 (Prod.ext hz1 eN.symm)
      refine .inr ⟨u, ⟨hu', hW0, hW1⟩, ?_⟩
      show deriv N u / deriv W u = R
      rw [div_eq_iff hW1]
      linarith
    · refine .inl ⟨u, ⟨hu', hW0, ?_⟩, ?_⟩
      · have hdiv : HasDerivAt (fun v => N v / W v) _ u := hNd.div hWd hW0
        rw [hdiv.deriv]
        rw [hNd.deriv, hWd.deriv] at hd
        have hN0 : N u = R * W u := by linarith
        rw [hN0, div_eq_zero_iff]
        left
        linear_combination (W u) * hd
      · show N u / W u = R
        rw [div_eq_iff hW0]
        linarith
  · refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun u => ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun v => N v / W v) u))
      (fun u hu => ?_) fun u hu => by simp [ContinuousLinearMap.det, hu.2.2]
    obtain ⟨q, hq⟩ := hu.1
    obtain ⟨z, -, -, hz⟩ := exists_velocity_lift he g hq
    exact ((hz _ hNs hNp).differentiableAt.div (hz _ hWs hWp).differentiableAt hu.2.1).hasDerivAt
      |>.hasFDerivAt.hasFDerivWithinAt

/-! ### Areas in band coordinates -/

omit he in
/-- The area of two vectors in band coordinates is the determinant times that of the axes. -/
theorem area_apply (o : ManifoldOrientation (𝓡 2) F) (p : F) (q x y : ℝ × ℝ) :
    area o p (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q x) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q y) =
      (x.1 * y.2 - x.2 * y.1) * area o p (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q (0, 1)) := by
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q
  set om := ((o.orient p).someVector.domDomCongr (finCongr finrank_euclideanSpace_fin))
  set b := Module.Basis.finTwoProd ℝ
  have h := congrArg (fun A : (ℝ × ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ => A ![x, y])
    ((om.compLinearMap D.toLinearMap).eq_smul_basis_det b)
  simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h
  have e1 : ∀ u v : ℝ × ℝ, (fun i => D.toLinearMap (![u, v] i)) = ![D u, D v] := fun u v =>
    funext fun i => by fin_cases i <;> rfl
  have e2 : (fun i => D.toLinearMap (b i)) = ![D (1, 0), D (0, 1)] := funext fun i => by
    fin_cases i <;> simp [b]
  rw [e1, e2] at h
  show om ![D x, D y] = _ * om ![D (1, 0), D (0, 1)]
  rw [h, Module.Basis.det_apply, Matrix.det_fin_two, mul_comm]
  congr 1
  simp [b, Module.Basis.toMatrix_apply]
  ring

/-- The area of the axes of a band does not vanish. -/
theorem area_ne_zero (o : ManifoldOrientation (𝓡 2) F) (p : F) (q : ℝ × ℝ) :
    area o p (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q (0, 1)) ≠ 0 := by
  intro h0
  refine Module.Ray.someVector_ne_zero (o.orient p) (AlternatingMap.ext fun v => ?_)
  set om := ((o.orient p).someVector.domDomCongr (finCongr finrank_euclideanSpace_fin))
  obtain ⟨x, hx⟩ := (he.bijective_mfderiv q).2 (v ((finCongr finrank_euclideanSpace_fin).symm 0))
  obtain ⟨y, hy⟩ := (he.bijective_mfderiv q).2 (v ((finCongr finrank_euclideanSpace_fin).symm 1))
  have h := area_apply (e := e) o p q x y
  rw [h0, mul_zero, hx, hy] at h
  refine Eq.trans ?_ h
  show _ = om ![_, _]
  simp only [om, AlternatingMap.domDomCongr_apply]
  congr 1
  funext i
  obtain ⟨k, rfl⟩ := (finCongr finrank_euclideanSpace_fin).symm.surjective i
  fin_cases k <;> rfl

omit he in
/-- The turn of three lines in band coordinates. -/
theorem turn_apply (o : ManifoldOrientation (𝓡 2) F) (q x y z : ℝ × ℝ) :
    turn o (e q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q x) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q y)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q z) =
      (x.1 * y.2 - x.2 * y.1) * (y.1 * z.2 - y.2 * z.1) * (z.1 * x.2 - z.2 * x.1) *
        area o (e q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q (0, 1)) ^ 3 := by
  show area o _ _ _ * area o _ _ _ * area o _ _ _ = _
  rw [area_apply o _ q x y, area_apply o _ q y z, area_apply o _ q z x]
  ring

end FloerAnalysis.MinusParity
