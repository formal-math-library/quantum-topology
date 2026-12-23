/-
An oriented flow along the rim of a sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FunctionChart
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.FrameSign
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The rim of a sheet as the orbits of a flow

The rim is compact and is cut out by the height and by `Im φ` with independent differentials, so
it is a union of periodic orbits of a flow whose field, between an inward vector and a vector
along which `Im φ` increases, makes a positive frame.

## Main definitions

* `Canon.Sutured.Piece.IsRimFlow`

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_rimFlow`
* `Canon.Sutured.Piece.IsRimFlow.exists_period`
* `Canon.Sutured.Piece.IsRimFlow.exists_time`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N]

/-- Where a coordinate of a chart is a function, its differential is that coordinate of the
differential of the chart. -/
theorem mfderiv_coordinate {e : OpenPartialHomeomorph N E3}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {u : N → ℝ} {l : Fin 3}
    (hu : ∀ y ∈ e.source, e y l = u y) {x : N} (hx : x ∈ e.source) (v : E3) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) u x v =
      differential (𝓡 3) (𝓡 3) e x v l := by
  have hev : u =ᶠ[𝓝 x] (EuclideanSpace.proj (𝕜 := ℝ) l : E3 →L[ℝ] ℝ) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact (hu y hy).symm
  show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x v = _
  rw [hev.mfderiv_eq, mfderiv_comp x
    (EuclideanSpace.proj (𝕜 := ℝ) l).differentiableAt.mdifferentiableAt
    ((contMDiffAt_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

variable [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- A flow along the rim: it keeps the rim, and next to a vector into the side and one along
which `Im φ` increases its field makes a positive frame. -/
structure Piece.IsRimFlow (P : Piece N) (o : Manifold.Orientation (𝓡 3) N) (φ : N → ℂ)
    (ψ : ℝ → N → N) (T : N → E3) : Prop where
  isFlow : IsFlowOf ψ T
  mem_rim : ∀ q ∈ P.rim φ, ∀ t, ψ t q ∈ P.rim φ
  positive : ∀ q ∈ P.rim φ, ∀ n ν : E3, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) P.height q n →
    differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) q n = 0 →
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) q ν → 0 < frameVolume o q n (T q) ν
  tangent : ∀ q ∈ P.rim φ, differential (𝓡 3) 𝓘(ℝ, ℝ) P.height q (T q) = 0 ∧
    differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) q (T q) = 0

variable [T2Space N] [CompactSpace N]

/-- **The rim of a sheet is swept by an oriented flow.** -/
theorem Piece.IsSheet.exists_rimFlow (hφ : P.IsSheet φ) (o : Manifold.Orientation (𝓡 3) N) :
    ∃ ψ T, P.IsRimFlow o φ ψ T := by
  classical
  set h := P.height with hh'
  set I : N → ℝ := fun y => (φ y).im with hI'
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := P.isCompactSide.contMDiff
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ I := hφ.contMDiff_im
  set O : Set N := {y | 0 < (φ y).re}
  have hO : IsOpen O :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  let R : Set N := P.rim φ
  have hRcl : IsClosed R := (isClosed_eq hh.continuous continuous_const).inter
    (isClosed_eq hφ.contMDiff.continuous continuous_const)
  -- about each point of the rim a field along both levels with the right sign
  have hlocal : ∀ p ∈ R, ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧ ∃ V : N → E3,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) N)) W ∧
      ∀ x ∈ W, (differential (𝓡 3) 𝓘(ℝ, ℝ) h x (V x) = 0 ∧
          differential (𝓡 3) 𝓘(ℝ, ℝ) I x (V x) = 0) ∧
        ∀ n ν : E3, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h x n →
          differential (𝓡 3) 𝓘(ℝ, ℝ) I x n = 0 →
          0 < differential (𝓡 3) 𝓘(ℝ, ℝ) I x ν → 0 < frameVolume o x n (V x) ν := by
    intro p hp
    obtain ⟨e, he, hpe, hsub, -, hev⟩ := exists_chart_two_functions hO
      (show p ∈ O by simp [O, hp.2]) hh.contMDiffOn hI.contMDiffOn (hφ.transverse p hp.1 hp.2)
    set oE : Manifold.Orientation (𝓡 3) E3 := Manifold.Orientation.ofModel (𝓡 3) stdOrientation
    have hsE : ∀ y, oE.sign stdOrientation y = 1 := fun y => Manifold.Orientation.sign_of_eq rfl
    have hec : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e p := contMDiffAt_of_mem_maximalAtlas he hpe
    have hne := det_ne_zero_of_bijective
      (L := (show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) e p))
      ((MorseDynamics.mdifferentiable_chart he).mfderiv_bijective hpe)
    set δ := signedDet o oE e p
    obtain ⟨W, hWsub, hW, hpW⟩ := eventually_nhds_iff.1 ((eventually_signedDet_mul_pos o oE
      (f := fun _ => e) (g := id) continuousAt_id hec.continuousAt
      (hec.mfderiv_const (m := 0) (by simp)).continuousAt hne).and
        (e.open_source.mem_nhds hpe))
    obtain ⟨V, hV, hVe⟩ := Canon.exists_chartField he
      (v := fun _ => (if 0 < δ then -1 else 1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      contDiff_const
    refine ⟨W, hW, hpW, fun x hx => hsub (hWsub x hx).2, V, hV.mono fun x hx => (hWsub x hx).2,
      fun x hx => ?_⟩
    obtain ⟨hxd, hxe⟩ := hWsub x hx
    set D : E3 →L[ℝ] E3 := differential (𝓡 3) (𝓡 3) e x with hD
    let w : E3 := V x
    have hDV : D w = (if 0 < δ then -1 else 1 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) :=
      (hVe x hxe).1
    have hh0 : ∀ v : E3, differential (𝓡 3) 𝓘(ℝ, ℝ) h x v = D v 0 := fun v =>
      mfderiv_coordinate he (fun y hy => (hev y hy).1) hxe v
    have hI1 : ∀ v : E3, differential (𝓡 3) 𝓘(ℝ, ℝ) I x v = D v 1 := fun v =>
      mfderiv_coordinate he (fun y hy => (hev y hy).2) hxe v
    refine ⟨⟨(hh0 w).trans (by rw [hDV]; split_ifs <;> simp), (hI1 w).trans (by rw [hDV]; split_ifs <;> simp)⟩,
      fun n ν hn hn1 hν => ?_⟩
    rw [hh0] at hn
    rw [hI1] at hn1 hν
    have hmap : frameVolume oE (e x) (D n) (D w) (D ν) =
        signedDet o oE e x * frameVolume o x n w ν := frameVolume_map o oE e x n w ν
    simp only [frameVolume, hsE, one_mul] at hmap
    rw [hDV, det3_apply, hn1] at hmap
    simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.reduceEq, if_false, if_true,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_sub] at hmap
    show 0 < frameVolume o x n w ν
    have hpos : 0 < D n 0 * D ν 1 := mul_pos hn hν
    unfold frameVolume
    generalize o.sign stdOrientation x * det3 ![n, w, ν] = F at hmap ⊢
    rcases lt_or_gt_of_ne (show δ ≠ 0 from fun h0 => by
      change 0 < signedDet o oE e x * δ at hxd
      simp [h0] at hxd) with hneg | hp'
    · rw [if_neg hneg.not_gt] at hmap
      have : signedDet o oE e x < 0 := neg_of_mul_pos_left hxd hneg.le
      nlinarith
    · rw [if_pos hp'] at hmap
      have : 0 < signedDet o oE e x := pos_of_mul_pos_left hxd hp'.le
      nlinarith
  choose! W hWo hpW hWO V hVs hV using hlocal
  set U := ⋃ p ∈ R, W p with hU
  have hUo : IsOpen U := isOpen_biUnion fun p hp => hWo p hp
  have hRU : R ⊆ U := fun p hp => mem_biUnion hp (hpW p hp)
  obtain ⟨Z, hZo, hRZ, hZU⟩ := normal_exists_closure_subset hRcl hUo hRU
  let t : ∀ x : N, Set (TangentSpace (𝓡 3) x) := fun x =>
    {v | (x ∈ closure Z → differential (𝓡 3) 𝓘(ℝ, ℝ) h x v = 0 ∧
        differential (𝓡 3) 𝓘(ℝ, ℝ) I x v = 0) ∧
      (x ∈ R → ∀ n ν : E3, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h x n →
        differential (𝓡 3) 𝓘(ℝ, ℝ) I x n = 0 →
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) I x ν → 0 < frameVolume o x n v ν)}
  have ht : ∀ x, Convex ℝ (t x) := fun x v hv v' hv' a b ha hb hab => by
    refine ⟨fun hx => ?_, fun hx n ν h1 h2 h3 => ?_⟩
    · have key : ∀ (A : E3 →L[ℝ] ℝ) (u u' : E3), A u = 0 → A u' = 0 →
          A (a • u + b • u') = 0 := fun A u u' hu hu' => by simp [hu, hu']
      exact ⟨key _ _ _ (hv.1 hx).1 (hv'.1 hx).1, key _ _ _ (hv.1 hx).2 (hv'.1 hx).2⟩
    · refine lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hv.2 hx n ν h1 h2 h3) (hv'.2 hx n ν h1 h2 h3)
        ha hb hab) ?_
      exact (frameVolume_add_smul o x a b n (show E3 from v) (show E3 from v') ν).symm
  obtain ⟨S, hS⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := ⊤)
    (TangentSpace (𝓡 3) : N → Type _) t ht fun x₀ => by
      by_cases hx₀ : x₀ ∈ U
      · obtain ⟨p, hp, hx₀p⟩ := mem_iUnion₂.1 hx₀
        exact ⟨W p, (hWo p hp).mem_nhds hx₀p, fun y => V p y, hVs p hp,
          fun y hy => ⟨fun _ => (hV p hp y hy).1, fun _ => (hV p hp y hy).2⟩⟩
      · refine ⟨(closure Z)ᶜ, isClosed_closure.isOpen_compl.mem_nhds fun hc => hx₀ (hZU hc),
          fun _ => 0, (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : N → Type _)).contMDiffOn,
          fun y hy => ⟨fun hc => absurd hc hy, fun hR => absurd (subset_closure (hRZ hR)) hy⟩⟩
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf (X := fun x => S x) S.contMDiff
  refine ⟨ψ, fun x => S x, hψ, fun q hq r => ?_, fun q hq => (hS q).2 hq,
    fun q hq => (hS q).1 (subset_closure (hRZ hq))⟩
  have hoc : Continuous fun r => ψ r q :=
    hψ.continuous.comp (continuous_id.prodMk continuous_const)
  have hcl : IsClosed {r | ψ r q ∈ R} := hRcl.preimage hoc
  have hop : IsOpen {r | ψ r q ∈ R} := by
    rw [Metric.isOpen_iff]
    intro r₀ hr₀
    obtain ⟨ε, hε, hin⟩ := Metric.mem_nhds_iff.1 (hoc.continuousAt.preimage_mem_nhds
      (((hZo.inter hO)).mem_nhds (show ψ r₀ q ∈ Z ∩ O from
        ⟨hRZ hr₀, by simp [O, (show ψ r₀ q ∈ P.rim φ from hr₀).2]⟩)))
    refine ⟨ε, hε, fun r hr => ?_⟩
    have hconst : ∀ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
        (∀ y ∈ Z, differential (𝓡 3) 𝓘(ℝ, ℝ) u y (S y) = 0) → u (ψ r q) = u (ψ r₀ q) := by
      intro u hu h0
      refine (convex_ball r₀ ε).is_const_of_fderivWithin_eq_zero
        (fun y _ => (hψ.hasDerivAt_comp (hu.mdifferentiable (by simp)) q
          y).differentiableAt.differentiableWithinAt) (fun y hy => ?_) hr (Metric.mem_ball_self hε)
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
      refine ((hψ.hasDerivAt_comp (hu.mdifferentiable (by simp)) q y).congr_deriv
        (h0 _ (hin hy).1)).hasFDerivAt.fderiv.trans ?_
      ext; simp
    have hH : h (ψ r q) = 0 := by
      rw [hconst h hh fun y hy => ((hS y).1 (subset_closure hy)).1]
      exact (show ψ r₀ q ∈ P.rim φ from hr₀).1
    refine ⟨hH, hφ.eq_one_of_im_eq_zero hH.ge ?_ (show 0 < (φ (ψ r q)).re from (hin hr).2).le⟩
    show I (ψ r q) = 0
    rw [hconst I hI fun y hy => ((hS y).1 (subset_closure hy)).2]
    simp [I, (show ψ r₀ q ∈ P.rim φ from hr₀).2]
  have huniv : {r | ψ r q ∈ R} = univ := (isClopen_iff.1 ⟨hcl, hop⟩).resolve_left fun he => by
    have : (0 : ℝ) ∈ {r | ψ r q ∈ R} := by simpa [hψ.map_zero] using hq
    rw [he] at this
    exact this
  exact (huniv ▸ mem_univ r : r ∈ {r | ψ r q ∈ R})

namespace Piece.IsRimFlow

variable {o : Manifold.Orientation (𝓡 3) N} {ψ : ℝ → N → N} {T : N → E3}

omit [T2Space N] [CompactSpace N] in
/-- Near each of its points the rim has a coordinate with non-zero rate along the rim flow. -/
theorem exists_coordinate (hψ : P.IsRimFlow o φ ψ T) (hφ : P.IsSheet φ) {q : N}
    (hq : q ∈ P.rim φ) : ∃ e : OpenPartialHomeomorph N E3, q ∈ e.source ∧
      (∀ y ∈ e.source, e y 0 = P.height y ∧ e y 1 = (φ y).im) ∧
      ∃ w : ℝ, w ≠ 0 ∧ HasDerivAt (fun t => e (ψ t q) 2) w 0 := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hI := hφ.contMDiff_im
  obtain ⟨e, he, hqe, -, -, hev⟩ := exists_chart_two_functions isOpen_univ (mem_univ q)
    hh.contMDiffOn hI.contMDiffOn (hφ.transverse q hq.1 hq.2)
  set D : E3 →L[ℝ] E3 := differential (𝓡 3) (𝓡 3) e q with hDdef
  have hD : Bijective D := (MorseDynamics.mdifferentiable_chart he).mfderiv_bijective hqe
  obtain ⟨n, hn⟩ := hD.2 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  obtain ⟨ν, hν⟩ := hD.2 (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hn' : D n = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := hn
  have hν' : D ν = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := hν
  have hT0 : D (T q) 0 = 0 := by
    rw [← mfderiv_coordinate he (fun y hy => (hev y hy).1) hqe]; exact (hψ.tangent q hq).1
  have hT1 : D (T q) 1 = 0 := by
    rw [← mfderiv_coordinate he (fun y hy => (hev y hy).2) hqe]; exact (hψ.tangent q hq).2
  have hT2 : D (T q) 2 ≠ 0 := fun h2 => by
    have hpos := hψ.positive q hq n ν
      (by rw [mfderiv_coordinate he (fun y hy => (hev y hy).1) hqe, hn']; simp)
      (by rw [mfderiv_coordinate he (fun y hy => (hev y hy).2) hqe, hn']; simp)
      (by rw [mfderiv_coordinate he (fun y hy => (hev y hy).2) hqe, hν']; simp)
    have hz : D (T q) = 0 := by
      ext l; fin_cases l
      · simpa using hT0
      · simpa using hT1
      · simpa using h2
    have hTq : T q = 0 := hD.1 (show D (T q) = D 0 by rw [hz, map_zero])
    simp [frameVolume, det3_apply, hTq] at hpos
  set c : ℝ → E3 := fun t => e (ψ t q)
  have hd : HasDerivAt (fun t => c t 2) (D (T q) 2) 0 := by
    have h1 := (MorseDynamics.mdifferentiable_chart he).mdifferentiableAt hqe
    rw [← hψ.isFlow.map_zero q] at h1
    have h2 := HasMFDerivAt.comp 0 h1.hasMFDerivAt (hψ.isFlow.isIntegralCurve q 0)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h2
    have h3 : HasFDerivAt c (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (T q))) 0 := by
      refine h2.congr_fderiv ?_
      simp only [hψ.isFlow.map_zero]
      have hDe : differential (𝓡 3) (𝓡 3) e (ψ 0 q) = D := by rw [hψ.isFlow.map_zero]
      exact congrArg (fun A : E3 →L[ℝ] E3 => A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (T q))) hDe
    have h4 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
      h3.hasDerivAt
    exact h4.congr_deriv (by simp)
  exact ⟨e, hqe, hev, D (T q) 2, hT2, hd⟩

omit [T2Space N] [CompactSpace N] in
/-- Short orbits fill the rim near their points. -/
theorem image_mem_nhdsWithin (hψ : P.IsRimFlow o φ ψ T) (hφ : P.IsSheet φ) {q : N}
    (hq : q ∈ P.rim φ) {δ : ℝ} (hδ : 0 < δ) :
    (fun t => ψ t q) '' Ioo (-δ) δ ∈ 𝓝[P.rim φ] q := by
  obtain ⟨e, hqe, hev, w, hT2, hd⟩ := hψ.exists_coordinate hφ hq
  set c : ℝ → E3 := fun t => e (ψ t q)
  have hoc : Continuous fun t => ψ t q :=
    hψ.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε, hε, hεin⟩ := Metric.mem_nhds_iff.1 (hoc.continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds (show ψ 0 q ∈ e.source by rw [hψ.isFlow.map_zero]; exact hqe)))
  have hc0 : c 0 2 = e q 2 := by simp [c, hψ.isFlow.map_zero]
  -- times on both sides
  obtain ⟨η, ⟨hη0, hηδ⟩, hs1, hs2⟩ : ∃ η ∈ Ioo 0 (min ε δ),
      0 < (c η 2 - c 0 2) * w ∧ (c (-η) 2 - c 0 2) * w < 0 := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * (c t 2 - c 0 2) * w := by
      have h2 := hd.tendsto_slope_zero.mul_const (w)
      simp only [zero_add, smul_eq_mul] at h2
      exact h2.eventually (eventually_gt_nhds (mul_self_pos.2 hT2))
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have hb : 0 < min (min ε δ) r := lt_min (lt_min hε hδ) hr
    have hlt : min (min ε δ) r / 2 < r := by linarith [min_le_right (min ε δ) r]
    refine ⟨min (min ε δ) r / 2, ⟨by linarith, by linarith [min_le_left (min ε δ) r]⟩, ?_, ?_⟩
    · have h4 : 0 < (min (min ε δ) r / 2)⁻¹ * (c (min (min ε δ) r / 2) 2 - c 0 2) * w :=
        hrs ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hb)]
          exact hlt, (half_pos hb).ne'⟩
      rw [mul_assoc] at h4
      exact pos_of_mul_pos_right h4 (inv_pos.2 (half_pos hb)).le
    · have h4 : 0 < (-(min (min ε δ) r / 2))⁻¹ * (c (-(min (min ε δ) r / 2)) 2 - c 0 2) *
          w :=
        hrs ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hb)]
          exact hlt, neg_ne_zero.2 (half_pos hb).ne'⟩
      rw [mul_assoc] at h4
      exact neg_of_mul_pos_right h4 (inv_lt_zero.2 (neg_neg_of_pos (half_pos hb))).le
  have hηε : η < ε := hηδ.trans_le (min_le_left _ _)
  have hsrc : ∀ t ∈ Icc (-η) η, ψ t q ∈ e.source := fun t ht => hεin (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.2 ⟨ht.1, ht.2⟩).trans_lt hηε)
  have hcont : ContinuousOn (fun t => c t 2) (Icc (-η) η) :=
    (PiLp.continuous_apply 2 _ 2).comp_continuousOn
      (e.continuousOn.comp hoc.continuousOn hsrc)
  have hnear : ∀ᶠ r in 𝓝[P.rim φ] q, r ∈ e.source ∧
      e r 2 ∈ uIoo (c (-η) 2) (c η 2) := by
    refine eventually_nhdsWithin_of_eventually_nhds ((e.open_source.eventually_mem hqe).and
      (((PiLp.continuous_apply 2 _ 2).continuousAt.comp (e.continuousAt hqe)).eventually_mem
        (isOpen_Ioo.mem_nhds ?_)))
    rw [comp_apply, ← hc0]
    rcases lt_or_gt_of_ne hT2 with hn | hp
    · have h3 : c η 2 < c 0 2 := by nlinarith
      have h4 : c 0 2 < c (-η) 2 := by nlinarith
      exact ⟨min_lt_iff.2 (Or.inr h3), lt_max_iff.2 (Or.inl h4)⟩
    · have h3 : c 0 2 < c η 2 := by nlinarith
      have h4 : c (-η) 2 < c 0 2 := by nlinarith
      exact ⟨min_lt_iff.2 (Or.inl h4), lt_max_iff.2 (Or.inr h3)⟩
  filter_upwards [hnear, self_mem_nhdsWithin] with r ⟨hre, hr2⟩ hrR
  obtain ⟨t, ht, htv⟩ := intermediate_value_uIcc
    (by rwa [uIcc_of_le (neg_le_self hη0.le)]) (Ioo_subset_Icc_self hr2)
  rw [uIcc_of_le (neg_le_self hη0.le)] at ht
  refine ⟨t, ⟨by linarith [ht.1, hηδ.trans_le (min_le_right ε δ)],
    by linarith [ht.2, hηδ.trans_le (min_le_right ε δ)]⟩, e.injOn (hsrc t ht) hre ?_⟩
  have hm := hψ.mem_rim q hq t
  ext l; fin_cases l
  · exact ((hev _ (hsrc t ht)).1.trans hm.1).trans ((hev r hre).1.trans hrR.1).symm
  · exact ((hev _ (hsrc t ht)).2.trans (show (φ (ψ t q)).im = 0 by simp [hm.2])).trans
      ((hev r hre).2.trans (show (φ r).im = 0 by simp [hrR.2])).symm
  · exact htv

omit [T2Space N] in
/-- **Every point of the rim comes back at arbitrarily late times.** -/
theorem exists_period (hψ : P.IsRimFlow o φ ψ T) (hφ : P.IsSheet φ) {q : N} (hq : q ∈ P.rim φ)
    (a : ℝ) : ∃ τ, a < τ ∧ ψ τ q = q := by
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map (fun t => ψ t q) atTop)
  have hzR : z ∈ P.rim φ := by
    have hcl : IsClosed (P.rim φ) :=
      (isClosed_eq P.isCompactSide.contMDiff.continuous continuous_const).inter
        (isClosed_eq hφ.contMDiff.continuous continuous_const)
    exact hcl.closure_subset (mem_closure_iff_clusterPt.2
      (hz.mono (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun t => hψ.mem_rim q hq t)))))
  obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hψ.image_mem_nhdsWithin hφ hzR one_pos)
  have hfr : ∀ b, ∃ t, b < t ∧ ∃ u ∈ Ioo (-1 : ℝ) 1, ψ t q = ψ u z := fun b => by
    obtain ⟨t, htU, ht⟩ := ((mapClusterPt_iff_frequently.1 hz U hU).and_eventually
      (eventually_gt_atTop b)).exists
    obtain ⟨u, hu, he⟩ := hUsub ⟨htU, hψ.mem_rim q hq t⟩
    exact ⟨t, ht, u, hu, he.symm⟩
  obtain ⟨t₁, -, u₁, hu₁, h₁⟩ := hfr 0
  obtain ⟨t₂, ht₂, u₂, hu₂, h₂⟩ := hfr (t₁ + max a 0 + 3)
  refine ⟨(t₂ - u₂) - (t₁ - u₁), by linarith [le_max_left a 0, hu₁.1, hu₂.2], ?_⟩
  have key : ∀ {t u}, ψ t q = ψ u z → ψ (t - u) q = z := fun {t u} h => by
    rw [sub_eq_neg_add, hψ.isFlow.map_add, h, ← hψ.isFlow.map_add, neg_add_cancel,
      hψ.isFlow.map_zero]
  rw [sub_eq_neg_add (t₂ - u₂), hψ.isFlow.map_add, key h₂, ← key h₁, ← hψ.isFlow.map_add,
    neg_add_cancel, hψ.isFlow.map_zero]

omit [T2Space N] [CompactSpace N] in
/-- A point of the rim does not come back at short times. -/
theorem eventually_ne (hψ : P.IsRimFlow o φ ψ T) (hφ : P.IsSheet φ) {q : N}
    (hq : q ∈ P.rim φ) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ψ t q ≠ q := by
  obtain ⟨e, hqe, -, w, hw, hd⟩ := hψ.exists_coordinate hφ hq
  filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd).eventually_ne hw] with t ht heq
  simp [slope_def_field, heq, hψ.isFlow.map_zero] at ht

omit [T2Space N] [CompactSpace N] in
/-- The component of a point of the rim lies in its orbit. -/
theorem exists_time (hψ : P.IsRimFlow o φ ψ T) (hφ : P.IsSheet φ) {q r : N} (hq : q ∈ P.rim φ)
    (hr : r ∈ connectedComponentIn (P.rim φ) q) : ∃ t, ψ t q = r := by
  have hopen : ∀ z ∈ P.rim φ, ∃ U, IsOpen U ∧ z ∈ U ∧ U ∩ P.rim φ ⊆ range fun t => ψ t z := by
    intro z hz
    obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hψ.image_mem_nhdsWithin hφ hz one_pos)
    obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hV, hzV, fun y hy =>
      image_subset_range _ _ (hsub ⟨hVU hy.1, hy.2⟩)⟩
  choose! U hUo hzU hUsub using hopen
  set O := range fun t => ψ t q
  have hmem : ∀ z ∈ P.rim φ, ∀ y ∈ U z ∩ P.rim φ, (y ∈ O ↔ z ∈ O) := by
    intro z hz y hy
    obtain ⟨u, hu⟩ := hUsub z hz hy
    simp only at hu
    refine ⟨fun ⟨t, ht⟩ => ⟨-u + t, ?_⟩, fun ⟨t, ht⟩ => ⟨u + t, ?_⟩⟩
    · simp only at ht ⊢
      rw [hψ.isFlow.map_add, ht, ← hu, ← hψ.isFlow.map_add, neg_add_cancel, hψ.isFlow.map_zero]
    · simp only at ht ⊢
      rw [hψ.isFlow.map_add, ht, hu]
  set A := ⋃ z ∈ P.rim φ ∩ O, U z
  set B := ⋃ z ∈ P.rim φ \ O, U z
  have hsub : connectedComponentIn (P.rim φ) q ⊆ A := by
    have hC : connectedComponentIn (P.rim φ) q ⊆ P.rim φ := connectedComponentIn_subset _ _
    by_contra hne
    obtain ⟨y, hy, hyA⟩ := not_subset.1 hne
    have hyB : y ∈ B := by
      refine mem_biUnion (x := y) ⟨hC hy, fun hO => hyA (mem_biUnion ⟨hC hy, hO⟩ (hzU y (hC hy)))⟩
        (hzU y (hC hy))
    obtain ⟨x, hxC, hxA, hxB⟩ := isPreconnected_connectedComponentIn A B
      (isOpen_biUnion fun z hz => hUo z hz.1) (isOpen_biUnion fun z hz => hUo z hz.1)
      (fun x hx => by
        by_cases hxO : x ∈ O
        · exact Or.inl (mem_biUnion ⟨hC hx, hxO⟩ (hzU x (hC hx)))
        · exact Or.inr (mem_biUnion (x := x) ⟨hC hx, hxO⟩ (hzU x (hC hx))))
      ⟨q, mem_connectedComponentIn hq,
        mem_biUnion ⟨hq, ⟨0, hψ.isFlow.map_zero q⟩⟩ (hzU q hq)⟩ ⟨y, hy, hyB⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxA
    obtain ⟨z', hz', hxz'⟩ := mem_iUnion₂.1 hxB
    exact hz'.2 ((hmem z' hz'.1 x ⟨hxz', hC hxC⟩).1 ((hmem z hz.1 x ⟨hxz, hC hxC⟩).2 hz.2))
  obtain ⟨z, hz, hrz⟩ := mem_iUnion₂.1 (hsub hr)
  exact (hmem z hz.1 r ⟨hrz, connectedComponentIn_subset _ _ hr⟩).2 hz.2

end Piece.IsRimFlow

end Canon.Sutured

end
