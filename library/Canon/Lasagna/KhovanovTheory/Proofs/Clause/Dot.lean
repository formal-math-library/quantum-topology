/-
Flat discs without balls and the product over the round unknot.
-/
import Canon.Lasagna.SphereProduct.Proofs.DotSlide.Pairs
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.SurfaceOrientation
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames
import Canon.Lemmas.Topology.CircleLog

/-!
# The value of a disc

A diagram without balls on the flat disc is the standard one up to isotopy rel boundary: its
orientation is fixed at the circle and its framing, read in the normal plane, has a logarithm, as
the disc is simply connected.  So discs have one value.  The product over the round unknot is an
annulus in the flat disc, oriented as the disc is and framed by `e₂` scaled with the norm.

## Main results

* `FurtherTheory.KhRTwoDot.of_evaluate_eq_of_flatDisc`: discs have one value.
* `FurtherTheory.KhRTwoDot.cone_roundUnknot`, `FurtherTheory.KhRTwoDot.coneFrames_roundUnknot`,
  `FurtherTheory.KhRTwoDot.coneFraming_roundUnknot`: the product over the round unknot.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Metric

noncomputable section

namespace FurtherTheory.KhRTwoDot

open Lasagna Lasagna.DotSlide

universe v w

local instance : ChartedSpace (EuclideanHalfSpace 2) SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiIsManifold

/-- Two discs without balls have the same positive bases. -/
theorem frames_eq_of_flatDisc {U V : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hU : U.surface.carrier = flatDisc) (hV : V.surface.carrier = flatDisc) :
    U.surface.frames = V.surface.frames := by
  have e : flatDisc = closedBall (0 : Space) 1 ∩ (flatPlane : Set Space) :=
    ext fun _ => mem_flatDisc_iff
  refine Surface.frames_eq_of_side (hU.trans hV.symm) fun x hx => ?_
  have hpre : IsPreconnected U.surface.carrier := by
    rw [hU, e]
    exact ((convex_closedBall (0 : Space) 1).inter flatPlane.convex).isPreconnected
  let v : TangentBundle (𝓡 3) (sphere (0 : Space) 1) := ⟨Knot.SphereTube.greatCircle 0 0,
    (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) 0 (1 : ℝ)⟩
  have hv : v ∈ roundUnknot.tangents := ⟨0, 1, one_pos, rfl⟩
  obtain ⟨a, ha, hq⟩ := U.crosses_standard'.2.1 v hv
  obtain ⟨b, hb, hq'⟩ := V.crosses_standard'.2.1 v hv
  set z : Space := (v.proj : Space)
  refine ⟨_, subset_rfl, hpre, hx, _, hq, _, hq', rfl,
    (U.crosses_standard'.1.superset (mem_image_of_mem Ball.standard.sphereMap
      (show v.proj ∈ roundUnknot.carrier from ⟨v, hv, rfl⟩))).1, innerₗ Space z, ?_, ?_, ?_⟩
  · have : Fact (Module.finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    show inner ℝ z ((tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space) v).2) = 0
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (range_mvfderiv_subtypeVal (n := 3) v.proj ▸ ⟨v.2, rfl⟩)
  · show 0 < inner ℝ z (mfderiv (𝓡 4) (𝓡 4) (id : Space → Space) z a)
    rw [mfderiv_id]
    exact lt_of_lt_of_eq ha (real_inner_comm _ _)
  · show 0 < inner ℝ z (mfderiv (𝓡 4) (𝓡 4) (id : Space → Space) z b)
    rw [mfderiv_id]
    exact lt_of_lt_of_eq hb (real_inner_comm _ _)

/-- A disc without balls with the standard orientation is isotopic rel boundary to one with the
standard framing also. -/
theorem isIsotopicRel_flatDisc {U V : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hU : U.surface.carrier = flatDisc) (hV : V.surface.carrier = flatDisc)
    (hVf : V.surface.frames = FlatDisc.discFrames)
    (hVn : V.surface.normal = range FlatDisc.discField) : U.IsIsotopicRel V := by
  have hf := (frames_eq_of_flatDisc hU hV).trans hVf
  obtain ⟨N, hN, hNp, hNn, hNt⟩ := U.surface.exists_continuousOn_field
  set w : Space → Space := fun x => (N x).2
  have hwc : ContinuousOn w flatDisc := hU ▸
    (contMDiff_snd_tangentBundle_modelSpace Space (𝓡 4) (n := ∞)).continuous.comp_continuousOn hN
  let plane : ℂ → Space := fun z => FlatDisc.plane !₂[z.re, z.im]
  let coord : Space → ℂ := fun x => ⟨x 0, x 1⟩
  have hcoord : Continuous coord := by
    have : coord = fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I :=
      funext fun x => Complex.ext (by simp [coord]) (by simp [coord])
    rw [this]
    fun_prop
  have hplane : ∀ z ∈ closedBall (0 : ℂ) 1, plane z ∈ flatDisc := by
    intro z hz
    refine mem_flatDisc_iff.2 ⟨mem_closedBall_zero_iff.2 ?_, by
      simp [plane, mem_flatPlane, FlatDisc.plane_apply]⟩
    rw [FlatDisc.norm_plane, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [Complex.norm_def, Complex.normSq_apply, sq] using mem_closedBall_zero_iff.1 hz
  have hinv : ∀ x ∈ flatDisc, coord x ∈ closedBall (0 : ℂ) 1 ∧ plane (coord x) = x := by
    intro x hx
    obtain ⟨hxc, hxP⟩ := mem_flatDisc_iff.1 hx
    have e : plane (coord x) = x := by
      ext i
      fin_cases i <;> simp [plane, coord, FlatDisc.plane_apply, hxP.1, hxP.2]
    refine ⟨?_, e⟩
    rw [mem_closedBall_zero_iff]
    refine le_trans (le_of_eq ?_) (mem_closedBall_zero_iff.1 hxc)
    conv_rhs => rw [← e]
    rw [FlatDisc.norm_plane, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Complex.norm_def, Complex.normSq_apply, sq]
  have hspan : ∀ q ∈ U.surface.frames,
      Submodule.span ℝ ({q.1.snd, q.2.snd} : Set Space) ≤ flatPlane := by
    rw [hf]
    rintro _ ⟨x, u, u', -, -, rfl⟩
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | rfl) <;> exact (mem_flatPlane).2 (by simp [FlatDisc.plane_apply])
  have hw : ∀ x ∈ flatDisc, w x ∉ flatPlane := by
    intro x hx hmem
    have hxc := (mem_flatDisc_iff.1 hx).1
    have e : FlatDisc.plane !₂[x 0, x 1] = x := (hinv x hx).2
    have hq : ((⟨x, FlatDisc.plane !₂[1, 0]⟩, ⟨x, FlatDisc.plane !₂[0, 1]⟩) :
        TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ U.surface.frames := by
      rw [hf]
      refine ⟨!₂[x 0, x 1], !₂[1, 0], !₂[0, 1], ?_, by simp, ?_⟩
      · rw [← FlatDisc.norm_plane, e]
        exact mem_closedBall_zero_iff.1 hxc
      · rw [e]
    refine hNt _ hq (show w x ∈ Submodule.span ℝ
      ({FlatDisc.plane !₂[1, 0], FlatDisc.plane !₂[0, 1]} : Set Space) from
        Submodule.mem_span_pair.2 ⟨w x 0, w x 1, ?_⟩)
    show w x 0 • FlatDisc.plane !₂[1, 0] + w x 1 • FlatDisc.plane !₂[0, 1] = w x
    ext i
    fin_cases i <;> simp [FlatDisc.plane_apply, hmem.1, hmem.2]
  have hbd : ∀ x ∈ U.surface.boundary, x ∈ flatDisc ∧ w x = planeNormal := by
    intro x hx
    rw [U.boundary_eq', iUnion_of_empty, union_empty] at hx
    obtain ⟨_, ⟨u, ⟨t, c, -, rfl⟩, rfl⟩, rfl⟩ := hx
    have : Fact (Module.finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hn := U.crosses_standard'.2.2 (mem_image_of_mem _
      (mem_range_self (f := (Knot.SphereTube.tube 0).coreField 1 0) t))
    rw [show tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap
        ((Knot.SphereTube.tube 0).coreField 1 0 t) =
          tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space)
            ((Knot.SphereTube.tube 0).coreField 1 0 t) from rfl,
      FlatDisc.tangentMap_coe_coreField] at hn
    have hxC := U.surface.proj_mem_carrier_of_mem_normal hn
    have ep : FlatDisc.plane !₂[Real.cos t, Real.sin t] =
        Ball.standard.sphereMap (Knot.SphereTube.greatCircle 0 t) :=
      (FlatDisc.coe_greatCircle_eq_plane t).symm
    change FlatDisc.plane !₂[Real.cos t, Real.sin t] ∈ U.surface.carrier at hxC
    rw [ep] at hn hxC
    refine ⟨hU ▸ hxC, ?_⟩
    rw [hNn] at hn
    obtain ⟨y, hy, he⟩ := hn
    obtain rfl : y = Ball.standard.sphereMap (Knot.SphereTube.greatCircle 0 t) :=
      (hNp y hy).symm.trans (congrArg Bundle.TotalSpace.proj he)
    exact congrArg (fun u : TangentBundle (𝓡 4) Space => (u.2 : Space)) he
  have hbd' : ∀ z : ℂ, ‖z‖ = 1 → plane z ∈ U.surface.boundary := by
    intro z hz
    obtain ⟨t, ht⟩ := exists_circlePoint_eq (x := plane z) (mem_sphere_zero_iff_norm.2 (by
      rw [FlatDisc.norm_plane, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simpa [Complex.norm_def, Complex.normSq_apply, sq] using hz))
      (by simp [plane, mem_flatPlane, FlatDisc.plane_apply])
    rw [U.boundary_eq']
    refine Or.inl ⟨Knot.SphereTube.greatCircle 0 t, ⟨_, ⟨t, 1, one_pos, rfl⟩, rfl⟩, ?_⟩
    rw [← ht]
    exact (FlatDisc.coe_greatCircle_eq_plane t).trans (by simp [circlePoint, FlatDisc.plane_apply])
  -- the normal part of the framing and its logarithm
  let f : ℂ → ℂ := fun z => (w (plane z) 2 : ℂ) + (w (plane z) 3 : ℂ) * Complex.I
  have hfc : ContinuousOn f (closedBall 0 1) := by
    have h : ContinuousOn (fun z => w (plane z)) (closedBall (0 : ℂ) 1) :=
      hwc.comp (by simp only [plane, FlatDisc.plane_apply]; fun_prop) hplane
    have h' : ∀ i : Fin 4, ContinuousOn (fun z => w (plane z) i) (closedBall (0 : ℂ) 1) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn h
    exact (Complex.continuous_ofReal.comp_continuousOn (h' 2)).add
      ((Complex.continuous_ofReal.comp_continuousOn (h' 3)).mul continuousOn_const)
  have hf0 : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0 := fun z hz h => hw _ (hplane z hz)
    (mem_flatPlane.2 ⟨by simpa [f] using congrArg Complex.re h,
      by simpa [f] using congrArg Complex.im h⟩)
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_continuousOn_log_closedBall f hfc hf0
  -- on the circle the logarithm is one constant
  have hone : ∀ z : ℂ, ‖z‖ = 1 → f z = 1 := fun z hz => by
    simp only [f, (hbd _ (hbd' z hz)).2]
    simp [planeNormal]
  have hconst : ∀ z : ℂ, ‖z‖ = 1 → l z = l 1 := by
    intro z hz
    have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hd : IsDiscrete (range ((↑) : ℤ → ℂ)) := isDiscrete_iff_discreteTopology.2
      Complex.isometry_intCast.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
    have hS : MapsTo (fun u => l u / (2 * Real.pi * Complex.I)) (sphere (0 : ℂ) 1)
        (range ((↑) : ℤ → ℂ)) := fun u hu => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 ((hexp u (sphere_subset_closedBall hu)).trans
        (hone u (mem_sphere_zero_iff_norm.1 hu)))
      exact ⟨n, by simp only [hn]; rw [mul_div_cancel_right₀ _ hπ]⟩
    exact (div_left_inj' hπ).1 ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _
      ).constant_of_mapsTo hd (hl.div_const _).continuousOn hS
      (mem_sphere_zero_iff_norm.2 hz) (mem_sphere_zero_iff_norm.2 norm_one))
  let H : ℝ → Space → Space := fun t x => !₂[(1 - t) * w x 0, (1 - t) * w x 1,
    (Complex.exp ((1 - t : ℂ) * (l (coord x) - l 1))).re,
    (Complex.exp ((1 - t : ℂ) * (l (coord x) - l 1))).im]
  have hl1 : Complex.exp (l 1) = 1 :=
    (hexp 1 (mem_closedBall_zero_iff.2 norm_one.le)).trans (hone 1 norm_one)
  have hH0 : ∀ x ∈ flatDisc, H 0 x = w x := by
    intro x hx
    obtain ⟨hxc, hxe⟩ := hinv x hx
    have e : Complex.exp (l (coord x) - l 1) = (w x 2 : ℂ) + (w x 3 : ℂ) * Complex.I := by
      rw [Complex.exp_sub, hl1, div_one, hexp _ hxc]
      simp only [f, hxe]
    ext i
    fin_cases i <;> simp [H, e]
  have hH1 : ∀ x, H 1 x = planeNormal := fun x => by
    ext i
    fin_cases i <;> simp [H, planeNormal]
  refine U.isIsotopicRel_of_fields V (fun e => e.elim) (hU.trans hV.symm)
    (frames_eq_of_flatDisc hU hV) H ?_ ?_ ?_ (fun t _ q hq hmem => ?_) fun t ht x hx => ?_
  · rw [hU]
    have h1 : ∀ i : Fin 4, ContinuousOn (fun q : ℝ × Space => w q.2 i) (Icc 0 1 ×ˢ flatDisc) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (hwc.comp continuous_snd.continuousOn fun q hq => hq.2)
    have h2 : Continuous fun q : ℝ × Space =>
        Complex.exp ((1 - q.1 : ℂ) * (l (coord q.2) - l 1)) := by fun_prop
    refine (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).comp_continuousOn
      (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact ((continuous_const.sub continuous_fst).continuousOn).mul (h1 0)
    · exact ((continuous_const.sub continuous_fst).continuousOn).mul (h1 1)
    · exact (Complex.continuous_re.comp h2).continuousOn
    · exact (Complex.continuous_im.comp h2).continuousOn
  · rw [hU, hNn, hU]
    exact image_congr fun x hx =>
      Bundle.TotalSpace.ext (hNp x (hU ▸ hx)) (heq_of_eq (hH0 x hx).symm)
  · rw [hVn, hV]
    ext u
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨_, mem_flatDisc_iff.2 ⟨mem_closedBall_zero_iff.2
        ((FlatDisc.norm_plane _).trans_le s.norm_val_le), by
          simp [mem_flatPlane, FlatDisc.plane_apply]⟩, ?_⟩
      simp only [hH1]
      rfl
    · rintro ⟨x, hx, rfl⟩
      have hxc := (mem_flatDisc_iff.1 hx).1
      have e : FlatDisc.plane !₂[x 0, x 1] = x := (hinv x hx).2
      refine ⟨Kirby.UnknotZeroTrace.Disc.mk !₂[x 0, x 1] (by
        rw [← FlatDisc.norm_plane, e]; exact mem_closedBall_zero_iff.1 hxc), ?_⟩
      simp only [hH1]
      refine Bundle.TotalSpace.ext ?_ HEq.rfl
      show FlatDisc.plane _ = x
      rw [Kirby.UnknotZeroTrace.Disc.val_mk, e]
  · obtain ⟨h2, h3⟩ := mem_flatPlane.1 (hspan q hq hmem)
    exact Complex.exp_ne_zero _ (Complex.ext (by simpa [H] using h2) (by simpa [H] using h3))
  · obtain ⟨hxD, hxw⟩ := hbd x hx
    have hn : ‖coord x‖ = 1 := by
      rw [U.boundary_eq', iUnion_of_empty, union_empty] at hx
      obtain ⟨p, -, rfl⟩ := hx
      have e := congrArg norm (hinv _ hxD).2
      rw [show plane (coord _) = FlatDisc.plane _ from rfl, FlatDisc.norm_plane,
        show ‖Ball.standard.sphereMap p‖ = 1 from mem_sphere_zero_iff_norm.1 p.2,
        EuclideanSpace.norm_eq, Fin.sum_univ_two] at e
      simpa [Complex.norm_def, Complex.normSq_apply, sq] using e
    ext i
    fin_cases i <;> simp [H, hxw, hconst _ hn, planeNormal]

/-- **Discs have one value**: that of the standard flat disc. -/
theorem of_evaluate_eq_of_flatDisc {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {U V : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hU : U.surface.carrier = flatDisc) (hV : V.surface.carrier = flatDisc)
    (hVf : V.surface.frames = FlatDisc.discFrames)
    (hVn : V.surface.normal = range FlatDisc.discField) :
    DirectSum.of (fun q => A.space roundUnknot q) (U.surface.degree N fun e : Empty => e.elim)
        (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) =
      DirectSum.of (fun q => A.space roundUnknot q) (V.surface.degree N fun e : Empty => e.elim)
        (A.evaluate V (fun e : Empty => e.elim) fun e => e.elim) :=
  (A.evaluate_isotopic' U V (isIsotopicRel_flatDisc hU hV hVf hVn) _ _).symm

/-- The norms on the rays over the great circle. -/
theorem norm_smul_circle {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ‖t • FlatDisc.plane !₂[Real.cos s, Real.sin s]‖ = t := by
  rw [norm_smul, FlatDisc.norm_plane, Real.norm_of_nonneg ht, EuclideanSpace.norm_eq,
    Fin.sum_univ_two]
  simp

/-- A point of the plane off the origin is on a ray over the great circle. -/
theorem exists_eq_smul_circle {y : Space} (hy : y ∈ flatPlane) (hy0 : y ≠ 0) :
    ∃ s, y = ‖y‖ • FlatDisc.plane !₂[Real.cos s, Real.sin s] := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
  obtain ⟨s, hs⟩ := exists_circlePoint_eq (x := ‖y‖⁻¹ • y)
    (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy0)) (flatPlane.smul_mem _ hy)
  refine ⟨s, ?_⟩
  rw [show FlatDisc.plane !₂[Real.cos s, Real.sin s] = circlePoint s by
    simp [circlePoint, FlatDisc.plane_apply], hs, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- The product over the round unknot is the annulus in the flat disc. -/
theorem cone_roundUnknot {a : ℝ} (ha : 0 < a) :
    SphereLink.cone roundUnknot a = flatDisc ∩ {y | a ≤ ‖y‖} := by
  ext y
  constructor
  · rintro ⟨p, ⟨v, ⟨s, c, -, rfl⟩, rfl⟩, t, ht, rfl⟩
    have hn := norm_smul_circle (ha.le.trans ht.1) s
    rw [← FlatDisc.coe_greatCircle_eq_plane] at hn
    refine ⟨mem_flatDisc_iff.2 ⟨mem_closedBall_zero_iff.2 (hn.trans_le ht.2),
      flatPlane.smul_mem _ ?_⟩, ht.1.trans_eq hn.symm⟩
    rw [show ((Knot.SphereTube.greatCircle 0 s : sphere (0 : Space) 1) : Space) =
      FlatDisc.plane !₂[Real.cos s, Real.sin s] from FlatDisc.coe_greatCircle_eq_plane s]
    simp [mem_flatPlane, FlatDisc.plane_apply]
  · rintro ⟨hy, hay⟩
    obtain ⟨hyc, hyP⟩ := mem_flatDisc_iff.1 hy
    obtain ⟨s, hs⟩ := exists_eq_smul_circle hyP (norm_pos_iff.1 (ha.trans_le hay))
    refine ⟨_, ⟨_, ⟨s, 1, one_pos, rfl⟩, rfl⟩, ‖y‖,
      ⟨hay, mem_closedBall_zero_iff.1 hyc⟩, ?_⟩
    rw [FlatDisc.coe_greatCircle_eq_plane]
    exact hs

/-- The positive bases of the product over the round unknot are those of the disc. -/
theorem coneFrames_roundUnknot {a : ℝ} (ha : 0 < a) :
    SphereLink.coneFrames roundUnknot a = {q ∈ FlatDisc.discFrames | a ≤ ‖q.1.proj‖} := by
  have hvec : ∀ s c : ℝ, sphereVec ⟨Knot.SphereTube.greatCircle 0 s,
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) s (1 : ℝ)⟩ =
        FlatDisc.plane (c • !₂[-Real.sin s, Real.cos s]) := FlatDisc.mfderiv_coe_greatCircle
  have hpair : ∀ {y y' v v' w w' : Space}, y = y' → v = v' → w = w' →
      ((⟨y, v⟩, ⟨y, w⟩) : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) =
        (⟨y', v'⟩, ⟨y', w'⟩) := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  ext q
  constructor
  · rintro ⟨_, ⟨s, c, hc, rfl⟩, t, ht, α, β, γ, δ, hdet, rfl⟩
    refine ⟨⟨t • !₂[Real.cos s, Real.sin s], α • !₂[Real.cos s, Real.sin s] +
      β • (c • !₂[-Real.sin s, Real.cos s]), γ • !₂[Real.cos s, Real.sin s] +
      δ • (c • !₂[-Real.sin s, Real.cos s]), ?_, ?_, ?_⟩, ?_⟩
    · rw [← FlatDisc.norm_plane, map_smul, norm_smul_circle (ha.le.trans ht.1)]
      exact ht.2
    · have h := Real.cos_sq_add_sin_sq s
      simp
      nlinarith [mul_pos hdet hc]
    · refine hpair ?_ ?_ ?_
      · rw [map_smul]
        exact congrArg (t • ·) (FlatDisc.coe_greatCircle_eq_plane s)
      all_goals
        simp only [hvec, map_add, map_smul]
        rw [← FlatDisc.coe_greatCircle_eq_plane]
    · show a ≤ ‖t • _‖
      rw [FlatDisc.coe_greatCircle_eq_plane, norm_smul_circle (ha.le.trans ht.1)]
      exact ht.1
  · rintro ⟨⟨x, u, v, hx, hd, rfl⟩, hax⟩
    change a ≤ ‖FlatDisc.plane x‖ at hax
    obtain ⟨s, hs⟩ := exists_eq_smul_circle (y := FlatDisc.plane x)
      (by simp [mem_flatPlane, FlatDisc.plane_apply]) (norm_pos_iff.1 (ha.trans_le hax))
    have hb : ∀ w : EuclideanSpace ℝ (Fin 2), FlatDisc.plane w =
        (w 0 * Real.cos s + w 1 * Real.sin s) • FlatDisc.plane !₂[Real.cos s, Real.sin s] +
        (w 1 * Real.cos s - w 0 * Real.sin s) •
          FlatDisc.plane ((1 : ℝ) • !₂[-Real.sin s, Real.cos s]) := fun w => by
      rw [← map_smul, ← map_smul, ← map_add]
      refine congrArg FlatDisc.plane ?_
      have h := Real.cos_sq_add_sin_sq s
      ext i
      fin_cases i <;> simp
      · linear_combination -(w 0) * h
      · linear_combination -(w 1) * h
    refine ⟨⟨Knot.SphereTube.greatCircle 0 s,
      (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) s (1 : ℝ)⟩,
      ⟨s, 1, one_pos, rfl⟩, ‖FlatDisc.plane x‖, ⟨hax, (FlatDisc.norm_plane x).trans_le hx⟩,
      u 0 * Real.cos s + u 1 * Real.sin s, u 1 * Real.cos s - u 0 * Real.sin s,
      v 0 * Real.cos s + v 1 * Real.sin s, v 1 * Real.cos s - v 0 * Real.sin s, ?_, ?_⟩
    · have h := Real.cos_sq_add_sin_sq s
      nlinarith
    · refine hpair (hs.trans ?_) ?_ ?_
      · exact congrArg (_ • ·) (FlatDisc.coe_greatCircle_eq_plane s).symm
      all_goals simp only [hvec, FlatDisc.coe_greatCircle_eq_plane, ← hb]

/-- The framing of the product over the round unknot is `e₂` scaled by the norm. -/
theorem coneFraming_roundUnknot {a : ℝ} (ha : 0 < a) :
    SphereLink.coneFraming roundUnknot a =
      (fun y : Space => (⟨y, ‖y‖ • planeNormal⟩ : TangentBundle (𝓡 4) Space)) ''
        (flatDisc ∩ {y | a ≤ ‖y‖}) := by
  have : Fact (Module.finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hvec : ∀ s, sphereVec ((Knot.SphereTube.tube 0).coreField 1 0 s) = planeNormal := fun s =>
    congrArg (fun v : TangentBundle (𝓡 4) Space => (v.2 : Space))
      (FlatDisc.tangentMap_coe_coreField s)
  have hpt : ∀ s, (((Knot.SphereTube.tube 0).coreField 1 0 s).proj : Space) =
      FlatDisc.plane !₂[Real.cos s, Real.sin s] := fun s =>
    congrArg Bundle.TotalSpace.proj (FlatDisc.tangentMap_coe_coreField s)
  ext v
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, t, ht, rfl⟩
    have hn := norm_smul_circle (ha.le.trans ht.1) s
    refine ⟨_, (cone_roundUnknot ha).subset
      ⟨_, ⟨_, ⟨s, 1, one_pos, rfl⟩, rfl⟩, t, ht, rfl⟩, ?_⟩
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · exact congrArg (t • ·) ((FlatDisc.coe_greatCircle_eq_plane s).trans (hpt s).symm)
    · show ‖t • ((Knot.SphereTube.greatCircle 0 s : sphere (0 : Space) 1) : Space)‖ • planeNormal =
        t • sphereVec _
      rw [hvec, FlatDisc.coe_greatCircle_eq_plane, hn]
  · rintro ⟨y, ⟨hy, hay⟩, rfl⟩
    obtain ⟨hyc, hyP⟩ := mem_flatDisc_iff.1 hy
    obtain ⟨s, hs⟩ := exists_eq_smul_circle hyP (norm_pos_iff.1 (ha.trans_le hay))
    refine ⟨_, mem_range_self s, ‖y‖, ⟨hay, mem_closedBall_zero_iff.1 hyc⟩, ?_⟩
    refine Bundle.TotalSpace.ext (hs.trans (congrArg (_ • ·) (hpt s).symm)) (heq_of_eq ?_)
    show ‖y‖ • planeNormal = ‖y‖ • sphereVec _
    rw [hvec]

end FurtherTheory.KhRTwoDot

end
