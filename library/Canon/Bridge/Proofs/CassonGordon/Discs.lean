/-
Essential discs of the sides of a splitting and null bands of its surface.
-/
import Canon.Bridge.Proofs.Waldhausen.InjectsInBody
import Canon.Bridge.Proofs.Waldhausen.SphereComponents
import Canon.Bridge.Proofs.Waldhausen.SystemPair
import Canon.Bridge.Proofs.Waldhausen.SystemSurface
import Canon.Manifold3.WeakReducibility

/-!
# Discs of the sides and bands of the surface

A splitting given by a regular function `h` is read in two ways: by essential embedded discs of
the pieces, as in the theorem of Casson and Gordon, and by bands of the surface null in a side, as
in the proof of Waldhausen's theorem.  A disc that bounds none in the surface has a rim that spans
no singular disc there, by Epstein's theorem, and conversely an essential band null in a side is
the rim of a smooth embedded disc of that side, by the loop theorem.

## Main results

* `CassonGordon.isReducibleSplitting_of_isReducible`
* `CassonGordon.isWeaklyReducible_of_isWeaklyReducibleSplitting`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {N : Type} [TopologicalSpace N]

/-- The trace of a disc bounded in a subset spans a singular disc there. -/
theorem exists_disc_of_boundsDisk [T2Space N] {S D : Set N}
    (hb : Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' D)) {a : ℂ → N}
    (ha : ContinuousOn a (sphere 0 1)) (haD : MapsTo a (sphere 0 1) D)
    (haS : MapsTo a (sphere 0 1) S) :
    ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) S ∧
      EqOn G a (sphere 0 1) := by
  obtain ⟨f, hf, hrim⟩ := hb
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, L.symm p ∈ closedBall (0 : ℂ) 1 :=
    fun p => mem_closedBall_zero_iff.2 ((L.symm.norm_map _).le.trans
      (mem_closedBall_zero_iff.1 p.2))
  have hemb : IsEmbedding fun p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ((f ⟨L.symm p, hL p⟩ : ↥S) : N) :=
    IsEmbedding.subtypeVal.comp (hf.comp ((L.symm.toHomeomorph.isEmbedding.comp
      IsEmbedding.subtypeVal).codRestrict _ hL))
  refine exists_disc_of_boundsDiscIn (γ := Subtype.val '' (Subtype.val ⁻¹' D : Set S))
    ⟨_, hemb, range_subset_iff.2 fun p => Subtype.prop _, ?_⟩ ha
    fun z hz => ⟨⟨a z, haS hz⟩, haD hz, rfl⟩
  rw [← hrim, image_image]
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨L.symm p, hL p⟩, (L.symm.norm_map _).trans hp, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨L w, mem_closedBall_zero_iff.2 ((L.norm_map _).le.trans
      (mem_closedBall_zero_iff.1 w.2))⟩, (L.norm_map _).trans hw, ?_⟩
    simp

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A simple closed curve of a regular level that spans a singular disc there bounds an embedded
disc there. -/
theorem boundsDisk_of_disc (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {G : ℂ → N}
    (hG : ContinuousOn G (closedBall 0 1)) (hGS : MapsTo G (closedBall 0 1) {x | h x = 0})
    (hi : InjOn G (sphere 0 1)) :
    Surface.BoundsDisk (X := ↥{x | h x = 0}) (Subtype.val ⁻¹' (G '' sphere 0 1)) := by
  classical
  let F : ℂ → {x // x ∈ {x | h x = 0}} := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨G z, hGS hz⟩
      else ⟨G 0, hGS (mem_closedBall_self zero_le_one)⟩
  have hFG : ∀ z ∈ closedBall (0 : ℂ) 1, (F z : N) = G z := fun z hz => by
    simp only [F, dif_pos hz]
  obtain ⟨g, hg, hgF⟩ := exists_isDiscMap_of_injOn_sphere (hasPlaneCharts_regularLevel hh hreg)
    (F := F) (IsInducing.subtypeVal.continuousOn_iff.2 (hG.congr fun z hz => hFG z hz))
    fun z hz w hw e => hi hz hw (by
      rw [← hFG z (sphere_subset_closedBall hz), e, hFG w (sphere_subset_closedBall hw)])
  refine ⟨fun z => g z, (hg.continuousOn.domRestrict.isClosedEmbedding
    hg.injOn.injective).isEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := hgF.subset ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    exact ⟨w, hw, by rw [← hFG w (sphere_subset_closedBall hw), e]⟩
  · rintro ⟨w, hw, e⟩
    have : F w = x := Subtype.ext ((hFG w (sphere_subset_closedBall hw)).trans e)
    obtain ⟨z, hz, hz'⟩ := hgF.superset ⟨w, hw, this⟩
    exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, hz'⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- In a chart whose cylinder is the zero set of a regular function, the function is regular in the
radial direction. -/
theorem fderiv_radial_ne_zero (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (h0 : ∀ p ∈ e.source, h (e p) = 0 ↔ ‖p.1‖ = 1) {z : ℂ} (hz : ‖z‖ = 1)
    (hze : (z, (0 : ℝ)) ∈ e.source) : fderiv ℝ (h ∘ e) (z, 0) (z, 0) ≠ 0 := by
  intro hr
  have hg : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) ∞ (h ∘ e) (z, 0) :=
    hh.contMDiffAt.comp _ (he.contMDiffAt (e.open_source.mem_nhds hze))
  have key : ∀ (c : ℝ → ℂ × ℝ) (v : ℂ × ℝ), c 0 = (z, 0) → HasDerivAt c v 0 →
      (∀ t, ‖(c t).1‖ = 1) → fderiv ℝ (h ∘ e) (z, 0) v = 0 := by
    intro c v hc hcv hc1
    refine ((hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcv
      hc.symm).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hcv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hc.symm ▸ hze))]
      with t ht
    exact (h0 _ ht).2 (hc1 t)
  have h1 : fderiv ℝ (h ∘ e) (z, 0) (z * Complex.I, 0) = 0 := by
    refine key (fun t => (z * Complex.exp (t * Complex.I), 0)) _ (by simp)
      (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)) fun t => by
        simp [hz, Complex.norm_exp_ofReal_mul_I]
    simpa using
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.const_mul z
  have h2 : fderiv ℝ (h ∘ e) (z, 0) (0, 1) = 0 :=
    key (fun t => (z, t)) _ rfl ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)) fun t => hz
  have h3 : fderiv ℝ (h ∘ e) (z, 0) = 0 := by
    refine ContinuousLinearMap.ext fun q => ?_
    set w := q.1 * (starRingEnd ℂ) z
    have hw : w * z = q.1 := by
      rw [mul_assoc, Complex.conj_mul', hz]
      simp
    have hq : q = w.re • (z, (0 : ℝ)) + w.im • (z * Complex.I, (0 : ℝ)) + q.2 • ((0 : ℂ), 1) := by
      refine Prod.ext ?_ (by simp)
      simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul, mul_zero, add_zero]
      linear_combination -hw - z * Complex.re_add_im w
    rw [hq, map_add, map_add, map_smul, map_smul, map_smul, hr, h1, h2]
    simp
  refine hreg (e (z, 0)) ((h0 _ hze).2 hz) ?_
  have hev : h =ᶠ[𝓝 (e (z, 0))] (h ∘ e) ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hze)] with x hx
    simp [e.right_inv hx]
  rw [hev.mfderiv_eq, mfderiv_comp (I' := 𝓘(ℝ, ℂ × ℝ)) _ (by
    rw [e.left_inv hze]; exact hg.mdifferentiableAt (by simp))
    ((he'.contMDiffAt (e.open_target.mem_nhds (e.map_source hze))).mdifferentiableAt (by simp)),
    e.left_inv hze, mfderiv_eq_fderiv, h3]
  exact ContinuousLinearMap.zero_comp _

variable [CompactSpace N]

/-- A band null in a side is the boundary circle of a disc of that side, which is smoothly embedded
and transverse to the surface. -/
theorem exists_transverseDisc (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (a : Band h)
    (hn : a.IsNullIn {x | 0 ≤ h x}) :
    ∃ f : ℂ → N, (∃ U : Set ℂ, IsOpen U ∧ closedBall 0 1 ⊆ U ∧
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U) ∧ InjOn f (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ h (f z) ∧ (h (f z) = 0 ↔ ‖z‖ = 1)) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ (h ∘ f) z ≠ 0) ∧ f '' sphere 0 1 = a.core := by
  obtain ⟨F, hF, hF0, hF1⟩ := hn
  obtain ⟨e, he, he', hsrc, hsign, hrim⟩ := exists_meridianChart_of_isCompact_zeros hh hreg
    (isClosed_eq hh.continuous continuous_const).isCompact (r := 1 / 2) (R := 2) (by norm_num)
    (by norm_num) one_lt_two a.contMDiffOn a.injOn a.exists_leftInverse a.map_eq_zero hF
    (fun z hz => hF0 hz) fun z hz => hF1 (mem_sphere_zero_iff_norm.2 hz)
  set f : ℂ → N := fun z => e (z, 0)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ e.source := fun z hz => hsrc ⟨hz, rfl⟩
  have hincl : ContDiff ℝ ∞ fun z : ℂ => (z, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  refine ⟨f, ⟨{z | (z, (0 : ℝ)) ∈ e.source}, e.open_source.preimage hincl.continuous, hmem,
    he.comp hincl.contMDiff.contMDiffOn fun z hz => hz⟩, fun z hz w hw hzw =>
      congrArg Prod.fst (e.injOn (hmem z hz) (hmem w hw) hzw), fun z hz => ?_, fun z hz => ?_,
    fun z hz h0 => ?_, hrim⟩
  · have hP : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (e.symm x).1) (f z) :=
      (contDiff_fst.contMDiff.contMDiffAt).comp _
        (he'.contMDiffAt (e.open_target.mem_nhds (e.map_source (hmem z hz))))
    have hf : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z :=
      (he.contMDiffAt (e.open_source.mem_nhds (hmem z hz))).comp z hincl.contMDiff.contMDiffAt
    have hid : (fun x => (e.symm x).1) ∘ f =ᶠ[𝓝 z] id := by
      filter_upwards [hincl.continuous.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (hmem z hz))] with w hw
      simp [f, e.left_inv hw]
    have h1 := mfderiv_comp z (hP.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [hid.mfderiv_eq, mfderiv_id] at h1
    intro u v huv
    exact (congrArg (fun L => L u) h1).trans
      ((congrArg _ huv).trans (congrArg (fun L => L v) h1).symm)
  · refine ⟨?_, (hsign _ (hmem z hz)).2⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · exact ((hsign _ (hmem z hz)).1.2 hlt).le
    · exact ((hsign _ (hmem z hz)).2.2 heq).ge
  · have hze := hmem z (sphere_subset_closedBall hz)
    refine fderiv_radial_ne_zero hh hreg he he' (fun p hp => (hsign p hp).2)
      (mem_sphere_zero_iff_norm.1 hz) hze ?_
    have h1 : DifferentiableAt ℝ (h ∘ e) (z, 0) :=
      (hh.contMDiffAt.comp _ (he.contMDiffAt (e.open_source.mem_nhds hze))).contDiffAt
        |>.differentiableAt (by simp)
    have h2 := (h1.hasFDerivAt.comp (f := fun w : ℂ => (w, (0 : ℝ))) z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z))).fderiv
    exact (congrArg (fun L => L z) h2).symm.trans (congrArg (fun L => L z) h0)

/-- An essential band null in a side is the boundary of an essential disc of that side. -/
theorem exists_isEssentialDiscIn (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {H : Set N} (hH : H = {x | 0 ≤ h x})
    (hS : frontier H = {x | h x = 0}) (a : Band h) (ha : a.IsEssential) (hn : a.IsNullIn H) :
    ∃ D, Manifold3.IsEssentialDiscIn H D ∧ D ∩ frontier H = a.core := by
  subst hH
  obtain ⟨f, hf, hinj, hd, hsign, -, hrim⟩ := exists_transverseDisc hh hreg a hn
  have hcirc : f '' closedBall 0 1 ∩ {x | h x = 0} = f '' sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hz0⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 ((hsign z hz).2.1 hz0), rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨mem_image_of_mem f (sphere_subset_closedBall hz),
        (hsign z (sphere_subset_closedBall hz)).2.2 (mem_sphere_zero_iff_norm.1 hz)⟩
  refine ⟨f '' closedBall 0 1, ⟨⟨f, hf, hinj, hd, rfl, by rw [hS, hcirc]⟩,
    image_subset_iff.2 fun z hz => (hsign z hz).1, ?_⟩, by rw [hS, hcirc]; exact hrim⟩
  rw [hS]
  intro hb
  obtain ⟨G, hG, hGS, hGa⟩ := exists_disc_of_boundsDisk hb (a.contMDiffOn.continuousOn.mono
    fun z hz => Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))
    (fun z hz => by
      obtain ⟨w, hw, hwz⟩ := hrim.superset (mem_image_of_mem a.toFun hz)
      exact ⟨w, sphere_subset_closedBall hw, hwz⟩)
    fun z hz => a.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))
  exact ha ((nullhomotopic_iff_exists_disc (Z := {x | h x = 0}) a.loop).2
    ⟨G, hG, hGS, fun u => hGa (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))⟩)

omit [CompactSpace N] in
/-- An essential disc of a side is a singular disc there whose rim spans none in the surface. -/
theorem exists_singularDisc (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {H D : Set N}
    (hS : frontier H = {x | h x = 0}) (hD : Manifold3.IsEssentialDiscIn H D) :
    ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) H ∧
      MapsTo F (sphere 0 1) {x | h x = 0} ∧ F '' sphere 0 1 = D ∩ frontier H ∧
      ¬ ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧
        MapsTo G (closedBall 0 1) {x | h x = 0} ∧ EqOn G F (sphere 0 1) := by
  obtain ⟨⟨f, ⟨U, -, hU, hf⟩, hi, -, himg, hrim⟩, hDH, hno⟩ := hD
  have hfc : ContinuousOn f (closedBall 0 1) := hf.continuousOn.mono hU
  rw [hS] at hrim hno ⊢
  refine ⟨f, hfc, fun z hz => hDH (himg.subset (mem_image_of_mem f hz)),
    fun z hz => (hrim.subset (mem_image_of_mem f hz)).2, hrim, fun ⟨G, hG, hGS, hGf⟩ => hno ?_⟩
  have hb := boundsDisk_of_disc hh hreg hG hGS fun z hz w hw e => hi (sphere_subset_closedBall hz)
    (sphere_subset_closedBall hw) (by rwa [hGf hz, hGf hw] at e)
  have he : (Subtype.val ⁻¹' (G '' sphere 0 1) : Set {x // x ∈ {x | h x = 0}}) =
      Subtype.val ⁻¹' D := by
    rw [hGf.image_eq, hrim]
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2⟩⟩
  exact he ▸ hb

/-- A reducible splitting by a function gives a reducible pair of pieces. -/
theorem isReducibleSplitting_of_isReducible (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hS₁ : frontier {x | 0 ≤ h x} = {x | h x = 0}) (hS₂ : frontier {x | h x ≤ 0} = {x | h x = 0})
    (hr : IsReducible h) :
    Manifold3.IsReducibleSplitting {x | 0 ≤ h x} {x | h x ≤ 0} := by
  obtain ⟨a, ha, ha₁, ha₂⟩ := hr
  obtain ⟨D, hD, hDc⟩ := exists_isEssentialDiscIn hh hreg rfl hS₁ a ha ha₁
  have hzero : {x | -h x = 0} = {x | h x = 0} := by simp
  have hane : a.neg.IsEssential := fun hn => ha (by
    obtain ⟨G, hG, hGS, hGa⟩ :=
      (nullhomotopic_iff_exists_disc (Z := {x | -h x = 0}) a.neg.loop).1 hn
    exact (nullhomotopic_iff_exists_disc (Z := {x | h x = 0}) a.loop).2
      ⟨G, hG, fun z hz => neg_eq_zero.1 (hGS hz), fun u => hGa u⟩)
  obtain ⟨E, hE, hEc⟩ := exists_isEssentialDiscIn hh.neg (regular_neg hreg)
    (H := {x | h x ≤ 0}) (by simp) (hS₂.trans hzero.symm) a.neg hane ha₂
  exact ⟨D, E, hD, hE, by rw [hDc, hEc]; rfl⟩

/-- A weakly reducible pair of pieces gives a weakly reducible splitting by a function. -/
theorem isWeaklyReducible_of_isWeaklyReducibleSplitting (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hS₁ : frontier {x | 0 ≤ h x} = {x | h x = 0}) (hS₂ : frontier {x | h x ≤ 0} = {x | h x = 0})
    (hw : Manifold3.IsWeaklyReducibleSplitting {x | 0 ≤ h x} {x | h x ≤ 0}) :
    IsWeaklyReducible h := by
  obtain ⟨D, E, hD, hE, hdisj⟩ := hw
  obtain ⟨F, hF, hFH, hFS, hFD, hFess⟩ := exists_singularDisc hh hreg hS₁ hD
  obtain ⟨F', hF', hF'H, hF'S, hF'E, hF'ess⟩ := exists_singularDisc hh hreg hS₂ hE
  have hl : IsLayer (fun _ => -1) h fun _ => 1 :=
    ⟨contMDiff_const, hh, contMDiff_const, fun x hx => by norm_num at hx, hreg,
      fun x hx => by norm_num at hx, fun x hx => by norm_num at hx, fun _ _ => one_pos⟩
  exact hasPair_const_iff.1 (hasPair_of_discs hl hF
    (fun z hz => ⟨by norm_num, hFH hz⟩) hFS hFess hF'
    (fun z hz => ⟨hF'H hz, by norm_num⟩) hF'S hF'ess (by rwa [hFD, hF'E]))

end CassonGordon
