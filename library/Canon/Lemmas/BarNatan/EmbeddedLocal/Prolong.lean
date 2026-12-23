/-
A line window may be prolonged until it begins on any given component of the surface.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineChain
import Canon.Lemmas.BarNatan.EmbeddedLocal.ProlongedWindow
import Canon.Lemmas.Manifold.ComplementCurves
import Canon.Lemmas.Manifold.WindowsAlike

/-!
# Prolonging a line

Let a surface `U` consist, in a window of the connected open set `Ω`, of parallel planes.  The line
that crosses these planes can be prolonged, beyond the first of them, so that it begins on any given
component of `U`.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_longerWindow`: a window about the longer line.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open ComparisonTheorems.WehrliEmbedded
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {g : ℂ × ℝ → ℂ × ℝ} {y : ℂ × ℝ}

/-- The reflection at the plane at height `0`. -/
def reflect : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
  (ContinuousLinearMap.id ℝ ℂ).prodMap (-ContinuousLinearMap.id ℝ ℝ)

theorem reflect_apply (q : ℂ × ℝ) : reflect q = (q.1, -q.2) := rfl

theorem reflect_reflect (q : ℂ × ℝ) : reflect (reflect q) = q := by simp [reflect_apply]

theorem det_reflect : reflect.det = -1 := by
  refine (LinearMap.det_prodMap (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)).trans ?_
  simp [LinearMap.det_ring]

/-- A window may be reflected so that it has any given orientation at its centre. -/
theorem exists_isWindow_det_pos {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow Ω e)
    (heU : ∀ q, e q ∈ U ↔ q.2 = 0) {d : ℝ} (hd : d ≠ 0) : ∃ e', IsWindow Ω e' ∧ e' 0 = e 0 ∧
      (∀ q, e' q ∈ U ↔ q.2 = 0) ∧ 0 < (fderiv ℝ e' 0).det * d := by
  have h0 : (fderiv ℝ e 0).det ≠ 0 := (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2
    (LinearMap.ker_eq_bot.2 (he.bijective_fderiv 0).1))).ne_zero
  rcases (mul_ne_zero h0 hd).lt_or_gt with h | h
  · refine ⟨e ∘ reflect, he.comp_of_inverse reflect.contDiff reflect.contDiff reflect_reflect
      reflect_reflect, by simp, fun q => by simp [heU, reflect_apply], ?_⟩
    have h1 : (fderiv ℝ (e ∘ reflect) 0).det = (fderiv ℝ e 0).det * reflect.det := by
      rw [fderiv_comp 0 (he.contDiff.differentiable (by simp) _) reflect.differentiableAt,
        reflect.fderiv, map_zero]
      exact LinearMap.det_comp _ _
    rw [h1, det_reflect]
    linarith
  · exact ⟨e, he, rfl, heU, h⟩

/-- A window is changed outside a part of its axis, so that the surface passes through its centre,
across the axis. -/
theorem exists_isWindow_axis (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hs : ∀ p ∈ U ∩ Ω, IsSurfaceAt U p) (hg : IsWindow Ω g) {k : ℕ} (hgU : g ⁻¹' U = planes k)
    (hy : y ∈ U ∩ Ω) {a b : ℝ} (ha : 0 < a) :
    ∃ G, IsWindow Ω G ∧ G 0 ∈ connectedComponentIn (U ∩ Ω) y ∧
      (∀ᶠ q in 𝓝 (0 : ℂ × ℝ), G q ∈ U ↔ q.1.re = 0) ∧
      ∀ x ∈ Icc a b, ∀ᶠ q in 𝓝 ((x : ℂ), (0 : ℝ)), G q = g q := by
  have hax : Continuous fun x : ℝ => ((x : ℂ), (0 : ℝ)) := by fun_prop
  have haxd : ContDiff ℝ ∞ fun x : ℝ => ((x : ℂ), (0 : ℝ)) :=
    Complex.ofRealCLM.contDiff.prodMk contDiff_const
  -- the complement of the part of the axis
  set S : Set (ℂ × ℝ) := (fun x : ℝ => g ((x : ℂ), (0 : ℝ))) '' Icc a b with hS
  have hSc : IsCompact S := isCompact_Icc.image (hg.contDiff.continuous.comp hax)
  set O := Ω \ S with hO
  have hOo : IsOpen O := hΩ.sdiff hSc.isClosed
  have hOc : IsPreconnected O := by
    refine Manifold.isPreconnected_sdiff_of_curves (I := 𝓘(ℝ, ℂ × ℝ)) ?_ hΩ hc
      (fun x _ => BoundarylessManifold.isInteriorPoint) (ι := Unit)
      (c := fun _ x => g ((x : ℂ), (0 : ℝ))) (D := fun _ => univ) (fun _ => isOpen_univ)
      (fun _ => ((hg.contDiff.comp haxd).of_le (by simp)).contMDiff.contMDiffOn) ?_
    · simp [Complex.finrank_real_complex]
    · rintro _ ⟨⟨x, -, rfl⟩, -⟩
      exact mem_iUnion.2 ⟨(), x, mem_univ x, rfl⟩
  -- a point of the component off the axis
  obtain ⟨y', hy', hy'O⟩ : ∃ y' ∈ connectedComponentIn (U ∩ Ω) y, y' ∈ O := by
    obtain ⟨w, hw, hw0, hwU⟩ := exists_planeWindow (hs y hy) hy.1 hΩ hy.2
    have hwi : Injective fun z : ℂ => w (z, 0) := fun z z' h => congrArg Prod.fst (hw.injective h)
    have hwc : Continuous fun z : ℂ => w (z, 0) := hw.contDiff.continuous.comp (by fun_prop)
    have hwm : ∀ z : ℂ, w (z, 0) ∈ U ∩ Ω := fun z =>
      ⟨(hwU _).2 rfl, hw.range_subset (mem_range_self _)⟩
    have hfin : {z : ℂ | w (z, 0) ∈ S}.Finite := by
      refine ((finite_range fun i : Fin k => g (((i + 1 : ℝ) : ℂ), (0 : ℝ))).preimage
        hwi.injOn).subset ?_
      rintro z ⟨x, -, hx⟩
      replace hx : g ((x : ℂ), (0 : ℝ)) = w (z, 0) := hx
      have h1 : ((x : ℂ), (0 : ℝ)) ∈ planes k := by
        rw [← hgU, mem_preimage, hx]
        exact (hwm z).1
      obtain ⟨i, hi⟩ := h1
      exact ⟨i, by simp only [← hi, ← hx, Complex.ofReal_re]⟩
    obtain ⟨z, hz⟩ := hfin.infinite_compl.nonempty
    refine ⟨w (z, 0), ?_, (hwm z).2, hz⟩
    rw [← hw0]
    exact (isPreconnected_range hwc).subset_connectedComponentIn ⟨0, rfl⟩
      (range_subset_iff.2 hwm) (mem_range_self z)
  have hy'U := (connectedComponentIn_subset _ _ hy').1
  -- a plane window at the centre, across the axis
  obtain ⟨c, hc', hc0, hcA⟩ := exists_planeWindow (A := {q : ℂ × ℝ | q.1.re = 0}) (p := 0)
    (U := {q : ℂ × ℝ | q.1.re < a})
    ⟨univ, fun q => q.1.re, isOpen_univ, mem_univ _,
      (Complex.reCLM.contDiff.comp contDiff_fst).contDiffOn, fun _ _ => Iff.rfl, fun h => by
        have h1 := (Complex.reCLM.hasFDerivAt.comp (0 : ℂ × ℝ) hasFDerivAt_fst).fderiv
        have h2 := DFunLike.congr_fun (h1.symm.trans h) ((1 : ℂ), (0 : ℝ))
        simp at h2⟩ rfl
    (isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const) (by simpa using ha)
  have hgc : IsWindow O (g ∘ c) := by
    refine isWindow_comp hc' (isOpen_lt (Complex.continuous_re.comp continuous_fst)
      continuous_const) hg.contDiff.contDiffOn hg.injective.injOn (fun q _ => hg.bijective_fderiv q)
      fun q hq => ⟨hg.range_subset (mem_range_self q), ?_⟩
    rintro ⟨x, hx, hxq⟩
    rw [← hg.injective hxq] at hq
    exact hq.not_ge hx.1
  -- the surface is moved there
  have hd : (fderiv ℝ (g ∘ c) 0).det ≠ 0 :=
    (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2
      (LinearMap.ker_eq_bot.2 (hgc.bijective_fderiv 0).1))).ne_zero
  obtain ⟨w', hw', hw'0, hw'U⟩ := exists_planeWindow (hs y' ⟨hy'U, hy'O.1⟩) hy'U hOo hy'O
  obtain ⟨w, hw, hw0, hwU, hwd⟩ := exists_isWindow_det_pos hw' hw'U hd
  obtain ⟨Θ, hΘ, hΘw⟩ := Manifold.exists_isSupportedFamily_eqOn_closedBall hOo hOc hw.contDiff
    hw.injective hw.bijective_fderiv hw.range_subset hgc.contDiff hgc.injective
    hgc.bijective_fderiv hgc.range_subset hwd 1
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hcw : ∀ q ∈ closedBall (0 : ℂ × ℝ) 1, Θ' 1 (g (c q)) = w q := fun q hq => by
    rw [← hinv 1 (w q) |>.1, hΘw q hq]
    rfl
  refine ⟨Θ' 1 ∘ g, isWindow_comp hg hΩ (hΘ'.contDiff 1).contDiffOn (hΘ'.bijective 1).1.injOn
    (fun x _ => hΘ'.bijective_fderiv 1 x) ((hΘ'.mono sdiff_subset).mapsTo 1), ?_, ?_,
    fun x hx => ?_⟩
  · have h1 := hcw 0 (mem_closedBall_self zero_le_one)
    rw [hc0] at h1
    rwa [comp_apply, h1, hw0, hw'0]
  · have h1 : c '' ball 0 1 ∈ 𝓝 (0 : ℂ × ℝ) :=
      (hc'.isOpenEmbedding.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self one_pos, hc0⟩
    filter_upwards [h1]
    rintro _ ⟨q, hq, rfl⟩
    rw [comp_apply, hcw q (ball_subset_closedBall hq), hwU]
    exact (hcA q).symm
  · obtain ⟨-, -, -, K, hK, hKO, hid⟩ := hΘ'
    have h1 : g ((x : ℂ), (0 : ℝ)) ∈ Kᶜ := fun h => (hKO h).2 (mem_image_of_mem _ hx)
    filter_upwards [(hK.isClosed.isOpen_compl.preimage hg.contDiff.continuous).mem_nhds h1]
      with q hq using hid 1 _ hq

/-- A surface in a window is a surface. -/
theorem isSurfaceAt_preimage {G : ℂ × ℝ → ℂ × ℝ} (hG : IsWindow Ω G) {q : ℂ × ℝ}
    (h : IsSurfaceAt U (G q)) : IsSurfaceAt (G ⁻¹' U) q := by
  obtain ⟨V, f, hV, hqV, hf, hU, hd⟩ := h
  refine ⟨G ⁻¹' V, f ∘ G, hV.preimage hG.contDiff.continuous, hqV,
    hf.comp hG.contDiff.contDiffOn fun q hq => hq, fun q hq => hU _ hq, fun h0 => hd ?_⟩
  rw [fderiv_comp _ ((hf.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp))
    (hG.contDiff.differentiable (by simp) _)] at h0
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (hG.bijective_fderiv q).2 v
  exact DFunLike.congr_fun h0 w

/-- The first axis crosses the planes across it. -/
theorem crossesAt_of_re {X : Set (ℂ × ℝ)} {x : ℝ}
    (h : ∀ᶠ q in 𝓝 ((x : ℂ), (0 : ℝ)), q ∈ X ↔ q.1.re = x) :
    CrossesAt X (1, 0) ((x : ℂ), (0 : ℝ)) := by
  obtain ⟨V, hVX, hV, hxV⟩ := _root_.mem_nhds_iff.1 h
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => q.1.re - x)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) ((x : ℂ), (0 : ℝ)) :=
    (Complex.reCLM.hasFDerivAt.comp _ hasFDerivAt_fst).sub_const x
  exact ⟨V, fun q => q.1.re - x, hV, hxV, ((Complex.reCLM.contDiff.comp contDiff_fst).sub
    contDiff_const).contDiffOn, fun q hq => (hVX hq).trans sub_eq_zero.symm, by simp [h1.fderiv]⟩

/-- Near a point of the axis there is at most one of the planes. -/
theorem eventually_mem_planes_iff {k : ℕ} {x : ℝ} (hx : ((x : ℂ), (0 : ℝ)) ∈ planes k) :
    ∀ᶠ q in 𝓝 ((x : ℂ), (0 : ℝ)), q ∈ planes k ↔ q.1.re = x := by
  obtain ⟨i, hi⟩ := hx
  replace hi : x = i + 1 := hi
  have h1 : ∀ᶠ q in 𝓝 ((x : ℂ), (0 : ℝ)), q.1.re ∈ Ioo (x - 1) (x + 1) :=
    (Complex.continuous_re.comp continuous_fst).continuousAt.eventually
      (Ioo_mem_nhds (by simp) (by simp))
  filter_upwards [h1] with q hq
  refine ⟨?_, fun h => ⟨i, h.trans hi⟩⟩
  rintro ⟨j, hj⟩
  rw [hj, hi] at hq
  have h3 : (j : ℕ) < i + 1 := by exact_mod_cast (by linarith [hq.2] : (j : ℝ) < i + 1)
  have h4 : (i : ℕ) < j + 1 := by exact_mod_cast (by linarith [hq.1] : (i : ℝ) < j + 1)
  rw [hj, hi, show (j : ℕ) = i by omega]

/-- **Prolonging a line.**  In a window in a connected open set let the surface consist of parallel
planes.  There is a window about a longer line, the first plane of which lies on any given component
of the surface, and the last planes of which are the given ones, contracted. -/
theorem exists_longerWindow (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hU : IsClosed U)
    (hs : ∀ p ∈ U ∩ Ω, IsSurfaceAt U p) (hg : IsWindow Ω g) {k : ℕ} (hk : 1 ≤ k)
    (hgU : g ⁻¹' U = planes k) (hy : y ∈ U ∩ Ω) :
    ∃ (j : ℕ) (δ : ℝ) (f : ℂ × ℝ → ℂ × ℝ), 0 < δ ∧ IsWindow Ω f ∧ 1 ≤ j ∧
      f ⁻¹' U = planes (j + k) ∧ f (1, 0) ∈ connectedComponentIn (U ∩ Ω) y ∧
      ∀ q : ℂ × ℝ, q.1.re ∈ Icc (1 : ℝ) k → q.1.im ^ 2 + q.2 ^ 2 ≤ 4 →
        f (q.1 + j, q.2) = g ((q.1.re : ℂ) + (δ * q.1.im : ℝ) * Complex.I, δ * q.2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨G, hG, hG0, hGre, hGg⟩ := exists_isWindow_axis hΩ hc hs hg hgU hy (b := k + 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨r, hr, hGr⟩ := Metric.eventually_nhds_iff_ball.1 hGre
  obtain ⟨ε, hε, hεr⟩ : ∃ ε > 0, ε < r ∧ ε < 1 / 2 := by
    obtain ⟨ε, h1, h2⟩ := exists_between (lt_min hr (by norm_num : (0 : ℝ) < 1 / 2))
    exact ⟨ε, h1, lt_min_iff.1 h2⟩
  set X : Set (ℂ × ℝ) := G ⁻¹' U with hX
  have hXs : ∀ p ∈ X, p ∈ (univ : Set (ℂ × ℝ)) → IsSurfaceAt X p := fun p hp _ =>
    isSurfaceAt_preimage hG (hs _ ⟨hp, hG.range_subset (mem_range_self p)⟩)
  -- the axis is bent between the new sheet and the old ones
  let l : ℂ × ℝ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have haxd : ContDiff ℝ ∞ fun x : ℝ => ((x : ℂ), (0 : ℝ)) :=
    Complex.ofRealCLM.contDiff.prodMk contDiff_const
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition (t - ε) * Real.smoothTransition (1 / 2 - t)
  have hρ : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hρ0 : ∀ t, t ∉ Ioo ε (1 / 2) → ρ t = 0 := fun t ht => by
    rcases le_or_gt t ε with h | h
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by linarith)) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (by linarith [not_lt.1 fun h' => ht ⟨h, h'⟩]))
  have hρ1 : ∀ t ∈ Ioo ε (1 / 2), ρ t ≠ 0 := fun t ht =>
    (mul_pos (Real.smoothTransition.pos_of_pos (by linarith [ht.1]))
      (Real.smoothTransition.pos_of_pos (by linarith [ht.2]))).ne'
  obtain ⟨v, hv, -, hvX⟩ := exists_crossesAt (l := l) isOpen_univ hXs haxd (fun t => by simp [l]) hρ
    one_pos Empty.elim nofun
  replace hv : v.1.re = 0 := hv
  set S : ℂ × ℝ → ℂ × ℝ := fun q => q + ρ q.1.re • v with hS
  have hSd : ContDiff ℝ ∞ S := contDiff_id.add
    ((hρ.comp (Complex.reCLM.contDiff.comp contDiff_fst)).smul contDiff_const)
  have hSre : ∀ q, (S q).1.re = q.1.re := fun q => by simp [hS, hv]
  have hS0 : ∀ q : ℂ × ℝ, q.1.re ∉ Ioo ε (1 / 2) → S q = q := fun q hq => by
    simp only [S, hρ0 _ hq, zero_smul, add_zero]
  have hSi : ∀ x : ℝ, x ∉ Icc ε (1 / 2) → ∀ᶠ q in 𝓝 ((x : ℂ), (0 : ℝ)), S q = q := fun x hx => by
    have h1 : ∀ᶠ q in 𝓝 ((x : ℂ), (0 : ℝ)), q.1.re ∉ Icc ε (1 / 2) :=
      (Complex.continuous_re.comp continuous_fst).continuousAt.eventually
        (isClosed_Icc.isOpen_compl.mem_nhds (by simpa using hx))
    filter_upwards [h1] with q hq using hS0 q fun h => hq (Ioo_subset_Icc_self h)
  have hG' : IsWindow Ω (G ∘ S) := hG.comp_of_inverse (g := fun q => q - ρ q.1.re • v) hSd
    (contDiff_id.sub ((hρ.comp (Complex.reCLM.contDiff.comp contDiff_fst)).smul contDiff_const))
    (fun q => by
      show S q - ρ (S q).1.re • v = q
      rw [hSre, add_sub_cancel_right])
    fun q => by
      have h1 : (q - ρ q.1.re • v).1.re = q.1.re := by simp [hv]
      show q - ρ q.1.re • v + ρ (q - ρ q.1.re • v).1.re • v = q
      rw [h1, sub_add_cancel]
  -- it crosses the surface
  have hcross : ∀ x ∈ Icc (-ε) (k + 1 / 2), ((x : ℂ), (0 : ℝ)) ∈ S ⁻¹' X →
      CrossesAt (S ⁻¹' X) (1, 0) ((x : ℂ), (0 : ℝ)) := fun x hx hxX => by
    have key : x ∉ Icc ε (1 / 2) → CrossesAt X (1, 0) ((x : ℂ), (0 : ℝ)) →
        CrossesAt (S ⁻¹' X) (1, 0) ((x : ℂ), (0 : ℝ)) := fun h1 h2 => by
      refine CrossesAt.preimage hSd ?_
      rwa [(show S =ᶠ[𝓝 ((x : ℂ), (0 : ℝ))] id from hSi x h1).fderiv_eq, fderiv_id,
        (hSi x h1).self_of_nhds]
    by_cases h : x ∈ Ioo ε (1 / 2)
    · refine CrossesAt.preimage hSd ?_
      have h1 : HasDerivAt (fun t : ℝ => ((t : ℂ), (0 : ℝ)) + ρ t • v)
          (fderiv ℝ S ((x : ℂ), (0 : ℝ)) (1, 0)) x :=
        (hSd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
          ((Complex.ofRealCLM.hasDerivAt (x := x)).prodMk (hasDerivAt_const x (0 : ℝ)))
      rw [← h1.deriv]
      exact (hvX x).2 (Or.inl (hρ1 x h)) hxX (mem_univ _)
    · rw [mem_preimage, hS0 _ h] at hxX
      rcases le_or_gt x ε with h1 | h1
      · have h2 : ((x : ℂ), (0 : ℝ)) ∈ ball (0 : ℂ × ℝ) r := by
          rw [mem_ball_zero_iff]
          simpa [abs_lt] using ⟨by linarith [hx.1], by linarith⟩
        obtain rfl : x = 0 := (hGr _ h2).1 hxX
        refine key (fun h => hε.not_ge h.1) (crossesAt_of_re ?_)
        filter_upwards [isOpen_ball.mem_nhds h2] with q hq using hGr q hq
      · have h2 : x ∈ Icc (1 / 2) ((k : ℝ) + 1 / 2) := ⟨not_lt.1 fun h2 => h ⟨h1, h2⟩, hx.2⟩
        have h3 : ∀ᶠ q in 𝓝 ((x : ℂ), (0 : ℝ)), q ∈ X ↔ q ∈ planes k := by
          filter_upwards [hGg x h2] with q hq
          rw [← hgU, mem_preimage, mem_preimage, hq]
        have h4 := h3.self_of_nhds.1 hxX
        refine key (fun h5 => ?_) (crossesAt_of_re ?_)
        · obtain ⟨i, hi⟩ := h4
          have h6 : x = i + 1 := hi
          linarith [h5.2, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
        · filter_upwards [h3, eventually_mem_planes_iff h4] with q h5 h6 using h5.trans h6
  have hSg : ∀ x ∈ Icc (3 / 4) ((k : ℝ) + 1 / 2), ∀ᶠ q in 𝓝 ((x : ℂ), (0 : ℝ)), G (S q) = g q :=
    fun x hx => by
      filter_upwards [hSi x fun h => by linarith [h.2, hx.1], hGg x ⟨by linarith [hx.1], hx.2⟩]
        with q h1 h2
      rw [h1, h2]
  have hball : ∀ x : ℝ, |x| ≤ ε → ((x : ℂ), (0 : ℝ)) ∈ S ⁻¹' X → x = 0 := fun x hx hxX => by
    rw [mem_preimage, hS0 _ fun h => ((le_abs_self x).trans hx).not_gt h.1] at hxX
    refine (hGr _ ?_).1 hxX
    rw [mem_ball_zero_iff]
    simpa using hx.trans_lt hεr.1
  -- the window
  set D : Set (ℂ × ℝ) := {q | q.1.re < 1} ∪ interior {q | G (S q) = g q} with hD
  have hDo : IsOpen D := (isOpen_lt (Complex.continuous_re.comp continuous_fst)
    continuous_const).union isOpen_interior
  obtain ⟨j, δ, f, hδ, hf, hfX, ⟨φ, hφ, hφf, hφX⟩, hfg⟩ := exists_prolongedWindow (X := S ⁻¹' X)
    (D := D) (a := -ε) (b := k + 1 / 2) (c := 3 / 4) (k := k)
    ((hU.preimage hG.contDiff.continuous).preimage hSd.continuous) hDo (by linarith)
    (by norm_num) hk (by linarith)
    (fun x hx => (lt_or_ge x 1).imp id fun h => mem_interior_iff_mem_nhds.2
      (hSg x ⟨by linarith, hx.2⟩)) hcross
    (fun h => by linarith [hball (-ε) (by rw [abs_neg, abs_of_pos hε]) h])
    fun x hx => by
      filter_upwards [hSg x hx] with q hq
      rw [← hgU, mem_preimage, mem_preimage, mem_preimage, hq]
  have hfmem : ∀ q, f q ∈ S ⁻¹' X ↔ q ∈ planes (j + k) := fun q => by
    rw [← hfX]
    rfl
  have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  -- its first plane
  obtain ⟨i, hi1, hi2, hi0⟩ := hφX 0 ⟨by linarith, by linarith⟩ (by
    rw [mem_preimage, hS0 _ fun h => hε.not_gt h.1]
    exact (hGr _ (by rw [h0]; exact mem_ball_self hr)).2 rfl)
  have hφ1 : φ 1 = 0 := hball _ (abs_le.2 ⟨(hφf 1).1.1, by
    have h1 : φ 1 ≤ φ i := hφ.monotone (by exact_mod_cast hi1)
    linarith⟩) (by
    rw [← (hφf 1).2, hfmem]
    exact ⟨⟨0, by omega⟩, by simp⟩)
  refine ⟨j, δ, (G ∘ S) ∘ f, hδ, isWindow_comp hf hDo hG'.contDiff.contDiffOn hG'.injective.injOn
    (fun q _ => hG'.bijective_fderiv q) fun q _ => hG'.range_subset (mem_range_self q), ?_, ?_, ?_,
    fun q hq hq4 => ?_⟩
  · by_contra! hj
    obtain rfl : j = 0 := by omega
    have h1 := hfg (((i : ℝ) : ℂ), (0 : ℝ)) ⟨by simpa using hi1, by simpa using hi2⟩ (by simp)
    rw [Nat.cast_zero, add_zero, (hφf _).2, hi0] at h1
    have h2 : (0 : ℝ) = i := by simpa using congrArg (fun q : ℂ × ℝ => q.1.re) h1
    have h3 : 0 = i := by exact_mod_cast h2
    omega
  · exact hfX
  · have h1 := (hφf 1).2
    rw [hφ1, Complex.ofReal_one] at h1
    show G (S (f (1, 0))) ∈ _
    rw [h1, hS0 _ fun h => hε.not_gt h.1, h0]
    exact hG0
  · have h1 := hfg q hq hq4
    have h2 : f (q.1 + j, q.2) ∈ D := hf.range_subset (mem_range_self _)
    show G (S (f (q.1 + j, q.2))) = _
    rw [h1] at h2 ⊢
    have h3 : _ ∈ interior {q | G (S q) = g q} := h2.resolve_left fun h3 => by
      have h4 : q.1.re < 1 := by simpa using h3
      exact h4.not_ge hq.1
    have h4 := interior_subset h3
    exact h4

end RefinedNotions.EmbeddedLocal
