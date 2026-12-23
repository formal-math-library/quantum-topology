/-
The ends of a surface in the symplectisation are near covers of the cylinders over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.EmbeddedContact.Index.IntersectionExists
import Canon.Lemmas.EmbeddedContact.IndexLimits.Covers
import Canon.Lemmas.EmbeddedContact.ReebFlow
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic

/-!
# Ends and covers of cylinders

A power of the coordinate round a puncture covers a part of the cylinder over a closed orbit.  An
end of a surface at the `k`-fold cover of the orbit comes near such a cover with `k` sheets, and the
cover meets a given surface `k` times as often as the cylinder does.

## Main results

* `EmbeddedContact.IsPuncturedDisc.exists_isSheetedCover`: the cover of a part of the sphere.
* `EmbeddedContact.Parametrisation.IsEnd.exists_eventually_mem`: an end is near a cover.
* `EmbeddedContact.eventually_hasIntersectionNumber_cylinder`: the intersections with a cover.
-/

open Filter Manifold3 Set Topology
open Canon.Models.RiemannSphereOnePoint
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The points of a compact set where two maps agree form a compact set. -/
theorem isCompact_setOf_eq_of_subset {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f g : X → Y} {S C : Set X} (hC : IsCompact C) (hCS : C ⊆ S)
    (hf : ContinuousOn f C) (hg : ContinuousOn g C) (h : ∀ x ∈ S, f x = g x → x ∈ C) :
    IsCompact {x | x ∈ S ∧ f x = g x} := by
  convert hC.of_isClosed_subset (hC.isClosed.isClosed_eq hf hg) (sep_subset _ _) using 1
  exact ext fun x => ⟨fun hx => ⟨h x hx.1 hx.2, hx.2⟩, fun hx => ⟨hCS hx.1, hx.2⟩⟩

section Sphere

attribute [local instance] sphereChartedSpace

/-- A part of the plane, after a dilation, covers a part of the sphere. -/
theorem isSheetedCover_coe {b : ℂ} (hb : b ≠ 0) {V : Set ℂ} (hV : IsOpen V) :
    IsSheetedCover (fun y : ℂ => ((b * y : ℂ) : OnePoint ℂ)) V
      ((fun y : ℂ => ((b * y : ℂ) : OnePoint ℂ)) '' V) 1 := by
  have h1 (w : ℂ) : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w (fun w : ℂ => (w : OnePoint ℂ)) = id := by
    have e : chartAt ℂ (w : OnePoint ℂ) = chartZero := rfl
    funext z
    simp [writtenInExtChartAt, extChartAt, e, chartAt_self_eq]
  have hd (w : ℂ) : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => (w : OnePoint ℂ)) w
      (ContinuousLinearMap.id ℝ ℂ) :=
    ⟨OnePoint.continuous_coe.continuousAt, by rw [h1]; exact hasFDerivWithinAt_id _ _⟩
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => (w : OnePoint ℂ)) := fun w =>
    contMDiffAt_iff.2 ⟨OnePoint.continuous_coe.continuousAt,
      (congrArg (ContDiffWithinAt ℝ ∞ · _ _) (h1 w)).mpr contDiffWithinAt_id⟩
  refine isSheetedCover_of_leftInvOn (s := fun x => b⁻¹ * chartZero x) hV ?_ (fun w _ => ?_) ?_
    fun w _ => ?_
  · exact (hs.comp (by fun_prop : ContDiff ℝ ∞ fun y : ℂ => b * y).contMDiff).contMDiffOn
  · refine ⟨b, hb, ?_⟩
    have h1 := ((hasDerivAt_id w).const_mul b).complexToReal_fderiv.hasMFDerivAt
    refine ((hd (b * w)).comp w h1).congr_mfderiv ?_
    simp
    rfl
  · refine continuousOn_const.mul (chartZero.continuousOn.mono ?_)
    rintro _ ⟨y, -, rfl⟩
    rw [chartZero_source]
    exact mem_range_self _
  · simp [hb]

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {p : D} {R : ℝ}

/-- A power function on a punctured disc covers a part of the sphere. -/
theorem IsPuncturedDisc.exists_isSheetedCover [T2Space D] (hR : 0 < R)
    (h : IsPuncturedDisc (discCoordinate p R) (puncturedDisc p R)) {j : ℤ} (hj : j ≠ 0) {b : ℂ}
    (hb : b ≠ 0) : ∃ V : Set (OnePoint ℂ), IsOpen V ∧ IsSheetedCover
      (fun w => ((b * (chartAt ℂ p w - chartAt ℂ p p) ^ j : ℂ) : OnePoint ℂ)) (puncturedDisc p R) V
        j.natAbs ∧ ∀ x, x ∈ V ↔ ∃ y : ℂ, y ≠ 0 ∧
          j * Real.log ‖y‖ < j * (Real.log ‖b‖ + j * Real.log R) ∧ (y : OnePoint ℂ) = x := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  let B : ℂ := b * R ^ j
  have hB : B ≠ 0 := mul_ne_zero hb (zpow_ne_zero _ hR0)
  let V : Set ℂ := {y | y ≠ 0 ∧ j * Real.log ‖y‖ < 0}
  have hV : IsOpen V := (continuousOn_const.mul (continuousOn_id.norm.log fun y hy =>
    norm_ne_zero_iff.2 hy)).isOpen_inter_preimage (isOpen_ne (x := (0 : ℂ))) isOpen_Iio
  have h1 : {w : ℂ | w ≠ 0 ∧ w ^ j ∈ V} = {ζ | ζ ≠ 0 ∧ ‖ζ‖ < 1} := by
    refine ext fun w => and_congr_right fun hw => ?_
    have h2 : (j : ℝ) * Real.log ‖w ^ j‖ = (j : ℝ) * j * Real.log ‖w‖ := by
      rw [norm_zpow, Real.log_zpow, mul_assoc]
    refine (and_iff_right (zpow_ne_zero j hw)).trans ?_
    rw [h2, ← Real.log_neg_iff (norm_pos_iff.2 hw), mul_neg_iff]
    have h3 : 0 < (j : ℝ) * j := mul_self_pos.2 (Int.cast_ne_zero.2 hj)
    simp [h3, h3.le]
  refine ⟨(fun y : ℂ => ((B * y : ℂ) : OnePoint ℂ)) '' V, ?_, ?_, fun x => ?_⟩
  · have h2 : IsOpenMap fun y : ℂ => ((B * y : ℂ) : OnePoint ℂ) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap.comp (Homeomorph.mulLeft₀ B hB).isOpenMap
    exact h2 V hV
  · have h2 := ((isSheetedCover_coe hB hV).comp
      (h1 ▸ isSheetedCover_zpow hj hV fun h => h.1 rfl)).comp h.isSheetedCover
    rw [one_mul, mul_one] at h2
    convert h2 using 1
    funext w
    simp only [Function.comp_apply, B, discCoordinate, div_zpow]
    congr 1
    field_simp
  · have h2 (y : ℂ) (hy : y ≠ 0) : Real.log ‖B * y‖ =
        Real.log ‖b‖ + j * Real.log R + Real.log ‖y‖ := by
      rw [norm_mul, norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Real.log_mul (by positivity) (norm_ne_zero_iff.2 hy), Real.log_mul (norm_ne_zero_iff.2 hb)
          (by positivity), Real.log_zpow]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, mul_ne_zero hB hy.1, ?_, rfl⟩
      rw [h2 y hy.1, mul_add]
      exact add_lt_of_neg_right _ hy.2
    · rintro ⟨y, hy, hyj, rfl⟩
      have hy' := mul_ne_zero (inv_ne_zero hB) hy
      refine ⟨B⁻¹ * y, ⟨hy', ?_⟩, by simp [hB]⟩
      have h3 := h2 _ hy'
      rw [mul_inv_cancel_left₀ hB] at h3
      rw [h3, mul_add] at hyj
      exact neg_of_add_lt_right hyj

end Sphere

variable {M : Type*} {γ : ℝ → M} {T : ℝ}

/-- A dilation raises the cylinder over an orbit. -/
theorem orbitCylinder_map_exp_mul (hT : T ≠ 0) (s : ℝ) {y : ℂ} (hy : y ≠ 0) :
    (orbitCylinder γ T).map ((Real.exp (2 * Real.pi / T * s) * y : ℂ) : OnePoint ℂ) =
      raise s ((orbitCylinder γ T).map (y : OnePoint ℂ)) := by
  have h1 : (T / (2 * Real.pi) * Real.log ‖(Real.exp (2 * Real.pi / T * s) * y : ℂ)‖ : ℝ) =
      T / (2 * Real.pi) * Real.log ‖y‖ + s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_mul
      (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hy), Real.log_exp]
    field_simp
    ring
  have h2 : (Real.exp (2 * Real.pi / T * s) * y : ℂ).arg = y.arg :=
    Complex.arg_real_mul y (Real.exp_pos _)
  exact Prod.ext h1 (by change γ _ = γ _; rw [h2])

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {p : v.Domain} {σ : ℤˣ} {k : ℕ}

/-- **An end looks like a cover of the cylinder over its orbit.** -/
theorem Parametrisation.IsEnd.exists_eventually_mem [T2Space M] (hα : IsContactForm o α)
    (hγ : IsReebOrbit α γ T) (h : v.IsEnd α p σ (range γ) k) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ w in 𝓝[≠] p, ((v.map w).2, ((orbitCylinder γ T).map
      ((b * (chartAt ℂ p w - chartAt ℂ p p) ^ (-((σ : ℤ) * k)) : ℂ) : OnePoint ℂ)).2) ∈ W := by
  obtain ⟨-, γ', T', c, hγ', hC, -, hW⟩ := h
  obtain ⟨rfl, d, hd⟩ := exists_shift hα hγ hγ' hC
  refine ⟨StandardTube.polar 1 ((c + d) / T'), StandardTube.norm_polar one_pos _, fun W hWd => ?_⟩
  refine eventually_nhdsWithin_iff.2 (eventually_of_endPoint σ ?_)
  have h1 := ((tendsto_circle (chartAt ℂ p p) σ).mono_right nhdsWithin_le_nhds).eventually
    ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source (mem_chart_source ℂ p)))
  rw [← principal_univ, eventually_prod_principal_iff] at h1
  filter_upwards [hW W hWd, h1, self_mem_nhdsWithin] with r h2 h3 (hr : 0 < r) t
  have h4 : StandardTube.polar 1 ((c + d) / T') * (chartAt ℂ p (v.endPoint p σ (r, t)) -
      chartAt ℂ p p) ^ (-((σ : ℤ) * k)) =
        StandardTube.polar (r ^ (-((σ : ℤ) * k))) ((c + d) / T' + k * t) := by
    rw [endPoint, (chartAt ℂ p).right_inv (h3 t (mem_univ t)), add_sub_cancel_left, mul_zpow,
      ← Complex.exp_int_mul, StandardTube.polar, StandardTube.polar, Complex.ofReal_one, one_mul,
      mul_left_comm, ← Complex.exp_add]
    push_cast
    congr 2
    have h5 : ((σ : ℤ) : ℂ) * (σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    linear_combination (k * (2 * Real.pi * t) * Complex.I) * h5
  have h5 := h2 t
  rw [hd] at h5
  rw [h4, orbitCylinder_map_polar hγ.1 hγ.2.2.1 (zpow_pos hr _)]
  convert h5 using 3
  have hT := hγ.1.ne'
  field_simp
  ring

/-- The cylinder over an orbit has compact parts of bounded height. -/
theorem isCompact_setOf_abs_orbitCylinder_le [T2Space M] (hα : IsContactForm o α)
    (hγ : IsReebOrbit α γ T) (R : ℝ) : IsCompact {x | x ∈ (orbitCylinder γ T).interior ∧
      |((orbitCylinder γ T).map x).1| ≤ R} := by
  have h1 (x) (hx : x ∈ (orbitCylinder γ T).punctures) :
      ∃ τ, (orbitCylinder γ T).IsEnd α x τ (range γ) 1 := by
    rcases mem_punctures_orbitCylinder.1 hx with rfl | rfl
    exacts [⟨_, isEnd_orbitCylinder_infty hγ⟩, ⟨_, isEnd_orbitCylinder_zero hγ⟩]
  choose! τ hτ using h1
  have : CompactSpace (orbitCylinder γ T).Domain := inferInstanceAs (CompactSpace (OnePoint ℂ))
  have : T2Space (orbitCylinder γ T).Domain := inferInstanceAs (T2Space (OnePoint ℂ))
  refine isCompact_setOf_abs_height_le (u := orbitCylinder γ T) (fun x hx => ?_)
    (fun x hx => (hτ x hx).tendsToEnd hα) R
  obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx
  exact (contMDiffAt_orbitCylinder hγ.1 hγ.2.2.1 (contMDiff_trajectory hα hγ.2.1)
    hw).continuousAt.continuousWithinAt

variable [CompactSpace M] [T2Space M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
  [T2Space D] [IsManifold 𝓘(ℂ) ω D] {g : D → ℝ × M} {U K : Set D} {N : Set M} {Q : M → M} {n : ℤ}

/-- **Intersections with a cover of the cylinder** over an orbit, near one of its ends. -/
theorem eventually_hasIntersectionNumber_cylinder {D' : Type*} [TopologicalSpace D']
    [ChartedSpace ℂ D'] [T2Space D'] [IsManifold 𝓘(ℂ) ω D'] {p : D'} {R : ℝ}
    (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hU : IsOpen U)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hγ : IsReebOrbit α γ T) (hQ : ContMDiff (𝓡 3) (𝓡 3) ∞ Q)
    (hgN : ∀ z ∈ U, (g z).2 ∈ Q '' range γ → z ∈ K)
    (hn : HasIntersectionNumber α (U ×ˢ (orbitCylinder γ T).interior) g
      ((orbitCylinder γ T).moved Q) n) (hR : 0 < R)
    (hφ : IsPuncturedDisc (discCoordinate p R) (puncturedDisc p R)) (hk : k ≠ 0) {b : ℂ}
    (hb : ‖b‖ = 1) : ∀ᶠ c : ℝ in atTop, HasIntersectionNumber α (U ×ˢ puncturedDisc p R) g
      (fun w => raise (-((σ : ℤ) * c)) ((orbitCylinder γ T).moved Q
        ((b * (chartAt ℂ p w - chartAt ℂ p p) ^ (-((σ : ℤ) * k)) : ℂ) : OnePoint ℂ))) (k * n) := by
  have : T2Space (orbitCylinder γ T).Domain := inferInstanceAs (T2Space (OnePoint ℂ))
  have : IsManifold 𝓘(ℂ) ω (orbitCylinder γ T).Domain := sphere_isManifold
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKU).fst
  have hC := isCompact_setOf_abs_orbitCylinder_le hα hγ R₀
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ((orbitCylinder γ T).moved Q)
      (orbitCylinder γ T).interior := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx
    have h1 := contMDiffAt_orbitCylinder hγ.1 hγ.2.2.1 (contMDiff_trajectory hα hγ.2.1) hw
    exact (h1.fst.prodMk (hQ.contMDiffAt.comp _ h1.snd)).contMDiffWithinAt
  -- the common points
  have hcom (r : D × (orbitCylinder γ T).Domain) (hr : r ∈ U ×ˢ (orbitCylinder γ T).interior)
      (h : g r.1 = (orbitCylinder γ T).moved Q r.2) : r.1 ∈ K ∧
        r.2 ∈ {x | x ∈ (orbitCylinder γ T).interior ∧ |((orbitCylinder γ T).map x).1| ≤ R₀} := by
    have h1 : (g r.1).2 ∈ Q '' range γ := by
      obtain ⟨w, -, hw⟩ := mem_interior_orbitCylinder.1 hr.2
      rw [h, ← hw]
      exact mem_image_of_mem Q (mem_range_self _)
    have h2 := hgN r.1 hr.1 h1
    have h3 : (g r.1).1 = ((orbitCylinder γ T).map r.2).1 := by rw [h]; rfl
    exact ⟨h2, hr.2, h3 ▸ hR₀ _ h2⟩
  have hgQ : ContinuousOn (fun r : D × (orbitCylinder γ T).Domain =>
      (g r.1, (orbitCylinder γ T).moved Q r.2)) (U ×ˢ (orbitCylinder γ T).interior) :=
    (hg.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
      (hs.continuousOn.comp continuousOn_snd fun r hr => hr.2)
  have hKC : K ×ˢ {x | x ∈ (orbitCylinder γ T).interior ∧ |((orbitCylinder γ T).map x).1| ≤ R₀} ⊆
      U ×ˢ (orbitCylinder γ T).interior := prod_mono hKU fun x hx => hx.1
  have hcc := isCompact_setOf_eq_of_subset (hK.prod hC) hKC (hgQ.mono hKC).fst
    (hgQ.mono hKC).snd hcom
  -- the cover
  have hT : 0 < 2 * Real.pi / T := div_pos Real.two_pi_pos hγ.1
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by simp [hb])
  have hj : -((σ : ℤ) * k) ≠ 0 := by simp [hk]
  filter_upwards [(tendsto_id.const_mul_atTop hT).eventually_gt_atTop
    (2 * Real.pi / T * R₀ - k * Real.log R)] with c hc
  have hB : (Real.exp (2 * Real.pi / T * -((σ : ℤ) * c)) * b : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hb0
  let χ (w : D') : (orbitCylinder γ T).Domain := ((Real.exp (2 * Real.pi / T * -((σ : ℤ) * c)) * b *
    (chartAt ℂ p w - chartAt ℂ p p) ^ (-((σ : ℤ) * k)) : ℂ) : OnePoint ℂ)
  obtain ⟨V, hV, hcov, hmem⟩ : ∃ V : Set (orbitCylinder γ T).Domain, IsOpen V ∧
      IsSheetedCover χ (puncturedDisc p R) V (-((σ : ℤ) * k)).natAbs ∧ _ :=
    hφ.exists_isSheetedCover hR hj hB
  have hVi : V ⊆ (orbitCylinder γ T).interior := fun x hx => by
    obtain ⟨y, hy, -, rfl⟩ := (hmem x).1 hx
    exact mem_interior_orbitCylinder.2 ⟨y, hy, rfl⟩
  have hin (r : D × (orbitCylinder γ T).Domain) (hr : r ∈ U ×ˢ (orbitCylinder γ T).interior)
      (h : g r.1 = (orbitCylinder γ T).moved Q r.2) : r ∈ U ×ˢ V := by
    refine ⟨hr.1, ?_⟩
    have h1 := (hcom r hr h).2
    obtain ⟨y, hy, hyr⟩ := mem_interior_orbitCylinder.1 h1.1
    refine (hmem r.2).2 ⟨y, hy, ?_, hyr⟩
    have h2 : |T / (2 * Real.pi) * Real.log ‖y‖| ≤ R₀ := by
      have h3 := h1.2
      rwa [← hyr] at h3
    have h3 : |Real.log ‖y‖| ≤ 2 * Real.pi / T * R₀ := by
      rw [abs_mul, abs_of_pos (div_pos hγ.1 Real.two_pi_pos)] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 hT.le
      rwa [← mul_assoc, div_mul_div_cancel₀ hγ.1.ne', div_self Real.two_pi_pos.ne', one_mul] at h4
    have h4 : Real.log ‖(Real.exp (2 * Real.pi / T * -((σ : ℤ) * c)) * b : ℂ)‖ =
        -((σ : ℤ) * (2 * Real.pi / T * c)) := by
      rw [norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.log_exp]
      ring
    have h5 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
    have h6 := abs_le.1 h3
    simp only [id] at hc
    rw [h4]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · push_cast
      nlinarith
    · push_cast
      nlinarith
  have hcc' : IsCompact {r | r ∈ U ×ˢ V ∧ g r.1 = (orbitCylinder γ T).moved Q r.2} := by
    convert hcc using 1
    exact ext fun r => ⟨fun h => ⟨⟨h.1.1, hVi h.1.2⟩, h.2⟩, fun h => ⟨hin r h.1 h.2, h.2⟩⟩
  have h1 := (hn.restrict (hU.prod hV) (hU.prod (orbitCylinder γ T).isOpen_interior)
    (prod_mono_right hVi) hgQ hcc hin).comp_cover hα he hcov hU hV hg (hs.mono hVi) hcc'
  have h2 : (-((σ : ℤ) * k)).natAbs = k := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [h2] at h1
  refine h1.congr (fun _ _ => rfl) fun r hr => ?_
  have h3 : b * (chartAt ℂ p r.2 - chartAt ℂ p p) ^ (-((σ : ℤ) * k)) ≠ 0 :=
    mul_ne_zero hb0 (zpow_ne_zero _ (sub_ne_zero.2 fun h => hr.2.2.1
      ((chartAt ℂ p).injOn hr.2.1 (mem_chart_source ℂ p) h)))
  have h4 := orbitCylinder_map_exp_mul (γ := γ) hγ.1.ne' (-((σ : ℤ) * c)) h3
  rw [← mul_assoc] at h4
  exact congrArg (fun q : ℝ × M => (q.1, Q q.2)) h4

end EmbeddedContact
