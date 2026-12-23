/-
Fewer circles and moved circles have flat crossings.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.MotionSum
import Canon.Lemmas.FloerAnalysis.GenericCurves.ShiftDiffeo

/-!
# Moved circles

Let two families of circles on a Riemann surface have flat crossings.  Then so have two families
of some of these circles.  A small sum of motions near the crossings is a diffeomorphism of the
surface that fixes the circles of the second family; it keeps the crossings, and if only finitely
many motions occur the moved circles are flat in smaller discs.

## Main results

* `FloerAnalysis.GenericCurves.IsFlat.of_mem_range`: fewer circles.
* `FloerAnalysis.GenericCurves.IsMotionSum.exists_isFlat`: moved circles.
-/

open Metric Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

/-- Circles moved by a map that fixes a point pass through it if and only if they did before. -/
theorem mem_circleSet_comp_iff {X ι : Type*} {a : ι → Circle → X} {h : X → X}
    (hh : Function.Injective h) {q : X} (hq : h q = q) :
    q ∈ Manifold3.circleSet (fun i => h ∘ a i) ↔ q ∈ Manifold3.circleSet a := by
  simp only [Manifold3.circleSet, mem_iUnion, mem_range, Function.comp_apply]
  exact exists₂_congr fun i t => ⟨fun e => hh (e.trans hq.symm), fun e => (congrArg h e).trans hq⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {a b : Fin n → Circle → S} {φ : OpenPartialHomeomorph S ℂ}

/-- A connected set on a union of disjoint circles lies on one of them. -/
theorem subset_range_of_isPreconnected (ha : CurveFamily.IsCurveFamily a) {A : Set S}
    (hA : IsPreconnected A) (hsub : A ⊆ Manifold3.circleSet a) {p : S} (hp : p ∈ A) {i : Fin n}
    (hpi : p ∈ range (a i)) : A ⊆ range (a i) := by
  intro q hq
  by_contra hqi
  have hcl : ∀ k, IsClosed (range (a k)) := fun k => (isCompact_range (ha.continuous k)).isClosed
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hA (range (a i)) (⋃ k ∈ ({i}ᶜ : Set _),
    range (a k)) (hcl i) ((toFinite _).isClosed_biUnion fun k _ => hcl k) (fun x hx => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hx)
      by_cases hki : k = i
      · exact Or.inl (hki ▸ hk)
      · exact Or.inr (mem_biUnion hki hk)) ⟨p, hp, hpi⟩ (by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hq)
      exact ⟨q, hq, mem_biUnion (fun hki : k = i => hqi (hki ▸ hk)) hk⟩)
  obtain ⟨k, hki, hk⟩ := mem_iUnion₂.1 hx'
  exact disjoint_left.1 (ha.disjoint hki) hk hx

/-- Some of the circles of a family contain all of its points in a disc about one of their points
if these form a convex set in a chart. -/
theorem symm_mem_circleSet_iff {m : ℕ} {a' : Fin m → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (ha' : ∀ i, a' i ∈ range a) {p : S} (hp : p ∈ φ.source)
    (hpa : p ∈ Manifold3.circleSet a') (hball : closedBall (φ p) 1 ⊆ φ.target) {L : Set ℂ}
    (hL : Convex ℝ L) (h0 : φ p ∈ L)
    (h : ∀ z ∈ closedBall (φ p) 1, φ.symm z ∈ Manifold3.circleSet a ↔ z ∈ L) {z : ℂ}
    (hz : z ∈ closedBall (φ p) 1) : φ.symm z ∈ Manifold3.circleSet a' ↔ z ∈ L := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hpa
  obtain ⟨j, hj⟩ := ha' i
  refine ⟨fun hza => (h z hz).1 ?_, fun hzL => mem_iUnion.2 ⟨i, hj ▸ ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hza
    obtain ⟨j, hj⟩ := ha' i
    exact mem_iUnion.2 ⟨j, hj ▸ hi⟩
  · refine subset_range_of_isPreconnected ha
      ((((convex_closedBall (φ p) 1).inter hL).isPreconnected).image φ.symm
        (φ.continuousOn_symm.mono (inter_subset_left.trans hball)))
      (image_subset_iff.2 fun w hw => (h w hw.1).2 hw.2)
      ⟨φ p, ⟨mem_closedBall_self zero_le_one, h0⟩, φ.left_inv hp⟩ (hj ▸ hi)
      (mem_image_of_mem _ ⟨hz, hzL⟩)

/-- A line of the plane is convex. -/
theorem convex_setOf_im_eq_zero (c u : ℂ) : Convex ℝ {z : ℂ | ((z - c) * u).im = 0} := by
  intro x hx y hy s t _ _ hst
  have h : s • x + t • y - c = s • (x - c) + t • (y - c) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [h, add_mul, smul_mul_assoc, smul_mul_assoc, Complex.add_im, Complex.smul_im, Complex.smul_im,
    hx, hy, smul_zero, smul_zero, add_zero]

/-- Two families of some of the circles of two families with flat crossings have flat
crossings. -/
theorem IsFlat.of_mem_range (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) {m : ℕ} {a' b' : Fin m → Circle → S}
    (ha' : ∀ i, a' i ∈ range a) (hb' : ∀ i, b' i ∈ range b) : IsFlat a' b' φ := by
  have hsub : ∀ {c : Fin n → Circle → S} {c' : Fin m → Circle → S}, (∀ i, c' i ∈ range c) →
      Manifold3.circleSet c' ⊆ Manifold3.circleSet c := fun h => iUnion_subset fun i => by
    obtain ⟨j, hj⟩ := h i
    exact hj ▸ subset_iUnion_of_subset j subset_rfl
  have hcr : crossings a' b' ⊆ crossings a b := inter_subset_inter (hsub ha') (hsub hb')
  exact
    { mem_maximalAtlas := hφ.mem_maximalAtlas
      mem_source := fun p hp => hφ.mem_source p (hcr hp)
      closedBall_subset := fun p hp => hφ.closedBall_subset p (hcr hp)
      disjoint := hφ.disjoint.subset hcr
      fst := fun p hp z hz => symm_mem_circleSet_iff (L := {z | (z - φ p).im = 0}) ha ha'
        (hφ.mem_source p (hcr hp)) hp.1 (hφ.closedBall_subset p (hcr hp))
        (by simpa using convex_setOf_im_eq_zero (φ p) 1) (by simp) (hφ.fst p (hcr hp)) hz
      snd := fun p hp z hz => symm_mem_circleSet_iff
        (L := {z | ((z - φ p) * Complex.exp (-Complex.I)).im = 0}) hb hb'
        (hφ.mem_source p (hcr hp)) hp.2 (hφ.closedBall_subset p (hcr hp))
        (convex_setOf_im_eq_zero (φ p) _) (by simp) (hφ.snd p (hcr hp)) hz }

/-- Circles with flat crossings are flat in smaller discs after a motion that fixes these discs
and the circles of the second family. -/
theorem IsFlat.comp (hφ : IsFlat a b φ) {h : S → S} (hh : Function.Injective h)
    (hb : ∀ q ∈ Manifold3.circleSet b, h q = q) {r : ℝ} (hr : 1 ≤ r)
    (hfix : ∀ p ∈ crossings a b, ∀ y, r * ‖y - φ p‖ ≤ 1 → h (φ.symm y) = φ.symm y) :
    ∃ φ' : OpenPartialHomeomorph S ℂ, IsFlat (fun i => h ∘ a i) b φ' ∧ φ'.source = φ.source ∧
      (∀ q, φ' q = r * φ q) ∧ ∀ z, φ'.symm z = φ.symm ((r : ℂ)⁻¹ * z) := by
  have hr0 : (0 : ℝ) < r := one_pos.trans_le hr
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hcr : crossings (fun i => h ∘ a i) b = crossings a b :=
    Set.ext fun q => and_congr_left fun hq => mem_circleSet_comp_iff hh (hb q hq)
  let φ' := φ.transHomeomorph (Homeomorph.mulLeft₀ (r : ℂ) h0)
  have hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hφ.mem_maximalAtlas)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas).comp
        (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun _ hu => hu
  have hsub : ∀ p z, z - φ' p = r * ((r : ℂ)⁻¹ * z - φ p) := fun p z => by
    rw [mul_sub, mul_inv_cancel_left₀ h0]
    rfl
  have hscale : ∀ p z, z ∈ closedBall (φ' p) 1 → r * ‖(r : ℂ)⁻¹ * z - φ p‖ ≤ 1 := fun p z hz => by
    rw [mem_closedBall_iff_norm, hsub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le] at hz
    exact hz
  have hnear : ∀ p z, z ∈ closedBall (φ' p) 1 → (r : ℂ)⁻¹ * z ∈ closedBall (φ p) 1 :=
    fun p z hz => mem_closedBall_iff_norm.2
      ((le_mul_of_one_le_left (norm_nonneg _) hr).trans (hscale p z hz))
  have him : ∀ p z u, ((z - φ' p) * u).im = 0 ↔ (((r : ℂ)⁻¹ * z - φ p) * u).im = 0 := by
    intro p z u
    rw [hsub, mul_assoc, Complex.im_ofReal_mul, mul_eq_zero, or_iff_right hr0.ne']
  refine ⟨φ', ⟨hφ', ?_, ?_, ?_, ?_, ?_⟩, rfl, fun _ => rfl, fun _ => rfl⟩
  · exact fun p hp => hφ.mem_source p (hcr.subset hp)
  · exact fun p hp z hz => hφ.closedBall_subset p (hcr.subset hp) (hnear p z hz)
  · exact fun p hp q hq hpq => disjoint_left.2 fun z hz hz' => disjoint_left.1
      (hφ.disjoint (hcr.subset hp) (hcr.subset hq) hpq) (hnear p z hz) (hnear q z hz')
  · exact fun p hp z hz =>
      (mem_circleSet_comp_iff hh (hfix p (hcr.subset hp) _ (hscale p z hz))).trans
        ((hφ.fst p (hcr.subset hp) _ (hnear p z hz)).trans (by simpa using (him p z 1).symm))
  · exact fun p hp z hz => (hφ.snd p (hcr.subset hp) _ (hnear p z hz)).trans (him p z _).symm

namespace IsMotionSum

variable {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ}

/-- A small sum of motions near flat crossings is an orientation preserving diffeomorphism that
fixes the circles of the second family. -/
theorem exists_diffeomorph (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ)
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b) {c : Parameters a b}
    (hc : ‖c‖ < 1) :
    ∃ h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, ⇑h = shift φ (fun z => Λ z c) ∧
      IsOrientationPreservingOn h univ ∧ ∀ q ∈ Manifold3.circleSet b, h q = q := by
  have hderiv : ∀ z, ‖fderiv ℝ (fun z => Λ z c) z‖ ≤ 1 / 2 := fun z => by
    have h1 : HasFDerivAt (fun z => Λ z c)
        ((ContinuousLinearMap.apply ℝ ℂ c).comp (fderiv ℝ Λ z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ c).hasFDerivAt.comp z
        (hΛ.contDiff.differentiable (by simp) z).hasFDerivAt
    rw [h1.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    calc ‖fderiv ℝ Λ z v c‖ ≤ ‖fderiv ℝ Λ z v‖ * ‖c‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 / 2 * ‖v‖ * 1 := mul_le_mul (ContinuousLinearMap.le_of_opNorm_le _
          (hΛ.norm_fderiv_le z) v) hc.le (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hsupp : (fun z => Λ z c).support ⊆ Λ.support := fun z hz h0 =>
    hz (by simp only [h0, zero_apply])
  obtain ⟨h, hh, hor⟩ := exists_diffeomorph_shift (h := fun z => Λ z c) hφ.mem_maximalAtlas
    (hΛ.contDiff.clm_apply contDiff_const) ((hΛ.hasCompactSupport hφ ha hb).mono hsupp)
    ((closure_mono hsupp).trans (hΛ.tsupport_subset hφ ha hb)) hderiv
  refine ⟨h, hh, hor, fun q hq => ?_⟩
  rw [hh]
  by_cases hs : q ∈ φ.source
  · rw [shift, if_pos hs, hΛ.apply_eq_zero_of_mem hφ hq hs, zero_apply, add_zero, φ.left_inv hs]
  · exact if_neg hs

/-- A sum of motions of low levels vanishes near the crossings. -/
theorem apply_apply_eq_zero_of_le (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ)
    {c : Parameters a b} {K : ℕ} (hK : ∀ i, c i ≠ 0 → i.2.2 + 2 ≤ K) {p : S}
    (hp : p ∈ crossings a b) {y : ℂ} (hy : 2 ^ K * ‖y - φ p‖ ≤ 1) : Λ y c = 0 := by
  refine hΛ.apply_apply_eq_zero fun i hi => ?_
  by_cases hip : (i.1 : S) = p
  · refine motion_eq_zero_of_norm_le ?_
    have h1 : (2 : ℝ) ^ (i.2.2 + 2) ≤ 2 ^ K := pow_le_pow_right₀ one_le_two (hK i hi)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (y - φ p))
    rw [pow_succ] at h2
    rw [hip]
    linarith
  · refine motion_eq_zero_of_le_norm ?_
    by_contra hlt
    exact disjoint_left.1 (hφ.disjoint i.1.2 hp hip)
      (mem_closedBall_iff_norm.2 (by linarith [not_le.1 hlt])) (mem_closedBall_iff_norm.2
        ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)).trans hy))

/-- **Moved circles.**  A small sum of motions near flat crossings is an orientation preserving
diffeomorphism of the surface that fixes the circles of the second family and keeps the crossings.
If only finitely many motions occur in it, the moved circles are flat in smaller discs, where the
motions are those of higher levels. -/
theorem exists_isFlat (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ)
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b) {c : Parameters a b}
    (hc : ‖c‖ < 1) :
    ∃ h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, ⇑h = shift φ (fun z => Λ z c) ∧
      IsOrientationPreservingOn h univ ∧ (∀ q ∈ Manifold3.circleSet b, h q = q) ∧
      crossings (fun i => h ∘ a i) b = crossings a b ∧
      ({i | c i ≠ 0}.Finite → ∃ φ' : OpenPartialHomeomorph S ℂ, ∃ K : ℕ,
        IsFlat (fun i => h ∘ a i) b φ' ∧ (∀ q, φ' q = 2 ^ K * φ q) ∧
        ∀ q ∈ crossings a b, ∀ (ε : ℤˣ) (j : ℕ) (s : ℝ),
          shift φ' (fun z => s * 2 ^ K * motion (φ' q) ε j z) =
            shift φ (fun z => s * motion (φ q) ε (j + K) z)) := by
  obtain ⟨h, hh, hor, hfix⟩ := hΛ.exists_diffeomorph hφ ha hb hc
  refine ⟨h, hh, hor, hfix, Set.ext fun q => and_congr_left fun hq =>
    mem_circleSet_comp_iff h.injective (hfix q hq), fun hfin => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ i, c i ≠ 0 → i.2.2 + 2 ≤ K :=
    ⟨hfin.toFinset.sup fun i => i.2.2 + 2, fun i hi =>
      Finset.le_sup (f := fun i : crossings a b × ℤˣ × ℕ => i.2.2 + 2) (hfin.mem_toFinset.2 hi)⟩
  have h1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ one_le_two
  obtain ⟨φ', hflat, hsource, hφ', hsymm⟩ := hφ.comp (h := h) h.injective hfix h1
    fun p hp y hy => by
      have hyt := hφ.closedBall_subset p hp (mem_closedBall_iff_norm.2
        ((le_mul_of_one_le_left (norm_nonneg _) h1).trans hy))
      rw [hh, shift, if_pos (φ.map_target hyt), φ.right_inv hyt,
        hΛ.apply_apply_eq_zero_of_le hφ hK hp hy, add_zero]
  have hφ2 : ∀ q, φ' q = 2 ^ K * φ q := fun q => by simpa using hφ' q
  refine ⟨φ', K, hflat, hφ2, fun q _ ε j s => funext fun x => ?_⟩
  by_cases hx : x ∈ φ.source
  · have hmot : motion (φ' q) ε j (φ' x) = motion (φ q) ε (j + K) (φ x) := by
      have : ((ε : ℤ) : ℂ) * 2 ^ (j + 1) * (2 ^ K * φ x - 2 ^ K * φ q) =
          (ε : ℤ) * 2 ^ (j + K + 1) * (φ x - φ q) := by ring
      rw [motion, motion, hφ2, hφ2, this]
    rw [shift, shift, if_pos hx, if_pos (hsource ▸ hx), hmot, hsymm, hφ2]
    congr 1
    push_cast
    field_simp
  · rw [shift, shift, if_neg hx, if_neg (hsource ▸ hx)]

end IsMotionSum

end FloerAnalysis.GenericCurves
