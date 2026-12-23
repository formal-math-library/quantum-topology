/-
Transverse lines with the same ends are joined by changes in small boxes.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.PlaneWindow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Chains of transverse lines

A line is a smooth curve in an open set `Ω` of space on which a linear function `l` is the
parameter, which has given ends and crosses a given surface `X`; the velocities at its ends are
free.  Lines are dense, and a function of lines that does not see small changes is constant if `Ω`
is convex.  A change is small if the two lines and their velocities stay near one point and one
direction as long as they differ; nothing is asked of the position of `X` to the line there, so `X`
may be tangent to this direction.

## Main results

* `exists_crossesAt`: general position.
* `exists_isLine`: near every smooth curve there is a line that avoids given curves.
* `IsLine.exists_mix`: two lines can be joined to one.
* `IsLocal.eq`: a function of lines that does not see small changes is constant.
-/

open Set Function Metric Topology Filter MeasureTheory Module
open FurtherNotions.AnnularCobordism ComparisonTheorems.WehrliEmbedded
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {X Ω : Set (ℂ × ℝ)} {l : ℂ × ℝ →L[ℝ] ℝ}

/-- In a window in which the surface is a plane, a vector that does not cross it is the image of a
vector of the plane. -/
theorem exists_fderiv_eq_of_not_crossesAt {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow Ω e)
    (heX : ∀ q, e q ∈ X ↔ q.2 = 0) {q v : ℂ × ℝ} (h : ¬ CrossesAt X v (e q)) :
    ∃ w : ℂ, fderiv ℝ e q (w, 0) = v := by
  obtain ⟨hro, g, hg, hge, -⟩ := he.exists_inverse
  have hgd : HasFDerivAt g (fderiv ℝ g (e q)) (e q) :=
    ((hg.contDiffAt (hro.mem_nhds (mem_range_self q))).differentiableAt (by simp)).hasFDerivAt
  have hed : HasFDerivAt e (fderiv ℝ e q) q := (he.contDiff.differentiable (by simp) q).hasFDerivAt
  have h0 : (fderiv ℝ g (e q) v).2 = 0 := by
    by_contra h1
    refine h ⟨range e, fun x => (g x).2, hro, mem_range_self q, hg.snd, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      show e x ∈ X ↔ (g (e x)).2 = 0
      rw [heX, hge]
    · rwa [hgd.snd.fderiv]
  obtain ⟨w, hw⟩ := (he.bijective_fderiv q).2 v
  have h1 : HasFDerivAt (g ∘ e) ((fderiv ℝ g (e q)).comp (fderiv ℝ e q)) q := hgd.comp q hed
  rw [show g ∘ e = id from funext hge] at h1
  have h2 : fderiv ℝ g (e q) v = w := by
    rw [← hw]
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id q)) w
  exact ⟨w.1, by rw [← hw, ← h2, show ((fderiv ℝ g (e q) v).1, (0 : ℝ)) = fderiv ℝ g (e q) v from
    Prod.ext rfl h0.symm]⟩

/-- A smooth curve in the plane has measure zero. -/
theorem volume_image_curve {k : ℝ → ℂ} {S : Set ℝ} (hk : ∀ t ∈ S, DifferentiableAt ℝ k t) :
    volume (k '' S) = 0 := by
  have hd : ∀ z ∈ Complex.re ⁻¹' S, HasFDerivWithinAt (fun z : ℂ => k z.re)
      ((fderiv ℝ k z.re).comp Complex.reCLM) (Complex.re ⁻¹' S) z := fun z hz =>
    ((hk _ hz).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).hasFDerivWithinAt
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hd
    fun z _ => ?_)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  · by_contra h
    exact Complex.I_ne_zero ((ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ h).injective
      (show fderiv ℝ k z.re Complex.I.re = fderiv ℝ k z.re (0 : ℂ).re by simp))

/-- A line in the plane has measure zero. -/
theorem volume_eq_zero_of_ne {m : ℂ →L[ℝ] ℝ} {r : ℝ} (h : m ≠ 0 ∨ r ≠ 0) :
    volume {c | m c = r} = 0 := by
  rcases eq_empty_or_nonempty {c | m c = r} with h0 | ⟨c₀, hc₀⟩
  · rw [h0, measure_empty]
  have hm : m ≠ 0 := by
    rintro rfl
    exact h.elim (fun h => h rfl) fun h => h hc₀.symm
  have h1 : {c | m c = r} = AffineSubspace.mk' c₀ (LinearMap.ker (m : ℂ →ₗ[ℝ] ℝ)) := by
    ext c
    simp [AffineSubspace.mem_mk', sub_eq_zero, show m c₀ = r from hc₀]
  rw [h1]
  refine Measure.addHaar_affineSubspace _ _ fun h2 => hm ?_
  have h3 := congrArg AffineSubspace.direction h2
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_top, LinearMap.ker_eq_top] at h3
  exact ContinuousLinearMap.coe_injective h3

/-- The simple zeros of a function are countable. -/
theorem countable_simple_zeros {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) :
    {t | ρ t = 0 ∧ deriv ρ t ≠ 0}.Countable := by
  have : DiscreteTopology {t | ρ t = 0 ∧ deriv ρ t ≠ 0} :=
    discreteTopology_subtype_iff.2 fun t ht => by
      rw [← disjoint_iff, disjoint_principal_right]
      filter_upwards [(hρ t).hasDerivAt.eventually_ne (c := 0) ht.2] with s hs h
      exact hs h.1
  exact countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

/-- **General position.**  A curve `g` on which `l` is the parameter is moved a little in a
direction of the kernel of `l`, at the speed `ρ`, so that it avoids given curves wherever it has
moved and crosses the surface wherever it or its velocity has moved. -/
theorem exists_crossesAt (hΩ : IsOpen Ω) (hX : ∀ p ∈ X, p ∈ Ω → IsSurfaceAt X p) {g : ℝ → ℂ × ℝ}
    (hg : ContDiff ℝ ∞ g) (hlg : ∀ t, l (g t) = t) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {δ : ℝ}
    (hδ : 0 < δ) {ι : Type*} [Countable ι] (k : ι → ℝ → ℂ × ℝ) (hk : ∀ i, Differentiable ℝ (k i)) :
    ∃ v, l v = 0 ∧ ‖v‖ < δ ∧ ∀ t, (ρ t ≠ 0 → ∀ i, g t + ρ t • v ∉ range (k i)) ∧
      (ρ t ≠ 0 ∨ deriv ρ t ≠ 0 → g t + ρ t • v ∈ X → g t + ρ t • v ∈ Ω →
        CrossesAt X (deriv (fun t => g t + ρ t • v) t) (g t + ρ t • v)) := by
  choose! e he he0 heX using fun p (hp : p ∈ X ∩ Ω) =>
    exists_planeWindow (hX p hp.1 hp.2) hp.1 hΩ hp.2
  obtain ⟨T, hTX, hT, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := X ∩ Ω)
    (f := fun p => range (e p)) fun p hp => mem_nhdsWithin_of_mem_nhds
      ((he p hp).exists_inverse.1.mem_nhds ⟨0, he0 p hp⟩)
  have hl : l ≠ 0 := fun h => by simpa [h] using hlg 1
  obtain ⟨L₀, hL₀, hL₀l⟩ := exists_equiv_snd_eq hl
  let L : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
    (LinearEquiv.ofBijective (L₀ : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) hL₀).toContinuousLinearEquiv
  have hLl : ∀ v, (L v).2 = l v := hL₀l
  -- the points of the surface in one window, read as directions
  let A : ℂ × ℝ → ℂ × ℝ := fun x => (ρ (l x))⁻¹ • (x - g (l x))
  let F : ℂ × ℝ → ℂ → ℂ := fun p z => (L (A (e p (z, 0)))).1
  let O : ℂ × ℝ → Set ℂ := fun p => {z | ρ (l (e p (z, 0))) ≠ 0}
  have hA : ∀ {x}, ρ (l x) ≠ 0 → DifferentiableAt ℝ A x := fun {x} hx => by
    have h1 : DifferentiableAt ℝ (fun x => ρ (l x)) x :=
      ((hρ.comp l.contDiff).differentiable (by simp)) x
    exact (h1.inv hx).smul (differentiableAt_id.sub ((hg.comp l.contDiff).differentiable
      (by simp) x))
  have hed : ∀ p ∈ T, ∀ q, DifferentiableAt ℝ (e p) q := fun p hp =>
    (he p (hTX hp)).contDiff.differentiable (by simp)
  have hι : ∀ z : ℂ, DifferentiableAt ℝ (fun z : ℂ => (z, (0 : ℝ))) z := fun z => by fun_prop
  have hF : ∀ p ∈ T, ∀ z ∈ O p, DifferentiableAt ℝ (F p) z := fun p hp z hz => by
    have h1 : DifferentiableAt ℝ (fun z : ℂ => A (e p (z, 0))) z :=
      DifferentiableAt.comp (f := fun z : ℂ => e p (z, 0)) z (hA hz) ((hed p hp _).comp z (hι z))
    exact (L.differentiableAt.comp z h1).fst
  have hnull : volume (⋃ p ∈ T, F p '' {z | z ∈ O p ∧ (fderiv ℝ (F p) z).det = 0}) = 0 :=
    (measure_biUnion_null_iff hT).2 fun p hp => addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      volume (fun z hz => (hF p hp z hz.1).hasFDerivAt.hasFDerivWithinAt) fun z hz => hz.2
  have hnull' : volume (⋃ i, (fun s => (L (A (k i s))).1) '' {s | ρ (l (k i s)) ≠ 0}) = 0 :=
    measure_iUnion_null fun i => volume_image_curve fun s hs =>
      (L.differentiableAt.comp s ((hA hs).comp s (hk i s))).fst
  have hlg' : ∀ t, l (deriv g t) = 1 := fun t => by
    have h1 : HasDerivAt (fun t => l (g t)) (l (deriv g t)) t :=
      l.hasFDerivAt.comp_hasDerivAt t (hg.differentiable (by simp) t).hasDerivAt
    rw [show (fun t => l (g t)) = id from funext hlg] at h1
    exact h1.unique (hasDerivAt_id t)
  have hnull'' : volume (⋃ t ∈ {t | ρ t = 0 ∧ deriv ρ t ≠ 0}, {c : ℂ | g t ∈ X ∧ g t ∈ Ω ∧
      ¬ CrossesAt X (deriv g t + deriv ρ t • L.symm (c, 0)) (g t)}) = 0 := by
    refine (measure_biUnion_null_iff (countable_simple_zeros (hρ.differentiable (by simp)))).2
      fun t ht => ?_
    by_cases hgX : g t ∈ X ∧ g t ∈ Ω
    swap
    · rw [show {c : ℂ | g t ∈ X ∧ g t ∈ Ω ∧ ¬ CrossesAt X (deriv g t + deriv ρ t • L.symm (c, 0))
        (g t)} = ∅ from eq_empty_of_forall_notMem fun c hc => hgX ⟨hc.1, hc.2.1⟩, measure_empty]
    obtain ⟨U, f, hU, hgU, hf, hfX, hf0⟩ := hX _ hgX.1 hgX.2
    set D := fderiv ℝ f (g t)
    refine measure_mono_null (fun c hc => ?_) (volume_eq_zero_of_ne
      (m := D.comp ((L.symm : ℂ × ℝ →L[ℝ] ℂ × ℝ).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)))
      (r := -(deriv ρ t)⁻¹ * D (deriv g t)) ?_)
    · have h1 : D (deriv g t + deriv ρ t • L.symm (c, 0)) = 0 := by
        by_contra h
        exact hc.2.2 ⟨U, f, hU, hgU, hf, hfX, h⟩
      rw [map_add, map_smul, smul_eq_mul] at h1
      show D (L.symm (c, 0)) = -(deriv ρ t)⁻¹ * D (deriv g t)
      have h2 := ht.2
      field_simp
      linarith
    · by_contra! h
      refine hf0 (ContinuousLinearMap.ext fun w => ?_)
      have h0 : (L (w - l w • deriv g t)).2 = 0 := by
        rw [hLl, map_sub, map_smul, hlg', smul_eq_mul, mul_one, sub_self]
      have h1 : w = L.symm ((L (w - l w • deriv g t)).1, 0) + l w • deriv g t := by
        rw [← sub_eq_iff_eq_add, eq_comm, L.symm_apply_eq]
        exact Prod.ext rfl h0.symm
      have h2 : D (L.symm ((L (w - l w • deriv g t)).1, 0)) = 0 := DFunLike.congr_fun h.1 _
      have h3 : D (deriv g t) = 0 := by
        simpa [ht.2] using h.2
      rw [h1, map_add, h2, map_smul, h3, smul_zero, add_zero]
      rfl
  obtain ⟨c, hc, hcN⟩ : ∃ c ∈ {c : ℂ | ‖L.symm (c, 0)‖ < δ},
      c ∉ ((⋃ p ∈ T, F p '' {z | z ∈ O p ∧ (fderiv ℝ (F p) z).det = 0}) ∪
        ⋃ i, (fun s => (L (A (k i s))).1) '' {s | ρ (l (k i s)) ≠ 0}) ∪
        ⋃ t ∈ {t | ρ t = 0 ∧ deriv ρ t ≠ 0}, {c : ℂ | g t ∈ X ∧ g t ∈ Ω ∧
          ¬ CrossesAt X (deriv g t + deriv ρ t • L.symm (c, 0)) (g t)} := by
    by_contra! hsub
    replace hnull := measure_union_null (measure_union_null hnull hnull') hnull''
    have h1 : IsOpen {c : ℂ | ‖L.symm (c, 0)‖ < δ} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : ‖L.symm ((0 : ℂ), (0 : ℝ))‖ < δ := by rwa [Prod.mk_zero_zero, map_zero, norm_zero]
    exact (h1.measure_pos volume ⟨0, h2⟩).ne' (measure_mono_null hsub hnull)
  set v := L.symm (c, 0)
  have hv : l v = 0 := by rw [← hLl, L.apply_symm_apply]
  rw [mem_union, mem_union, not_or, not_or] at hcN
  have hlx : ∀ t, l (g t + ρ t • v) = t := fun t => by
    rw [map_add, map_smul, hv, smul_zero, add_zero, hlg]
  have hAx : ∀ t, ρ t ≠ 0 → A (g t + ρ t • v) = v := fun t ht => by
    show (ρ (l (g t + ρ t • v)))⁻¹ • (g t + ρ t • v - g (l (g t + ρ t • v))) = v
    rw [hlx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
  refine ⟨v, hv, hc, fun t => ⟨fun ht => ?_, fun ht' hxX hxΩ => ?_⟩⟩
  · rintro i ⟨s, hs⟩
    refine hcN.1.2 (mem_iUnion.2 ⟨i, s, ?_, ?_⟩)
    · show ρ (l (k i s)) ≠ 0
      rwa [hs, hlx]
    · show (L (A (k i s))).1 = c
      rw [hs, hAx t ht, L.apply_symm_apply]
  have hh : HasDerivAt (fun t => g t + ρ t • v) (deriv g t + deriv ρ t • v) t :=
    (hg.differentiable (by simp) t).hasDerivAt.add
      ((hρ.differentiable (by simp) t).hasDerivAt.smul_const v)
  rw [hh.deriv]
  by_contra hcr
  by_cases ht : ρ t = 0
  · rw [ht, zero_smul, add_zero] at hxX hxΩ hcr
    exact hcN.2 (mem_iUnion₂.2 ⟨t, ⟨ht, ht'.resolve_left fun h => h ht⟩, hxX, hxΩ, hcr⟩)
  obtain ⟨p, hp, q, hq⟩ := mem_iUnion₂.1 (hcov ⟨hxX, hxΩ⟩)
  have hq0 : q.2 = 0 := (heX p (hTX hp) q).1 (hq ▸ hxX)
  obtain ⟨w, hw⟩ := exists_fderiv_eq_of_not_crossesAt (he p (hTX hp)) (heX p (hTX hp))
    (q := q) (hq ▸ hcr)
  have hqe : q = (q.1, 0) := Prod.ext rfl hq0
  rw [hqe] at hq hw
  set z := q.1
  set x := g t + ρ t • v
  set u := deriv g t + deriv ρ t • v
  have hlu : l u = 1 := by rw [map_add, map_smul, hv, smul_zero, add_zero, hlg']
  -- a curve in the surface in the direction of the given curve
  set γ : ℝ → ℂ × ℝ := fun s => e p (z + s • w, 0)
  have hγ0 : γ 0 = x := by simp only [γ, zero_smul, add_zero, hq]
  have hz : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hγ : HasDerivAt γ u 0 := hw ▸ HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hed p hp (z, 0)).hasFDerivAt (hz.prodMk (hasDerivAt_const _ _)) (by simp)
  have hlγ : HasDerivAt (fun s => l (γ s)) 1 0 := hlu ▸ l.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hlγ0 : l (γ 0) = t := by rw [hγ0, hlx]
  have h1 : HasDerivAt (fun s => ρ (l (γ s))) (deriv ρ t) 0 := by
    have h := HasDerivAt.comp_of_eq (0 : ℝ) (hρ.differentiable (by simp) t).hasDerivAt hlγ
      hlγ0.symm
    rwa [mul_one] at h
  have h2 : HasDerivAt (fun s => g (l (γ s))) (deriv g t) 0 := by
    have h := HasDerivAt.scomp_of_eq (0 : ℝ) (hg.differentiable (by simp) t).hasDerivAt hlγ
      hlγ0.symm
    rwa [one_smul] at h
  have h3 : HasDerivAt (fun s => A (γ s)) 0 0 := by
    refine ((h1.inv (by rwa [hlγ0])).smul (hγ.sub h2)).congr_deriv ?_
    simp only [Pi.inv_apply, Pi.sub_apply]
    rw [hlγ0, hγ0, show x - g t = ρ t • v from add_sub_cancel_left _ _,
      show u - deriv g t = deriv ρ t • v from add_sub_cancel_left _ _, smul_smul, smul_smul,
      ← add_smul]
    convert zero_smul ℝ v using 2
    field_simp
    ring
  have hzO : z ∈ O p := by
    show ρ (l (e p (z, 0))) ≠ 0
    rwa [hq, hlx]
  have h4 : fderiv ℝ (F p) z w = 0 := by
    have h5 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hF p hp z hzO).hasFDerivAt hz (by simp)
    have h6 : HasDerivAt (fun s => (L (A (γ s))).1) (L 0).1 0 :=
      (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).fst
    rw [map_zero] at h6
    exact h5.unique h6
  have hFc : F p z = c := by
    show (L (A (e p (z, 0)))).1 = c
    rw [hq, hAx t ht, L.apply_symm_apply]
  have hdet : (fderiv ℝ (F p) z).det ≠ 0 := fun h0 =>
    hcN.1.1 (mem_iUnion₂.2 ⟨p, hp, z, ⟨hzO, h0⟩, hFc⟩)
  have hw0 : w = 0 := ((fderiv ℝ (F p) z).toContinuousLinearEquivOfDetNeZero hdet).injective
    (h4.trans (map_zero _).symm)
  rw [hw0, Prod.mk_zero_zero, map_zero] at hw
  rw [← hw, map_zero] at hlu
  exact zero_ne_one hlu

/-- A line from `p` to `q`: a smooth curve `γ` on which `l` is the parameter, which runs in `Ω` from
`p` to `q` between the times `a` and `b` and crosses the surface `X` at each common point. -/
structure IsLine (X Ω : Set (ℂ × ℝ)) (l : ℂ × ℝ →L[ℝ] ℝ) (a b : ℝ) (p q : ℂ × ℝ)
    (γ : ℝ → ℂ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ γ
  apply_apply : ∀ t, l (γ t) = t
  apply_left : γ a = p
  apply_right : γ b = q
  mem : ∀ t ∈ Icc a b, γ t ∈ Ω
  crossesAt : ∀ t ∈ Icc a b, γ t ∈ X → CrossesAt X (deriv γ t) (γ t)

variable {a b : ℝ} {p q : ℂ × ℝ} {f f' g : ℝ → ℂ × ℝ}

/-- A function with values in the unit interval has derivative zero where its value is an end of
the interval. -/
theorem deriv_eq_zero_of_mul_eq_zero {χ : ℝ → ℝ} (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (h : χ t * (1 - χ t) = 0) : (χ t = 0 ∨ χ t = 1) ∧ deriv χ t = 0 := by
  rcases mul_eq_zero.1 h with h0 | h1
  · refine ⟨Or.inl h0, IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)⟩
    rw [h0]
    exact (hχ s).1
  · have h2 : χ t = 1 := (sub_eq_zero.1 h1).symm
    refine ⟨Or.inr h2, IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)⟩
    rw [h2]
    exact (hχ s).2

/-- **Mixing two lines.**  A line that follows `f'` where `χ = 1` and `f` where `χ = 0`. -/
theorem IsLine.exists_mix (hΩ : IsOpen Ω) (hX : ∀ p ∈ X, p ∈ Ω → IsSurfaceAt X p)
    (hf : IsLine X Ω l a b p q f) (hf' : IsLine X Ω l a b p q f') {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχa : χ a * (1 - χ a) = 0)
    (hχb : χ b * (1 - χ b) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v, l v = 0 ∧ ‖v‖ < δ ∧
      ((∀ t ∈ Icc a b, f t + χ t • (f' t - f t) + (χ t * (1 - χ t)) • v ∈ Ω) →
        IsLine X Ω l a b p q fun t => f t + χ t • (f' t - f t) + (χ t * (1 - χ t)) • v) := by
  have hg : ContDiff ℝ ∞ fun t => f t + χ t • (f' t - f t) :=
    hf.contDiff.add (hχ.smul (hf'.contDiff.sub hf.contDiff))
  have hlg : ∀ t, l (f t + χ t • (f' t - f t)) = t := fun t => by
    simp [hf.apply_apply, hf'.apply_apply]
  have hρ : ContDiff ℝ ∞ fun t => χ t * (1 - χ t) := hχ.mul (contDiff_const.sub hχ)
  obtain ⟨v, hv, hvδ, h⟩ := exists_crossesAt hΩ hX hg hlg hρ hδ Empty.elim nofun
  refine ⟨v, hv, hvδ, fun hmem => ⟨hg.add (hρ.smul contDiff_const), fun t => ?_, ?_, ?_,
    hmem, fun t ht hX => ?_⟩⟩
  · rw [map_add, hlg, map_smul, hv, smul_zero, add_zero]
  · simp [hχa, hf.apply_left, hf'.apply_left]
  · simp [hχb, hf.apply_right, hf'.apply_right]
  · by_cases h0 : χ t * (1 - χ t) = 0
    · obtain ⟨h01, hd⟩ := deriv_eq_zero_of_mul_eq_zero hχ01 h0
      have hχt : HasDerivAt χ 0 t := hd ▸ (hχ.differentiable (by simp) t).hasDerivAt
      have hft := (hf.contDiff.differentiable (by simp) t).hasDerivAt
      have hft' := (hf'.contDiff.differentiable (by simp) t).hasDerivAt
      have hh : HasDerivAt (fun t => f t + χ t • (f' t - f t) + (χ t * (1 - χ t)) • v)
          (deriv f t + χ t • (deriv f' t - deriv f t)) t := by
        refine ((hft.add (hχt.smul (hft'.sub hft))).add
          ((hχt.mul (hχt.const_sub 1)).smul_const v)).congr_deriv ?_
        simp
      rw [hh.deriv]
      simp only [h0, zero_smul, add_zero] at hX ⊢
      rcases h01 with h1 | h1
      · simp only [h1, zero_smul, add_zero] at hX ⊢
        exact hf.crossesAt t ht hX
      · simp only [h1, one_smul, add_sub_cancel] at hX ⊢
        exact hf'.crossesAt t ht hX
    · exact (h t).2 (Or.inl h0) hX (hmem t ht)

/-- The curve `f` and its velocity are `δ`-near those of `g` between the times `a` and `b`. -/
def IsNear (a b : ℝ) (g : ℝ → ℂ × ℝ) (δ : ℝ) (f : ℝ → ℂ × ℝ) : Prop :=
  ∀ t ∈ Icc a b, ‖f t - g t‖ < δ ∧ ‖deriv f t - deriv g t‖ < δ

theorem IsNear.mono {δ ε : ℝ} (h : IsNear a b g δ f) (hδ : δ ≤ ε) : IsNear a b g ε f :=
  fun t ht => ⟨(h t ht).1.trans_le hδ, (h t ht).2.trans_le hδ⟩

theorem isNear_self {δ : ℝ} (hδ : 0 < δ) : IsNear a b g δ g := fun t _ => by simpa

/-- Curves mixed from curves near `g` are near `g`. -/
theorem exists_isNear_mix (a b : ℝ) (g : ℝ → ℂ × ℝ) {χ ρ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hρ : ContDiff ℝ ∞ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f f' : ℝ → ℂ × ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ f' → IsNear a b g δ f →
      IsNear a b g δ f' → ∀ v : ℂ × ℝ, ‖v‖ < δ →
        IsNear a b g ε fun t => f t + χ t • (f' t - f t) + ρ t • v := by
  have hχc : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hρc : Continuous (deriv ρ) := hρ.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun t => |χ t| + |deriv χ t| + |ρ t| + |deriv ρ t|)
    (((hχ.continuous.abs.add hχc.abs).add hρ.continuous.abs).add hρc.abs).continuousOn
  have hC0 : 0 < 1 + 2 * |C| := by positivity
  refine ⟨ε / (1 + 2 * |C|), by positivity, fun f f' hf hf' hfg hfg' v hv t ht => ?_⟩
  set δ := ε / (1 + 2 * |C|)
  have hδ : δ * (1 + 2 * |C|) = ε := div_mul_cancel₀ _ hC0.ne'
  have hδ0 : 0 < δ := by positivity
  have hb : |χ t| + |deriv χ t| + |ρ t| + |deriv ρ t| ≤ |C| :=
    (le_abs_self _).trans ((hC t ht).trans (le_abs_self C))
  obtain ⟨h1, h2⟩ := hfg t ht
  obtain ⟨h1', h2'⟩ := hfg' t ht
  have hft := (hf.differentiable (by simp) t).hasDerivAt
  have hft' := (hf'.differentiable (by simp) t).hasDerivAt
  have hd : ‖f' t - f t‖ ≤ 2 * δ := by
    rw [← sub_sub_sub_cancel_right _ _ (g t)]
    linarith [norm_sub_le (f' t - g t) (f t - g t)]
  have hd' : ‖deriv f' t - deriv f t‖ ≤ 2 * δ := by
    rw [← sub_sub_sub_cancel_right _ _ (deriv g t)]
    linarith [norm_sub_le (deriv f' t - deriv g t) (deriv f t - deriv g t)]
  have hs : ∀ (x : ℝ) {w : ℂ × ℝ} {r : ℝ}, ‖w‖ ≤ r → ‖x • w‖ ≤ |x| * r := fun x w r hw => by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  constructor
  · rw [show f t + χ t • (f' t - f t) + ρ t • v - g t =
      (f t - g t) + χ t • (f' t - f t) + ρ t • v by abel]
    refine (norm_add₃_le ..).trans_lt ?_
    nlinarith [hs (χ t) hd, hs (ρ t) hv.le, abs_nonneg (χ t), abs_nonneg (deriv χ t),
      abs_nonneg (ρ t), abs_nonneg (deriv ρ t)]
  · have hh : HasDerivAt (fun t => f t + χ t • (f' t - f t) + ρ t • v)
        (deriv f t + (χ t • (deriv f' t - deriv f t) + deriv χ t • (f' t - f t)) + deriv ρ t • v)
        t := (hft.add ((hχ.differentiable (by simp) t).hasDerivAt.smul (hft'.sub hft))).add
      ((hρ.differentiable (by simp) t).hasDerivAt.smul_const v)
    rw [hh.deriv, show deriv f t + (χ t • (deriv f' t - deriv f t) + deriv χ t • (f' t - f t)) +
      deriv ρ t • v - deriv g t = (deriv f t - deriv g t) + (χ t • (deriv f' t - deriv f t) +
        deriv χ t • (f' t - f t)) + deriv ρ t • v by abel]
    refine (norm_add₃_le ..).trans_lt ?_
    nlinarith [hs (χ t) hd', hs (deriv χ t) hd, hs (deriv ρ t) hv.le, abs_nonneg (χ t),
      abs_nonneg (deriv χ t), abs_nonneg (ρ t), abs_nonneg (deriv ρ t),
      norm_add_le (χ t • (deriv f' t - deriv f t)) (deriv χ t • (f' t - f t))]

/-- Curves near a curve that runs in an open set run in this set. -/
theorem exists_isNear_mem (hΩ : IsOpen Ω) (hg : ContDiff ℝ ∞ g) (hgΩ : ∀ t ∈ Icc a b, g t ∈ Ω) :
    ∃ δ > 0, ∀ f, IsNear a b g δ f → ∀ t ∈ Icc a b, f t ∈ Ω := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_Icc.image hg.continuous).exists_thickening_subset_open hΩ
    (image_subset_iff.2 hgΩ)
  refine ⟨δ, hδ, fun f hf t ht => h (mem_thickening_iff.2 ⟨g t, mem_image_of_mem g ht, ?_⟩)⟩
  rw [dist_eq_norm]
  exact (hf t ht).1

/-- **Lines are dense.**  Near every smooth curve on which `l` is the parameter there is a line with
the same ends, and it avoids given curves. -/
theorem exists_isLine (hΩ : IsOpen Ω) (hX : ∀ p ∈ X, p ∈ Ω → IsSurfaceAt X p) (hab : a < b)
    (hg : ContDiff ℝ ∞ g) (hlg : ∀ t, l (g t) = t) (hgΩ : ∀ t ∈ Icc a b, g t ∈ Ω) {δ : ℝ}
    (hδ : 0 < δ) {ι : Type*} [Countable ι] (k : ι → ℝ → ℂ × ℝ) (hk : ∀ i, Differentiable ℝ (k i)) :
    ∃ f, IsLine X Ω l a b (g a) (g b) f ∧ IsNear a b g δ f ∧
      ∀ t ∈ Ioo a b, ∀ i, f t ∉ range (k i) := by
  have hρ : ContDiff ℝ ∞ fun t : ℝ => (t - a) * (b - t) := by fun_prop
  have hρ' : ∀ t, deriv (fun t : ℝ => (t - a) * (b - t)) t = b - t - (t - a) := fun t => by
    have h : HasDerivAt (fun t : ℝ => (t - a) * (b - t)) (1 * (b - t) + (t - a) * -1) t :=
      ((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).const_sub b)
    rw [h.deriv]
    ring
  set ρ : ℝ → ℝ := fun t => (t - a) * (b - t)
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_isNear_mem hΩ hg hgΩ
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_isNear_mix a b g (contDiff_const (c := (0 : ℝ))) hρ
    (lt_min hδ hδ₁)
  obtain ⟨v, hv, hvδ, h⟩ := exists_crossesAt hΩ hX hg hlg hρ hδ₂ k hk
  have hn : IsNear a b g (min δ δ₁) fun t => g t + ρ t • v := by
    simpa using h₂ g g hg hg (isNear_self hδ₂) (isNear_self hδ₂) v hvδ
  have hm := h₁ _ (hn.mono (min_le_right _ _))
  have hρ0 : ∀ t ∈ Ioo a b, ρ t ≠ 0 := fun t ht =>
    (mul_pos (sub_pos.2 ht.1) (sub_pos.2 ht.2)).ne'
  refine ⟨fun t => g t + ρ t • v, ⟨hg.add (hρ.smul contDiff_const), fun t => ?_, ?_, ?_, hm,
    fun t ht hX => (h t).2 ?_ hX (hm t ht)⟩, hn.mono (min_le_left _ _),
      fun t ht => (h t).1 (hρ0 t ht)⟩
  · rw [map_add, hlg, map_smul, hv, smul_zero, add_zero]
  · simp [ρ]
  · simp [ρ]
  · by_contra! h0
    rw [hρ'] at h0
    rcases mul_eq_zero.1 h0.1 with h1 | h1 <;> linarith [h0.2]

/-- The function `s` of curves does not see small changes: near every point and every direction it
is the same for two lines that differ only there. -/
def IsLocal {α : Type*} (X Ω : Set (ℂ × ℝ)) (l : ℂ × ℝ →L[ℝ] ℝ) (a b : ℝ) (p q : ℂ × ℝ)
    (s : (ℝ → ℂ × ℝ) → α) : Prop :=
  ∀ x ∈ Ω, ∀ v, l v = 1 → ∃ N ∈ 𝓝 (x, v), ∀ f f', IsLine X Ω l a b p q f → IsLine X Ω l a b p q f' →
    ∀ c d, a ≤ c → c < d → d ≤ b → (∀ t ∈ Icc a b, t ∉ Ioo c d → f t = f' t) →
      (∀ t ∈ Icc c d, (f t, deriv f t) ∈ N ∧ (f' t, deriv f' t) ∈ N) → s f = s f'

variable {α : Type*} {s : (ℝ → ℂ × ℝ) → α}

/-- Near one curve, small changes are small in one and the same sense. -/
theorem IsLocal.exists_eq (hs : IsLocal X Ω l a b p q s) (hg : ContDiff ℝ ∞ g)
    (hlg : ∀ t, l (g t) = t) (hgΩ : ∀ t ∈ Icc a b, g t ∈ Ω) :
    ∃ δ > 0, ∃ η > 0, ∀ f f', IsLine X Ω l a b p q f → IsLine X Ω l a b p q f' →
      IsNear a b g δ f → IsNear a b g δ f' → ∀ c d, a ≤ c → c < d → d ≤ b → d - c < η →
        (∀ t ∈ Icc a b, t ∉ Ioo c d → f t = f' t) → s f = s f' := by
  have hgc : Continuous fun t => (g t, deriv g t) :=
    hg.continuous.prodMk (hg.continuous_deriv (by simp))
  have hlg' : ∀ t, l (deriv g t) = 1 := fun t => by
    have h1 : HasDerivAt (fun t => l (g t)) (l (deriv g t)) t :=
      l.hasFDerivAt.comp_hasDerivAt t (hg.differentiable (by simp) t).hasDerivAt
    rw [show (fun t => l (g t)) = id from funext hlg] at h1
    exact h1.unique (hasDerivAt_id t)
  choose N hN hNs using fun t : Icc a b => hs (g t) (hgΩ t t.2) (deriv g t) (hlg' t)
  obtain ⟨δ, hδ, hδN⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc.image hgc)
    (c := fun t => interior (N t)) (fun _ => isOpen_interior) (image_subset_iff.2 fun t ht =>
      mem_iUnion.2 ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.2 (hN ⟨t, ht⟩)⟩)
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hgc.continuousOn) (δ / 2) (half_pos hδ)
  refine ⟨δ / 2, half_pos hδ, η, hη, fun f f' hf hf' hfg hfg' c d hac hcd hdb hη'' hff => ?_⟩
  have hc : c ∈ Icc a b := ⟨hac, hcd.le.trans hdb⟩
  obtain ⟨t₀, ht₀⟩ := hδN _ (mem_image_of_mem _ hc)
  have hmem : ∀ k, IsNear a b g (δ / 2) k → ∀ t ∈ Icc c d, (k t, deriv k t) ∈ N t₀ :=
    fun k hk t ht => by
      have htab : t ∈ Icc a b := ⟨hac.trans ht.1, ht.2.trans hdb⟩
      refine interior_subset (ht₀ (mem_ball.2 ?_))
      have h1 : dist (k t, deriv k t) (g t, deriv g t) < δ / 2 := by
        rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
        exact hk t htab
      have h2 := hη' t htab _ hc <| by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
        linarith [ht.2]
      linarith [dist_triangle (k t, deriv k t) (g t, deriv g t) (g c, deriv g c)]
  exact hNs t₀ f f' hf hf' c d hac hcd hdb hff fun t ht => ⟨hmem f hfg t ht, hmem f' hfg' t ht⟩

/-- Near one curve all lines have the same value. -/
theorem IsLocal.exists_eq_of_isNear (hΩ : IsOpen Ω) (hX : ∀ p ∈ X, p ∈ Ω → IsSurfaceAt X p)
    (hab : a < b) (hs : IsLocal X Ω l a b p q s) (hg : ContDiff ℝ ∞ g) (hlg : ∀ t, l (g t) = t)
    (hgΩ : ∀ t ∈ Icc a b, g t ∈ Ω) :
    ∃ δ > 0, ∀ f f', IsLine X Ω l a b p q f → IsLine X Ω l a b p q f' → IsNear a b g δ f →
      IsNear a b g δ f' → s f = s f' := by
  obtain ⟨δ₀, hδ₀, η, hη, h₀⟩ := hs.exists_eq hg hlg hgΩ
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_isNear_mem hΩ hg hgΩ
  set μ := η / 3
  have hμ : 0 < μ := by positivity
  have hμη : 3 * μ = η := by ring
  suffices h : ∀ n : ℕ, ∃ δ > 0, ∀ f f', IsLine X Ω l a b p q f → IsLine X Ω l a b p q f' →
      IsNear a b g δ f → IsNear a b g δ f' →
        (∀ t ∈ Icc a b, a + (n + 1) * μ ≤ t → f t = f' t) → s f = s f' by
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / μ)
    obtain ⟨δ, hδ, h⟩ := h n
    refine ⟨δ, hδ, fun f f' hf hf' hfg hfg' => h f f' hf hf' hfg hfg' fun t ht htn => ?_⟩
    rw [div_lt_iff₀ hμ] at hn
    linarith [ht.2]
  intro n
  induction n with
  | zero =>
    refine ⟨δ₀, hδ₀, fun f f' hf hf' hfg hfg' h => h₀ f f' hf hf' hfg hfg' a (min b (a + μ)) le_rfl
      (lt_min hab (by linarith)) (min_le_left _ _) (by linarith [min_le_right b (a + μ)])
        fun t ht htn => ?_⟩
    rcases ht.1.eq_or_lt with rfl | hta
    · rw [hf.apply_left, hf'.apply_left]
    rcases ht.2.eq_or_lt with rfl | htb
    · rw [hf.apply_right, hf'.apply_right]
    · exact h t ht (by simpa [hta, htb] using htn)
  | succ n ih =>
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih
    by_cases hnb : a + (n + 1) * μ ≤ b
    swap
    · exact ⟨δ₂, hδ₂, fun f f' hf hf' hfg hfg' _ => h₂ f f' hf hf' hfg hfg' fun t ht htn =>
        absurd (htn.trans ht.2) hnb⟩
    have hχ : ContDiff ℝ ∞ fun t => Real.smoothTransition ((t - (a + n * μ)) / μ) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - (a + n * μ)) / μ)
    have hχ0 : ∀ t ≤ a + n * μ, χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le)
    have hχ1 : ∀ t, a + (n + 1) * μ ≤ t → χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
      ((one_le_div hμ).2 (by linarith))
    have hρ : ContDiff ℝ ∞ fun t => χ t * (1 - χ t) := hχ.mul (contDiff_const.sub hχ)
    have hnμ : 0 ≤ n * μ := mul_nonneg n.cast_nonneg hμ.le
    obtain ⟨δ₃, hδ₃, h₃⟩ := exists_isNear_mix a b g hχ hρ (lt_min hδ₀ (lt_min hδ₁ hδ₂))
    refine ⟨min δ₃ (min δ₀ δ₂), lt_min hδ₃ (lt_min hδ₀ hδ₂), fun f f' hf hf' hfg hfg' hff => ?_⟩
    obtain ⟨v, -, hvδ, hv⟩ := hf.exists_mix hΩ hX hf' hχ
      (fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      (by rw [hχ0 a (by linarith), zero_mul]) (by rw [hχ1 b hnb, sub_self, mul_zero]) hδ₃
    have hn := h₃ f f' hf.contDiff hf'.contDiff (hfg.mono (min_le_left _ _))
      (hfg'.mono (min_le_left _ _)) v hvδ
    have hk := hv (h₁ _ (hn.mono ((min_le_right _ _).trans (min_le_left _ _))))
    refine (h₀ f _ hf hk (hfg.mono ((min_le_right _ _).trans (min_le_left _ _)))
      (hn.mono (min_le_left _ _)) (a + n * μ) (min b (a + (n + 2) * μ)) (by linarith)
        (lt_min (by linarith) (by linarith)) (min_le_left _ _)
          (by linarith [min_le_right b (a + (n + 2) * μ)]) fun t ht htn => ?_).trans
            (h₂ _ f' hk hf' (hn.mono ((min_le_right _ _).trans (min_le_right _ _)))
              (hfg'.mono ((min_le_right _ _).trans (min_le_right _ _))) fun t ht htn => ?_)
    · rcases le_or_gt t (a + n * μ) with h | h
      · simp [hχ0 t h]
      have h' : min b (a + (n + 2) * μ) ≤ t := not_lt.1 fun h' => htn ⟨h, h'⟩
      rcases min_le_iff.1 h' with h' | h'
      · rw [le_antisymm ht.2 h']
        exact hf.apply_right.trans hk.apply_right.symm
      · rw [hχ1 t (by linarith), sub_self, mul_zero, zero_smul, add_zero, one_smul, add_sub_cancel]
        exact hff t ht (by push_cast; linarith)
    · simp [hχ1 t htn]

/-- **Chain lemma.**  A function of lines that does not see small changes is constant. -/
theorem IsLocal.eq (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) (hX : ∀ p ∈ X, p ∈ Ω → IsSurfaceAt X p)
    (hab : a < b) (hs : IsLocal X Ω l a b p q s) (hf : IsLine X Ω l a b p q f)
    (hf' : IsLine X Ω l a b p q f') : s f = s f' := by
  let g : unitInterval → ℝ → ℂ × ℝ := fun u t => f t + (u : ℝ) • (f' t - f t)
  have hg : ∀ u, ContDiff ℝ ∞ (g u) := fun u =>
    hf.contDiff.add ((hf'.contDiff.sub hf.contDiff).const_smul _)
  have hlg : ∀ u t, l (g u t) = t := fun u t => by
    simp [g, hf.apply_apply, hf'.apply_apply]
  have hgΩ : ∀ u, ∀ t ∈ Icc a b, g u t ∈ Ω := fun u t ht =>
    hΩc.add_smul_sub_mem (hf.mem t ht) (hf'.mem t ht) u.2
  have hga : ∀ u, g u a = p := fun u => by simp [g, hf.apply_left, hf'.apply_left]
  have hgb : ∀ u, g u b = q := fun u => by simp [g, hf.apply_right, hf'.apply_right]
  choose δ hδ h using fun u => hs.exists_eq_of_isNear hΩ hX hab (hg u) (hlg u) (hgΩ u)
  choose k hk hkn _ using fun u => exists_isLine hΩ hX hab (hg u) (hlg u) (hgΩ u) (hδ u)
    Empty.elim nofun
  simp only [hga, hgb] at hk
  have hft := fun t => (hf.contDiff.differentiable (by simp) t).hasDerivAt
  have hft' := fun t => (hf'.contDiff.differentiable (by simp) t).hasDerivAt
  have hgd : ∀ u t, deriv (g u) t = deriv f t + (u : ℝ) • (deriv f' t - deriv f t) := fun u t => by
    have h : HasDerivAt (g u) (deriv f t + (u : ℝ) • (deriv f' t - deriv f t)) t :=
      (hft t).add (((hft' t).sub (hft t)).const_smul (u : ℝ))
    exact h.deriv
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun t => (f' t - f t, deriv f' t - deriv f t))
    ((hf'.contDiff.continuous.sub hf.contDiff.continuous).prodMk
      ((hf'.contDiff.continuous_deriv (by simp)).sub
        (hf.contDiff.continuous_deriv (by simp)))).continuousOn
  have hloc : IsLocallyConstant fun u => s (k u) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_
    have hev : ∀ᶠ w : unitInterval in 𝓝 u, |(w : ℝ) - u| * C < δ u / 2 := by
      refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
      simpa using hδ u
    filter_upwards [hev] with w hw
    have hwu : ∀ (t : ℝ) {x y : ℂ × ℝ}, ‖y‖ ≤ C →
        ‖(x + (w : ℝ) • y) - (x + (u : ℝ) • y)‖ < δ u / 2 := fun t x y hy => by
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans_lt hw
    obtain ⟨m, hm, hmn, -⟩ := exists_isLine hΩ hX hab (hg w) (hlg w) (hgΩ w)
      (lt_min (hδ w) (half_pos (hδ u))) Empty.elim nofun
    rw [hga, hgb] at hm
    have hmu : IsNear a b (g u) (δ u) m := fun t ht => by
      obtain ⟨h1, h2⟩ := hmn t ht
      have hCt := hC t ht
      rw [Prod.norm_def, max_le_iff] at hCt
      have h3 := hwu t (x := f t) hCt.1
      have h4 := hwu t (x := deriv f t) hCt.2
      rw [← hgd, ← hgd] at h4
      constructor
      · linarith [norm_sub_le_norm_sub_add_norm_sub (m t) (g w t) (g u t), min_le_right (δ w)
          (δ u / 2)]
      · linarith [norm_sub_le_norm_sub_add_norm_sub (deriv m t) (deriv (g w) t) (deriv (g u) t),
          min_le_right (δ w) (δ u / 2)]
    rw [← h w m (k w) hm (hk w) (hmn.mono (min_le_left _ _)) (hkn w),
      h u m (k u) hm (hk u) hmu (hkn u)]
  have h0 : g 0 = f := funext fun t => by simp [g]
  have h1 : g 1 = f' := funext fun t => by simp [g]
  rw [h 0 f (k 0) hf (hk 0) (h0 ▸ isNear_self (hδ 0)) (hkn 0),
    h 1 f' (k 1) hf' (hk 1) (h1 ▸ isNear_self (hδ 1)) (hkn 1)]
  exact hloc.apply_eq_of_preconnectedSpace 0 1

end RefinedNotions.EmbeddedLocal
