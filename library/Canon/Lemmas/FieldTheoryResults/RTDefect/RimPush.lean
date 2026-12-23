/-
Pushing a surface along the lines of its rims.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.DefectTQFT.Manifold.HalfLineRate
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Manifold.Orientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing along rims

Rims of a manifold with boundary are finitely many disjoint collars covering the boundary.  Along
their lines the manifold is pushed inwards at every speed, and it is embedded into its interior
by a push of a small depth which is the translation near the rims and rests away from them.

## Main definitions

* `FieldTheoryResults.RTDefect.rimProfile c`: `1` up to `c / 2`, `0` from `c` on.
* `FieldTheoryResults.RTDefect.rimMap r f`: the map `f` of the depths, along the lines of the rims.
* `FieldTheoryResults.RTDefect.rimPush c r t x`: the push by the amount `t`.
* `FieldTheoryResults.RTDefect.rimShift c ε r s x`: the push by `ε` after the push by `s`.

## Main results

* `FieldTheoryResults.RTDefect.exists_rimShift_spec`: for small `ε` the shift is an embedding into the
  interior which preserves orientation.
-/

open Set Function Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The profile of the push at the depth `t`. -/
def rimProfile (c t : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * t / c - 1)

/-- The profile is smooth. -/
theorem contDiff_rimProfile (c : ℝ) : ContDiff ℝ ∞ (rimProfile c) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const c).sub contDiff_const))

/-- The profile is nowhere negative. -/
theorem rimProfile_nonneg (c t : ℝ) : 0 ≤ rimProfile c t :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

/-- The profile is at most one. -/
theorem rimProfile_le_one (c t : ℝ) : rimProfile c t ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

/-- The profile is one up to half the depth. -/
theorem rimProfile_eq_one {c t : ℝ} (hc : 0 < c) (ht : t ≤ c / 2) : rimProfile c t = 1 := by
  rw [rimProfile, Real.smoothTransition.zero_of_nonpos, sub_zero]
  rw [sub_nonpos, div_le_one hc]
  linarith

/-- The profile vanishes from the depth on. -/
theorem rimProfile_eq_zero {c t : ℝ} (hc : 0 < c) (ht : c ≤ t) : rimProfile c t = 0 := by
  rw [rimProfile, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_sub_iff_add_le, le_div_iff₀ hc]
  linarith

/-- A small multiple of the profile has derivative above `-1`. -/
theorem exists_deriv_rimShift_pos {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ > (0 : ℝ), ε₀ ≤ c / 4 ∧
      ∀ ε ∈ Ioc 0 ε₀, ∀ t, 0 < deriv (fun t => t + ε * rimProfile c t) t := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := c / 2) (b := c)).bddAbove_image
    ((contDiff_rimProfile c).continuous_deriv (by simp)).abs.continuousOn
  have hbound : ∀ t, |deriv (rimProfile c) t| ≤ max K 0 := fun t => by
    by_cases ht : t ∈ Icc (c / 2) c
    · exact (hK (mem_image_of_mem _ ht)).trans (le_max_left _ _)
    · rcases not_and_or.1 ht with h | h
      · rw [(show rimProfile c =ᶠ[𝓝 t] fun _ => 1 from (eventually_le_nhds (not_le.1 h)).mono
          fun u hu => rimProfile_eq_one hc hu).deriv_eq]
        simp
      · rw [(show rimProfile c =ᶠ[𝓝 t] fun _ => 0 from (eventually_ge_nhds (not_le.1 h)).mono
          fun u hu => rimProfile_eq_zero hc hu).deriv_eq]
        simp
  have hK1 : 0 < max K 0 + 1 := by positivity
  refine ⟨min (c / 4) (1 / (2 * (max K 0 + 1))), lt_min (by positivity) (by positivity),
    min_le_left _ _, fun ε hε t => ?_⟩
  have hd : HasDerivAt (fun t => t + ε * rimProfile c t) (1 + ε * deriv (rimProfile c) t) t :=
    (hasDerivAt_id t).add
      (((contDiff_rimProfile c).differentiable (by simp) t).hasDerivAt.const_mul ε)
  rw [hd.deriv]
  have h1 : ε * (max K 0 + 1) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (hε.2.trans (min_le_right _ _)) hK1.le).trans (le_of_eq ?_)
    field_simp
  have h2 := mul_le_mul_of_nonneg_left ((abs_le.1 (hbound t)).1) hε.1.le
  nlinarith [hε.1]

section RimMap

variable {X : Type} {ι : Type} {N : Type} (r : ι → EuclideanHalfSpace 1 × N → X)

open Classical in
/-- The map `f` of the depths along the lines of the rims, the identity elsewhere. -/
def rimMap (f : ℝ → ℝ) (x : X) : X :=
  if h : ∃ p : ι × (EuclideanHalfSpace 1 × N), r p.1 p.2 = x then
    r h.choose.1 (halfLineMk (f (halfLineCoord h.choose.2.1)), h.choose.2.2)
  else x

variable {r}

/-- On a rim the map of the depths acts on the depth. -/
theorem rimMap_apply (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × N) => r p.1 p.2)
    (f : ℝ → ℝ) (a : ι) (q : EuclideanHalfSpace 1 × N) :
    rimMap r f (r a q) = r a (halfLineMk (f (halfLineCoord q.1)), q.2) := by
  have h : ∃ p : ι × (EuclideanHalfSpace 1 × N), r p.1 p.2 = r a q := ⟨(a, q), rfl⟩
  rw [rimMap, dif_pos h]
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj (a₁ := h.choose) (a₂ := (a, q)) h.choose_spec)
  rw [h1, h2]

/-- Off the rims up to the depth where it rests the map is the identity. -/
theorem rimMap_of_notMem (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × N) => r p.1 p.2)
    {f : ℝ → ℝ} {c : ℝ} (hf : ∀ u, c ≤ u → f u = u) {x : X}
    (hx : x ∉ ⋃ a, r a '' {q | halfLineCoord q.1 ≤ c}) : rimMap r f x = x := by
  by_cases h : ∃ p : ι × (EuclideanHalfSpace 1 × N), r p.1 p.2 = x
  · obtain ⟨⟨a, q⟩, rfl⟩ := h
    rw [rimMap_apply hinj, hf _ (not_le.1 fun hle => hx
      (mem_iUnion.2 ⟨a, mem_image_of_mem _ hle⟩)).le, halfLineMk_coord]
  · rw [rimMap, dif_neg h]

end RimMap

variable {X : Type} {ι : Type} {N : Type} (c ε : ℝ) (r : ι → EuclideanHalfSpace 1 × N → X)

/-- The push by the amount `t`. -/
def rimPush (t : EuclideanHalfSpace 1) (x : X) : X :=
  rimMap r (fun u => u + halfLineCoord t * rimProfile c u) x

/-- The push by `ε` after the push by `s`, also for small negative `s`. -/
def rimShift (s : ℝ) (x : X) : X :=
  rimMap r (fun u => u + s * rimProfile c u + ε * rimProfile c (u + s * rimProfile c u)) x

variable {c ε r}

/-- The shift at `s ≥ 0` is the push by `s` followed by the shift at `0`. -/
theorem rimShift_rimPush (hc : 0 < c)
    (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × N) => r p.1 p.2)
    (t : EuclideanHalfSpace 1) (x : X) :
    rimShift c ε r 0 (rimPush c r t x) = rimShift c ε r (halfLineCoord t) x := by
  by_cases h : ∃ p : ι × (EuclideanHalfSpace 1 × N), r p.1 p.2 = x
  · obtain ⟨⟨a, q⟩, rfl⟩ := h
    simp only [rimShift, rimPush, rimMap_apply hinj]
    rw [halfLineCoord_mk_of_nonneg (add_nonneg (halfLineCoord_nonneg _)
      (mul_nonneg (halfLineCoord_nonneg _) (rimProfile_nonneg _ _)))]
    simp
  · have hx : x ∉ ⋃ a, r a '' {q | halfLineCoord q.1 ≤ c} := fun hm => h (by
      obtain ⟨a, q, -, rfl⟩ := mem_iUnion.1 hm
      exact ⟨(a, q), rfl⟩)
    have h0 : ∀ {s : ℝ} u, c ≤ u → u + s * rimProfile c u = u := fun u hu => by
      rw [rimProfile_eq_zero hc hu, mul_zero, add_zero]
    rw [rimPush, rimMap_of_notMem hinj (fun u hu => h0 u hu) hx, rimShift, rimShift,
      rimMap_of_notMem hinj (c := c) ?_ hx, rimMap_of_notMem hinj (c := c) ?_ hx]
    all_goals
      intro u hu
      rw [h0 u hu, h0 u hu]

/-- On the boundary the push is the straight line of the rim. -/
theorem rimPush_zero_line (hc : 0 < c)
    (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × N) => r p.1 p.2)
    (t : EuclideanHalfSpace 1) (a : ι) (z : N) :
    rimPush c r t (r a (halfLineMk 0, z)) = r a (t, z) := by
  rw [rimPush, rimMap_apply hinj, halfLineCoord_mk_of_nonneg le_rfl,
    rimProfile_eq_one hc (by linarith), mul_one, zero_add, halfLineMk_coord]

/-- For `s ≤ 0` the shift of a boundary point lies at the depth `ε + s`. -/
theorem rimShift_zero_line (hc : 0 < c)
    (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × N) => r p.1 p.2)
    {s : ℝ} (hs : s ≤ c / 2) (a : ι) (z : N) :
    rimShift c ε r s (r a (halfLineMk 0, z)) = r a (halfLineMk (s + ε), z) := by
  rw [rimShift, rimMap_apply hinj]
  simp only [halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ)),
    rimProfile_eq_one hc (show (0 : ℝ) ≤ c / 2 by linarith), zero_add, mul_one,
    rimProfile_eq_one hc hs]

section Smooth

variable [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  (hr : ∀ a, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (r a))
  (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × N) => r p.1 p.2)

include hr hinj in
/-- A family of maps of the depths which rests from `c` on gives a smooth family along the
rims. -/
theorem contMDiffAt_rimMap [T2Space X] [CompactSpace N] [Finite ι] {E H P : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace P] [ChartedSpace H P] {f : P → ℝ → ℝ} {U : Set P} (hU : IsOpen U)
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : P × ℝ => f q.1 q.2) (U ×ˢ univ))
    (hnn : ∀ s ∈ U, ∀ u, 0 ≤ u → 0 ≤ f s u) (hout : ∀ s ∈ U, ∀ u, c ≤ u → f s u = u)
    {w : P × X} (hw : w.1 ∈ U) :
    ContMDiffAt (I.prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : P × X => rimMap r (f w.1) w.2) w := by
  by_cases hx : ∃ p : ι × (EuclideanHalfSpace 1 × N), r p.1 p.2 = w.2
  · obtain ⟨⟨a, q⟩, hq⟩ := hx
    have hl := hr a q
    have hg : ContMDiffAt (I.prod ((𝓡∂ 1).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡 1)) ∞
        (fun p : P × (EuclideanHalfSpace 1 × N) =>
          (halfLineMk (f p.1 (halfLineCoord p.2.1)), p.2.2)) (w.1, q) := by
      refine ContMDiffAt.prodMk ?_ (contMDiff_snd.comp contMDiff_snd).contMDiffAt
      have hO : IsOpen (U ×ˢ (univ : Set (EuclideanHalfSpace 1 × N))) := hU.prod isOpen_univ
      refine ContMDiffOn.contMDiffAt ?_ (hO.mem_nhds ⟨hw, mem_univ _⟩)
      rw [contMDiffOn_iff_halfLineCoord_comp]
      refine (hf.comp (contMDiff_fst.prodMk (contMDiff_halfLineCoord.comp
        (contMDiff_fst.comp contMDiff_snd))).contMDiffOn fun p hp => ⟨hp.1, mem_univ _⟩).congr
        fun p hp => ?_
      exact halfLineCoord_mk_of_nonneg (hnn _ hp.1 _ (halfLineCoord_nonneg _))
    have h1 : ContMDiffAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ hl.localInverse w.2 :=
      hq ▸ hl.localInverse_contMDiffAt
    have h2 : hl.localInverse w.2 = q := by
      rw [← hq]
      exact hl.localInverse_eventuallyEq_left.self_of_nhds
    have h3 : ContMDiffAt (I.prod ((𝓡∂ 1).prod (𝓡 1))) (𝓡∂ 2) ∞
        (fun p : P × (EuclideanHalfSpace 1 × N) =>
          r a (halfLineMk (f p.1 (halfLineCoord p.2.1)), p.2.2)) (w.1, q) :=
      ((hr a).contMDiff.contMDiffAt).comp _ hg
    refine (h3.comp_of_eq (contMDiffAt_fst.prodMk (h1.comp w contMDiffAt_snd))
      (Prod.ext rfl h2)).congr_of_eventuallyEq ?_
    filter_upwards [(hl.localInverse.open_source.preimage continuous_snd).mem_nhds
      (show w.2 ∈ hl.localInverse.source from hq ▸ hl.localInverse_mem_source)] with z hz
    show rimMap r (f z.1) z.2 = _
    conv_lhs => rw [← hl.localInverse_right_inv hz]
    exact rimMap_apply hinj _ _ _
  · have hcl : IsClosed (⋃ a, r a '' {q | halfLineCoord q.1 ≤ c}) :=
      isClosed_iUnion_of_finite fun a =>
        isClosed_image_halfLineCoord_le (hr a).contMDiff.continuous c
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [((hU.preimage continuous_fst).inter
      (hcl.isOpen_compl.preimage continuous_snd)).mem_nhds ⟨hw, fun hm => hx (by
        obtain ⟨a, q, -, hq⟩ := mem_iUnion.1 hm
        exact ⟨(a, q), hq⟩)⟩] with z hz
    exact rimMap_of_notMem hinj (hout _ hz.1) hz.2

include hr hinj in
/-- The push is smooth. -/
theorem contMDiff_rimPush [T2Space X] [CompactSpace N] [Finite ι] (hc : 0 < c) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun w : EuclideanHalfSpace 1 × X => rimPush c r w.1 w.2) := fun w => by
  refine contMDiffAt_rimMap hr hinj (U := univ)
    (f := fun t u => u + halfLineCoord t * rimProfile c u) isOpen_univ ?_
    (fun s _ u hu => add_nonneg hu (mul_nonneg (halfLineCoord_nonneg _) (rimProfile_nonneg _ _)))
    (fun s _ u hu => by rw [rimProfile_eq_zero hc hu, mul_zero, add_zero]) (mem_univ _)
  exact (contMDiff_snd.add ((contMDiff_halfLineCoord.comp contMDiff_fst).smul
    ((contDiff_rimProfile c).contMDiff.comp contMDiff_snd))).contMDiffOn

include hr hinj in
/-- The shift is smooth for `s > -ε / 2`. -/
theorem contMDiffAt_rimShift [T2Space X] [CompactSpace N] [Finite ι] (hc : 0 < c) (hε : 0 < ε)
    {w : ℝ × X} (hw : -(ε / 2) < w.1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun w : ℝ × X => rimShift c ε r w.1 w.2) w := by
  refine contMDiffAt_rimMap (c := c) hr hinj (U := Ioi (-(ε / 2)))
    (f := fun s u => u + s * rimProfile c u + ε * rimProfile c (u + s * rimProfile c u))
    isOpen_Ioi ?_ (fun s hs u hu => ?_) (fun s _ u hu => ?_) hw
  · have h : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        q.2 + q.1 * rimProfile c q.2 + ε * rimProfile c (q.2 + q.1 * rimProfile c q.2) :=
      (contDiff_snd.add (contDiff_fst.mul ((contDiff_rimProfile c).comp contDiff_snd))).add
        (contDiff_const.mul ((contDiff_rimProfile c).comp
          (contDiff_snd.add (contDiff_fst.mul ((contDiff_rimProfile c).comp contDiff_snd)))))
    exact (h.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn
  · have hs' : -(ε / 2) < s := hs
    have h1 := rimProfile_nonneg c u
    have h2 := rimProfile_le_one c u
    by_cases hv : u + s * rimProfile c u ≤ 0
    · rw [rimProfile_eq_one (t := u + s * rimProfile c u) hc (by linarith)]
      nlinarith
    · exact add_nonneg (not_le.1 hv).le (mul_nonneg hε.le (rimProfile_nonneg _ _))
  · simp [rimProfile_eq_zero hc hu]

/-- The rate along the push of a regular equation of the boundary is positive. -/
theorem halfLineRate_rimPush_pos [T2Space X] [CompactSpace N] [Finite ι]
    [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡 1) ∞ N] (hc : 0 < c)
    (hr : ∀ a, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (r a))
    (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × N) => r p.1 p.2)
    {h : X → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ x, 0 ≤ h x)
    (hzero : ∀ x, h x = 0 ↔ x ∈ (𝓡∂ 2).boundary X)
    (hreg : ∀ x ∈ (𝓡∂ 2).boundary X, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x ≠ 0) (a : ι) (z : N) :
    0 < halfLineRate (I := 𝓡∂ 2) (h ∘ fun w : EuclideanHalfSpace 1 × X => rimPush c r w.1 w.2)
      (halfLineMk 0, r a (halfLineMk 0, z)) := by
  have hg : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (h ∘ r a) := hh.comp (hr a).contMDiff
  have hbd : ∀ z', r a (halfLineMk 0, z') ∈ (𝓡∂ 2).boundary X := fun z' => by
    by_contra hn
    exact ((((𝓡∂ 1).prod (𝓡 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((hr a _).isInteriorPoint_iff (by simp)).2
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hn)))
      (isBoundaryPoint_halfLine_prod (p := (halfLineMk 0, z'))
        (halfLineCoord_mk_of_nonneg le_rfl))
  have hbot : ∀ z', (h ∘ r a) (halfLineMk 0, z') = 0 := fun z' => (hzero _).2 (hbd z')
  set ρ : ℝ := halfLineRate (I := 𝓡 1) (h ∘ r a) (halfLineMk 0, z)
  have h2 := hasDerivWithinAt_halfLine hg (le_refl (0 : ℝ)) z
  have heq : halfLineRate (I := 𝓡∂ 2)
      (h ∘ fun w : EuclideanHalfSpace 1 × X => rimPush c r w.1 w.2)
      (halfLineMk 0, r a (halfLineMk 0, z)) = ρ :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      (hasDerivWithinAt_halfLine (hh.comp (contMDiff_rimPush hr hinj hc)) le_rfl _)
      (h2.congr (fun t _ => congrArg h (rimPush_zero_line hc hinj _ a z))
        (congrArg h (rimPush_zero_line hc hinj _ a z)))
  rw [heq]
  have hρ : 0 ≤ ρ := by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (h2.mono Ioi_subset_Ici_self)) (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
    rw [slope_def_field, sub_zero, hbot, sub_zero]
    exact div_nonneg (hnn _) ht.le
  refine hρ.lt_of_ne fun h0 => hreg _ (hbd z) ?_
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) (h ∘ r a) (halfLineMk 0, z)
  have hu : L (EuclideanSpace.single 0 1, 0) = 0 := h0.symm
  have hw : ∀ w : EuclideanSpace ℝ (Fin 1), L (0, w) = 0 := fun w => by
    refine (mfderiv_prod_eq_add_apply (p := (halfLineMk 0, z))
      (v := ((0, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (hg.mdifferentiableAt (by simp))).trans ?_
    rw [show (fun z => (h ∘ r a) (halfLineMk 0, z)) = fun _ => (0 : ℝ) from funext hbot,
      mfderiv_const]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨⟨x, w⟩, rfl⟩ :=
    ((hr a (halfLineMk 0, z)).mfderivToContinuousLinearEquiv (by simp)).surjective v
  refine (congrArg (fun T => T (x, w)) (mfderiv_comp (halfLineMk 0, z)
    (hh.mdifferentiableAt (by simp)) ((hr a).contMDiff.mdifferentiableAt (by simp)))).symm.trans ?_
  show L (x, w) = 0
  rw [show (x, w) = x 0 • ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
      (0 : EuclideanSpace ℝ (Fin 1))) + (0, w) from Prod.ext (by
        ext j
        rw [Subsingleton.elim j 0]
        simp) (by simp), map_add, map_smul, hu, hw, smul_zero, add_zero]

/-- **The shift of a small depth embeds into the interior.**  It is injective, with bijective
differentials, preserves orientation, and moves only points of depth less than `c`. -/
theorem exists_rimShift_spec [T2Space X] [CompactSpace N] [ConnectedSpace N] [Finite ι]
    [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡 1) ∞ N] (hc : 0 < c)
    (hr : ∀ a, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (r a))
    (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × N) => r p.1 p.2)
    (hcover : (𝓡∂ 2).boundary X ⊆ ⋃ a, r a '' {q | halfLineCoord q.1 = 0}) :
    ∃ ε₀ > (0 : ℝ), ε₀ ≤ c / 4 ∧ ∀ ε ∈ Ioc 0 ε₀,
      (∀ t, 0 < deriv (fun t => t + ε * rimProfile c t) t) ∧
      Injective (rimShift c ε r 0) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (rimShift c ε r 0) x)) ∧
      (∀ x, (𝓡∂ 2).IsInteriorPoint (rimShift c ε r 0 x)) ∧
      (∀ (o : Manifold.Orientation (𝓡∂ 2) X) x, o.PreservesAt o (rimShift c ε r 0) x) ∧
      (∀ a q, rimShift c ε r 0 (r a q) = r a
        (halfLineMk (halfLineCoord q.1 + ε * rimProfile c (halfLineCoord q.1)), q.2)) ∧
      ∀ x, x ∉ (⋃ a, r a '' {q | halfLineCoord q.1 ≤ c}) →
        rimShift c ε r 0 =ᶠ[𝓝 x] id := by
  obtain ⟨ε₀, hε₀, hle, hder⟩ := exists_deriv_rimShift_pos hc
  refine ⟨ε₀, hε₀, hle, fun ε hε => ?_⟩
  set F : ℝ → ℝ := fun t => t + ε * rimProfile c t
  set K : X → X := rimShift c ε r 0
  have hd : ∀ t, 0 < deriv F t := hder ε hε
  have hmono : StrictMono F := strictMono_of_deriv_pos hd
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_id.add (contDiff_const.mul (contDiff_rimProfile c))
  have hFpos : ∀ u, 0 ≤ u → 0 < F u := fun u hu => lt_of_lt_of_le (by
    show 0 < 0 + ε * rimProfile c 0
    rw [rimProfile_eq_one hc (by linarith), mul_one, zero_add]
    exact hε.1) (hmono.monotone hu)
  have hK : ∀ a q, K (r a q) = r a (halfLineMk (F (halfLineCoord q.1)), q.2) := fun a q => by
    simp [K, F, rimShift, rimMap_apply hinj]
  set Z : Set X := ⋃ a, r a '' {q | halfLineCoord q.1 ≤ c}
  have hout : ∀ x ∉ Z, K x = x := fun x hx => rimMap_of_notMem hinj
    (fun u hu => by simp [rimProfile_eq_zero hc hu]) hx
  have hcl : IsClosed Z := isClosed_iUnion_of_finite fun a =>
    isClosed_image_halfLineCoord_le (hr a).contMDiff.continuous c
  have hnear : ∀ x ∉ Z, K =ᶠ[𝓝 x] id := fun x hx =>
    (hcl.isOpen_compl.mem_nhds hx : Zᶜ ∈ 𝓝 x) |> fun h => eventually_of_mem h hout
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ K := fun x =>
    (contMDiffAt_rimShift hr hinj (ε := ε) hc hε.1 (w := (0, x))
      (show -(ε / 2) < 0 by linarith [hε.1])).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
  have hrange : ∀ x, x ∉ (⋃ a, range (r a)) → x ∉ Z := fun x hx hz => hx (by
    obtain ⟨a, q, -, rfl⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨a, mem_range_self q⟩)
  have hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) K x) := fun x => by
    by_cases hx : x ∈ ⋃ a, range (r a)
    · obtain ⟨a, q, rfl⟩ := mem_iUnion.1 hx
      set g : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
        Prod.map (fun u => halfLineMk (F (halfLineCoord u))) id
      have hg1 := (hasMFDerivAt_halfLineMk (hFpos _ (halfLineCoord_nonneg q.1))).comp q.1
        ((hasMFDerivAt_iff_hasFDerivAt.2
          ((hFs.differentiable (by simp) _).hasDerivAt.hasFDerivAt)).comp q.1
          (hasMFDerivAt_halfLineCoord q.1))
      have hg := hg1.prodMap (hasMFDerivAt_id (I := 𝓡 1) q.2)
      let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
        mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) g q
      have hLeq : ∀ v, L v =
          (EuclideanSpace.single (0 : Fin 1) (deriv F (halfLineCoord q.1) * v.1 0), v.2) :=
        fun v => by
          refine (congrArg (fun T => T v) hg.mfderiv).trans ?_
          refine Prod.ext
            ((congrArg (fun T => T v.1) hg1.mfderiv).trans ?_)
            (congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => T v.2)
              (mfderiv_id (I := 𝓡 1) (x := q.2)))
          refine (equivOfUnique_symm_eq_single _).trans (congrArg _ ?_)
          show v.1 0 • deriv F (halfLineCoord q.1) = _
          rw [smul_eq_mul, mul_comm]
      have hLinj : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
        have hv' := (hLeq v).symm.trans hv
        have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) (congrArg Prod.fst hv')
        have h2 : deriv F (halfLineCoord q.1) * v.1 0 = 0 := by simpa using h1
        refine Prod.ext ?_ (congrArg Prod.snd hv' :)
        ext i
        rw [Subsingleton.elim i 0]
        exact (mul_eq_zero.1 h2).resolve_left (hd _).ne'
      have hLbij : Bijective L :=
        ⟨hLinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hLinj⟩
      have hcomp := (mfderiv_comp q (hsm.mdifferentiableAt (by simp))
        ((hr a).contMDiff.mdifferentiableAt (by simp))).symm.trans
        ((show K ∘ r a = r a ∘ g from funext (hK a)) ▸ mfderiv_comp q
          ((hr a).contMDiff.mdifferentiableAt (by simp)) hg.mdifferentiableAt)
      have hA := ((hr a q).mfderivToContinuousLinearEquiv (by simp)).bijective
      have hB := ((hr a (g q)).mfderivToContinuousLinearEquiv (by simp)).bijective
      refine (Bijective.of_comp_iff _ hA).1 ?_
      have := hB.comp hLbij
      exact (congrArg Bijective (congrArg DFunLike.coe hcomp)).mpr this
    · rw [(hnear x (hrange x hx)).mfderiv_eq, mfderiv_id]
      exact bijective_id
  have hint : ∀ x, (𝓡∂ 2).IsInteriorPoint (K x) := fun x => by
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    obtain ⟨a, q, hq, he⟩ := mem_iUnion.1 (hcover hb)
    by_cases hx : x ∈ ⋃ a, range (r a)
    · obtain ⟨b, p, rfl⟩ := mem_iUnion.1 hx
      rw [hK] at he
      have hh := congrArg (fun w => halfLineCoord w.1)
        (Prod.ext_iff.1 (hinj (a₁ := (a, q)) (a₂ := (b, _)) he)).2
      simp only at hh
      rw [halfLineCoord_mk_of_nonneg (hFpos _ (halfLineCoord_nonneg _)).le] at hh
      exact (hFpos _ (halfLineCoord_nonneg p.1)).ne' (hh.symm.trans hq)
    · rw [hout x (hrange x hx)] at he
      exact hx (mem_iUnion.2 ⟨a, q, he⟩)
  have hKinj : Injective K := fun x y e => by
    by_cases hx : x ∈ ⋃ a, range (r a) <;> by_cases hy : y ∈ ⋃ a, range (r a)
    · obtain ⟨a, q, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨b, p, rfl⟩ := mem_iUnion.1 hy
      rw [hK, hK] at e
      obtain ⟨hab, hqp⟩ := Prod.ext_iff.1 (hinj (a₁ := (a, _)) (a₂ := (b, _)) e)
      obtain rfl : a = b := hab
      have h1 := congrArg (fun w => halfLineCoord w.1) hqp
      simp only [halfLineCoord_mk_of_nonneg (hFpos _ (halfLineCoord_nonneg _)).le] at h1
      exact congrArg (r a)
        (Prod.ext (halfLine_ext (hmono.injective h1)) (congrArg Prod.snd hqp :))
    · obtain ⟨a, q, rfl⟩ := mem_iUnion.1 hx
      rw [hK, hout y (hrange y hy)] at e
      exact absurd (mem_iUnion.2 (⟨a, _, e⟩ : ∃ a, y ∈ range (r a))) hy
    · obtain ⟨b, p, rfl⟩ := mem_iUnion.1 hy
      rw [hK, hout x (hrange x hx)] at e
      exact absurd (mem_iUnion.2 (⟨b, _, e.symm⟩ : ∃ b, x ∈ range (r b))) hx
    · rwa [hout x (hrange x hx), hout y (hrange y hy)] at e
  refine ⟨hd, hKinj, hbij, hint, fun o x => ?_, hK, hnear⟩
  by_cases hx : x ∈ Z
  · obtain ⟨a, q, -, rfl⟩ := mem_iUnion.1 hx
    have hU : IsPreconnected (range (r a)) := by
      rw [← image_univ]
      have : PreconnectedSpace (EuclideanHalfSpace 1) := ⟨by
        rw [show (univ : Set (EuclideanHalfSpace 1)) = halfLineMk '' Ici 0 from
          (eq_univ_of_forall fun p =>
            (⟨halfLineCoord p, halfLineCoord_nonneg p, halfLineMk_coord p⟩ :
              p ∈ halfLineMk '' Ici 0)).symm]
        exact isPreconnected_Ici.image _ continuous_halfLineMk.continuousOn⟩
      exact isPreconnected_univ.image _ (hr a).contMDiff.continuous.continuousOn
    set x₀ := r a (halfLineMk (c + 1), q.2)
    have hx₀ : x₀ ∉ Z := fun hz => by
      obtain ⟨b, p, hp, he⟩ := mem_iUnion.1 hz
      have h1 : halfLineCoord p.1 = c + 1 :=
        (congrArg (fun w => halfLineCoord w.1)
          (Prod.ext_iff.1 (hinj (a₁ := (b, p)) (a₂ := (a, _)) he)).2).trans
          (halfLineCoord_mk_of_nonneg (by linarith))
      linarith [show halfLineCoord p.1 ≤ c from hp]
    exact Orientation.carriesOrientation_mfderiv_of_isPreconnected
      ((hr a).isLocalHomeomorph.isOpenMap.isOpen_range) hU
      (hsm.of_le (by simp)).contMDiffOn (fun y _ => hbij y) (mem_range_self _)
      ((Orientation.preservesAt_iff_carriesOrientation).1
        ((Orientation.preservesAt_id o x₀).congr_of_eventuallyEq (hnear x₀ hx₀).symm))
      (mem_range_self q) |> Orientation.preservesAt_iff_carriesOrientation.2
  · exact (Orientation.preservesAt_id o x).congr_of_eventuallyEq (hnear x hx).symm

end Smooth

end FieldTheoryResults.RTDefect

end
