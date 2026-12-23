/-
Extension of a germ of diffeomorphism of a collar to a diffeomorphism with compact support.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Germs of diffeomorphisms of a collar

Let `N` be a compact manifold without boundary.  A diffeomorphism `g` between two neighbourhoods
of the end `{0} × N` of the collar `[0, ∞) × N` which fixes the end pointwise agrees near the end
with a diffeomorphism of the whole collar which is the identity far out
(`Manifold.exists_diffeomorph_eq_germ`).  This is the analytic core of the uniqueness of collars:
two collars of the same boundary component differ by such a germ.

The diffeomorphism is found without integrating vector fields.  Write `h` for the inverse germ.
The map `S (s, y) = ((h (s, y)).1, y)` preserves the `N`-coordinate, and `F p = (p.1, (g p).2)`
preserves the half-line coordinate; near the end `F = S ∘ g`.  The map `F` is extended to the
collar by freezing, far out, the half-line coordinate at which `g` is evaluated
(`Manifold.exists_level_extension`), and `S` by interpolating its half-line coordinate with a
linear function (`Manifold.exists_height_interpolation`).  Both extensions are bijections and, by
the inverse function theorem at interior points, local diffeomorphisms away from the end.  The
first extension followed by the inverse of the second is the diffeomorphism sought: near the end
it is `g`, so it is a local diffeomorphism there as well.

## Main results

* `Manifold.hasMFDerivAt_halfLineCoord`: the differential of the coordinate of the half line.
* `Manifold.exists_forall_halfLineCoord_lt_mem`: a neighbourhood of the end of a collar over a
  compact manifold contains a strip `{t < δ}`.
* `Manifold.injective_mfderiv_iff_deriv_ne_zero`: the differential of a map of the collar which
  preserves the `N`-coordinate is injective exactly when the derivative of its half-line
  coordinate in the half-line direction does not vanish.
* `Manifold.bijective_prodMk_halfLineMk`, `Manifold.isLocalDiffeomorphAt_prodMk_halfLineMk`: a
  height function which increases along the half lines gives a bijection `(s, y) ↦ (A (s, y), y)`
  of the collar, a local diffeomorphism away from the end.
* `Manifold.exists_strip_deriv_pos`, `Manifold.exists_strip_slice_bijective`: the normal form of a
  germ on a strip.
* `Manifold.exists_diffeomorph_eq_germ`: the extension of germs.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The differential of the coordinate of the half line is the coordinate projection; boundary
points are included. -/
theorem hasMFDerivAt_halfLineCoord (p : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
  refine ⟨continuous_halfLineCoord.continuousAt, ?_⟩
  have h : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ((𝓡∂ 1) p) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have key : ∀ q : EuclideanHalfSpace 1,
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ) p halfLineCoord ((𝓡∂ 1) q) = ((𝓡∂ 1) q) 0 := by
    intro q
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    rfl
  have hpt : extChartAt (𝓡∂ 1) p p = (𝓡∂ 1) p := by
    simp only [extChartAt, chartAt_self_eq, mfld_simps]
  rw [hpt]
  refine h.hasFDerivWithinAt.congr ?_ (key p)
  rintro x ⟨q, rfl⟩
  exact key q

section Collar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- An open subset of `[0, ∞) × N`, `N` compact, which contains the end `{0} × N` contains all
points whose half-line coordinate is small. -/
theorem exists_forall_halfLineCoord_lt_mem [CompactSpace N]
    {O : Set (EuclideanHalfSpace 1 × N)} (hO : IsOpen O) (h0 : ∀ x, (halfLineMk 0, x) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < δ → p ∈ O := by
  obtain ⟨u, v, hu, -, hsu, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := halfLineMk 0)) (isCompact_univ (X := N)) hO (by
      rintro ⟨a, x⟩ ⟨ha, -⟩
      rw [mem_singleton_iff] at ha
      subst ha
      exact h0 x)
  have h1 : halfLineMk ⁻¹' u ∈ 𝓝 (0 : ℝ) :=
    (hu.preimage continuous_halfLineMk).mem_nhds (hsu rfl)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨δ, hδ, fun p hp => huv ⟨?_, hv (mem_univ _)⟩⟩
  have h2 : halfLineCoord p.1 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg _)]
    exact hp
  have h3 := hball h2
  rwa [mem_preimage, halfLineMk_coord] at h3

/-- The points of `[0, ∞) × N` with positive half-line coordinate are interior points, when `N`
has no boundary. -/
theorem isInteriorPoint_of_halfLineCoord_pos [BoundarylessManifold J N]
    {p : EuclideanHalfSpace 1 × N} (hp : 0 < halfLineCoord p.1) :
    ((𝓡∂ 1).prod J).IsInteriorPoint p := by
  have h1 : p ∈ ((𝓡∂ 1).prod J).interior (EuclideanHalfSpace 1 × N) := by
    rw [ModelWithCorners.interior_prod]
    refine ⟨?_, BoundarylessManifold.isInteriorPoint⟩
    change extChartAt (𝓡∂ 1) p.1 p.1 ∈ interior (range (𝓡∂ 1))
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    simpa [halfLineCoord, chartAt_self_eq] using hp
  exact h1

/-- A self-map `Ψ` of `[0, ∞) × N` which preserves the second coordinate has injective
differential at a point `(s, y)` with `s > 0` exactly when the derivative at `s` of the
half-line coordinate of `Ψ (s', y)`, as a function of `s'`, does not vanish. -/
theorem injective_mfderiv_iff_deriv_ne_zero
    {Ψ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N} {s : ℝ} (hs : 0 < s) (y : N)
    (hΨ : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Ψ (halfLineMk s, y))
    (hsnd : ∀ q, (Ψ q).2 = q.2) :
    Injective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Ψ (halfLineMk s, y)) ↔
      deriv (fun s' => halfLineCoord (Ψ (halfLineMk s', y)).1) s ≠ 0 := by
  set D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin 1) × F :=
    mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Ψ (halfLineMk s, y) with hD
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) with hL
  have hL1 : L 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := equivOfUnique_symm_eq_single 1
  -- the curve `s' ↦ (s', y)` and the coordinate of `Ψ` along it
  have hγ : HasMFDerivAt 𝓘(ℝ) ((𝓡∂ 1).prod J) (fun s' : ℝ => (halfLineMk s', y)) s
      (L.prod (0 : ℝ →L[ℝ] F)) :=
    (hasMFDerivAt_halfLineMk hs).prodMk (hasMFDerivAt_const y s)
  have hcoord : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ) (fun q => halfLineCoord (Ψ q).1)
      (halfLineMk s, y) (((EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ F)).comp D) :=
    ((hasMFDerivAt_halfLineCoord (Ψ (halfLineMk s, y)).1).comp _
      (hasMFDerivAt_fst (Ψ (halfLineMk s, y)))).comp _ hΨ.hasMFDerivAt
  have hφ : HasFDerivAt (fun s' => halfLineCoord (Ψ (halfLineMk s', y)).1)
      ((((EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ F)).comp D).comp
        (L.prod (0 : ℝ →L[ℝ] F))) s :=
    (HasMFDerivAt.comp (g := fun q : EuclideanHalfSpace 1 × N => halfLineCoord (Ψ q).1) s
      hcoord hγ).hasFDerivAt
  have hderiv : deriv (fun s' => halfLineCoord (Ψ (halfLineMk s', y)).1) s = (D (L 1, 0)).1 0 :=
    hφ.hasDerivAt.deriv
  rw [hderiv]
  have hsnd' : ∀ v : EuclideanSpace ℝ (Fin 1) × F, (D v).2 = v.2 := fun v =>
    mfderiv_apply_snd_of_snd_eq hΨ hsnd v
  have hzero : ∀ u : EuclideanSpace ℝ (Fin 1), u 0 = 0 → u = 0 := by
    intro u hu
    ext i
    rw [Subsingleton.elim i 0, hu]
    rfl
  constructor
  · intro hinj h0
    have h1 : D (L 1, 0) = 0 := Prod.ext (hzero _ h0) (hsnd' _)
    have h2 : ((L 1, 0) : EuclideanSpace ℝ (Fin 1) × F) = 0 :=
      (injective_iff_map_eq_zero D).1 hinj _ h1
    have h3 : L 1 = 0 := congrArg Prod.fst h2
    rw [hL1] at h3
    have h4 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) h3
    simp at h4
  · intro hne
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hv2 : v.2 = 0 := by rw [← hsnd' v, hv]; rfl
    have hv1 : v = (v.1 0) • ((L 1, 0) : EuclideanSpace ℝ (Fin 1) × F) := by
      refine Prod.ext ?_ (by simp [hv2])
      ext i
      rw [Subsingleton.elim i 0, hL1]
      simp
    have h1 : (v.1 0) • D (L 1, 0) = 0 := by rw [← map_smul, ← hv1, hv]
    have h2 : (v.1 0) * (D (L 1, 0)).1 0 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 1) × F => w.1 0) h1
      simpa using this
    have h3 : v.1 0 = 0 := (mul_eq_zero.1 h2).resolve_right hne
    exact Prod.ext (hzero _ h3) hv2

end Collar

/-- A nonnegative function which vanishes at `0`, is continuous on `[0, δ)` and has nonvanishing
derivative on `(0, δ)` has positive derivative on `(0, δ)`. -/
theorem deriv_pos_of_deriv_ne_zero_of_nonneg {α : ℝ → ℝ} {δ : ℝ}
    (hcont : ContinuousOn α (Ico 0 δ)) (h0 : α 0 = 0) (hnn : ∀ s, 0 ≤ α s)
    (hne : ∀ s ∈ Ioo 0 δ, deriv α s ≠ 0) {s : ℝ} (hs : s ∈ Ioo 0 δ) : 0 < deriv α s := by
  have hd : ∀ x ∈ Ioo 0 δ, HasDerivWithinAt α (deriv α x) (Ioo 0 δ) x := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (hne x hx)).hasDerivAt.hasDerivWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo 0 δ) hd hne with h | h
  · exfalso
    have hanti : StrictAntiOn α (Ico 0 δ) :=
      strictAntiOn_of_deriv_neg (convex_Ico 0 δ) hcont (by
        rw [interior_Ico]
        exact h)
    have h1 : α s < α 0 := hanti ⟨le_rfl, hs.1.trans hs.2⟩ ⟨hs.1.le, hs.2⟩ hs.1
    rw [h0] at h1
    exact absurd (hnn s) (not_le.2 h1)
  · exact h s hs

/-- Interpolation between a function `α` with positive derivative near `0` and the linear
function `s ↦ C * s`, followed by a function `θ` with positive derivative: the result has
positive derivative on `(0, ∞)`, provided `α s ≤ C * s` where the interpolation takes place. -/
theorem deriv_interpolation_pos {α θ : ℝ → ℝ} {δ η₁ η₂ C : ℝ} (hη : η₁ < η₂) (hηδ : η₂ < δ)
    (hC : 0 < C) (hα : ∀ s ∈ Ioo 0 δ, 0 < deriv α s) (hαC : ∀ s ∈ Icc η₁ η₂, α s ≤ C * s)
    (hθ : Differentiable ℝ θ) (hθ' : ∀ u, 0 < deriv θ u) {s : ℝ} (hs : 0 < s) :
    0 < deriv (fun s' => θ ((1 - SmoothReparam.step η₁ η₂ s') * α s' +
      SmoothReparam.step η₁ η₂ s' * (C * s'))) s := by
  rcases le_or_gt s η₂ with hle | hgt
  · have hsδ : s ∈ Ioo 0 δ := ⟨hs, hle.trans_lt hηδ⟩
    have hαd : HasDerivAt α (deriv α s) s :=
      (differentiableAt_of_deriv_ne_zero (hα s hsδ).ne').hasDerivAt
    have hσd := SmoothReparam.hasDerivAt_step η₁ η₂ s
    have hinner : HasDerivAt (fun s' => (1 - SmoothReparam.step η₁ η₂ s') * α s' +
        SmoothReparam.step η₁ η₂ s' * (C * s'))
        ((-deriv (SmoothReparam.step η₁ η₂) s) * α s +
          (1 - SmoothReparam.step η₁ η₂ s) * deriv α s +
          (deriv (SmoothReparam.step η₁ η₂) s * (C * s) +
            SmoothReparam.step η₁ η₂ s * (C * 1))) s :=
      ((hσd.const_sub 1).mul hαd).add (hσd.mul ((hasDerivAt_id s).const_mul C))
    have hcomp := (hθ _).hasDerivAt.comp s hinner
    have hderiv : deriv (fun s' => θ ((1 - SmoothReparam.step η₁ η₂ s') * α s' +
        SmoothReparam.step η₁ η₂ s' * (C * s'))) s = _ := hcomp.deriv
    rw [hderiv]
    refine mul_pos (hθ' _) ?_
    have h0 := SmoothReparam.step_nonneg η₁ η₂ s
    have h1 := SmoothReparam.step_le_one η₁ η₂ s
    have h2 := hα s hsδ
    have h3 : 0 ≤ deriv (SmoothReparam.step η₁ η₂) s * (C * s - α s) := by
      rcases le_or_gt s η₁ with h | h
      · rw [SmoothReparam.deriv_step_of_le hη h, zero_mul]
      · exact mul_nonneg (SmoothReparam.deriv_step_nonneg hη s)
          (sub_nonneg.2 (hαC s ⟨h.le, hle⟩))
    have h4 : 0 < (1 - SmoothReparam.step η₁ η₂ s) * deriv α s +
        SmoothReparam.step η₁ η₂ s * C := by
      rcases le_or_gt (SmoothReparam.step η₁ η₂ s) (1 / 2) with h | h
      · have : 0 < (1 - SmoothReparam.step η₁ η₂ s) * deriv α s :=
          mul_pos (by linarith) h2
        have : 0 ≤ SmoothReparam.step η₁ η₂ s * C := mul_nonneg h0 hC.le
        linarith
      · have : 0 ≤ (1 - SmoothReparam.step η₁ η₂ s) * deriv α s :=
          mul_nonneg (by linarith) h2.le
        have : 0 < SmoothReparam.step η₁ η₂ s * C := mul_pos (by linarith) hC
        linarith
    nlinarith [h3, h4]
  · have hev : (fun s' => θ ((1 - SmoothReparam.step η₁ η₂ s') * α s' +
        SmoothReparam.step η₁ η₂ s' * (C * s'))) =ᶠ[𝓝 s] fun s' => θ (C * s') := by
      filter_upwards [lt_mem_nhds hgt] with s' hs'
      rw [SmoothReparam.step_of_ge hη hs'.le]
      ring_nf
    rw [hev.deriv_eq]
    have hcomp := (hθ (C * s)).hasDerivAt.comp s ((hasDerivAt_id s).const_mul C)
    have hderiv : deriv (fun s' => θ (C * s')) s = _ := hcomp.deriv
    rw [hderiv]
    exact mul_pos (hθ' _) (by simpa using hC)

section Germ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

section Height

variable {A : EuclideanHalfSpace 1 × N → ℝ}

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
/-- A continuous nonnegative height function `A` on the collar `[0, ∞) × N` which vanishes on the
end, is the half-line coordinate far out and increases strictly along the half lines gives a
bijection `(s, y) ↦ (A (s, y), y)` of the collar. -/
theorem bijective_prodMk_halfLineMk (hA : Continuous A) (hnn : ∀ q, 0 ≤ A q)
    (h0 : ∀ y, A (halfLineMk 0, y) = 0) {R : ℝ}
    (hR : ∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → A q = halfLineCoord q.1)
    (hd : ∀ y s, 0 < s → 0 < deriv (fun s' => A (halfLineMk s', y)) s) :
    Bijective (fun q : EuclideanHalfSpace 1 × N => (halfLineMk (A q), q.2)) := by
  have hψc : ∀ y : N, Continuous (fun s : ℝ => A (halfLineMk s, y)) := fun y =>
    hA.comp (continuous_halfLineMk.prodMk continuous_const)
  have hmono : ∀ y : N, StrictMonoOn (fun s : ℝ => A (halfLineMk s, y)) (Ici 0) := fun y =>
    strictMonoOn_of_deriv_pos (convex_Ici 0) (hψc y).continuousOn (by
      rw [interior_Ici]
      exact fun s hs => hd y s hs)
  have hAeq : ∀ q : EuclideanHalfSpace 1 × N, A q = A (halfLineMk (halfLineCoord q.1), q.2) := by
    intro q
    rw [halfLineMk_coord]
  constructor
  · intro q q' hqq'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hqq'
    have h3 : A q = A q' := by
      have := congrArg halfLineCoord h1
      rwa [halfLineCoord_mk_of_nonneg (hnn q), halfLineCoord_mk_of_nonneg (hnn q')] at this
    have h2' : q.2 = q'.2 := h2
    rw [hAeq q, hAeq q', ← h2'] at h3
    have h4 : halfLineCoord q.1 = halfLineCoord q'.1 :=
      (hmono q.2).injOn (halfLineCoord_nonneg _) (halfLineCoord_nonneg _) h3
    exact Prod.ext (halfLine_ext h4) h2'
  · rintro ⟨t, y⟩
    set r := halfLineCoord t with hr
    have hr0 : 0 ≤ r := halfLineCoord_nonneg t
    set b := max r (max R 0) with hb
    have hb0 : 0 ≤ b := le_max_of_le_right (le_max_right _ _)
    have hψb : A (halfLineMk b, y) = b := by
      rw [hR _ (by
        rw [halfLineCoord_mk_of_nonneg hb0]
        exact le_max_of_le_right (le_max_left _ _)), halfLineCoord_mk_of_nonneg hb0]
    have hmem : r ∈ Icc ((fun s : ℝ => A (halfLineMk s, y)) 0)
        ((fun s : ℝ => A (halfLineMk s, y)) b) := by
      simp only [h0 y, hψb]
      exact ⟨hr0, le_max_left _ _⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc hb0 (hψc y).continuousOn hmem
    refine ⟨(halfLineMk s, y), ?_⟩
    have hs' : A (halfLineMk s, y) = r := hs
    simp only [hs', hr, halfLineMk_coord]

/-- The bijection `(s, y) ↦ (A (s, y), y)` of the collar given by a smooth height function is a
local diffeomorphism at the points away from the end. -/
theorem isLocalDiffeomorphAt_prodMk_halfLineMk [BoundarylessManifold J N]
    (hA : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ A) (hnn : ∀ q, 0 ≤ A q)
    (hd : ∀ y s, 0 < s → 0 < deriv (fun s' => A (halfLineMk s', y)) s)
    {q : EuclideanHalfSpace 1 × N} (hq : 0 < halfLineCoord q.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (fun q : EuclideanHalfSpace 1 × N => (halfLineMk (A q), q.2)) q := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hmap : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (fun q : EuclideanHalfSpace 1 × N => (halfLineMk (A q), q.2)) :=
    (contMDiff_halfLineMk_comp hA hnn).prodMk contMDiff_snd
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (isInteriorPoint_of_halfLineCoord_pos hq) (Eventually.of_forall fun y => hmap y)
    (bijective_mfderiv_of_injective ?_)
  have key := (injective_mfderiv_iff_deriv_ne_zero (J := J)
    (Ψ := fun q : EuclideanHalfSpace 1 × N => (halfLineMk (A q), q.2)) hq q.2
    ((hmap _).mdifferentiableAt (by simp)) (fun _ => rfl)).2 (by
      have hfun : (fun s' => halfLineCoord ((fun q : EuclideanHalfSpace 1 × N =>
          (halfLineMk (A q), q.2)) (halfLineMk s', q.2)).1) =
          fun s' => A (halfLineMk s', q.2) :=
        funext fun s' => halfLineCoord_mk_of_nonneg (hnn _)
      rw [hfun]
      exact (hd q.2 _ hq).ne')
  have hqeq : ((halfLineMk (halfLineCoord q.1), q.2) : EuclideanHalfSpace 1 × N) = q :=
    Prod.ext (halfLineMk_coord q.1) rfl
  rwa [hqeq] at key

end Height

variable [CompactSpace N]

/-- Let `h` be a map of the collar `[0, ∞) × N` which is a local diffeomorphism at the points of
an open set `V` containing the end `{0} × N`, and which fixes the end pointwise.  Then on some
strip `{t < δ}` inside `V` the map `q ↦ ((h q).1, q.2)` has bijective differential, and the
half-line coordinate of `h (s, y)` has positive derivative in `s`. -/
theorem exists_strip_deriv_pos {h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {V : Set (EuclideanHalfSpace 1 × N)} (hV : IsOpen V) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y)) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < δ → q ∈ V) ∧
      (∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < δ →
        Bijective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
          (fun q : EuclideanHalfSpace 1 × N => ((h q).1, q.2)) q)) ∧
      ∀ y : N, ∀ s ∈ Ioo 0 δ, 0 < deriv (fun s' => halfLineCoord (h (halfLineMk s', y)).1) s := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hS : ∀ q ∈ V, ContMDiffAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (fun q : EuclideanHalfSpace 1 × N => ((h q).1, q.2)) q := fun q hq =>
    (contMDiffAt_fst.comp q (hh q hq).contMDiffAt).prodMk contMDiffAt_snd
  -- at the end the differential is bijective
  have hend : ∀ y : N, Bijective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
      (fun q : EuclideanHalfSpace 1 × N => ((h q).1, q.2)) (halfLineMk 0, y)) := by
    intro y
    have hy := hh _ (hV0 y)
    exact bijective_mfderiv_of_injective (injective_mfderiv_prodMk_fst_comp_snd
      (hy.mdifferentiableAt (by simp)) (hy.mfderivToContinuousLinearEquiv (by simp)).injective
      hfix)
  -- hence on a strip
  obtain ⟨δ, hδ, hstrip⟩ := exists_forall_halfLineCoord_lt_mem
    (O := V ∩ interior {q | Bijective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
      (fun q : EuclideanHalfSpace 1 × N => ((h q).1, q.2)) q)})
    (hV.inter isOpen_interior) (fun y => ⟨hV0 y, mem_interior_iff_mem_nhds.2
      (eventually_bijective_mfderiv ((hS _ (hV0 y)).of_le (by simp)) (hend y))⟩)
  have hmemV : ∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < δ → q ∈ V := fun q hq =>
    (hstrip q hq).1
  have hbij : ∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < δ →
      Bijective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
        (fun q : EuclideanHalfSpace 1 × N => ((h q).1, q.2)) q) := by
    intro q hq
    have hq' : q ∈ {q | Bijective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
        (fun q : EuclideanHalfSpace 1 × N => ((h q).1, q.2)) q)} :=
      interior_subset (hstrip q hq).2
    exact hq'
  refine ⟨δ, hδ, hmemV, hbij, fun y s hs => ?_⟩
  have hlt : ∀ s' : ℝ, s' < δ → halfLineCoord ((halfLineMk s', y) :
      EuclideanHalfSpace 1 × N).1 < δ := by
    intro s' hs'
    rw [halfLineCoord_mk]
    exact max_lt hs' hδ
  refine deriv_pos_of_deriv_ne_zero_of_nonneg (δ := δ) ?_ ?_ (fun _ => halfLineCoord_nonneg _)
    ?_ hs
  · intro s' hs'
    have h1 : ContinuousAt h (halfLineMk s', y) :=
      (hh _ (hmemV _ (hlt s' hs'.2))).contMDiffAt.continuousAt
    have h2 : ContinuousAt (fun s'' : ℝ => ((halfLineMk s'', y) : EuclideanHalfSpace 1 × N)) s' :=
      (continuous_halfLineMk.prodMk continuous_const).continuousAt
    have h3 : ContinuousAt (fun s'' : ℝ => h (halfLineMk s'', y)) s' :=
      ContinuousAt.comp (f := fun s'' : ℝ => ((halfLineMk s'', y) : EuclideanHalfSpace 1 × N))
        h1 h2
    exact (continuous_halfLineCoord.continuousAt.comp
      (continuous_fst.continuousAt.comp h3)).continuousWithinAt
  · rw [hfix y]
    exact halfLineCoord_mk_of_nonneg le_rfl
  · intro s' hs'
    have hq := hlt s' hs'.2
    exact (injective_mfderiv_iff_deriv_ne_zero (J := J)
      (Ψ := fun q : EuclideanHalfSpace 1 × N => ((h q).1, q.2)) hs'.1 y
      ((hS _ (hmemV _ hq)).mdifferentiableAt (by simp)) (fun _ => rfl)).1 (hbij _ hq).1

/-- Let `h` be a map of the collar `[0, ∞) × N` which is a local diffeomorphism at the points of
an open set `V` containing the end, and which fixes the end pointwise.  Then there is a smooth
nonnegative height function `A` on the collar which is the half-line coordinate of `h` near the
end, the half-line coordinate itself far out, and which has positive derivative along the half
lines. -/
theorem exists_height_interpolation {h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {V : Set (EuclideanHalfSpace 1 × N)} (hV : IsOpen V) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y)) :
    ∃ (A : EuclideanHalfSpace 1 × N → ℝ) (ε R : ℝ), 0 < ε ∧
      ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ A ∧ (∀ q, 0 ≤ A q) ∧
      (∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < ε → A q = halfLineCoord (h q).1) ∧
      (∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → A q = halfLineCoord q.1) ∧
      ∀ y s, 0 < s → 0 < deriv (fun s' => A (halfLineMk s', y)) s := by
  obtain ⟨δ, hδ, hmemV, -, hderiv⟩ := exists_strip_deriv_pos hV hV0 hh hfix
  -- the half-line coordinate of `h`
  set a : EuclideanHalfSpace 1 × N → ℝ := fun q => halfLineCoord (h q).1 with ha
  have hasm : ∀ q ∈ V, ContMDiffAt ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ a q := fun q hq =>
    contMDiff_halfLineCoord.contMDiffAt.comp q (contMDiffAt_fst.comp q (hh q hq).contMDiffAt)
  have hacont : ContinuousOn a V := fun q hq => (hasm q hq).continuousAt.continuousWithinAt
  have ha0 : ∀ y, a (halfLineMk 0, y) = 0 := fun y => by
    simp only [ha, hfix y]
    exact halfLineCoord_mk_of_nonneg le_rfl
  -- the parameters of the interpolation
  have hη : δ / 4 < δ / 2 := by linarith
  have hηδ : δ / 2 < δ := by linarith
  have hη₁ : 0 < δ / 4 := by linarith
  have hKc : IsCompact ({p : EuclideanHalfSpace 1 | halfLineCoord p ≤ δ / 2} ×ˢ (univ : Set N)) :=
    (isCompact_halfLineCoord_le (δ / 2)).prod isCompact_univ
  have hKV : {p : EuclideanHalfSpace 1 | halfLineCoord p ≤ δ / 2} ×ˢ (univ : Set N) ⊆ V :=
    fun q hq => hmemV q (lt_of_le_of_lt hq.1 hηδ)
  obtain ⟨A₀, hA₀⟩ := hKc.bddAbove_image (hacont.mono hKV)
  set C : ℝ := (|A₀| + 1) / (δ / 4) with hCdef
  have hC : 0 < C := div_pos (by positivity) hη₁
  have hCη : C * (δ / 4) = |A₀| + 1 := by
    rw [hCdef]
    field_simp
  have hαC : ∀ y : N, ∀ s ∈ Icc (δ / 4) (δ / 2), a (halfLineMk s, y) ≤ C * s := by
    intro y s hs
    have hs0 : 0 ≤ s := hη₁.le.trans hs.1
    have h1 : a (halfLineMk s, y) ≤ A₀ := hA₀ ⟨(halfLineMk s, y), ⟨by
      change halfLineCoord (halfLineMk s) ≤ δ / 2
      rw [halfLineCoord_mk_of_nonneg hs0]
      exact hs.2, mem_univ _⟩, rfl⟩
    have h2 : C * (δ / 4) ≤ C * s := mul_le_mul_of_nonneg_left hs.1 hC.le
    have h3 := le_abs_self A₀
    linarith
  obtain ⟨Θ, hΘmono, hΘd, hΘ0, hΘ1, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1) (b := C + 1) (α₀ := 1) (β₀ := 0) (α₁ := 1 / C) (β₁ := 0) (by linarith) one_pos
    (by positivity) (by
      have : 1 / C * (C + 1) = 1 + 1 / C := by field_simp
      rw [this]
      have : 0 < 1 / C := by positivity
      linarith)
  have hΘdiff : Differentiable ℝ Θ :=
    (contMDiff_iff_contDiff.1 Θ.contMDiff).differentiable (by simp)
  have hΘzero : Θ 0 = 0 := by rw [hΘ0 0 zero_le_one]; ring
  -- the strip on which `a < 1`
  obtain ⟨ε₀, hε₀, hO⟩ := exists_forall_halfLineCoord_lt_mem (O := V ∩ a ⁻¹' Iio 1)
    (hacont.isOpen_inter_preimage hV isOpen_Iio) (fun y => ⟨hV0 y, by
      rw [mem_preimage, ha0 y]
      exact mem_Iio.2 zero_lt_one⟩)
  refine ⟨fun q => Θ ((1 - SmoothReparam.step (δ / 4) (δ / 2) (halfLineCoord q.1)) * a q +
    SmoothReparam.step (δ / 4) (δ / 2) (halfLineCoord q.1) * (C * halfLineCoord q.1)),
    min ε₀ (δ / 4), max (δ / 2) (1 + 1 / C), lt_min hε₀ hη₁, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    have hcoord : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞
        (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) :=
      contMDiff_halfLineCoord.comp contMDiff_fst
    have hσ : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞
        (fun q : EuclideanHalfSpace 1 × N =>
          SmoothReparam.step (δ / 4) (δ / 2) (halfLineCoord q.1)) :=
      (SmoothReparam.contDiff_step _ _).contMDiff.comp hcoord
    intro q
    by_cases hq : halfLineCoord q.1 < δ
    · have h1 : ContMDiffAt ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞
          (fun q : EuclideanHalfSpace 1 × N =>
            (1 - SmoothReparam.step (δ / 4) (δ / 2) (halfLineCoord q.1)) * a q +
            SmoothReparam.step (δ / 4) (δ / 2) (halfLineCoord q.1) * (C * halfLineCoord q.1)) q :=
        (((contMDiffAt_const (c := (1 : ℝ))).sub (hσ q)).mul (hasm q (hmemV q hq))).add
          ((hσ q).mul ((contMDiffAt_const (c := C)).mul (hcoord q)))
      exact Θ.contMDiff.contMDiffAt.comp q h1
    · have h1 : ContMDiffAt ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞
          (fun q : EuclideanHalfSpace 1 × N => Θ (C * halfLineCoord q.1)) q :=
        Θ.contMDiff.contMDiffAt.comp q ((contMDiffAt_const (c := C)).mul (hcoord q))
      refine h1.congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : EuclideanHalfSpace 1 × N | δ / 2 < halfLineCoord q.1} :=
        isOpen_lt continuous_const hcoord.continuous
      filter_upwards [hopen.mem_nhds (show δ / 2 < halfLineCoord q.1 by linarith)] with q' hq'
      rw [SmoothReparam.step_of_ge hη (le_of_lt hq')]
      ring_nf
  · -- nonnegativity
    intro q
    have h0 := SmoothReparam.step_nonneg (δ / 4) (δ / 2) (halfLineCoord q.1)
    have h1 := SmoothReparam.step_le_one (δ / 4) (δ / 2) (halfLineCoord q.1)
    have h2 : 0 ≤ (1 - SmoothReparam.step (δ / 4) (δ / 2) (halfLineCoord q.1)) * a q +
        SmoothReparam.step (δ / 4) (δ / 2) (halfLineCoord q.1) * (C * halfLineCoord q.1) :=
      add_nonneg (mul_nonneg (by linarith) (halfLineCoord_nonneg _))
        (mul_nonneg h0 (mul_nonneg hC.le (halfLineCoord_nonneg _)))
    have h3 := hΘmono.monotone h2
    rwa [hΘzero] at h3
  · -- near the end
    intro q hq
    have hq1 : halfLineCoord q.1 < ε₀ := lt_of_lt_of_le hq (min_le_left _ _)
    have hq2 : halfLineCoord q.1 ≤ δ / 4 := (lt_of_lt_of_le hq (min_le_right _ _)).le
    have hq3 : a q < 1 := (hO q hq1).2
    simp only [SmoothReparam.step_of_le hη hq2]
    rw [sub_zero, one_mul, zero_mul, add_zero, hΘ0 _ hq3.le]
    ring
  · -- far out
    intro q hq
    have hq1 : δ / 2 ≤ halfLineCoord q.1 := (le_max_left _ _).trans hq
    have hq2 : 1 + 1 / C ≤ halfLineCoord q.1 := (le_max_right _ _).trans hq
    have hq3 : C + 1 ≤ C * halfLineCoord q.1 := by
      have := mul_le_mul_of_nonneg_left hq2 hC.le
      have h4 : C * (1 + 1 / C) = C + 1 := by field_simp
      linarith
    simp only [SmoothReparam.step_of_ge hη hq1]
    rw [sub_self, zero_mul, zero_add, one_mul, hΘ1 _ hq3, add_zero, one_div,
      inv_mul_cancel_left₀ hC.ne']
  · -- the derivative along the half lines
    intro y s hs
    have hev : (fun s' => Θ ((1 - SmoothReparam.step (δ / 4) (δ / 2)
          (halfLineCoord ((halfLineMk s', y) : EuclideanHalfSpace 1 × N).1)) *
          a (halfLineMk s', y) +
        SmoothReparam.step (δ / 4) (δ / 2)
          (halfLineCoord ((halfLineMk s', y) : EuclideanHalfSpace 1 × N).1) *
          (C * halfLineCoord ((halfLineMk s', y) : EuclideanHalfSpace 1 × N).1))) =ᶠ[𝓝 s]
        fun s' => Θ ((1 - SmoothReparam.step (δ / 4) (δ / 2) s') * a (halfLineMk s', y) +
          SmoothReparam.step (δ / 4) (δ / 2) s' * (C * s')) := by
      filter_upwards [lt_mem_nhds hs] with s' hs'
      simp only [halfLineCoord_mk_of_nonneg hs'.le]
    rw [hev.deriv_eq]
    exact deriv_interpolation_pos (α := fun s' => a (halfLineMk s', y)) hη hηδ hC (hderiv y)
      (hαC y) hΘdiff hΘd hs

/-- Let `g` and `h` be mutually inverse local diffeomorphisms between neighbourhoods `U` and `V`
of the end of the collar `[0, ∞) × N` which fix the end pointwise.  Then for all small `u ≥ 0`
the map `x ↦ (g (u, x)).2` is a bijection of `N` with injective differential. -/
theorem exists_strip_slice_bijective
    {g h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {U V : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hhg : ∀ p ∈ U, h (g p) = p) (hgh : ∀ q ∈ V, g (h q) = q)
    (hg : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x)) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < δ → p ∈ U) ∧
      ∀ u : ℝ, 0 ≤ u → u < δ → Bijective (fun x : N => (g (halfLineMk u, x)).2) ∧
        ∀ x : N, Injective (mfderiv J J (fun x' : N => (g (halfLineMk u, x')).2) x) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨1, one_pos, fun p _ => isEmptyElim p.2, fun u _ _ =>
      ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩⟩
  have hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by
    have := hhg _ (hU0 y)
    rwa [hg0 y] at this
  obtain ⟨δ₀, hδ₀, hmemV, hbij, hderiv⟩ := exists_strip_deriv_pos hV hV0 hh hfix
  have hgcont : ContinuousOn g U := fun p hp =>
    (hg p hp).contMDiffAt.continuousAt.continuousWithinAt
  -- the half-line coordinate of `h` along the half lines
  have hαcont : ∀ y : N, ContinuousOn (fun s : ℝ => halfLineCoord (h (halfLineMk s, y)).1)
      (Iio δ₀) := by
    intro y s hs
    have hq : ((halfLineMk s, y) : EuclideanHalfSpace 1 × N) ∈ V := hmemV _ (by
      change halfLineCoord (halfLineMk s) < δ₀
      rw [halfLineCoord_mk]
      exact max_lt hs hδ₀)
    have h1 : ContinuousAt h (halfLineMk s, y) := (hh _ hq).contMDiffAt.continuousAt
    have h2 : ContinuousAt (fun s' : ℝ => ((halfLineMk s', y) : EuclideanHalfSpace 1 × N)) s :=
      (continuous_halfLineMk.prodMk continuous_const).continuousAt
    have h3 : ContinuousAt (fun s' : ℝ => h (halfLineMk s', y)) s :=
      ContinuousAt.comp (f := fun s' : ℝ => ((halfLineMk s', y) : EuclideanHalfSpace 1 × N))
        h1 h2
    exact (continuous_halfLineCoord.continuousAt.comp
      (continuous_fst.continuousAt.comp h3)).continuousWithinAt
  have hmono : ∀ y : N, StrictMonoOn (fun s : ℝ => halfLineCoord (h (halfLineMk s, y)).1)
      (Ico 0 δ₀) := fun y =>
    strictMonoOn_of_deriv_pos (convex_Ico 0 δ₀) ((hαcont y).mono fun s hs => hs.2) (by
      rw [interior_Ico]
      exact hderiv y)
  have hα0 : ∀ y : N, halfLineCoord (h (halfLineMk 0, y)).1 = 0 := fun y => by
    rw [hfix y]
    exact halfLineCoord_mk_of_nonneg le_rfl
  -- the least value at `δ₀ / 2`
  have hs₀ : δ₀ / 2 ∈ Ico 0 δ₀ := ⟨by linarith, by linarith⟩
  have hycont : Continuous (fun y : N => halfLineCoord (h (halfLineMk (δ₀ / 2), y)).1) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have hq : ((halfLineMk (δ₀ / 2), y) : EuclideanHalfSpace 1 × N) ∈ V := hmemV _ (by
      change halfLineCoord (halfLineMk (δ₀ / 2)) < δ₀
      rw [halfLineCoord_mk_of_nonneg hs₀.1]
      exact hs₀.2)
    have h1 : ContinuousAt h (halfLineMk (δ₀ / 2), y) := (hh _ hq).contMDiffAt.continuousAt
    have h2 : ContinuousAt (fun y' : N => ((halfLineMk (δ₀ / 2), y') :
        EuclideanHalfSpace 1 × N)) y := (continuous_const.prodMk continuous_id).continuousAt
    have h3 : ContinuousAt (fun y' : N => h (halfLineMk (δ₀ / 2), y')) y :=
      ContinuousAt.comp (f := fun y' : N => ((halfLineMk (δ₀ / 2), y') :
        EuclideanHalfSpace 1 × N)) h1 h2
    exact continuous_halfLineCoord.continuousAt.comp (continuous_fst.continuousAt.comp h3)
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := N))
    hycont.continuousOn
  set m : ℝ := halfLineCoord (h (halfLineMk (δ₀ / 2), y₀)).1 with hm
  have hmpos : 0 < m := by
    have := hmono y₀ ⟨le_rfl, hδ₀⟩ hs₀ (by linarith : (0 : ℝ) < δ₀ / 2)
    simp only [hα0 y₀] at this
    exact this
  have hmle : ∀ y : N, m ≤ halfLineCoord (h (halfLineMk (δ₀ / 2), y)).1 := fun y =>
    hy₀ (mem_univ y)
  -- a strip which `g` maps into the strip `{t < δ₀ / 2}`
  obtain ⟨δ₁, hδ₁, hO₁⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U ∩ g ⁻¹' {q | halfLineCoord q.1 < δ₀ / 2})
    (hgcont.isOpen_inter_preimage hU
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
    (fun x => ⟨hU0 x, by
      rw [mem_preimage, hg0 x]
      change halfLineCoord (halfLineMk 0) < δ₀ / 2
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      linarith⟩)
  refine ⟨min m δ₁, lt_min hmpos hδ₁, fun p hp => (hO₁ p (lt_of_lt_of_le hp (min_le_right _ _))).1,
    fun u hu0 hu => ?_⟩
  have hpt : ∀ x : N, ((halfLineMk u, x) : EuclideanHalfSpace 1 × N) ∈ U ∧
      halfLineCoord (g (halfLineMk u, x)).1 < δ₀ / 2 := fun x =>
    hO₁ _ (by
      change halfLineCoord (halfLineMk u) < δ₁
      rw [halfLineCoord_mk_of_nonneg hu0]
      exact lt_of_lt_of_le hu (min_le_right _ _))
  -- the value of the half-line coordinate of `h` at `g (u, x)`
  have hval : ∀ x : N, halfLineCoord (h (halfLineMk (halfLineCoord (g (halfLineMk u, x)).1),
      (g (halfLineMk u, x)).2)).1 = u := by
    intro x
    rw [halfLineMk_coord, hhg _ (hpt x).1]
    exact halfLineCoord_mk_of_nonneg hu0
  refine ⟨⟨fun x x' hxx' => ?_, fun y => ?_⟩, fun x => ?_⟩
  · have hxx : (g (halfLineMk u, x)).2 = (g (halfLineMk u, x')).2 := hxx'
    have h1 := hval x
    have h2 := hval x'
    rw [hxx] at h1
    have h3 : halfLineCoord (g (halfLineMk u, x)).1 = halfLineCoord (g (halfLineMk u, x')).1 :=
      (hmono (g (halfLineMk u, x')).2).injOn
        ⟨halfLineCoord_nonneg _, (hpt x).2.trans (by linarith)⟩
        ⟨halfLineCoord_nonneg _, (hpt x').2.trans (by linarith)⟩ (h1.trans h2.symm)
    have h4 : g (halfLineMk u, x) = g (halfLineMk u, x') := Prod.ext (halfLine_ext h3) hxx
    have h5 := congrArg h h4
    rw [hhg _ (hpt x).1, hhg _ (hpt x').1] at h5
    exact (Prod.mk.inj h5).2
  · have hmem : u ∈ Icc ((fun s : ℝ => halfLineCoord (h (halfLineMk s, y)).1) 0)
        ((fun s : ℝ => halfLineCoord (h (halfLineMk s, y)).1) (δ₀ / 2)) := by
      simp only [hα0 y]
      exact ⟨hu0, (hu.le.trans (min_le_left _ _)).trans (hmle y)⟩
    obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc hs₀.1
      ((hαcont y).mono fun s hs => lt_of_le_of_lt hs.2 hs₀.2) hmem
    have hsu' : halfLineCoord (h (halfLineMk s, y)).1 = u := hsu
    have hq : ((halfLineMk s, y) : EuclideanHalfSpace 1 × N) ∈ V := hmemV _ (by
      change halfLineCoord (halfLineMk s) < δ₀
      rw [halfLineCoord_mk_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 hs₀.2)
    refine ⟨(h (halfLineMk s, y)).2, ?_⟩
    have h1 : ((halfLineMk u, (h (halfLineMk s, y)).2) : EuclideanHalfSpace 1 × N) =
        h (halfLineMk s, y) :=
      Prod.ext (halfLine_ext (by
        change halfLineCoord (halfLineMk u) = _
        rw [halfLineCoord_mk_of_nonneg hu0, hsu'])) rfl
    change (g (halfLineMk u, (h (halfLineMk s, y)).2)).2 = y
    rw [h1, hgh _ hq]
  · -- the differential, through the map `p ↦ (p.1, (g p).2)`
    have hp := (hpt x).1
    have hgp : g (halfLineMk u, x) ∈ V :=
      hmemV _ ((hpt x).2.trans (by linarith))
    have hgd : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) g (halfLineMk u, x) :=
      (hg _ hp).mdifferentiableAt (by simp)
    have hSd : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
        (fun q : EuclideanHalfSpace 1 × N => ((h q).1, q.2)) (g (halfLineMk u, x)) :=
      (mdifferentiableAt_fst.comp _ ((hh _ hgp).mdifferentiableAt (by simp))).prodMk
        mdifferentiableAt_snd
    have hFd : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
        (fun p : EuclideanHalfSpace 1 × N => (p.1, (g p).2)) (halfLineMk u, x) :=
      mdifferentiableAt_fst.prodMk (mdifferentiableAt_snd.comp _ hgd)
    have hev : (fun p : EuclideanHalfSpace 1 × N => (p.1, (g p).2)) =ᶠ[𝓝 (halfLineMk u, x)]
        (fun q : EuclideanHalfSpace 1 × N => ((h q).1, q.2)) ∘ g := by
      filter_upwards [hU.mem_nhds hp] with p hp'
      simp only [comp_apply, hhg p hp']
    have hFinj : Injective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
        (fun p : EuclideanHalfSpace 1 × N => (p.1, (g p).2)) (halfLineMk u, x)) := by
      rw [hev.mfderiv_eq, mfderiv_comp _ hSd hgd]
      exact (hbij _ ((hpt x).2.trans (by linarith))).1.comp
        ((hg _ hp).mfderivToContinuousLinearEquiv (by simp)).injective
    exact (injective_mfderiv_iff_of_fst_eq hFd (fun _ => rfl)).1 hFinj

/-- Let `g` and `h` be mutually inverse local diffeomorphisms between neighbourhoods `U` and `V`
of the end of the collar `[0, ∞) × N` which fix the end pointwise.  Then the map
`p ↦ (p.1, (g p).2)`, defined near the end, agrees near the end with a bijection of the collar
which preserves the half-line coordinate, is the identity far out and is a local diffeomorphism
away from the end. -/
theorem exists_level_extension [BoundarylessManifold J N]
    {g h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {U V : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hhg : ∀ p ∈ U, h (g p) = p) (hgh : ∀ q ∈ V, g (h q) = q)
    (hg : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x)) :
    ∃ (Φ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) (ε R : ℝ), 0 < ε ∧
      Bijective Φ ∧ (∀ q, (Φ q).1 = q.1) ∧
      (∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < ε → Φ q = (q.1, (g q).2)) ∧
      (∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → Φ q = q) ∧
      ∀ q : EuclideanHalfSpace 1 × N, 0 < halfLineCoord q.1 →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Φ q := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨δ, hδ, hmemU, hslice⟩ :=
    exists_strip_slice_bijective hU hV hU0 hV0 hhg hgh hg hh hg0
  have hη : δ / 3 < δ / 2 := by linarith
  -- the half-line coordinate is frozen far out
  set τ : ℝ → ℝ := fun t => t * (1 - SmoothReparam.step (δ / 3) (δ / 2) t) with hτ
  have hτsm : ContDiff ℝ ∞ τ :=
    contDiff_id.mul (contDiff_const.sub (SmoothReparam.contDiff_step _ _))
  have hτnear : ∀ t, t ≤ δ / 3 → τ t = t := fun t ht => by
    simp only [hτ, SmoothReparam.step_of_le hη ht, sub_zero, mul_one]
  have hτfar : ∀ t, δ / 2 ≤ t → τ t = 0 := fun t ht => by
    simp only [hτ, SmoothReparam.step_of_ge hη ht, sub_self, mul_zero]
  have hτnn : ∀ t, 0 ≤ t → 0 ≤ τ t := fun t ht =>
    mul_nonneg ht (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))
  have hτlt : ∀ t, 0 ≤ t → τ t < δ := by
    intro t ht
    rcases le_or_gt (δ / 2) t with h1 | h1
    · rw [hτfar t h1]
      exact hδ
    · have h2 : τ t ≤ t * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (SmoothReparam.step_nonneg _ _ _)) ht
      linarith
  have hκ : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (fun q : EuclideanHalfSpace 1 × N => (halfLineMk (τ (halfLineCoord q.1)), q.2)) :=
    (contMDiff_halfLineMk_comp
      (hτsm.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst))
      (fun q => hτnn _ (halfLineCoord_nonneg _))).prodMk contMDiff_snd
  have hκU : ∀ q : EuclideanHalfSpace 1 × N,
      ((halfLineMk (τ (halfLineCoord q.1)), q.2) : EuclideanHalfSpace 1 × N) ∈ U := fun q =>
    hmemU _ (by
      change halfLineCoord (halfLineMk (τ (halfLineCoord q.1))) < δ
      rw [halfLineCoord_mk_of_nonneg (hτnn _ (halfLineCoord_nonneg _))]
      exact hτlt _ (halfLineCoord_nonneg _))
  have hΦsm : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (fun q : EuclideanHalfSpace 1 × N =>
        (q.1, (g (halfLineMk (τ (halfLineCoord q.1)), q.2)).2)) := by
    intro q
    have h1 : ContMDiffAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
        (fun q : EuclideanHalfSpace 1 × N => g (halfLineMk (τ (halfLineCoord q.1)), q.2)) q :=
      ContMDiffAt.comp (g := g) q (hg _ (hκU q)).contMDiffAt (hκ q)
    exact contMDiffAt_fst.prodMk (contMDiffAt_snd.comp q h1)
  refine ⟨fun q => (q.1, (g (halfLineMk (τ (halfLineCoord q.1)), q.2)).2), δ / 3, δ / 2,
    by linarith, ⟨?_, ?_⟩, fun _ => rfl, ?_, ?_, ?_⟩
  · intro q q' hqq'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hqq'
    have h1' : q.1 = q'.1 := h1
    rw [← h1'] at h2
    exact Prod.ext h1' ((hslice _ (hτnn _ (halfLineCoord_nonneg _))
      (hτlt _ (halfLineCoord_nonneg _))).1.1 h2)
  · rintro ⟨t, y⟩
    obtain ⟨x, hx⟩ := (hslice _ (hτnn _ (halfLineCoord_nonneg t))
      (hτlt _ (halfLineCoord_nonneg t))).1.2 y
    exact ⟨(t, x), Prod.ext rfl hx⟩
  · intro q hq
    simp only [hτnear _ hq.le, halfLineMk_coord]
  · intro q hq
    simp only [hτfar _ hq, hg0]
  · intro q hq
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (isInteriorPoint_of_halfLineCoord_pos hq) (Eventually.of_forall fun y => hΦsm y)
      (bijective_mfderiv_of_injective ?_)
    exact (injective_mfderiv_iff_of_fst_eq ((hΦsm q).mdifferentiableAt (by simp))
      (fun _ => rfl)).2 ((hslice _ (hτnn _ (halfLineCoord_nonneg _))
        (hτlt _ (halfLineCoord_nonneg _))).2 q.2)

/-- **Extension of germs of diffeomorphisms of a collar.**  Let `N` be a compact manifold without
boundary, and let `g` and `h` be mutually inverse local diffeomorphisms between neighbourhoods
`U` and `V` of the end `{0} × N` of the collar `[0, ∞) × N` which fix the end pointwise.  Then
some diffeomorphism of the collar agrees with `g` near the end and is the identity far out. -/
theorem exists_diffeomorph_eq_germ [BoundarylessManifold J N]
    {g h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {U V : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hhg : ∀ p ∈ U, h (g p) = p) (hgh : ∀ q ∈ V, g (h q) = q)
    (hg : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x)) :
    ∃ (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
        (EuclideanHalfSpace 1 × N)) (ε R : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Γ p = g p) ∧
      ∀ p : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord p.1 → Γ p = p := by
  have hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by
    have := hhg _ (hU0 y)
    rwa [hg0 y] at this
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  -- the two extensions
  obtain ⟨A, εA, RA, hεA, hAsm, hAnn, hAnear, hAfar, hAd⟩ :=
    exists_height_interpolation hV hV0 hh hfix
  have hA0 : ∀ y : N, A (halfLineMk 0, y) = 0 := fun y => by
    rw [hAnear _ (by rw [hzero]; exact hεA), hfix y, hzero]
  have hSbij : Bijective (fun q : EuclideanHalfSpace 1 × N => (halfLineMk (A q), q.2)) :=
    bijective_prodMk_halfLineMk hAsm.continuous hAnn hA0 hAfar hAd
  obtain ⟨Φ, εΦ, RΦ, hεΦ, hΦbij, hΦlev, hΦnear, hΦfar, hΦloc⟩ :=
    exists_level_extension hU hV hU0 hV0 hhg hgh hg hh hg0
  set e := Equiv.ofBijective _ hSbij with he
  have hgcont : ContinuousOn g U := fun p hp =>
    (hg p hp).contMDiffAt.continuousAt.continuousWithinAt
  -- near the end the quotient of the two extensions is `g`
  obtain ⟨ε₀, hε₀, hO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U ∩ g ⁻¹' {q | halfLineCoord q.1 < εA})
    (hgcont.isOpen_inter_preimage hU
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
    (fun x => ⟨hU0 x, by
      rw [mem_preimage, hg0 x]
      change halfLineCoord (halfLineMk 0) < εA
      rw [hzero]
      exact hεA⟩)
  have hnear : ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < min ε₀ εΦ →
      e.symm (Φ p) = g p := by
    intro p hp
    obtain ⟨hpU, hgp⟩ := hO p (lt_of_lt_of_le hp (min_le_left _ _))
    have hgp' : halfLineCoord (g p).1 < εA := hgp
    rw [Equiv.symm_apply_eq, hΦnear p (lt_of_lt_of_le hp (min_le_right _ _))]
    change (p.1, (g p).2) = (halfLineMk (A (g p)), (g p).2)
    rw [hAnear _ hgp', hhg p hpU, halfLineMk_coord]
  have hfar : ∀ p : EuclideanHalfSpace 1 × N, max RA RΦ ≤ halfLineCoord p.1 →
      e.symm (Φ p) = p := by
    intro p hp
    rw [Equiv.symm_apply_eq, hΦfar p ((le_max_right _ _).trans hp)]
    change p = (halfLineMk (A p), p.2)
    rw [hAfar p ((le_max_left _ _).trans hp), halfLineMk_coord]
  have hbij : Bijective (fun p => e.symm (Φ p)) := e.symm.bijective.comp hΦbij
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (fun p => e.symm (Φ p)) := by
    intro p
    by_cases hp : halfLineCoord p.1 < min ε₀ εΦ
    · have hopen : IsOpen {p : EuclideanHalfSpace 1 × N | halfLineCoord p.1 < min ε₀ εΦ} :=
        isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hg p (hO p (lt_of_lt_of_le hp (min_le_left _ _))).1) ?_
      filter_upwards [hopen.mem_nhds hp] with p' hp'
      exact (hnear p' hp').symm
    · have hpos : 0 < halfLineCoord p.1 := lt_of_lt_of_le (lt_min hε₀ hεΦ) (not_lt.1 hp)
      have hq : 0 < halfLineCoord (e.symm (Φ p)).1 := by
        by_contra hcon
        have h0 : halfLineCoord (e.symm (Φ p)).1 = 0 :=
          le_antisymm (not_lt.1 hcon) (halfLineCoord_nonneg _)
        have h1 : e (e.symm (Φ p)) = Φ p := e.apply_symm_apply _
        have h2 : (e (e.symm (Φ p))).1 = halfLineMk (A (e.symm (Φ p))) := rfl
        have h3 : A (e.symm (Φ p)) = 0 := by
          have h5 : e.symm (Φ p) = (halfLineMk 0, (e.symm (Φ p)).2) :=
            Prod.ext (halfLine_ext (by rw [h0, hzero])) rfl
          rw [h5, hA0]
        have h4 : halfLineCoord (Φ p).1 = 0 := by rw [← h1, h2, h3, hzero]
        rw [hΦlev p] at h4
        exact absurd h4 hpos.ne'
      have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ e.symm
          (e (e.symm (Φ p))) :=
        isLocalDiffeomorphAt_of_eventually_comp_eq
          (isLocalDiffeomorphAt_prodMk_halfLineMk hAsm hAnn hAd hq)
          ((Diffeomorph.refl ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N) ∞).isLocalDiffeomorph _)
          (Eventually.of_forall fun u => e.symm_apply_apply u)
      rw [e.apply_symm_apply] at h1
      exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)
        (hΦloc p hpos) h1
  exact ⟨hloc.diffeomorphOfBijective hbij, min ε₀ εΦ, max RA RΦ, lt_min hε₀ hεΦ, hnear, hfar⟩

end Germ

end Manifold
