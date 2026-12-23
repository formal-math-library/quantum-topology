/-
Pseudo-gradients tangent to a knot.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Joined
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeHeight
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotHeight
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotTangent

/-!
# Pseudo-gradients tangent to a knot

A Morse function adapted to a knot (`FloerAnalysis.IsKnotHeight`) has pseudo-gradients tangent to
the knot.  In a chart in which the knot is the first axis the field with components
`(∂₀g, r² ∂₁g, r² ∂₂g)`, with `r` the distance from the axis, is one near every point, the two
critical points included; a partition of unity glues these.

## Main definitions

* `FloerAnalysis.KnotSplit.IsTangentField K X`: the field is tangent to the knot along it.

## Main results

* `FloerAnalysis.IsKnotHeight.exists_tangent_eqOn`: a pseudo-gradient tangent to the
  knot with prescribed values on a closed set.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.KnotSplit

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- The field is tangent to the knot at each of its points. -/
def IsTangentField (K : Circle → M.carrier) (X : M.carrier → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ z, X (K z) ∈ range (differential (𝓡 1) (𝓡 3) K z)

/-- Linear combinations of tangent fields are tangent. -/
theorem IsTangentField.combination {X Y : M.carrier → EuclideanSpace ℝ (Fin 3)}
    (hX : IsTangentField K X) (hY : IsTangentField K Y) (a b : M.carrier → ℝ) :
    IsTangentField K fun x => a x • X x + b x • Y x := fun z => by
  obtain ⟨u, hu⟩ := hX z
  obtain ⟨v, hv⟩ := hY z
  refine ⟨a (K z) • u + b (K z) • v, ?_⟩
  rw [map_add, map_smul, map_smul, hu, hv]

/-- The first end of an adapted function is a low critical point. -/
theorem _root_.FloerAnalysis.IsKnotHeight.low_one {f : M.carrier → ℝ} (hf : IsKnotHeight K f) :
    IsLowCritical f (K 1) :=
  ⟨hf.source_critical, (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    + (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)),
    fun v hv => hf.source_pos _ fun h => hv <| by
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
      simp at h0 h1
      ext l
      fin_cases l <;> simp [h0, h1]⟩

/-- The second end of an adapted function is not low. -/
theorem _root_.FloerAnalysis.IsKnotHeight.not_low_neg_one {f : M.carrier → ℝ}
    (hf : IsKnotHeight K f) : ¬IsLowCritical f (K (-1)) := fun ⟨_, L, hL⟩ => by
  have hv : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by simp
  have h := hL _ hv
  by_cases h0 : L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0
  · rw [h0] at h
    simp at h
  · exact h.asymm (hf.sink_neg _ h0)

/-- An adapted function has a nonzero derivative along the knot off the two ends. -/
theorem _root_.FloerAnalysis.IsKnotHeight.deriv_ne_zero {f : M.carrier → ℝ}
    (hf : IsKnotHeight K f) (hK : ContMDiff (𝓡 1) (𝓡 3) ∞ K) {z : Circle} (h1 : z ≠ 1)
    (h2 : z ≠ -1) :
    ∃ u, differential (𝓡 3) 𝓘(ℝ, ℝ) f (K z) (differential (𝓡 1) (𝓡 3) K z u) ≠ 0 := by
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
  have hsin : Real.sin θ ≠ 0 := fun h0 => by
    have him : ((Circle.exp θ : Circle) : ℂ).im = 0 := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h0]
    rcases circle_eq_one_or_eq_neg_one_of_im_eq_zero him with e | e
    exacts [h1 e, h2 e]
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => f (K (Circle.exp s))) θ
      ((differential (𝓡 3) 𝓘(ℝ, ℝ) f (K (Circle.exp θ))).comp
        ((differential (𝓡 1) (𝓡 3) K (Circle.exp θ)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ))) :=
    ((hf.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).comp θ
      (((hK.mdifferentiableAt (by simp)).hasMFDerivAt).comp θ
        ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt)
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ (1 : ℝ), fun h0 => ?_⟩
  let L : ℝ →L[ℝ] ℝ := (differential (𝓡 3) 𝓘(ℝ, ℝ) f (K (Circle.exp θ))).comp
    ((differential (𝓡 1) (𝓡 3) K (Circle.exp θ)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ))
  have h3 : HasFDerivAt (fun s => f (K (Circle.exp s))) L θ := hc.hasFDerivAt
  have hd := (hasFDerivAt_iff_hasDerivAt.1 h3).deriv
  have h := hf.deriv_sign θ hsin
  rw [hd] at h
  change 0 < Real.sin θ * differential (𝓡 3) 𝓘(ℝ, ℝ) f (K (Circle.exp θ))
    (differential (𝓡 1) (𝓡 3) K (Circle.exp θ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ (1 : ℝ))) at h
  rw [h0, mul_zero] at h
  exact lt_irrefl _ h

/-- At a non-degenerate critical point whose second derivative times the sign `σ` is positive,
the function times `σ` has a strict local minimum. -/
theorem eventually_lt_of_chartHessian_pos {f : M.carrier → ℝ} (hf : IsMorseFunction (𝓡 3) f)
    {p : M.carrier} (hp : IsCriticalPoint (𝓡 3) f p) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ v, v ≠ 0 → 0 < σ * chartHessian (𝓡 3) f p v v) :
    ∀ᶠ x in 𝓝[≠] p, σ * f p < σ * f x := by
  obtain ⟨i, e, -, he, A, hA⟩ := hf.exists_isNormalChart hp
  have hform : ∀ l : Fin 3,
      morseForm i (EuclideanSpace.single l (1 : ℝ)) = morseSign i l := fun l => by
    simp [morseForm]
  have hsign : ∀ l : Fin 3, morseSign i l = σ := fun l => by
    have h1 := h (A.symm (EuclideanSpace.single l (1 : ℝ))) fun h0 => by
      simpa using congrArg A h0
    rw [hA, A.apply_symm_apply, hform] at h1
    rcases morseSign_eq_or i l with e | e <;> rcases hσ with rfl | rfl <;> rw [e] at h1 ⊢ <;>
      linarith
  have hlin : ∀ y : EuclideanSpace ℝ (Fin 3), linField i y = σ • y := fun y => by
    ext l
    rw [linField_apply, hsign, PiLp.smul_apply, smul_eq_mul]
  have hfe : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := contMDiffOn_iff_contDiffOn.1
    (ContMDiff.comp_contMDiffOn hf.1 (contMDiffOn_symm_of_mem_maximalAtlas he.mem_atlas))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target 0
    (he.map_center ▸ e.map_source he.mem_source)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [e.open_source.mem_nhds he.mem_source,
    (e.continuousAt he.mem_source).preimage_mem_nhds (t := Metric.ball 0 r)
      (by rw [he.map_center]; exact Metric.ball_mem_nhds _ hr)] with x hx hxr hne
  set y := e x
  have hy : y ≠ 0 := fun h0 => hne (e.injOn hx he.mem_source (h0.trans he.map_center.symm))
  set u : ℝ → ℝ := fun s => σ * (f ∘ e.symm) (s • y)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s • y ∈ e.target := fun s hs => hball (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) (mem_ball_zero_iff.1 hxr))
  have hu : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt u (σ * fderiv ℝ (f ∘ e.symm) (s • y) y) s := fun s hs =>
    ((((hfe.contDiffAt (e.open_target.mem_nhds (hmem s hs))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const y).congr_deriv (one_smul ℝ y)))).const_mul σ
  have hmono : StrictMonoOn u (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s hs => (hu s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hu s (Ioo_subset_Icc_self hs)).deriv]
    have hs' := hmem s (Ioo_subset_Icc_self hs)
    have h1 := he.fderiv_pos (e.symm (s • y)) (e.map_target hs') fun h0 => by
      have := congrArg e h0
      rw [e.right_inv hs', he.map_center, smul_eq_zero] at this
      exact this.elim hs.1.ne' hy
    rw [e.right_inv hs', hlin, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_left_comm] at h1
    exact pos_of_mul_pos_right h1 hs.1.le
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have hp' : e.symm 0 = p := he.map_center ▸ e.left_inv he.mem_source
  simpa [u, y, hp', e.left_inv hx] using h01

/-- In a chart, the field with components `(∂₀g, ρ ∂₁g, ρ ∂₂g)` for a weight `ρ` near a point. -/
theorem exists_weightedGradient {f : M.carrier → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) {x₀ : M.carrier} (hx₀ : x₀ ∈ φ.source)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ∃ W ∈ 𝓝 x₀, ∃ V : (x : M.carrier) → TangentSpace (𝓡 3) x,
      W ⊆ φ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M.carrier)) W ∧
      ∀ x ∈ W,
        let g : Fin 3 → ℝ := fun l =>
          fderiv ℝ (f ∘ φ.symm) (φ x) (EuclideanSpace.single l (1 : ℝ))
        differential (𝓡 3) (𝓡 3) φ x (V x) = !₂[g 0, ρ (φ x) * g 1, ρ (φ x) * g 2] ∧
          differential (𝓡 3) 𝓘(ℝ, ℝ) f x (V x) =
            g 0 ^ 2 + ρ (φ x) * (g 1 ^ 2 + g 2 ^ 2) ∧
          (IsCriticalPoint (𝓡 3) f x → V x = 0) ∧
          (¬IsCriticalPoint (𝓡 3) f x → ∃ l, g l ≠ 0) := by
  have hfφ : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target := contMDiffOn_iff_contDiffOn.1
    (ContMDiff.comp_contMDiffOn hf (contMDiffOn_symm_of_mem_maximalAtlas hφ))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hx₀))
  let c : ContDiffBump (φ x₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let G : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun l y =>
    c y * fderiv ℝ (f ∘ φ.symm) y (EuclideanSpace.single l (1 : ℝ))
  have hG : ∀ l, ContDiff ℝ ∞ (G l) := fun l => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ φ.target
    · exact c.contDiffAt.mul
        ((((hfφ.fderiv_of_isOpen φ.open_target (m := ∞) (by simp)).contDiffAt
          (φ.open_target.mem_nhds hy))).clm_apply contDiffAt_const)
    · have hy' : y ∉ tsupport (c : EuclideanSpace ℝ (Fin 3) → ℝ) := by
        rw [c.tsupport_eq]
        exact fun h => hy (hball h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy'] with u hu
      simp [G, hu]
  obtain ⟨V, hV, hVd⟩ := exists_chartField hφ
    (v := fun y => !₂[G 0 y, ρ y * G 1 y, ρ y * G 2 y])
    (contDiff_euclidean.2 fun l => by
      fin_cases l <;> simp <;> first | exact hG 0 | exact hρ.mul (hG 1) | exact hρ.mul (hG 2))
  refine ⟨φ.source ∩ φ ⁻¹' Metric.closedBall (φ x₀) (r / 2),
    inter_mem (φ.open_source.mem_nhds hx₀) ((φ.continuousAt hx₀).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ (half_pos hr))), V, inter_subset_left,
    hV.mono inter_subset_left, fun x hx => ?_⟩
  intro g
  have hc1 : c (φ x) = 1 := c.one_of_mem_closedBall hx.2
  have hGg : ∀ l, G l (φ x) = g l := fun l => by simp [G, g, hc1]
  obtain ⟨hd, hdg⟩ := hVd x hx.1
  simp only [hGg] at hd hdg
  have hsum : ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (f ∘ φ.symm) (φ x) v = v 0 * g 0 + v 1 * g 1 + v 2 * g 2 := fun v => by
    have e : v = ∑ l, v l • EuclideanSpace.single l (1 : ℝ) := by
      ext m
      fin_cases m <;> simp [Fin.sum_univ_three]
    conv_lhs => rw [e]
    simp [Fin.sum_univ_three, g]
  have hzero : IsCriticalPoint (𝓡 3) f x ↔ fderiv ℝ (f ∘ φ.symm) (φ x) = 0 := by
    simpa using isCriticalPoint_iff_fderiv_extend_eq_zero hφ hx.1
      BoundarylessManifold.isInteriorPoint (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  refine ⟨hd, ?_, fun hc => ?_, fun hc => ?_⟩
  · rw [hdg f (hf.mdifferentiableAt (by simp)), hsum]
    simp
    ring
  · have hg : ∀ l, g l = 0 := fun l => by simp [g, hzero.1 hc]
    have h0 : (!₂[g 0, ρ (φ x) * g 1, ρ (φ x) * g 2] : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext l
      fin_cases l <;> simp [hg]
    exact ((mdifferentiable_chart hφ).mfderiv_bijective hx.1).1
      ((hd.trans h0).trans (map_zero (differential (𝓡 3) (𝓡 3) φ x)).symm)
  · by_contra! hg
    exact hc (hzero.2 (ContinuousLinearMap.ext fun v => by simp [hsum, hg]))

/-- A pseudo-gradient tangent to the knot, equal to a given tangent field on a closed set along
which this field increases the function. -/
theorem _root_.FloerAnalysis.IsKnotHeight.exists_tangent_eqOn
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {f : M.carrier → ℝ} (hf : IsKnotHeight K f) {L : Set M.carrier} (hL : IsClosed L)
    {X₀ : M.carrier → EuclideanSpace ℝ (Fin 3)}
    (hX₀ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X₀ x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hXL : ∀ x ∈ L, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X₀ x)) (hXK : IsTangentField K X₀) :
    ∃ X, IsPseudoGradient f X ∧ IsTangentField K X ∧ EqOn X X₀ L := by
  let t : (x : M.carrier) → Set (TangentSpace (𝓡 3) x) := fun x =>
    {v | (IsCriticalPoint (𝓡 3) f x → v = 0) ∧
      (¬IsCriticalPoint (𝓡 3) f x → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x v) ∧
      (∀ z, K z = x → v ∈ range (differential (𝓡 1) (𝓡 3) K z)) ∧ (x ∈ L → v = X₀ x)}
  have key : ∀ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 3)),
      A (a • u + b • v) = a • A u + b • A v := fun A a b u v => by simp
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab => by
    refine ⟨fun hx => ?_, fun hx => ?_, fun z hz => ?_, fun hx => ?_⟩
    · rw [hu.1 hx, hv.1 hx, smul_zero, smul_zero, add_zero]
    · exact lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hu.2.1 hx) (hv.2.1 hx) ha hb hab)
        (key _ a b u v).symm
    · obtain ⟨p, hp⟩ := hu.2.2.1 z hz
      obtain ⟨q, hq⟩ := hv.2.2.1 z hz
      refine ⟨a • p + b • q, ?_⟩
      subst hz
      rw [map_add, map_smul, map_smul, hp, hq]
      rfl
    · rw [hu.2.2.2 hx, hv.2.2.2 hx]
      exact Convex.combo_self hab _
  have hcl := (isCompact_range hK.isEmbedding.continuous).isClosed
  have hfs := hf.contMDiff
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := ⊤)
    (TangentSpace (𝓡 3) : M.carrier → Type _) t ht fun x₀ => by
    by_cases hxL : x₀ ∈ L
    · refine ⟨{y | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f y (X₀ y)},
        (isOpen_lt continuous_const (continuous_differential_apply hX₀ hfs)).mem_nhds
          (hXL x₀ hxL), fun y => X₀ y, hX₀.contMDiffOn,
        fun y hy => ⟨fun hc => ?_, fun _ => hy, fun z hz => hz ▸ hXK z, fun _ => rfl⟩⟩
      have h0 : differential (𝓡 3) 𝓘(ℝ, ℝ) f y (X₀ y) = 0 := DFunLike.congr_fun hc.2 (X₀ y)
      exact absurd h0 (show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f y (X₀ y) from hy).ne'
    by_cases hxK : x₀ ∈ range K
    · obtain ⟨q, rfl⟩ := hxK
      obtain ⟨φ, hφ⟩ := exists_isAxisChart hK q
      obtain ⟨W, hW, V, hWφ, hV, hVp⟩ := exists_weightedGradient hfs hφ.mem_atlas hφ.mem_source
        (ρ := fun y => y 1 ^ 2 + y 2 ^ 2)
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2))
      refine ⟨W ∩ Lᶜ, inter_mem hW (hL.isOpen_compl.mem_nhds hxL), V, hV.mono inter_subset_left,
        fun y hy => ?_⟩
      obtain ⟨hd, hdf, hzero, hne⟩ := hVp y hy.1
      have hys := hWφ hy.1
      refine ⟨hzero, fun hc => ?_, fun z hz => ?_, fun h => absurd h hy.2⟩
      · set g : Fin 3 → ℝ := fun l =>
          fderiv ℝ (f ∘ φ.symm) (φ y) (EuclideanSpace.single l (1 : ℝ)) with hg
        change differential (𝓡 3) 𝓘(ℝ, ℝ) f y (V y) =
          g 0 ^ 2 + ((φ y) 1 ^ 2 + (φ y) 2 ^ 2) * (g 1 ^ 2 + g 2 ^ 2) at hdf
        rw [hdf]
        by_cases h0 : g 0 = 0
        swap
        · positivity
        refine add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ?_ ?_)
        · -- off the axis
          by_contra! hle
          have h1 : (φ y) 1 = 0 ∧ (φ y) 2 = 0 := by
            constructor <;> nlinarith [sq_nonneg ((φ y) 1), sq_nonneg ((φ y) 2)]
          obtain ⟨z, rfl⟩ := (hφ.mem_range_iff y hys).2 ((perp_eq_zero_iff _).2 h1)
          have hz1 : z ≠ 1 := fun e => hc (e ▸ hf.source_critical)
          have hz2 : z ≠ -1 := fun e => hc (e ▸ hf.sink_critical)
          obtain ⟨u, hu⟩ := hf.deriv_ne_zero hK.isImmersion.contMDiff hz1 hz2
          set w := differential (𝓡 1) (𝓡 3) K z u
          obtain ⟨V₁, -, hV₁⟩ := exists_chartField hφ.mem_atlas
            (v := fun _ => differential (𝓡 3) (𝓡 3) φ (K z) w) contDiff_const
          obtain ⟨e1, e2⟩ := hV₁ _ hys
          have hV₁w : V₁ (K z) = w :=
            ((mdifferentiable_chart hφ.mem_atlas).mfderiv_bijective hys).1 e1
          refine hu ?_
          rw [← hV₁w, e2 f (hfs.mdifferentiableAt (by simp))]
          have hp := (mem_range_differential_iff_perp hK hφ.mem_atlas hφ.mem_range_iff hys w).1
            ⟨u, rfl⟩
          set v := differential (𝓡 3) (𝓡 3) φ (K z) w
          have hv : v = v 0 • EuclideanSpace.single 0 1 := by
            have := smul_single_add_perp v
            rw [hp, add_zero] at this
            exact this.symm
          rw [hv, map_smul, smul_eq_mul]
          exact mul_eq_zero_of_right _ h0
        · obtain ⟨l, hl⟩ := hne hc
          rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
          · exact absurd h0 hl
          · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
          · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
      · subst hz
        refine (mem_range_differential_iff_perp hK hφ.mem_atlas hφ.mem_range_iff hys _).2 ?_
        obtain ⟨h1, h2⟩ := (perp_eq_zero_iff _).1 ((hφ.mem_range_iff _ hys).1 ⟨z, rfl⟩)
        rw [hd]
        exact (perp_eq_zero_iff _).2 ⟨by simp [h1, h2], by simp [h1, h2]⟩
    · obtain ⟨W, hW, V, -, hV, hVp⟩ := exists_weightedGradient hfs
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x₀)) (mem_chart_source _ x₀)
        (ρ := fun _ => 1) contDiff_const
      refine ⟨W ∩ (range K)ᶜ ∩ Lᶜ,
        inter_mem (inter_mem hW (hcl.isOpen_compl.mem_nhds hxK)) (hL.isOpen_compl.mem_nhds hxL),
        V, hV.mono fun y hy => hy.1.1, fun y hy => ?_⟩
      obtain ⟨-, hdf, hzero, hne⟩ := hVp y hy.1.1
      refine ⟨hzero, fun hc => ?_, fun _ hz => absurd ⟨_, hz⟩ hy.1.2, fun h => absurd h hy.2⟩
      rw [hdf, one_mul]
      obtain ⟨l, hl⟩ := hne hc
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
      · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _))
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))
  exact ⟨fun x => s x, ⟨s.contMDiff, fun x => (hs x).1, fun x => (hs x).2.1⟩,
    fun z => (hs (K z)).2.2.1 z rfl, fun x => (hs x).2.2.2⟩

/-- A function adapted to a knot has a pseudo-gradient tangent to it. -/
theorem _root_.FloerAnalysis.IsKnotHeight.exists_tangent
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {f : M.carrier → ℝ} (hf : IsKnotHeight K f) :
    ∃ X, IsPseudoGradient f X ∧ IsTangentField K X :=
  (hf.exists_tangent_eqOn hK isClosed_empty
    (X₀ := fun _ => (0 : EuclideanSpace ℝ (Fin 3)))
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M.carrier → Type _))
    (fun _ h => h.elim) fun _ => ⟨0, map_zero _⟩).imp fun _ h => ⟨h.1, h.2.1⟩

end FloerAnalysis.KnotSplit

end
