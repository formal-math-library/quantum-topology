/-
Bends of a side away from the knot: they exist, follow moves and can be brought to one side.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Canon.Bridge.Proofs.Heegaard.Stable.TubeModel
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed

/-!
# Bends away from a knot

The frontier of a side relative to a knot meets the knot in finitely many points, so it stays
connected without them and any of its other points is moved to any other one by flows which keep
the side and the knot. So a bend in a chart off the knot exists, it follows the moves keeping
the knot, and of two such bends the second can be moved into a chart beside the first: then both
together are a bend of each.

## Main definitions

* `FloerAnalysis.MOV.IsBendChart K U V ψ`: the chart of a bend off `K`;
* `FloerAnalysis.MOV.IsMoveKeeping K U h`: a move of `U` which keeps `K`.

## Main results

* `FloerAnalysis.MOV.IsKnotSide.exists_bendOff`: existence;
* `FloerAnalysis.MOV.IsBendOff.follow`: bends follow moves;
* `FloerAnalysis.MOV.IsKnotSide.exists_common`: a common bend of two bends.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon Canon.BirthModel Bridge.Stable
open Bridge.HeegaardStable (modelCoord contDiff_modelCoord contDiff_modelCoord_symm
  modelCoord_apply)

variable {M : ClosedOrientedManifold 3} {K U V : Set M.carrier}
  {ψ : OpenPartialHomeomorph M.carrier Space}

/-! ### Moves keeping a set -/

/-- A set kept by flows is moved by them to itself alone. -/
theorem IsFlowMovableKeeping.eq_of_self {W : Set M.carrier} (h : IsFlowMovableKeeping K K W) :
    W = K := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨φ, Y, -, -, hK, rfl⟩ := hs
    rw [ih, hK]

/-- The diffeomorphism keeps `U` and carries every set to one to which flows keeping `K` move
it. -/
def IsMoveKeeping (K U : Set M.carrier) (h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) : Prop :=
  h '' U = U ∧ ∀ A : Set M.carrier, IsFlowMovableKeeping K A (h '' A)

/-- A move keeping a set carries it to itself. -/
theorem IsMoveKeeping.image_eq {h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hh : IsMoveKeeping K U h) : h '' K = K :=
  (hh.2 K).eq_of_self

/-- The identity is a move. -/
theorem IsMoveKeeping.refl (K U : Set M.carrier) :
    IsMoveKeeping K U (Diffeomorph.refl (𝓡 3) M.carrier ∞) :=
  ⟨by simp, fun A => by rw [Diffeomorph.coe_refl, image_id]; exact .refl K A⟩

/-- Moves compose. -/
theorem IsMoveKeeping.trans {h k : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hh : IsMoveKeeping K U h) (hk : IsMoveKeeping K U k) : IsMoveKeeping K U (h.trans k) := by
  refine ⟨?_, fun A => ?_⟩
  · rw [Diffeomorph.coe_trans, image_comp, hh.1, hk.1]
  · rw [Diffeomorph.coe_trans, image_comp]
    exact (hh.2 A).trans (hk.2 _)

/-- The inverse of a move is one. -/
theorem IsMoveKeeping.symm {h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hh : IsMoveKeeping K U h) : IsMoveKeeping K U h.symm := by
  refine ⟨?_, fun A => .symm ?_⟩
  · conv_lhs => rw [← hh.1]
    simp [image_image]
  · simpa [image_image] using hh.2 (h.symm '' A)

/-- A compactly supported field in a chart off `K`, changing a function which is negative
exactly on `U` by a multiple of itself, gives a move keeping `K`. -/
theorem exists_isMoveKeeping_of_field {e : OpenPartialHomeomorph M.carrier Space}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) (hdis : Disjoint e.source K)
    {w : Space → Space} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwe : tsupport w ⊆ e.target) {g : ℝ → (Space ≃ₘ[ℝ] Space)} (hg0 : ∀ y, g 0 y = y)
    (hgd : ∀ y t, HasDerivAt (fun r => g r y) (w (g t y)) t)
    (hgfix : ∀ t, ∀ y ∉ tsupport w, g t y = y) {L a : Space → ℝ} (hL : Differentiable ℝ L)
    (ha : Continuous a) (hLw : ∀ y, fderiv ℝ L y (w y) = a y * L y)
    (hUe : ∀ x ∈ e.source, x ∈ U ↔ L (e x) < 0) :
    ∃ h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, IsMoveKeeping K U h ∧
      ∀ y ∈ e.target, h (e.symm y) = e.symm (g 1 y) := by
  obtain ⟨h₀, hh₀, hh₀e, -⟩ := exists_isMove_of_field he hw hwc hwe hg0 hgd hgfix hL ha hLw hUe
  set X := MorseDynamics.chartPush e w
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier) :=
    MorseDynamics.contMDiff_chartPush he hw hwe hwc fun y hy => image_eq_zero_of_notMem_tsupport hy
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX
  have hout : ∀ x ∉ e.source, ∀ t, φ t x = x := fun x hx =>
    hφ.eq_self_of_field_eq_zero hX (by simp [X, MorseDynamics.chartPush, hx])
  have hcurve : ∀ y ∈ e.target, φ 1 (e.symm y) = e.symm (g 1 y) := fun y hy => by
    have hmem : ∀ r, g r y ∈ e.target := fun r => by
      by_contra hr
      have hfix := hgfix r _ fun hs => hr (hwe hs)
      exact hr (by rwa [(g r).injective hfix])
    have hc := MorseDynamics.isMIntegralCurveOn_symm_comp he (X := X) (W := w)
      (c := fun r => g r y) (s := univ) (fun r _ => hmem r)
      (fun r _ => by
        rw [MorseDynamics.differential_chartPush he w (e.map_target (hmem r)),
          e.right_inv (hmem r)])
      fun r _ => (hgd y r).hasDerivWithinAt
    refine congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hX.of_le (by simp)) (hφ.isIntegralCurve (e.symm y))
      (isMIntegralCurve_iff_isMIntegralCurveOn.2 hc) ?_) 1
    simp [hφ.map_zero, hg0]
  have hU : ∀ x, φ 1 x ∈ U ↔ x ∈ U := fun x => by
    by_cases hx : x ∈ e.source
    · have hxe : φ 1 x = h₀ x := by
        have h1 := hcurve _ (e.map_source hx)
        have h2 := hh₀e _ (e.map_source hx)
        rw [e.left_inv hx] at h1 h2
        rw [h1, h2]
      rw [hxe]
      conv_lhs => rw [← hh₀.1]
      exact h₀.injective.mem_set_image
    · rw [hout x hx 1]
  have hK : ∀ t, φ t '' K = K := fun t =>
    (image_congr fun x hx => hout x (disjoint_right.1 hdis hx) t).trans (image_id' K)
  refine ⟨hφ.timeDiffeo 1, ⟨?_, fun A => .single ⟨φ, X, hX, hφ, hK, rfl⟩⟩, hcurve⟩
  refine Subset.antisymm (image_subset_iff.2 fun x hx => (hU x).2 hx) fun x hx =>
    ⟨φ (-1) x, (hU _).1 ?_, hφ.apply_neg 1 x⟩
  rwa [hφ.apply_neg]

/-- The ball of a chart off `K` in which `U` is the negative side of the model without critical
points is moved, keeping `K`, into any neighbourhood of its centre, multiplying the model by a
constant. -/
theorem exists_isMoveKeeping_shrink {r : ℝ}
    (he : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) (hdis : Disjoint ψ.source K)
    (hr : 0 ≤ r) (hball : closedBall 0 r ⊆ ψ.target)
    (hUe : ∀ x ∈ ψ.source, x ∈ U ↔ flat 1 (-1) (ψ x) < 0) {N : Set M.carrier}
    (hN : N ∈ 𝓝 (ψ.symm 0)) :
    ∃ h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, IsMoveKeeping K U h ∧
      h '' (ψ.symm '' closedBall 0 r) ⊆ N ∧
      ∃ k, 0 < k ∧ ∀ y ∈ closedBall 0 r, h (ψ.symm y) ∈ ψ.source ∧
        flat 1 (-1) (ψ (h (ψ.symm y))) = k * flat 1 (-1) y := by
  obtain ⟨ε, hε, hεN⟩ :=
    Metric.mem_nhds_iff.1 ((ψ.symm.continuousAt (hball (mem_closedBall_self hr))) hN)
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hχs⟩ := exists_cutoff_ball ψ.open_target hball
  set T : ℝ := (r ^ 2 + 1) / ε ^ 2
  have hT : 0 ≤ T := by positivity
  set w : Space → Space := fun p => (T * χ p) • contraction p
  have hw : ContDiff ℝ ∞ w := (contDiff_const.mul hχ).smul contDiff_contraction
  have hws : tsupport w ⊆ tsupport χ := closure_mono fun p hp h => hp (by simp [w, h])
  have hwc : HasCompactSupport w := hχc.of_isClosed_subset (isClosed_tsupport w) hws
  obtain ⟨g, -, hg0, -, hgd, hgfix, -⟩ :=
    FurtherProofs.SmallFacts.exists_fieldFlow hw hwc
  obtain ⟨h, hh, hhe⟩ := exists_isMoveKeeping_of_field he hdis hw hwc (hws.trans hχs) hg0 hgd
    hgfix (L := flat 1 (-1)) (a := fun p => -2 * (T * χ p))
    ((contDiff_flat 1 (-1)).differentiable (by simp))
    (continuous_const.mul (continuous_const.mul hχ.continuous))
    (fun p => by simp only [w, map_smul, fderiv_flat_contraction, smul_eq_mul]; ring) hUe
  have hval' : ∀ y s, inner ℝ (g s y) (w (g s y)) ≤
      -(2 / 3) * (T * χ (g s y) * ‖g s y‖ ^ 2) := fun y s => by
    rw [show inner ℝ (g s y) (w (g s y)) = _ from real_inner_smul_right _ _ _]
    nlinarith [mul_le_mul_of_nonneg_left (inner_contraction_le (g s y))
      (mul_nonneg hT (hχ0 (g s y)))]
  have hanti' : ∀ y, Antitone fun s => ‖g s y‖ ^ 2 := fun y => antitone_of_hasDerivAt_nonpos
    (fun s => (hgd y s).norm_sq) fun s => by
      have : 0 ≤ T * χ (g s y) * ‖g s y‖ ^ 2 := by
        have := mul_nonneg hT (hχ0 (g s y)); positivity
      show 2 * inner ℝ (g s y) (w (g s y)) ≤ 0
      linarith [hval' y s]
  refine ⟨h, hh, ?_, Real.exp (-2 * T), Real.exp_pos _, fun y hy => ?_⟩
  swap
  · -- in the ball the model decreases at the rate `2 T`
    have hin : ∀ s, 0 ≤ s → g s y ∈ closedBall 0 r := fun s hs => mem_closedBall_zero_iff.2 <|
      le_of_pow_le_pow_left₀ two_ne_zero hr ((hanti' y hs).trans (by
        show ‖g 0 y‖ ^ 2 ≤ r ^ 2
        rw [hg0]
        exact pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.1 hy) 2))
    rw [hhe y (hball hy)]
    have hy1 := hball (hin 1 zero_le_one)
    refine ⟨ψ.map_target hy1, ?_⟩
    rw [ψ.right_inv hy1]
    have hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.exp (2 * T * s) * flat 1 (-1) (g s y)) 0 s := fun s hs => by
      have h1 := (((contDiff_flat 1 (-1)).differentiable (by simp) (g s y)).hasFDerivAt
        ).comp_hasDerivAt s (hgd y s)
      refine ((((hasDerivAt_id s).const_mul (2 * T)).exp).mul h1).congr_deriv ?_
      simp only [w, map_smul, fderiv_flat_contraction, smul_eq_mul, hχ1 _ (hin s hs.1)]
      simp
      ring
    have h2 := constant_of_has_deriv_right_zero
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1
      (right_mem_Icc.2 zero_le_one)
    simp only [mul_one, mul_zero, Real.exp_zero, one_mul, hg0] at h2
    rw [← h2, ← mul_assoc, ← Real.exp_add]
    simp
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rw [hhe y (hball hy)]
  refine hεN (mem_ball_zero_iff.2 ?_)
  -- the squared norm decreases at a definite rate as long as it is not small
  have hanti := hanti' y
  rw [mem_closedBall_zero_iff] at hy
  have hy2 : ‖g 0 y‖ ^ 2 ≤ r ^ 2 := by rw [hg0]; exact pow_le_pow_left₀ (norm_nonneg y) hy 2
  have hfast : AntitoneOn (fun s => ‖g s y‖ ^ 2 + 4 / 3 * (r ^ 2 + 1) * s)
      (Icc 0 1) ∨ ‖g 1 y‖ < ε := by
    by_contra! hcon
    refine hcon.1 (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun s _ => (((hgd y s).norm_sq.add ((hasDerivAt_id s).const_mul
        (4 / 3 * (r ^ 2 + 1))))).continuousAt.continuousWithinAt)
      (fun s _ => ((hgd y s).norm_sq.add ((hasDerivAt_id s).const_mul
        (4 / 3 * (r ^ 2 + 1)))).hasDerivWithinAt) fun s hs => ?_)
    rw [interior_Icc] at hs
    have hin : χ (g s y) = 1 := hχ1 _ (mem_closedBall_zero_iff.2
      (le_of_pow_le_pow_left₀ two_ne_zero hr ((hanti hs.1.le).trans hy2)))
    have hge : ε ^ 2 ≤ ‖g s y‖ ^ 2 :=
      (pow_le_pow_left₀ hε.le hcon.2 2).trans (hanti hs.2.le)
    have h1 := hval' y s
    rw [hin, mul_one] at h1
    have h2 : T * ε ^ 2 = r ^ 2 + 1 := div_mul_cancel₀ _ (pow_ne_zero 2 hε.ne')
    nlinarith [mul_le_mul_of_nonneg_left hge hT]
  rcases hfast with hfast | hfast
  · have h1 := hfast (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [mul_one, mul_zero, add_zero] at h1
    nlinarith [sq_nonneg ‖g 1 y‖, sq_nonneg r]
  · exact hfast

/-! ### The frontier -/

/-- A point of the frontier of a flat side off a closed set is moved, keeping the set, to every
nearby point of the frontier. -/
theorem eventually_exists_isMoveKeeping (hK : IsClosed K) (hU : IsFlatSide U) {x : M.carrier}
    (hx : x ∈ frontier U) (hxK : x ∉ K) :
    ∀ᶠ y in 𝓝[frontier U] x,
      ∃ h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, IsMoveKeeping K U h ∧ h x = y := by
  obtain ⟨e₀, he₀, hxe₀, hex, hside₀⟩ := hU.2 x hx
  set e := e₀.restrOpen Kᶜ hK.isOpen_compl
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier := e.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas he₀).mono inter_subset_left)
    ((contMDiffOn_symm_of_mem_maximalAtlas he₀).mono inter_subset_left)
  have hxe : x ∈ e.source := ⟨hxe₀, hxK⟩
  have hex' : e x = 0 := hex
  have hside : ∀ y ∈ e.source, y ∈ U ↔ e y 0 < 0 := fun y hy => hside₀ y hy.1
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (hex' ▸ e.map_source hxe))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
    (e.open_source.mem_nhds hxe) ((e.continuousAt hxe).preimage_mem_nhds
      (show closedBall (0 : Space) r ∈ 𝓝 (e x) from hex' ▸ closedBall_mem_nhds _ hr)))]
    with y hyU hy
  set q := e y
  have hq0 : q 0 = 0 :=
    apply_eq_zero_of_mem_frontier (L := fun p : Space => p 0) (by fun_prop) hside hy.1 hyU
  obtain ⟨χ, hχ, hχc, -, hχ1, hχs⟩ := exists_cutoff_ball e.open_target hball
  set w : Space → Space := fun p => χ p • q
  have hw : ContDiff ℝ ∞ w := hχ.smul contDiff_const
  have hws : tsupport w ⊆ tsupport χ := closure_mono fun p hp h => hp (by simp [w, h])
  have hwc : HasCompactSupport w := hχc.of_isClosed_subset (isClosed_tsupport w) hws
  obtain ⟨g, -, hg0, -, hgd, hgfix, hguniq⟩ :=
    FurtherProofs.SmallFacts.exists_fieldFlow hw hwc
  obtain ⟨h, hh, hhe⟩ := exists_isMoveKeeping_of_field he
    (disjoint_left.2 fun z hz => hz.2) hw hwc (hws.trans hχs) hg0 hgd hgfix
    (L := fun p => p 0) (a := fun _ => 0)
    ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).differentiable) continuous_const (fun p => by
      rw [show (fun p : Space => p 0) = (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) from rfl,
        ContinuousLinearMap.fderiv]
      simp [w, hq0]) hside
  refine ⟨h, hh, ?_⟩
  have hc := hguniq (fun s => s • q) 1 zero_le_one fun s hs => by
    have h1 : χ (s • q) = 1 := hχ1 _ (mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg q) hs.2).trans (mem_closedBall_zero_iff.1 hy.2)))
    simpa [w, h1] using (hasDerivAt_id s).smul_const q
  simp only [zero_smul, one_smul] at hc
  have h2 := hhe _ (e.map_source hxe)
  rwa [e.left_inv hxe, hex', hc, e.left_inv hy.1] at h2

/-- The frontier of a flat side stays connected without finitely many points, and none of its
points is isolated from the others. -/
theorem isPreconnected_frontier_sdiff (hU : IsFlatSide U) {P : Set M.carrier} (hP : P.Finite) :
    IsPreconnected (frontier U \ P) ∧ ∀ x ∈ frontier U, x ∈ closure (frontier U \ P) := by
  set S := frontier U
  -- about every point of the frontier the other points lie in one connected set
  have hloc : ∀ x ∈ S, ∃ W, IsOpen W ∧ x ∈ W ∧ x ∈ closure (S \ P) ∧
      ∀ a ∈ W ∩ (S \ P), ∀ b ∈ W ∩ (S \ P),
        ∃ t ⊆ S \ P, a ∈ t ∧ b ∈ t ∧ IsPreconnected t := by
    intro x hx
    obtain ⟨e, -, hxe, hex, hside⟩ := hU.2 x hx
    have hPx : (P \ {x})ᶜ ∈ 𝓝 x :=
      (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have h0 : e.symm 0 = x := by rw [← hex, e.left_inv hxe]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (e.open_target.mem_nhds (hex ▸ e.map_source hxe))
      ((e.symm.continuousAt (hex ▸ e.map_source hxe)).preimage_mem_nhds
        (show (P \ {x})ᶜ ∈ 𝓝 (e.symm 0) from h0.symm ▸ hPx)))
    set polar : ℝ × ℝ → Space := fun q => !₂[0, q.1 * Real.cos q.2, q.1 * Real.sin q.2]
    have hnorm : ∀ q, ‖polar q‖ ^ 2 = q.1 ^ 2 := fun q => by
      simp [polar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      nlinarith [Real.sin_sq_add_cos_sq q.2]
    have hmem : ∀ q ∈ Ioo 0 r ×ˢ univ, polar q ∈ ball 0 r ∧ polar q ≠ 0 := fun q hq => by
      refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
      · nlinarith [hnorm q, norm_nonneg (polar q), hq.1.1, hq.1.2]
      · have := hnorm q
        rw [h, norm_zero] at this
        nlinarith [hq.1.1]
    set T := (fun q => e.symm (polar q)) '' (Ioo 0 r ×ˢ univ)
    have hTS : T ⊆ S \ P := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨hb, hne⟩ := hmem q hq
      obtain ⟨ht, hnP⟩ := hball hb
      refine ⟨mem_frontier_of_apply_eq_zero hside (e.map_target ht)
        (by rw [e.right_inv ht]; simp [polar]), fun hmP => hnP ⟨hmP, fun hxq => hne ?_⟩⟩
      rw [← e.right_inv ht, show e.symm (polar q) = x from hxq, hex]
    have hTc : IsPreconnected T :=
      (isPreconnected_Ioo.prod isPreconnected_univ).image _ (e.continuousOn_symm.comp
        ((show Continuous polar by fun_prop).continuousOn) fun q hq => (hball (hmem q hq).1).1)
    have hxT : x ∈ closure T := by
      refine mem_closure_of_tendsto (f := fun ρ => e.symm (polar (ρ, 0)))
        (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · have : Tendsto (fun ρ : ℝ => polar (ρ, 0)) (𝓝 0) (𝓝 0) :=
          (show Continuous fun ρ : ℝ => polar (ρ, 0) by fun_prop).tendsto' 0 0
            (by ext l; fin_cases l <;> simp [polar])
        exact (h0 ▸ ((e.symm.continuousAt (hex ▸ e.map_source hxe)).tendsto.comp this)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)]
          with ρ h1 h2 using mem_image_of_mem _ ⟨⟨h1, h2⟩, mem_univ _⟩
    refine ⟨e.source ∩ e ⁻¹' ball 0 r, e.isOpen_inter_preimage isOpen_ball,
      ⟨hxe, by simpa [hex] using hr⟩, closure_mono hTS hxT, fun a ha b hb => ?_⟩
    have hcl : ∀ y ∈ (e.source ∩ e ⁻¹' ball 0 r) ∩ (S \ P), y ∈ closure T := by
      rintro y ⟨⟨hye, hyr⟩, hyS, -⟩
      by_cases hy0 : e y = 0
      · rwa [← e.left_inv hye, hy0, h0]
      refine subset_closure ⟨(‖e y‖, Complex.arg ⟨e y 1, e y 2⟩), ⟨⟨norm_pos_iff.2 hy0,
        mem_ball_zero_iff.1 hyr⟩, mem_univ _⟩, ?_⟩
      have h00 : e y 0 = 0 :=
        apply_eq_zero_of_mem_frontier (L := fun p : Space => p 0) (by fun_prop) hside hye hyS
      have hn : ‖(⟨e y 1, e y 2⟩ : ℂ)‖ = ‖e y‖ := by
        rw [Complex.norm_def, EuclideanSpace.norm_eq, Complex.normSq_mk]
        simp [Fin.sum_univ_three, h00, sq]
      show e.symm (polar _) = y
      conv_rhs => rw [← e.left_inv hye]
      refine congrArg e.symm ?_
      ext l
      fin_cases l
      · simp [polar, h00]
      · simpa [polar, hn] using Complex.norm_mul_cos_arg (⟨e y 1, e y 2⟩ : ℂ)
      · simpa [polar, hn] using Complex.norm_mul_sin_arg (⟨e y 1, e y 2⟩ : ℂ)
    refine ⟨T ∪ {a, b}, union_subset hTS (insert_subset ha.2 (singleton_subset_iff.2 hb.2)),
      .inr (mem_insert a _), .inr (mem_insert_of_mem a rfl), hTc.subset_closure
        subset_union_left (union_subset subset_closure
          (insert_subset (hcl a ha) (singleton_subset_iff.2 (hcl b hb))))⟩
  choose W hWo hxW hcl hW using hloc
  refine ⟨isPreconnected_of_forall_pair fun p hp q hq => ?_, hcl⟩
  have key := hU.1.induction₂ (fun x y => ∀ᶠ z in 𝓝[S \ P] x ×ˢ 𝓝[S \ P] y,
    ∃ t ⊆ S \ P, z.1 ∈ t ∧ z.2 ∈ t ∧ IsPreconnected t) ?_ ?_ ?_ hp.1 hq.1
  · obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 key
    exact hAB (mk_mem_prod (mem_of_mem_nhdsWithin hp hA) (mem_of_mem_nhdsWithin hq hB))
  · intro x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hWo x hx).mem_nhds (hxW x hx))] with y hy
    have hn : ∀ z ∈ W x hx, W x hx ∩ (S \ P) ∈ 𝓝[S \ P] z := fun z hz =>
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds ((hWo x hx).mem_nhds hz)) self_mem_nhdsWithin
    filter_upwards [prod_mem_prod (hn x (hxW x hx)) (hn y hy)] with z hz
    exact hW x hx _ hz.1 _ hz.2
  · intro x y z hx hy hz hxy hyz
    have : (𝓝[S \ P] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl y hy)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hxy
    obtain ⟨B', hB', C, hC, hBC⟩ := mem_prod_iff.1 hyz
    obtain ⟨b, hb, hb'⟩ := Filter.nonempty_of_mem (Filter.inter_mem hB hB')
    filter_upwards [prod_mem_prod hA hC] with c hc
    obtain ⟨t, ht, hat, hbt, htc⟩ := hAB (mk_mem_prod hc.1 hb)
    obtain ⟨t', ht', hbt', hct', htc'⟩ := hBC (mk_mem_prod hb' hc.2)
    exact ⟨t ∪ t', union_subset ht ht', .inl hat, .inr hct', htc.union b hbt hbt' htc'⟩
  · intro x y hx hy hxy
    exact (tendsto_snd.prodMk tendsto_fst).eventually hxy |>.mono
      fun c ⟨t, ht, h1, h2, h3⟩ => ⟨t, ht, h2, h1, h3⟩

/-- Moves keeping a closed set carry any point of the frontier off it to any other one, when
the set meets the frontier in finitely many points. -/
theorem exists_isMoveKeeping_apply_eq (hK : IsClosed K) (hU : IsFlatSide U)
    (hfin : (frontier U ∩ K).Finite) {p q : M.carrier} (hp : p ∈ frontier U \ K)
    (hq : q ∈ frontier U \ K) :
    ∃ h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, IsMoveKeeping K U h ∧ h p = q := by
  have hc := (isPreconnected_frontier_sdiff hU hfin).1
  rw [sdiff_self_inter] at hc
  refine hc.induction₂
    (fun x y => ∃ h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, IsMoveKeeping K U h ∧ h x = y)
    (fun x hx => (eventually_exists_isMoveKeeping hK hU hx.1 hx.2).filter_mono
      (nhdsWithin_mono x sdiff_subset)) ?_ ?_ hp hq
  · rintro x y z - - - ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩
    exact ⟨h.trans k, hh.trans hk, rfl⟩
  · rintro x y - - ⟨h, hh, rfl⟩
    exact ⟨h.symm, hh.symm, h.symm_apply_apply x⟩

/-- A side relative to a knot is flat and its frontier meets the knot in finitely many points,
with points off it. -/
theorem IsKnotSide.isFlatSide {K : Circle → M.carrier} {U : Set M.carrier} (hU : IsKnotSide K U) :
    IsFlatSide U ∧ (frontier U ∩ range K).Finite ∧ (frontier U \ range K).Nonempty := by
  obtain ⟨N, hc, hN⟩ := hU
  induction hN with
  | refl =>
    have hflat := isFlatSide_lowSide N
    have hfr := N.middle.isSideCollar.frontier_eq
    have hfin : (frontier N.middle.lowSide ∩ range K).Finite := by
      refine ((toFinite {N.middle.upperFoot K, N.middle.lowerFoot K}).image
        fun y => N.middle.collar (y, 0)).subset ?_
      rintro z ⟨hz, hzK⟩
      rw [hfr] at hz
      obtain ⟨⟨y, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := hz
      exact ⟨y, (N.middle.collar_mem_range_iff hc y 0).1 hzK, rfl⟩
    refine ⟨hflat, hfin, ?_⟩
    have hmem : N.middle.collar (N.middle.upperFoot K, 0) ∈ frontier N.middle.lowSide := by
      rw [hfr]
      exact ⟨(_, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    refine nonempty_iff_ne_empty.2 fun h0 => ?_
    have := (isPreconnected_frontier_sdiff hflat hfin).2 _ hmem
    rw [sdiff_self_inter, h0, closure_empty] at this
    exact this
  | @tail A B _ hs ih =>
    obtain ⟨φ, Y, -, hφ, hK, rfl⟩ := hs
    obtain ⟨hflat, hfin, hne⟩ := ih
    set e := hφ.timeDiffeo 1
    have hf : frontier (φ 1 '' A) = φ 1 '' frontier A := (e.toHomeomorph.image_frontier A).symm
    have hi : Injective (φ 1) := e.injective
    refine ⟨hflat.image e, ?_, ?_⟩
    · rw [hf, ← hK 1, ← image_inter hi]
      exact hfin.image _
    · rw [hf, ← hK 1, ← image_sdiff hi]
      exact hne.image _

/-! ### Bends -/

/-- The chart `ψ` misses `K` and bends `U` to `V`. -/
def IsBendChart (K U V : Set M.carrier) (ψ : OpenPartialHomeomorph M.carrier Space) : Prop :=
  ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier ∧ closedBall 0 128 ⊆ ψ.target ∧
    (∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0)) ∧
    (∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U)) ∧ Disjoint ψ.source K

/-- A bend off a set is a bend in some such chart. -/
theorem isBendOff_iff_exists_isBendChart : IsBendOff K U V ↔ ∃ ψ, IsBendChart K U V ψ :=
  Iff.rfl

/-- A diffeomorphism keeping the set carries the chart of a bend along. -/
theorem IsBendChart.image (h : IsBendChart K U V ψ)
    (e : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (hK : e '' K = K) :
    IsBendChart K (e '' U) (e '' V)
      (e.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ) := by
  obtain ⟨hψ, hball, hin, hout, hdis⟩ := h
  set ψ' := e.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ
  have hmem : ∀ (S : Set M.carrier) x, x ∈ e '' S ↔ e.symm x ∈ S := fun S x =>
    e.toHomeomorph.image_eq_preimage_symm S ▸ Iff.rfl
  refine ⟨ψ'.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hψ).comp e.symm.contMDiff.contMDiffOn fun x hx => hx.2)
      (e.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono fun y hy => hy.1)),
    by simpa [ψ'] using hball, fun x hx => ?_, fun x hx => ?_,
    disjoint_left.2 fun x hx hxK => ?_⟩
  · rw [hmem, hmem]
    exact hin _ hx.2
  · rw [hmem, hmem]
    exact hout _ fun hxs => hx ⟨trivial, hxs⟩
  · rw [← hK, hmem] at hxK
    exact disjoint_left.1 hdis hx.2 hxK

/-- The chart of a bend may be cut down to any open set about its ball. -/
theorem IsBendChart.restrOpen (h : IsBendChart K U V ψ) {O : Set M.carrier} (hO : IsOpen O)
    (hball : ψ.symm '' closedBall 0 128 ⊆ O) : IsBendChart K U V (ψ.restrOpen O hO) := by
  obtain ⟨hψ, hb, hin, hout, hdis⟩ := h
  refine ⟨(ψ.restrOpen O hO).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hψ).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono inter_subset_left),
    fun y hy => ⟨hb hy, hball ⟨y, hy, rfl⟩⟩, fun x hx => hin x hx.1, fun x hx => ?_,
    hdis.mono_left inter_subset_left⟩
  refine mem_iff_of_notMem_core hin hout fun hxs => le_of_not_gt fun hlt => hx ⟨hxs, hball ?_⟩
  exact ⟨ψ x, mem_closedBall_zero_iff.2 (by linarith), ψ.left_inv hxs⟩

/-- A diffeomorphism keeping the set carries bends off it to bends off it. -/
theorem IsBendOff.image (h : IsBendOff K U V) (e : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hK : e '' K = K) : IsBendOff K (e '' U) (e '' V) :=
  let ⟨_, hψ⟩ := isBendOff_iff_exists_isBendChart.1 h
  ⟨_, hψ.image e hK⟩

/-- A bend off a set follows the moves keeping it. -/
theorem IsBendOff.follow {U' : Set M.carrier} (h : IsBendOff K U V)
    (hU : IsFlowMovableKeeping K U U') :
    ∃ V', IsBendOff K U' V' ∧ IsFlowMovableKeeping K V V' := by
  induction hU with
  | refl => exact ⟨V, h, .refl K V⟩
  | tail _ hs ih =>
    obtain ⟨V', hV', hm⟩ := ih
    obtain ⟨φ, Y, hY, hφ, hK, rfl⟩ := hs
    exact ⟨φ 1 '' V', hV'.image (hφ.timeDiffeo 1) (hK 1),
      hm.trans (.single ⟨φ, Y, hY, hφ, hK, rfl⟩)⟩

/-- A flat side has, in every open set which meets its frontier and misses `K`, the chart of a
bend off `K`. -/
theorem exists_isBendChart_within {K U : Set M.carrier} (hflat : IsFlatSide U) {x : M.carrier}
    (hx : x ∈ frontier U) {O : Set M.carrier} (hO : IsOpen O) (hxO : x ∈ O)
    (hKO : Disjoint O K) : ∃ V ψ, IsBendChart K U V ψ ∧ ψ.source ⊆ O := by
  classical
  obtain ⟨e₀, he₀, hxe₀, hex, hside⟩ := hflat.2 x hx
  set e := e₀.restrOpen O hO
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier := e.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas he₀).mono inter_subset_left)
    ((contMDiffOn_symm_of_mem_maximalAtlas he₀).mono inter_subset_left)
  have h0 : (0 : Space) ∈ e.target := hex ▸ e.map_source ⟨hxe₀, hxO⟩
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (e.open_target.mem_nhds h0)
  set S : Space ≃L[ℝ] Space :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toContinuousLinearEquiv
  set A : Space ≃ₜ Space := modelCoord.trans S.toHomeomorph
  have hA : ContDiff ℝ ∞ A := S.contDiff.comp contDiff_modelCoord
  have hAs : ContDiff ℝ ∞ A.symm := contDiff_modelCoord_symm.comp S.symm.contDiff
  have hA0 : ∀ p, A p 0 = Bridge.HeegaardStable.scale * flat 1 (-1) p := fun p => by
    rw [← (modelCoord_apply p).2.2]
    simp [A, S, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
      Equiv.swap_apply_def]
  obtain ⟨R, hR⟩ := (((isCompact_closedBall (0 : Space) 128).image
    A.continuous).isBounded).subset_closedBall 0
  set l : ℝ := r / (|R| + 1)
  have hl : 0 < l := by positivity
  set Θ : Space ≃ₜ Space := A.trans (Homeomorph.smulOfNeZero l hl.ne')
  have hΘ : ∀ p, Θ p = l • A p := fun p => rfl
  set χ := e.transHomeomorph Θ.symm
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff he _
      (hAs.comp (contDiff_const_smul (l⁻¹))) (hA.const_smul l)
  have hsrc : χ.source = e.source := rfl
  have hU' : ∀ y ∈ χ.source, y ∈ U ↔ flat 1 (-1) (χ y) < 0 := fun y hy => by
    rw [hsrc] at hy
    have : e y 0 = l * (Bridge.HeegaardStable.scale * flat 1 (-1) (χ y)) := by
      rw [← hA0, show χ y = Θ.symm (e y) from rfl, ← smul_eq_mul, ← PiLp.smul_apply, ← hΘ,
        Θ.apply_symm_apply]
    rw [hside y hy.1, show e₀ y 0 = e y 0 from rfl, this]
    constructor <;> intro h <;> nlinarith [mul_pos hl Bridge.HeegaardStable.scale_pos]
  refine ⟨{y | (y ∈ χ.source ∧ height 1 (-1) 0 (χ y) < 0) ∨ (y ∉ χ.source ∧ y ∈ U)}, χ,
    ⟨hχ, fun p hp => hball ?_, fun y hy => ⟨hU' y hy, by simp [hy]⟩, fun y hy => by simp [hy],
      disjoint_left.2 fun y hy => disjoint_left.1 hKO hy.2⟩, fun y hy => hy.2⟩
  rw [mem_closedBall_zero_iff]
  show ‖Θ.symm.symm p‖ ≤ r
  have hAp : ‖A p‖ ≤ |R| + 1 := by
    have := mem_closedBall_zero_iff.1 (hR (mem_image_of_mem A hp))
    linarith [le_abs_self R]
  rw [Homeomorph.symm_symm, hΘ, norm_smul, Real.norm_of_nonneg hl.le]
  exact (mul_le_mul_of_nonneg_left hAp hl.le).trans (div_mul_cancel₀ _ (by positivity)).le

/-- A side relative to a knot has a bend off the knot. -/
theorem IsKnotSide.exists_bendOff {K : Circle → M.carrier} (hK : Continuous K)
    {U : Set M.carrier} (hU : IsKnotSide K U) : ∃ V, IsBendOff (range K) U V := by
  obtain ⟨hflat, -, x, hx, hxK⟩ := hU.isFlatSide
  obtain ⟨V, ψ, h, -⟩ := exists_isBendChart_within hflat hx
    (isCompact_range hK).isClosed.isOpen_compl hxK disjoint_compl_left
  exact ⟨V, isBendOff_iff_exists_isBendChart.2 ⟨ψ, h⟩⟩

/-- Two bends of a side off a knot have, up to moves keeping it, a common bend off it. -/
theorem IsKnotSide.exists_common {K : Circle → M.carrier} (hK : Continuous K)
    {U V₁ V₂ : Set M.carrier} (hU : IsKnotSide K U) (h₁ : IsBendOff (range K) U V₁)
    (h₂ : IsBendOff (range K) U V₂) :
    ∃ V W, IsFlowMovableKeeping (range K) V₂ V ∧ IsBendOff (range K) V₁ W ∧
      IsBendOff (range K) V W := by
  classical
  obtain ⟨hflat, hfin, -⟩ := hU.isFlatSide
  obtain ⟨ψ₁, h₁⟩ := isBendOff_iff_exists_isBendChart.1 h₁
  obtain ⟨ψ₂, h₂⟩ := isBendOff_iff_exists_isBendChart.1 h₂
  obtain ⟨hψ₁, hb₁, hin₁, hout₁, hd₁⟩ := h₁
  obtain ⟨hψ₂, hb₂, hin₂, hout₂, hd₂⟩ := h₂
  set C₁ := ψ₁.symm '' closedBall 0 128
  have hC₁ : IsCompact C₁ :=
    (isCompact_closedBall _ _).image_of_continuousOn (ψ₁.continuousOn_symm.mono hb₁)
  -- a point of the frontier off the first ball
  obtain ⟨δ, hδ, hδt⟩ :=
    (isCompact_closedBall (0 : Space) 128).exists_cthickening_subset_open ψ₁.open_target hb₁
  rw [cthickening_closedBall hδ.le (by norm_num)] at hδt
  set a : ℝ := √((128 + δ) ^ 2 / 2)
  set y₀ : Space := !₂[0, a, a]
  have hy₀n : ‖y₀‖ = 128 + δ := by
    have ha : a ^ 2 = (128 + δ) ^ 2 / 2 := Real.sq_sqrt (by positivity)
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero]
    simp [y₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ha]
  have hy₀t : y₀ ∈ ψ₁.target := hδt (mem_closedBall_zero_iff.2 (by linarith))
  set q := ψ₁.symm y₀
  have hq : q ∈ frontier U \ range K := ⟨(mem_frontier_iff_flat hψ₁ (fun x hx => (hin₁ x hx).1)
    (ψ₁.map_target hy₀t)).2 (by rw [ψ₁.right_inv hy₀t]; simp [flat, y₀]),
    disjoint_left.1 hd₁ (ψ₁.map_target hy₀t)⟩
  have hqC : q ∉ C₁ := by
    rintro ⟨y, hy, hyq⟩
    rw [ψ₁.symm.injOn (hb₁ hy) hy₀t hyq, mem_closedBall_zero_iff, hy₀n] at hy
    linarith
  have h0₂ : (0 : Space) ∈ ψ₂.target := hb₂ (mem_closedBall_self (by norm_num))
  have hp : ψ₂.symm 0 ∈ frontier U \ range K := ⟨(mem_frontier_iff_flat hψ₂
    (fun x hx => (hin₂ x hx).1) (ψ₂.map_target h0₂)).2 (by rw [ψ₂.right_inv h0₂]; simp [flat]),
    disjoint_left.1 hd₂ (ψ₂.map_target h0₂)⟩
  -- the second ball is moved off the first
  obtain ⟨h, hh, hhq⟩ :=
    exists_isMoveKeeping_apply_eq (isCompact_range hK).isClosed hflat hfin hp hq
  obtain ⟨k, hk, hkC, -⟩ := exists_isMoveKeeping_shrink hψ₂ hd₂ (by norm_num : (0 : ℝ) ≤ 128) hb₂
    (fun x hx => (hin₂ x hx).1) (N := h ⁻¹' C₁ᶜ)
    ((hC₁.isClosed.isOpen_compl.preimage h.continuous).mem_nhds (by
      show h (ψ₂.symm 0) ∉ C₁
      rwa [hhq]))
  set g := k.trans h
  have hg : IsMoveKeeping (range K) U g := hk.trans hh
  set C₂ := g '' (ψ₂.symm '' closedBall 0 128)
  have hC₂ : IsCompact C₂ :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ₂.continuousOn_symm.mono hb₂)).image
      g.continuous
  obtain ⟨O₁, O₂, hO₁, hO₂, hCO₁, hCO₂, hO⟩ :=
    SeparatedNhds.of_isCompact_isCompact hC₁ hC₂ (disjoint_left.2 fun x hx₁ hx₂ => by
      obtain ⟨z, hz, rfl⟩ := hx₂
      exact hkC ⟨z, hz, rfl⟩ hx₁)
  obtain ⟨χ₁, hχ₁, hs₁⟩ : ∃ χ, IsBendChart (range K) U V₁ χ ∧ χ.source ⊆ O₁ :=
    ⟨_, (IsBendChart.restrOpen ⟨hψ₁, hb₁, hin₁, hout₁, hd₁⟩ hO₁ hCO₁), inter_subset_right⟩
  have h₂' := (IsBendChart.image (K := range K) (U := U) (V := V₂)
    ⟨hψ₂, hb₂, hin₂, hout₂, hd₂⟩ g hg.image_eq).restrOpen hO₂ (by
      rintro _ ⟨y, hy, rfl⟩
      exact hCO₂ ⟨ψ₂.symm y, ⟨y, hy, rfl⟩, rfl⟩)
  rw [hg.1] at h₂'
  obtain ⟨χ₂, hχ₂, hs₂⟩ : ∃ χ, IsBendChart (range K) U (g '' V₂) χ ∧ χ.source ⊆ O₂ :=
    ⟨_, h₂', inter_subset_right⟩
  -- both bends at once
  obtain ⟨ha₁, hb₁', hi₁, ho₁, hk₁⟩ := hχ₁
  obtain ⟨ha₂, hb₂', hi₂, ho₂, hk₂⟩ := hχ₂
  have hne : ∀ x ∈ χ₁.source, x ∉ χ₂.source := fun x hx hx' =>
    disjoint_left.1 hO (hs₁ hx) (hs₂ hx')
  set W : Set M.carrier := {x | (x ∈ χ₁.source ∧ x ∈ V₁) ∨ (x ∉ χ₁.source ∧ x ∈ g '' V₂)}
  have hW₁ : ∀ x ∈ χ₁.source, (x ∈ W ↔ x ∈ V₁) := fun x hx => by simp [W, hx]
  have hW₂ : ∀ x ∉ χ₁.source, (x ∈ W ↔ x ∈ g '' V₂) := fun x hx => by simp [W, hx]
  refine ⟨g '' V₂, W, hg.2 V₂, ⟨χ₂, ha₂, hb₂', fun x hx => ?_, fun x hx => ?_, hk₂⟩,
    ⟨χ₁, ha₁, hb₁', fun x hx => ?_, fun x hx => hW₂ x hx, hk₁⟩⟩
  · have hn : x ∉ χ₁.source := fun h' => hne x h' hx
    exact ⟨(ho₁ x hn).trans (hi₂ x hx).1, (hW₂ x hn).trans (hi₂ x hx).2⟩
  · by_cases hx₁ : x ∈ χ₁.source
    · exact hW₁ x hx₁
    · exact (hW₂ x hx₁).trans ((ho₂ x hx).trans (ho₁ x hx₁).symm)
  · exact ⟨(ho₂ x (hne x hx)).trans (hi₁ x hx).1, (hW₁ x hx).trans (hi₁ x hx).2⟩

end FloerAnalysis.MOV

end
