/-
Creating a pair of zeros with opposite signs.
-/
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# New pairs of zeros

A map `F` of a finite-dimensional space to itself can be changed near an arc between two points so
as to have two more zeros, at the two points, at which the determinants of the derivatives have
opposite signs.  For a constant map this is done by a formula: the component along the value of the
map is replaced by `t ^ 2 - δ ^ 2` near the segment between the points, and the other components by
the coordinates.  In general the points are moved close together, off the zeros of `F`, and `F` is
made constant near them.

## Main results

* `EulerVect.exists_dipole_const`: the zeros of a constant map.
* `EulerVect.exists_dipole`: the zeros at two points of a connected open set.
-/

open Set Module Filter Metric
open scoped Topology ContDiff Manifold

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A pair of zeros of a constant map.**  A nonzero constant map can be changed in a ball around
`p` so as to have just two zeros, one of them at `p`, at which the determinants of the derivatives
have opposite signs. -/
theorem exists_dipole_const {v : E} (hv : v ≠ 0) (p : E) {R : ℝ} (hR : 0 < R) :
    ∃ q ∈ ball p R, q ≠ p ∧ ∃ D : E → E, ContDiff ℝ ∞ D ∧ (∀ x ∉ ball p R, D x = v) ∧
      (∀ x, D x = 0 ↔ x = p ∨ x = q) ∧ (fderiv ℝ D p).det < 0 ∧ 0 < (fderiv ℝ D q).det := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set δ : ℝ := R / (16 * ‖v‖) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδv : δ * ‖v‖ = R / 16 := by rw [hδ]; field_simp
  set m : E := p + δ • v with hm
  have hmp : dist m p = R / 16 := by
    rw [dist_eq_norm, hm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le, hδv]
  let η : ContDiffBump m := ⟨R / 8, R / 4, by positivity, by linarith⟩
  let c : ContDiffBump m := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let D : E → E := fun x => (1 - η x + η x * (l (x - m) ^ 2 - δ ^ 2)) • v +
    c x • (x - m - l (x - m) • v)
  have hη1 : ∀ x ∈ ball m (R / 8), η x = 1 := fun x hx =>
    η.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hc1 : ∀ x ∈ ball m (R / 8), c x = 1 := fun x hx =>
    c.one_of_mem_closedBall (closedBall_subset_closedBall (by show R / 8 ≤ R / 4; linarith)
      (ball_subset_closedBall hx))
  -- the map near the segment between the two zeros
  have hD : ∀ x ∈ ball m (R / 8), D x = (l (x - m) ^ 2 - δ ^ 2) • v + (x - m - l (x - m) • v) :=
    fun x hx => by simp only [D, hη1 x hx, hc1 x hx, sub_self, zero_add, one_mul, one_smul]
  have hball : ∀ t : ℝ, |t| ≤ δ → m + t • v ∈ ball m (R / 8) := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ht hv'.le).trans_lt (by rw [hδv]; linarith)
  have hdet : ∀ t : ℝ, |t| ≤ δ → (fderiv ℝ D (m + t • v)).det = 2 * t := fun t ht => by
    have h1 : D =ᶠ[𝓝 (m + t • v)] fun x =>
        (l (x - m) ^ 2 - δ ^ 2) • v + (x - m - l (x - m) • v) :=
      eventually_of_mem (isOpen_ball.mem_nhds (hball t ht)) hD
    have h2 : HasFDerivAt (fun x => l (x - m)) l (m + t • v) :=
      l.hasFDerivAt.comp (m + t • v) ((hasFDerivAt_id (𝕜 := ℝ) (m + t • v)).sub_const m)
    have h3 := ((((h2.pow 2).sub_const (δ ^ 2)).smul_const v).add
      (((hasFDerivAt_id (𝕜 := ℝ) (m + t • v)).sub_const m).sub (h2.smul_const v))).fderiv
    have h4 : ∀ A : E →L[ℝ] E, (∀ x, A x = x + ((2 * t - 1) • (l : E →ₗ[ℝ] ℝ)) x • v) →
        A.det = 2 * t := fun A hA => by
      have h5 : (A : E →ₗ[ℝ] E) =
          LinearMap.transvection ((2 * t - 1) • (l : E →ₗ[ℝ] ℝ)) v := LinearMap.ext hA
      rw [ContinuousLinearMap.det, h5, LinearMap.transvection.det]
      simp [hl]
    rw [h1.fderiv_eq]
    refine h4 _ fun x => ?_
    refine (DFunLike.congr_fun h3 x).trans ?_
    simp [hl]
    module
  have hp : p = m + (-δ) • v := by rw [hm]; module
  have hδ' : |-δ| ≤ δ := by rw [abs_neg, abs_of_pos hδ0]
  refine ⟨m + δ • v, ?_, ?_, D, ?_, fun x hx => ?_, fun x => ⟨fun hx => ?_, ?_⟩, ?_, ?_⟩
  · refine mem_ball.2 ((dist_triangle _ m _).trans_lt ?_)
    have := mem_ball.1 (hball δ (abs_of_pos hδ0).le)
    linarith
  · intro h
    have h1 : (2 * δ) • v = 0 := by
      rw [← sub_eq_zero.2 h, hm]
      module
    exact (smul_ne_zero (by positivity) hv) h1
  · exact ((((contDiff_const.sub η.contDiff).add (η.contDiff.mul
      (((l.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2).sub contDiff_const))).smul
      contDiff_const).add (c.contDiff.smul ((contDiff_id.sub contDiff_const).sub
      ((l.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const))))
  · have h1 : R / 2 ≤ dist x m := by
      have h2 := dist_triangle x m p
      have h3 : R ≤ dist x p := not_lt.1 hx
      linarith
    have h2 : η x = 0 := η.zero_of_le_dist (by show R / 4 ≤ _; linarith)
    have h3 : c x = 0 := c.zero_of_le_dist h1
    simp only [D, h2, h3, sub_zero, zero_mul, add_zero, one_smul, zero_smul]
  · have h1 : 1 - η x + η x * (l (x - m) ^ 2 - δ ^ 2) = 0 := by
      simpa [D, hl] using congrArg l hx
    have h2 : c x • (x - m - l (x - m) • v) = 0 := by
      simpa only [D, h1, zero_smul, zero_add] using hx
    have h3 : c x ≠ 0 := fun h => by
      have h4 : R / 2 ≤ dist x m := not_lt.1 fun h5 => (c.pos_of_mem_ball h5).ne' h
      rw [η.zero_of_le_dist (by show R / 4 ≤ _; linarith)] at h1
      norm_num at h1
    have h4 : x = m + l (x - m) • v := by
      have h5 := (smul_eq_zero.1 h2).resolve_left h3
      rw [sub_sub, sub_eq_zero] at h5
      exact h5
    have h5 : |l (x - m)| ≤ δ := by
      by_contra h
      have h6 : δ ^ 2 < l (x - m) ^ 2 := sq_lt_sq.2 (by rwa [abs_of_pos hδ0, ← not_le])
      have h7 := η.nonneg (x := x)
      have h8 := η.le_one (x := x)
      have h9 : η x = 0 := by nlinarith
      rw [h9] at h1
      norm_num at h1
    have h6 := hball _ h5
    rw [← h4] at h6
    rw [hη1 x h6] at h1
    have h7 : l (x - m) ^ 2 = δ ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h7 with h8 | h8
    · exact Or.inr (by rw [h4, h8])
    · exact Or.inl (by rw [h4, h8, ← hp])
  · have h1 : ∀ t : ℝ, |t| ≤ δ → t ^ 2 = δ ^ 2 → D (m + t • v) = 0 := fun t ht h => by
      rw [hD _ (hball t ht)]
      simp [hl, h]
    rintro (rfl | rfl)
    · rw [hp]
      exact h1 _ hδ' (by ring)
    · exact h1 _ (abs_of_pos hδ0).le rfl
  · rw [hp, hdet _ hδ']
    linarith
  · rw [hdet _ (abs_of_pos hδ0).le]
    linarith

omit [FiniteDimensional ℝ E] in
/-- The determinant of the derivative of a diffeomorphism which fixes all points off a compact set
is positive. -/
theorem det_fderiv_pos [Nontrivial E] (φ : E ≃ₘ[ℝ] E) {K : Set E} (hK : IsCompact K)
    (hφ : ∀ x ∉ K, φ x = x) (x : E) : 0 < (fderiv ℝ φ x).det := by
  have h0 : ∀ y, (fderiv ℝ φ y).det ≠ 0 := fun y h => by
    have h1 : HasFDerivAt (φ.symm ∘ φ) ((fderiv ℝ φ.symm (φ y)).comp (fderiv ℝ φ y)) y :=
      ((φ.symm.contDiff.differentiable (by simp)) (φ y)).hasFDerivAt.comp y
        ((φ.contDiff.differentiable (by simp)) y).hasFDerivAt
    have h2 : φ.symm ∘ φ = id := funext φ.symm_apply_apply
    rw [h2] at h1
    have h3 := congrArg ContinuousLinearMap.det (h1.unique (hasFDerivAt_id y))
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h3
    change LinearMap.det _ * (fderiv ℝ φ y).det = LinearMap.det LinearMap.id at h3
    rw [h, mul_zero, LinearMap.det_id] at h3
    exact zero_ne_one h3
  have hc : Continuous fun y => (fderiv ℝ φ y).det :=
    ContinuousLinearMap.continuous_det.comp (φ.contDiff.continuous_fderiv (by simp))
  obtain ⟨z, hz⟩ : Kᶜ.Nonempty := by
    have := NormedSpace.noncompactSpace ℝ E
    exact nonempty_compl.2 hK.ne_univ
  have h1 : (fderiv ℝ φ z).det = 1 := by
    have h2 : φ =ᶠ[𝓝 z] id := eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz) hφ
    rw [h2.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra h
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x, not_lt.1 h⟩
    ⟨z, h1.symm ▸ zero_le_one⟩
  exact h0 y hy

/-- Two points of a connected open set lie in a connected open set with compact closure in it. -/
theorem exists_isPreconnected_isCompact_closure {V : Set E} (hV : IsOpen V) (hc : IsPreconnected V)
    {p q : E} (hp : p ∈ V) (hq : q ∈ V) :
    ∃ W, IsOpen W ∧ IsPreconnected W ∧ p ∈ W ∧ q ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ V := by
  obtain ⟨γ, hγ⟩ := (hV.isConnected_iff_isPathConnected.1 ⟨⟨p, hp⟩, hc⟩).joinedIn p hp q hq
  have hC : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨ε, hε, hεV⟩ := hC.exists_cthickening_subset_open hV (range_subset_iff.2 hγ)
  have hsub : range γ ⊆ thickening ε (range γ) := self_subset_thickening hε _
  refine ⟨thickening ε (range γ), isOpen_thickening, isPreconnected_of_forall p fun y hy => ?_,
    hsub ⟨0, γ.source⟩, hsub ⟨1, γ.target⟩,
    hC.cthickening.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening _ _),
    (closure_thickening_subset_cthickening _ _).trans hεV⟩
  obtain ⟨c, hc, hyc⟩ := mem_thickening_iff.1 hy
  exact ⟨range γ ∪ ball c ε, union_subset hsub fun x hx => mem_thickening_iff.2 ⟨c, hc, hx⟩,
    Or.inl ⟨0, γ.source⟩, Or.inr hyc, (isPreconnected_range γ.continuous).union c hc
      (mem_ball_self hε) (convex_ball c ε).isPreconnected⟩

/-- **A new pair of zeros.**  Let a smooth map of an open connected set `U` have finitely many
zeros, and let `p` and `q` be two further points of `U`.  The map can be changed on a compact part
of `U` without zeros so as to have just the two zeros `p` and `q` there, at which the determinants
of the derivatives are negative and positive. -/
theorem exists_dipole (hE : 1 < finrank ℝ E) {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U)
    {F : E → E} (hF : ContDiffOn ℝ ∞ F U) (hZ : {x ∈ U | F x = 0}.Finite) {p q : E} (hpq : p ≠ q)
    (hp : p ∈ U) (hq : q ∈ U) (hFp : F p ≠ 0) (hFq : F q ≠ 0) :
    ∃ (F' : E → E) (K : Set E), IsCompact K ∧ K ⊆ U ∧ (∀ x ∈ K, F x ≠ 0) ∧
      ContDiffOn ℝ ∞ F' U ∧ (∀ x ∉ K, F' x = F x) ∧ p ∈ interior K ∧ q ∈ interior K ∧
      (∀ x ∈ K, F' x = 0 ↔ x = p ∨ x = q) ∧
      (fderiv ℝ F' p).det < 0 ∧ 0 < (fderiv ℝ F' q).det := by
  have : Nontrivial E := nontrivial_of_finrank_pos (zero_lt_one.trans hE)
  have hVo : IsOpen (U \ {x ∈ U | F x = 0}) := hU.sdiff hZ.isClosed
  have hVc : IsPreconnected (U \ {x ∈ U | F x = 0}) :=
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, E)) (one_lt_rank_of_one_lt_finrank hE) hU hc
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hZ
  obtain ⟨W, hWo, hW, hpW, hqW, hWK, hWV⟩ := exists_isPreconnected_isCompact_closure hVo hVc
    (p := p) (q := q) ⟨hp, fun h => hFp h.2⟩ ⟨hq, fun h => hFq h.2⟩
  have hKU : closure W ⊆ U := fun x hx => (hWV hx).1
  have hK0 : ∀ x ∈ closure W, F x ≠ 0 := fun x hx h => (hWV hx).2 ⟨hKU hx, h⟩
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hWo p hpW
  obtain ⟨q', hq', hqp', D, hD, hDv, hD0, hDp, hDq⟩ :=
    exists_dipole_const hFp p (half_pos hR)
  -- the two points are moved close together
  obtain ⟨φ, hφq, hφW, hφp, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_finite (I := 𝓘(ℝ, E))
    hE hWo hW (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton p)
    ⟨hqW, fun h => hpq h.symm⟩ ⟨hRW (ball_subset_ball (by linarith) hq'), hqp'⟩
  replace hφp : φ p = p := hφp p rfl
  have hφK : ∀ x ∉ closure W, φ x = x := fun x hx => hφW x fun h => hx (subset_closure h)
  have hdet := det_fderiv_pos φ hWK hφK
  -- the map is made constant near them
  let b : ContDiffBump p := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  let s : E → E := fun x => p + (1 - b x) • (x - p)
  have hs : ContDiff ℝ ∞ s :=
    contDiff_const.add ((contDiff_const.sub b.contDiff).smul (contDiff_id.sub contDiff_const))
  have hs1 : ∀ x ∈ ball p (R / 2), s x = p := fun x hx => by
    simp only [s, b.one_of_mem_closedBall (ball_subset_closedBall hx), sub_self, zero_smul,
      add_zero]
  have hs2 : ∀ x ∉ ball p R, s x = x := fun x hx => by
    simp only [s, b.zero_of_le_dist (show 3 * R / 4 ≤ dist x p by
      linarith [not_lt.1 (mem_ball.not.1 hx)]), sub_zero, one_smul, add_sub_cancel]
  have hs3 : ∀ x ∈ ball p R, s x ∈ ball p R := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    rw [show s x - p = (1 - b x) • (x - p) from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 b.le_one)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ b.nonneg)).trans_lt hx
  set σ : E → E := fun x => φ.symm (s (φ x)) with hσ
  have hσc : ContDiff ℝ ∞ σ := φ.symm.contDiff.comp (hs.comp φ.contDiff)
  have hφo : ∀ x ∉ closure W, φ x ∉ ball p R := fun x hx h => hx <| subset_closure <|
    hRW ((hφK x hx) ▸ h)
  have hσ1 : ∀ x ∉ closure W, σ x = x := fun x hx => by
    rw [hσ]
    simp only [hs2 _ (hφo x hx), φ.symm_apply_apply]
  have hσ2 : ∀ x ∈ closure W, σ x ∈ closure W := fun x hx => by
    by_contra h
    have h1 : φ (σ x) = s (φ x) := φ.apply_symm_apply _
    rw [hφK _ h] at h1
    by_cases h2 : φ x ∈ ball p R
    · exact h (subset_closure (hRW (h1 ▸ hs3 _ h2)))
    · rw [hs2 _ h2] at h1
      have h3 : σ x = x := φ.injective ((hφK _ h).trans h1)
      rw [h3] at h
      exact h hx
  have hφnear : ∀ x, φ x ∈ ball p (R / 2) → F (σ x) = F p := fun x hx => by
    rw [hσ]
    simp only [hs1 _ hx]
    rw [show φ.symm p = p from φ.injective ((φ.apply_symm_apply p).trans hφp.symm)]
  have hpb : φ p ∈ ball p (R / 2) := hφp.symm ▸ mem_ball_self (half_pos hR)
  have hqb : φ q ∈ ball p (R / 2) := hφq.symm ▸ hq'
  have hfd : ∀ x, φ x ∈ ball p (R / 2) →
      (fderiv ℝ (fun x => F (σ x) + (D (φ x) - F p)) x).det =
        (fderiv ℝ D (φ x)).det * (fderiv ℝ φ x).det := fun x hx => by
    have h1 : (fun x => F (σ x) + (D (φ x) - F p)) =ᶠ[𝓝 x] D ∘ φ :=
      eventually_of_mem ((isOpen_ball.preimage φ.continuous).mem_nhds hx) fun y hy => by
        simp only [hφnear y hy, add_sub_cancel, Function.comp_apply]
    rw [h1.fderiv_eq, fderiv_comp x ((hD.differentiable (by simp)) _)
      ((φ.contDiff.differentiable (by simp)) x), ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine ⟨fun x => F (σ x) + (D (φ x) - F p), closure W, hWK, hKU, hK0, ?_, fun x hx => ?_,
    interior_maximal subset_closure hWo hpW, interior_maximal subset_closure hWo hqW,
    fun x hx => ?_, ?_, ?_⟩
  · refine (hF.comp hσc.contDiffOn fun x hx => ?_).add
      ((hD.comp φ.contDiff).sub contDiff_const).contDiffOn
    by_cases h : x ∈ closure W
    · exact hKU (hσ2 x h)
    · exact (hσ1 x h).symm ▸ hx
  · have h1 : φ x ∉ ball p (R / 2) := fun h => hφo x hx (ball_subset_ball (by linarith) h)
    simp only [hσ1 x hx, hDv _ h1, sub_self, add_zero]
  · by_cases h : φ x ∈ ball p (R / 2)
    · simp only [hφnear x h, add_sub_cancel, hD0]
      exact or_congr ⟨fun h => φ.injective (h.trans hφp.symm), fun h => h ▸ hφp⟩
        ⟨fun h => φ.injective (h.trans hφq.symm), fun h => h ▸ hφq⟩
    · simp only [hDv _ h, sub_self, add_zero]
      refine iff_of_false (hK0 _ (hσ2 x hx)) ?_
      rintro (rfl | rfl)
      exacts [h hpb, h hqb]
  · rw [hfd p hpb, hφp]
    exact mul_neg_of_neg_of_pos hDp (hdet p)
  · rw [hfd q hqb, hφq]
    exact mul_pos hDq (hdet q)

end EulerVect
