import Canon.Lemmas.ComplementaryLemmas.NormallyNonsingular.Gap
import Canon.Lemmas.ComplementaryLemmas.NormallyNonsingular.TangentPlane
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A surface of shrinking circles

The surface `x² + y² = t² x` has a circle of diameter `t²` at each height `t ≠ 0` and a point at
height `0`. The plane `t = 0` meets it in the origin alone and is transverse to the line
`x = y = 0`, but near the origin the surface is no line. No stratification of the surface with
smooth strata that satisfies Whitney's condition has a transverse slice of codimension `1` through
the origin alone.

## Main results

* `ComplementaryLemmas.NormallyNonsingular.not_slice_circles`: there is no such slice.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace ComplementaryLemmas.NormallyNonsingular

/-- The surface `x² + y² = t² x`, a circle of diameter `t²` at height `t`. -/
def circles : Set (ℝ × ℝ × ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 = p.2.2 ^ 2 * p.1}

/-- The origin lies on the surface of circles. -/
theorem zero_mem_circles : (0 : ℝ × ℝ × ℝ) ∈ circles := by simp [circles]

/-- The surface of circles is closed. -/
theorem isClosed_circles : IsClosed circles := isClosed_eq (by fun_prop) (by fun_prop)

/-- At height `t` the surface of circles is at distance at most `t²` from the axis. -/
theorem abs_le_of_mem_circles {p : ℝ × ℝ × ℝ} (hp : p ∈ circles) :
    |p.1| ≤ p.2.2 ^ 2 ∧ |p.2.1| ≤ p.2.2 ^ 2 := by
  have h : p.1 ^ 2 + p.2.1 ^ 2 = p.2.2 ^ 2 * p.1 := hp
  have h0 : 0 ≤ p.1 := by
    by_contra! hneg
    nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2, mul_pos_of_neg_of_neg hneg hneg,
      mul_nonneg (sq_nonneg p.2.2) (neg_pos.2 hneg).le]
  have h1 : p.1 ≤ p.2.2 ^ 2 := by
    by_contra! hlt
    have : 0 < p.1 := (sq_nonneg _).trans_lt hlt
    nlinarith [sq_nonneg p.2.1, mul_lt_mul_of_pos_right hlt this]
  refine ⟨abs_le.2 ⟨by nlinarith [sq_nonneg p.2.2], h1⟩,
    abs_le_of_sq_le_sq ?_ (sq_nonneg _)⟩
  nlinarith [sq_nonneg p.1, mul_le_mul_of_nonneg_left h1 (sq_nonneg p.2.2)]

/-- The tangent cone of the surface of circles at the origin lies in the axis. -/
theorem eq_zero_of_mem_tangentConeAt_circles {v : ℝ × ℝ × ℝ}
    (hv : v ∈ tangentConeAt ℝ circles 0) : v.1 = 0 ∧ v.2.1 = 0 := by
  obtain ⟨α, l, hl, c, d, hd, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have ht : Tendsto (fun n => |c n * (d n).2.2| * |(d n).2.2|) l (𝓝 0) := by
    have h1 : Tendsto (fun n => c n * (d n).2.2) l (𝓝 v.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto v).comp hcd
    have h2 : Tendsto (fun n => (d n).2.2) l (𝓝 0) :=
      ((continuous_snd.comp continuous_snd).tendsto (0 : ℝ × ℝ × ℝ)).comp hd
    have := h1.abs.mul h2.abs
    rwa [abs_zero, mul_zero] at this
  have hb : ∀ (x : α → ℝ), (∀ᶠ n in l, |x n| ≤ (d n).2.2 ^ 2) →
      Tendsto (fun n => c n * x n) l (𝓝 0) := fun x hx => by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hx] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc, ← sq, sq_abs]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  have hmem : ∀ᶠ n in l, |(d n).1| ≤ (d n).2.2 ^ 2 ∧ |(d n).2.1| ≤ (d n).2.2 ^ 2 :=
    hds.mono fun n hn => abs_le_of_mem_circles (by simpa using hn)
  exact ⟨tendsto_nhds_unique ((continuous_fst.tendsto v).comp hcd)
      (hb _ (hmem.mono fun _ h => h.1)),
    tendsto_nhds_unique (((continuous_fst.comp continuous_snd).tendsto v).comp hcd)
      (hb _ (hmem.mono fun _ h => h.2))⟩

/-- A submanifold through the origin with vertical tangent cone has, near the origin, at most one
point at each height. -/
theorem eventually_eq_of_height_eq {S : Set (ℝ × ℝ × ℝ)} {d : ℕ}
    (hS : IsSubmanifoldAt ℝ (ℝ × ℝ × ℝ) ∞ d S 0) (h0 : 0 ∈ S)
    (hT : ∀ v ∈ tangentConeAt ℝ S 0, v.1 = 0 ∧ v.2.1 = 0) :
    ∀ᶠ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) in 𝓝 (0, 0),
      p.1 ∈ S → p.2 ∈ S → p.1.2.2 = p.2.2.2 → p.1 = p.2 := by
  obtain ⟨e, D, F, hy, -, hF, hD, hD'⟩ := exists_flattening hS
  have hε : (0 : ℝ) < (‖(D : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)‖ + 1)⁻¹ := by positivity
  have hfst : Tendsto (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => p.1) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.tendsto _
  have hsnd : Tendsto (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => p.2) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_snd.tendsto _
  have hcont : Tendsto (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (e p.1, e p.2)) (𝓝 (0, 0))
      (𝓝 (e 0, e 0)) :=
    ((e.continuousAt hy).tendsto.comp hfst).prodMk_nhds ((e.continuousAt hy).tendsto.comp hsnd)
  have hs : ∀ᶠ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) in 𝓝 (0, 0), p.1 ∈ e.source ∧ p.2 ∈ e.source :=
    (hfst.eventually (e.open_source.mem_nhds hy)).and
      (hsnd.eventually (e.open_source.mem_nhds hy))
  filter_upwards [hcont.eventually (hD'.isLittleO.def hε), hs] with p hp hps h1 h2 ht
  have hmem : ∀ q ∈ e.source, q ∈ S → e q ∈ F := fun q hq hqS =>
    (show e q ∈ e.target ∩ F from hF ▸ mem_image_of_mem e ⟨hq, hqS⟩).2
  have hf : e p.1 - e p.2 ∈ F := F.sub_mem (hmem _ hps.1 h1) (hmem _ hps.2 h2)
  obtain ⟨hv1, hv2⟩ := hT _ (symm_mem_tangentConeAt h0 hy hF hD' hf)
  simp only [e.left_inv hps.1, e.left_inv hps.2] at hp
  set w : ℝ × ℝ × ℝ := D.symm (e p.1 - e p.2) with hw
  have hw' : w = (0, 0, w.2.2) := by ext <;> simp_all
  have hnorm : ‖w‖ ≤ ‖p.1 - p.2 - w‖ := by
    rw [hw']
    have h3 : ‖(p.1 - p.2 - (0, 0, w.2.2) : ℝ × ℝ × ℝ).2.2‖ = ‖w.2.2‖ := by
      simp [ht]
    simpa [Prod.norm_def] using Or.inr (Or.inr h3.ge)
  have hDw : e p.1 - e p.2 = D w := by rw [hw, D.apply_symm_apply]
  have hle : ‖e p.1 - e p.2‖ ≤ ‖(D : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)‖ * ‖w‖ := by
    rw [hDw]; exact (D : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ).le_opNorm w
  have hzero : ‖w‖ = 0 := by
    set K := ‖(D : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)‖ with hK
    have hK0 : 0 < K + 1 := by positivity
    have h4 : ‖w‖ ≤ (K + 1)⁻¹ * (K * ‖w‖) :=
      (hnorm.trans hp).trans (mul_le_mul_of_nonneg_left hle hε.le)
    have h5 : (K + 1) * ‖w‖ ≤ K * ‖w‖ := by
      calc (K + 1) * ‖w‖ ≤ (K + 1) * ((K + 1)⁻¹ * (K * ‖w‖)) :=
            mul_le_mul_of_nonneg_left h4 hK0.le
        _ = K * ‖w‖ := by rw [← mul_assoc, mul_inv_cancel₀ hK0.ne', one_mul]
    exact le_antisymm (by linarith) (norm_nonneg _)
  have : e p.1 = e p.2 := by
    rw [norm_eq_zero] at hzero
    rw [hzero, map_zero, sub_eq_zero] at hDw
    exact hDw
  exact e.injOn hps.1 hps.2 this

/-- Tangent planes of subsets of the surface of circles lie in the kernel of the derivative of its
equation. -/
theorem derivative_eq_zero_of_mem_tangentPlane {S : Set (ℝ × ℝ × ℝ)} (hS : S ⊆ circles)
    {p v : ℝ × ℝ × ℝ} (hp : p ∈ circles) (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    (2 * p.1 - p.2.2 ^ 2) * v.1 + 2 * p.2.1 * v.2.1 = 2 * p.2.2 * p.1 * v.2.2 := by
  let f (q : ℝ × ℝ × ℝ) : ℝ := q.1 ^ 2 + q.2.1 ^ 2 - q.2.2 ^ 2 * q.1
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have hf := ((h1.pow 2).add (h2.pow 2)).sub ((h3.pow 2).mul h1)
  set L := _
  have hL : HasFDerivAt f L p := hf
  have hker : Submodule.span ℝ (tangentConeAt ℝ S p) ≤ LinearMap.ker (L : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ) := by
    refine Submodule.span_le.2 fun w hw => ?_
    have h4 := hL.hasFDerivWithinAt.mapsTo_tangent_cone hw
    have h5 : f '' S ⊆ ((⊥ : Submodule ℝ ℝ) : Set ℝ) := by
      rintro _ ⟨q, hq, rfl⟩
      exact (Submodule.mem_bot ℝ).2 (sub_eq_zero.2 (hS hq))
    have h6 : f p ∈ (⊥ : Submodule ℝ ℝ) := (Submodule.mem_bot ℝ).2 (sub_eq_zero.2 hp)
    exact tangentConeAt_submodule_subset isClosed_singleton h6 (tangentConeAt_mono h5 h4)
  have h7 : L v = (2 * p.1 - p.2.2 ^ 2) * v.1 + 2 * p.2.1 * v.2.1 - 2 * p.2.2 * p.1 * v.2.2 := by
    simp [L]
    ring
  exact sub_eq_zero.1 (h7.symm.trans (hker hv))

/-- The point opposite to a point of the surface of circles, on the circle at the same height. -/
def opposite (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.2.2 ^ 2 - p.1, -p.2.1, p.2.2)

/-- Opposite points depend continuously on the point. -/
theorem continuous_opposite : Continuous opposite := by
  unfold opposite
  fun_prop

/-- The point opposite to a point of the surface of circles lies on this surface. -/
theorem opposite_mem_circles {p : ℝ × ℝ × ℝ} (hp : p ∈ circles) : opposite p ∈ circles := by
  have h : p.1 ^ 2 + p.2.1 ^ 2 = p.2.2 ^ 2 * p.1 := hp
  show (p.2.2 ^ 2 - p.1) ^ 2 + (-p.2.1) ^ 2 = p.2.2 ^ 2 * (p.2.2 ^ 2 - p.1)
  linear_combination h

/-- The only point of the surface of circles at height `0` is the origin. -/
theorem height_ne_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ circles) (h0 : p ≠ 0) : p.2.2 ≠ 0 := by
  intro ht
  have h := abs_le_of_mem_circles hp
  rw [ht, zero_pow two_ne_zero, abs_nonpos_iff, abs_nonpos_iff] at h
  exact h0 (Prod.ext h.1 (Prod.ext h.2 ht))

/-- The vector of length `1` from a point of the surface of circles towards the opposite point. -/
noncomputable def diameter (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.2.2 ^ 2)⁻¹ • (opposite p - p)

/-- The direction of the diameter is a horizontal vector of length `1`. -/
theorem diameter_sq {p : ℝ × ℝ × ℝ} (hp : p ∈ circles) (h0 : p ≠ 0) :
    (diameter p).1 ^ 2 + (diameter p).2.1 ^ 2 = 1 := by
  have h : p.1 ^ 2 + p.2.1 ^ 2 = p.2.2 ^ 2 * p.1 := hp
  have ht := height_ne_zero hp h0
  simp only [diameter, opposite, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul]
  field_simp
  linear_combination 4 * h

/-- The direction of the diameter lies in the unit ball. -/
theorem diameter_mem_closedBall {p : ℝ × ℝ × ℝ} (hp : p ∈ circles) (h0 : p ≠ 0) :
    diameter p ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 1 := by
  have h := diameter_sq hp h0
  have h3 : (diameter p).2.2 = 0 := by simp [diameter, opposite]
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, h3, norm_zero,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ (max_le ?_ zero_le_one)
  · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (diameter p).2.1])
  · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (diameter p).1])

/-- A smooth submanifold of codimension `1` has a proper tangent plane. -/
theorem span_tangentConeAt_ne_top {N : Set (ℝ × ℝ × ℝ)} {y : ℝ × ℝ × ℝ}
    (hN : IsSubmanifoldAt ℝ (ℝ × ℝ × ℝ) ∞ 1 N y) (hy : y ∈ N) :
    Submodule.span ℝ (tangentConeAt ℝ N y) ≠ ⊤ := by
  obtain ⟨e, D, F, hye, hrank, hF, hD, -⟩ := exists_flattening hN
  intro htop
  have hle : Submodule.span ℝ (tangentConeAt ℝ N y) ≤
      F.comap (D : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) :=
    Submodule.span_le.2 fun v hv => map_mem_of_mem_tangentConeAt hy hye hF hD hv
  have hFtop : F = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    have : D.symm v ∈ F.comap (D : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) :=
      hle (htop ▸ Submodule.mem_top)
    simpa using this
  have : Subsingleton ((ℝ × ℝ × ℝ) ⧸ F) := Submodule.Quotient.subsingleton_iff.2 hFtop
  rw [rank_subsingleton'] at hrank
  simp at hrank

/-- Near the origin the opposite points of a stratum with vertical tangent lie, along a suitable
sequence, in one and the same other stratum. -/
theorem exists_seq_opposite {ι : Type*} (S : Stratification circles ι) {α : ι}
    (h0 : (0 : ℝ × ℝ × ℝ) ∈ Subtype.val '' (S.strat ⁻¹' {α}))
    (hS : IsSubmanifold ℝ (ℝ × ℝ × ℝ) ∞ (Subtype.val '' (S.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ)))
    {v : ℝ × ℝ × ℝ}
    (hv : v ∈ tangentConeAt ℝ (Subtype.val '' (S.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ)) 0)
    (hv0 : v ≠ 0) :
    ∃ (β : ι) (a : ℕ → ℝ × ℝ × ℝ), β ≠ α ∧ Tendsto a atTop (𝓝 0) ∧ (∀ n, a n ≠ 0) ∧
      (∀ n, a n ∈ (Subtype.val '' (S.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ))) ∧
      ∀ n, opposite (a n) ∈ (Subtype.val '' (S.strat ⁻¹' {β}) : Set (ℝ × ℝ × ℝ)) := by
  set A : Set (ℝ × ℝ × ℝ) := Subtype.val '' (S.strat ⁻¹' {α}) with hA
  have hAc : A ⊆ circles := by
    rintro _ ⟨q, -, rfl⟩
    exact q.2
  -- points of the stratum that converge to the origin
  obtain ⟨x, hx, hxA⟩ := exists_seq_forall_of_frequently
    (accPt_iff_frequently.1 (AccPt.of_mem_tangentConeAt_ne_zero hv hv0))
  -- the opposite points, as points of the surface
  let y (n : ℕ) : circles := ⟨opposite (x n), opposite_mem_circles (hAc (hxA n).2)⟩
  have hy : Tendsto y atTop (𝓝 ⟨0, zero_mem_circles⟩) := by
    rw [tendsto_subtype_rng]
    have h := (continuous_opposite.tendsto 0).comp hx
    have h1 : opposite 0 = 0 := by simp [opposite]
    rwa [h1] at h
  obtain ⟨t, ht, hfin⟩ := S.locallyFinite ⟨0, zero_mem_circles⟩
  have hex : ∃ β, ∃ᶠ n in atTop, S.strat (y n) = β := by
    by_contra! hcon
    have h1 : ∀ᶠ n in atTop, ∀ β ∈ {β | ((S.strat ⁻¹' {β}) ∩ t).Nonempty}, S.strat (y n) ≠ β :=
      (eventually_all_finite hfin).2 fun β _ => hcon β
    obtain ⟨n, hn, hnt⟩ := (h1.and (hy.eventually ht)).exists
    exact hn _ ⟨y n, rfl, hnt⟩ rfl
  obtain ⟨β, hβ⟩ := hex
  obtain ⟨φ, hφ, hφβ⟩ := extraction_of_frequently_atTop hβ
  have hxφ : Tendsto (x ∘ φ) atTop (𝓝 0) := hx.comp hφ.tendsto_atTop
  refine ⟨β, x ∘ φ, ?_, hxφ, fun n => (hxA _).1, fun n => (hxA _).2,
    fun n => ⟨y (φ n), hφβ n, rfl⟩⟩
  rintro rfl
  obtain ⟨d, hd⟩ := hS 0 h0
  have hev := eventually_eq_of_height_eq hd h0 fun w hw =>
    eq_zero_of_mem_tangentConeAt_circles (tangentConeAt_mono hAc hw)
  have hlim : Tendsto (fun n => (x (φ n), opposite (x (φ n)))) atTop
      (𝓝 ((0 : ℝ × ℝ × ℝ), (0 : ℝ × ℝ × ℝ))) := by
    refine hxφ.prodMk_nhds ?_
    have h := (continuous_opposite.tendsto 0).comp hxφ
    have h1 : opposite 0 = 0 := by simp [opposite]
    rwa [h1] at h
  obtain ⟨n, hn⟩ := (hlim.eventually hev).exists
  have heq : x (φ n) = opposite (x (φ n)) := hn (hxA _).2 ⟨y (φ n), hφβ n, rfl⟩ rfl
  have h1 := diameter_sq (hAc (hxA (φ n)).2) (hxA (φ n)).1
  rw [diameter, ← heq, sub_self, smul_zero] at h1
  simp at h1

/-- **No Whitney stratification of the surface of circles has a slice at the origin.** If the
strata are smooth and satisfy Whitney's condition, then no smooth submanifold of codimension `1`
that is transverse to the strata meets the surface in the origin alone. So the origin is not
normally nonsingular of codimension `1` in this surface. -/
theorem not_slice_circles {ι : Type*} (S : Stratification circles ι)
    (hS : ∀ α, IsSubmanifold ℝ (ℝ × ℝ × ℝ) ∞
      (Subtype.val '' (S.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ)))
    (hW : ∀ α β, α ≠ β → WhitneyCondition ℝ (ℝ × ℝ × ℝ)
      (Subtype.val '' (S.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ))
      (Subtype.val '' (S.strat ⁻¹' {β}) : Set (ℝ × ℝ × ℝ)))
    {N : Set (ℝ × ℝ × ℝ)} (hN : ∀ y ∈ N, IsSubmanifoldAt ℝ (ℝ × ℝ × ℝ) ∞ 1 N y)
    (hX : {0} = circles ∩ N)
    (hT : ∀ α, IsTransverseTo ℝ (ℝ × ℝ × ℝ) N
      (Subtype.val '' (S.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ))) : False := by
  have h0N : (0 : ℝ × ℝ × ℝ) ∈ N := (hX ▸ mem_singleton (0 : ℝ × ℝ × ℝ)).2
  set α := S.strat ⟨0, zero_mem_circles⟩ with hα
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ Subtype.val '' (S.strat ⁻¹' {α}) :=
    ⟨⟨0, zero_mem_circles⟩, rfl, rfl⟩
  -- the stratum of the origin has a tangent vector
  have hv : ∃ v ∈ tangentConeAt ℝ (Subtype.val '' (S.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ)) 0,
      v ≠ 0 := by
    by_contra! hcon
    have h1 := hT α 0 ⟨h0N, h0⟩
    rw [tangentPlaneIn_eq_span, tangentPlaneIn_eq_span,
      Submodule.span_eq_bot.2 hcon, sup_bot_eq] at h1
    exact span_tangentConeAt_ne_top (hN 0 h0N) h0N h1
  obtain ⟨v, hv, hv0⟩ := hv
  obtain ⟨β, a, hβα, ha, ha0, haα, haβ⟩ := exists_seq_opposite S h0 (hS α) hv hv0
  have hac : ∀ n, a n ∈ circles := fun n => by
    obtain ⟨q, -, hq⟩ := haα n
    exact hq ▸ q.2
  have hβc : (Subtype.val '' (S.strat ⁻¹' {β}) : Set (ℝ × ℝ × ℝ)) ⊆ circles := by
    rintro _ ⟨q, -, rfl⟩
    exact q.2
  -- pass to subsequences: diameters, tangent planes and secants converge
  obtain ⟨u, -, φ₁, hφ₁, hu⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1).tendsto_subseq
    fun n => diameter_mem_closedBall (hac n) (ha0 n)
  obtain ⟨τ, φ₂, hφ₂, hτ⟩ := exists_subseq_tendsto_gap fun n =>
    tangentPlaneIn ℝ (chartAt (ℝ × ℝ × ℝ) (0 : ℝ × ℝ × ℝ))
      (Subtype.val '' (S.strat ⁻¹' {β}) : Set (ℝ × ℝ × ℝ)) (opposite (a (φ₁ n)))
  obtain ⟨ℓ, φ₃, hφ₃, hℓ⟩ := exists_subseq_tendsto_gap fun n =>
    Submodule.span ℝ {chartAt (ℝ × ℝ × ℝ) (0 : ℝ × ℝ × ℝ) (opposite (a (φ₁ (φ₂ n)))) -
      chartAt (ℝ × ℝ × ℝ) (0 : ℝ × ℝ × ℝ) (a (φ₁ (φ₂ n)))}
  let b (n : ℕ) : ℝ × ℝ × ℝ := a (φ₁ (φ₂ (φ₃ n)))
  have hmono : Tendsto (fun n => φ₂ (φ₃ n)) atTop atTop :=
    hφ₂.tendsto_atTop.comp hφ₃.tendsto_atTop
  have hb : Tendsto b atTop (𝓝 0) := ha.comp (hφ₁.tendsto_atTop.comp hmono)
  have hbo : Tendsto (fun n => opposite (b n)) atTop (𝓝 0) := by
    have h := (continuous_opposite.tendsto 0).comp hb
    have h1 : opposite 0 = 0 := by simp [opposite]
    rwa [h1] at h
  have hbu : Tendsto (fun n => diameter (b n)) atTop (𝓝 u) := hu.comp hmono
  have hτ' : Tendsto (fun n => (tangentPlaneIn ℝ (chartAt (ℝ × ℝ × ℝ) (0 : ℝ × ℝ × ℝ))
      (Subtype.val '' (S.strat ⁻¹' {β}) : Set (ℝ × ℝ × ℝ)) (opposite (b n))).gap τ) atTop
      (𝓝 0) := hτ.comp hφ₃.tendsto_atTop
  have hle : ℓ ≤ τ := hW β α hβα 0 h0 b (fun n => opposite (b n)) ℓ τ
    τ.closed_of_finiteDimensional (fun n => ⟨haα _, by simp [chartAt_self_eq]⟩)
    (fun n => ⟨haβ _, by simp [chartAt_self_eq]⟩) hb hbo hℓ hτ'
  -- the limit of the diameters lies in the limit of the secants
  have huℓ : u ∈ ℓ := by
    refine mem_of_tendsto_gap ℓ.closed_of_finiteDimensional hℓ (fun n => ?_) hbu
    refine Submodule.mem_span_singleton.2 ⟨((b n).2.2 ^ 2)⁻¹, ?_⟩
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply]
    rfl
  obtain ⟨w, hw, hwu⟩ := exists_tendsto_of_tendsto_gap hτ' (hle huℓ)
  -- the diameters are orthogonal to the tangent planes, up to a small error
  have hsmall : ∀ n, |(diameter (b n)).1 * (w n).1 + (diameter (b n)).2.1 * (w n).2.1| ≤
      2 * |(b n).2.2| * |(w n).2.2| := by
    intro n
    have hbn : b n ∈ circles := hac _
    have ht : (b n).2.2 ≠ 0 := height_ne_zero hbn (ha0 _)
    have h1 := derivative_eq_zero_of_mem_tangentPlane hβc (opposite_mem_circles hbn)
      (by rw [← tangentPlaneIn_eq_span _ 0]; exact hw n)
    have h2 : (diameter (b n)).1 * (w n).1 + (diameter (b n)).2.1 * (w n).2.1 =
        ((b n).2.2 ^ 2)⁻¹ * (2 * (b n).2.2 * (opposite (b n)).1 * (w n).2.2) := by
      have h3 : (2 * (opposite (b n)).1 - (b n).2.2 ^ 2) * (w n).1 +
          2 * (opposite (b n)).2.1 * (w n).2.1 =
            2 * (b n).2.2 * (opposite (b n)).1 * (w n).2.2 := h1
      rw [← h3]
      simp only [diameter, opposite, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul]
      ring
    have h4 : |(opposite (b n)).1| ≤ (b n).2.2 ^ 2 :=
      (abs_le_of_mem_circles (opposite_mem_circles hbn)).1
    have h5 : (0 : ℝ) < (b n).2.2 ^ 2 := by positivity
    rw [h2, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (inv_pos.2 h5),
      inv_mul_le_iff₀ h5]
    calc 2 * |(b n).2.2| * |(opposite (b n)).1| * |(w n).2.2|
        ≤ 2 * |(b n).2.2| * (b n).2.2 ^ 2 * |(w n).2.2| := by gcongr
      _ = (b n).2.2 ^ 2 * (2 * |(b n).2.2| * |(w n).2.2|) := by ring
  have hlim : Tendsto (fun n => |(diameter (b n)).1 * (w n).1 + (diameter (b n)).2.1 * (w n).2.1|)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) hsmall ?_
    have h1 : Tendsto (fun n => (b n).2.2) atTop (𝓝 0) :=
      ((continuous_snd.comp continuous_snd).tendsto (0 : ℝ × ℝ × ℝ)).comp hb
    have h2 : Tendsto (fun n => (w n).2.2) atTop (𝓝 u.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto u).comp hwu
    have := (h1.abs.const_mul 2).mul h2.abs
    rwa [abs_zero, mul_zero, zero_mul] at this
  have hfst : Tendsto (fun n => (diameter (b n)).1) atTop (𝓝 u.1) :=
    (continuous_fst.tendsto u).comp hbu
  have hsnd : Tendsto (fun n => (diameter (b n)).2.1) atTop (𝓝 u.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto u).comp hbu
  have hwfst : Tendsto (fun n => (w n).1) atTop (𝓝 u.1) := (continuous_fst.tendsto u).comp hwu
  have hwsnd : Tendsto (fun n => (w n).2.1) atTop (𝓝 u.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto u).comp hwu
  have h1 : u.1 ^ 2 + u.2.1 ^ 2 = 1 :=
    tendsto_nhds_unique ((hfst.pow 2).add (hsnd.pow 2))
      (tendsto_const_nhds.congr fun n => (diameter_sq (hac _) (ha0 _)).symm)
  have h2 : |u.1 * u.1 + u.2.1 * u.2.1| = 0 :=
    tendsto_nhds_unique ((hfst.mul hwfst).add (hsnd.mul hwsnd)).abs hlim
  rw [← sq, ← sq, h1, abs_one] at h2
  exact one_ne_zero h2

end ComplementaryLemmas.NormallyNonsingular
