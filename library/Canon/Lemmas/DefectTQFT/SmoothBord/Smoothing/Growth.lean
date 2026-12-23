/-
Families of functions that follow the barycentric coordinates of a triangulation.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Independence
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.LowerBound
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.SubHeight
import Canon.Lemmas.Manifold.Largest.Smooth
import Canon.Lemmas.Manifold.Largest.Stability
import Canon.Lemmas.Manifold.Largest.Transport

/-!
# Families of functions that follow barycentric coordinates

The barycentric coordinates of a `C¹` triangulation are not smooth, and smoothed coordinates are
smooth.  Both are Lipschitz functions near the coordinates which grow in the directions of the large
coordinates.  All families with this property form a convex set, and for each of them the largest
functions are independent.

## Main definitions

* `Manifold.GrowsWithAt`: families that grow in the directions of the large functions of another.
* `Manifold.FollowsAt`: families that also are Lipschitz.
* `Manifold.IsSteadyAt`: functions that do not change in the directions of the large functions.

## Main results

* `TriangulationB.IsOfClass.followsAt_coordinates`,
  `TriangulationB.IsOfClass.followsAt_of_isSmoothedAt`: the coordinates and smoothed coordinates
  follow the coordinates.
* `Manifold.FollowsAt.blend`: convexity.
* `TriangulationB.IsOfClass.isIndependentAt`: independence.
-/

open Set Filter Topology Function
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped Manifold ContDiff

namespace FunOnFinite

variable {n N : ℕ} {e : Fin n → Fin N}

/-- Sums over equal numbers, paired with a function of the numbers. -/
theorem sum_linearMap_mul (e : Fin n → Fin N) (c : Fin n → ℝ) (g : Fin N → ℝ) :
    ∑ i, linearMap ℝ ℝ e c i * g i = ∑ v, c v * g (e v) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [linearMap_apply_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2]

/-- If the numbers are different, the sums over equal numbers are the given values and zeros. -/
theorem linearMap_eq_extend (he : Injective e) (c : Fin n → ℝ) :
    linearMap ℝ ℝ e c = extend e c 0 := by
  classical
  funext i
  rw [linearMap_apply_apply]
  by_cases hi : i ∈ range e
  · obtain ⟨v, rfl⟩ := hi
    rw [he.extend_apply]
    exact Finset.sum_eq_single_of_mem v (by simp) fun w hw h => absurd (he (by simpa using hw)) h
  · rw [extend_apply' _ _ _ hi]
    exact Finset.sum_eq_zero fun v hv => absurd ⟨v, by simpa using hv⟩ hi

/-- A family over the numbers, moved to vertices with these numbers and back. -/
theorem linearMap_linearMap_of_forall {r : Fin N → Fin n} {c : Fin N → ℝ}
    (hr : ∀ i, c i ≠ 0 → e (r i) = i) : linearMap ℝ ℝ e (linearMap ℝ ℝ r c) = c := by
  rw [← LinearMap.comp_apply, ← linearMap_comp]
  funext j
  rw [linearMap_apply_apply]
  refine Finset.sum_eq_single j (fun i hi hij => ?_) fun hj => ?_
  · by_contra h
    exact hij ((hr i h).symm.trans (by simpa using hi))
  · by_contra h
    exact hj (by simpa using hr j h)

end FunOnFinite

/-- If the numbers are different, then no more than two are equal. -/
theorem Function.Injective.card_filter_le_two {α β : Type*} [Fintype α] [DecidableEq β] {e : α → β}
    (he : Injective e) (i : β) : (Finset.univ.filter fun v => e v = i).card ≤ 2 :=
  (Finset.card_le_one.2 fun v hv w hw => he (by simp_all)).trans one_le_two

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k n N : ℕ}
  {Φ Φ' : M → Fin n → ℝ} {e : Fin n → Fin N} {F F' : M → Fin N → ℝ} {ε : ℝ} {x : M}

/-- Near `x` the family `F` grows with the family `Φ` with the numbers `e`, up to the error `ε`: it
differs at `x` by less than `ε` from the sums of the functions with equal numbers, and when `t • c`
is added to the values of `Φ`, where `c` has the sum zero, changes only values which are at least
`ε` at `x` and does not cancel on equal numbers, then `∑ v, c v * F · (e v)` grows by at least a
constant multiple of `t`. -/
structure GrowsWithAt (Φ : M → Fin n → ℝ) (e : Fin n → Fin N) (ε : ℝ) (F : M → Fin N → ℝ) (x : M) :
    Prop where
  norm_sub_lt : ‖F x - FunOnFinite.linearMap ℝ ℝ e (Φ x)‖ < ε
  exists_le_sum : ∀ c : Fin n → ℝ, FunOnFinite.linearMap ℝ ℝ e c ≠ 0 → ∑ v, c v = 0 →
    (∀ v, c v ≠ 0 → ε ≤ Φ x v) → ∃ κ > (0 : ℝ), ∀ᶠ p : M × M in 𝓝 (x, x), ∀ t > (0 : ℝ),
      Φ p.2 = Φ p.1 + t • c → κ * t ≤ ∑ v, c v * (F p.2 (e v) - F p.1 (e v))

variable (I) in
/-- Near `x` the family `F` follows the family `Φ` with the numbers `e` up to the error `ε`: it is
Lipschitz and grows with it. -/
structure FollowsAt (Φ : M → Fin n → ℝ) (e : Fin n → Fin N) (ε : ℝ) (F : M → Fin N → ℝ) (x : M) :
    Prop extends GrowsWithAt Φ e ε F x where
  isLipschitzAt : IsLipschitzAt I F x

/-- Near `x` the function `ψ` does not change when a vector is added to the values of `Φ` that
changes only values which are at least `ε` at `x`. -/
def IsSteadyAt (Φ : M → Fin n → ℝ) (ε : ℝ) (ψ : M → ℝ) (x : M) : Prop :=
  ∀ c : Fin n → ℝ, (∀ i, c i ≠ 0 → ε ≤ Φ x i) → ∀ᶠ p : M × M in 𝓝 (x, x), ∀ t > (0 : ℝ),
    Φ p.2 = Φ p.1 + t • c → ψ p.2 = ψ p.1

theorem IsLipschitzAt.prodMk {G G' : Type*} [PseudoEMetricSpace G] [PseudoEMetricSpace G']
    {f : M → G} {f' : M → G'} (h : IsLipschitzAt I f x) (h' : IsLipschitzAt I f' x) :
    IsLipschitzAt I (fun y => (f y, f' y)) x := by
  obtain ⟨C, s, hs, hC⟩ := h
  obtain ⟨C', s', hs', hC'⟩ := h'
  exact ⟨_, _, inter_mem hs hs',
    (hC.mono inter_subset_left).prodMk (hC'.mono inter_subset_right)⟩

omit [ChartedSpace H M] in
/-- A property of the points near `x` holds for both points of each pair near `(x, x)`. -/
theorem eventually_and_of_eventually {P : M → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ p in 𝓝 (x, x), P p.1 ∧ P p.2 :=
  (continuous_fst.continuousAt.eventually h).and (continuous_snd.continuousAt.eventually h)

/-- Only the functions near the point matter. -/
theorem FollowsAt.congr (h : FollowsAt I Φ e ε F x) (hF : F =ᶠ[𝓝 x] F') :
    FollowsAt I Φ e ε F' x where
  isLipschitzAt := h.isLipschitzAt.congr hF
  norm_sub_lt := by rw [← hF.self_of_nhds]; exact h.norm_sub_lt
  exists_le_sum c hc h0 hl := by
    obtain ⟨κ, hκ, h1⟩ := h.exists_le_sum c hc h0 hl
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [h1, eventually_and_of_eventually hF] with p hp h2 t ht hpt
    rw [← h2.1, ← h2.2]
    exact hp t ht hpt

/-- The sums over equal numbers of a family `Φ'` follow `Φ` if `Φ'` changes like `Φ` in the
directions of the large functions. -/
theorem followsAt_linearMap (hL : IsLipschitzAt I Φ' x)
    (hn : ‖FunOnFinite.linearMap ℝ ℝ e (Φ' x) - FunOnFinite.linearMap ℝ ℝ e (Φ x)‖ < ε)
    (h : ∀ c : Fin n → ℝ, (∀ v, c v ≠ 0 → ε ≤ Φ x v) → ∀ᶠ p : M × M in 𝓝 (x, x), ∀ t > (0 : ℝ),
      Φ p.2 = Φ p.1 + t • c → Φ' p.2 = Φ' p.1 + t • c) :
    FollowsAt I Φ e ε (fun y => FunOnFinite.linearMap ℝ ℝ e (Φ' y)) x where
  isLipschitzAt := hL.comp_contDiffAt
    (LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ e)).contDiff.contDiffAt
  norm_sub_lt := hn
  exists_le_sum c hc _ hl := by
    obtain ⟨i, hi⟩ := ne_iff.1 hc
    refine ⟨∑ i, FunOnFinite.linearMap ℝ ℝ e c i * FunOnFinite.linearMap ℝ ℝ e c i,
      Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩,
      (h c hl).mono fun p hp t ht hpt => le_of_eq ?_⟩
    rw [hp t ht hpt, map_add, map_smul, ← FunOnFinite.sum_linearMap_mul e c (fun i =>
      (FunOnFinite.linearMap ℝ ℝ e (Φ' p.1) + t • FunOnFinite.linearMap ℝ ℝ e c) i -
        FunOnFinite.linearMap ℝ ℝ e (Φ' p.1) i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The families that follow a given one form a convex set, also with weights that change, but not
in the directions of the large functions. -/
theorem FollowsAt.blend (h : FollowsAt I Φ e ε F x) (h' : FollowsAt I Φ e ε F' x) {ψ : M → ℝ}
    (hψ : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) (hψL : IsLipschitzAt I ψ x) (hψc : IsSteadyAt Φ ε ψ x) :
    FollowsAt I Φ e ε (fun y => (1 - ψ y) • F y + ψ y • F' y) x where
  isLipschitzAt := by
    have h0 : ContDiff ℝ 1 fun p : ℝ × (Fin N → ℝ) × (Fin N → ℝ) =>
      (1 - p.1) • p.2.1 + p.1 • p.2.2 := by fun_prop
    exact (hψL.prodMk (h.isLipschitzAt.prodMk h'.isLipschitzAt)).comp_contDiffAt h0.contDiffAt
  norm_sub_lt := mem_ball_iff_norm.1 (convex_ball (FunOnFinite.linearMap ℝ ℝ e (Φ x)) ε
    (mem_ball_iff_norm.2 h.norm_sub_lt) (mem_ball_iff_norm.2 h'.norm_sub_lt)
    (sub_nonneg.2 (hψ x).2) (hψ x).1 (sub_add_cancel _ _))
  exists_le_sum c hc h0 hl := by
    obtain ⟨κ, hκ, h1⟩ := h.exists_le_sum c hc h0 hl
    obtain ⟨κ', hκ', h2⟩ := h'.exists_le_sum c hc h0 hl
    refine ⟨min κ κ', lt_min hκ hκ', ?_⟩
    filter_upwards [h1, h2, hψc c hl] with p hp hp' hpψ t ht hpt
    have e : ∑ v, c v * (((1 - ψ p.2) • F p.2 + ψ p.2 • F' p.2) (e v) -
        ((1 - ψ p.1) • F p.1 + ψ p.1 • F' p.1) (e v)) =
          (1 - ψ p.1) * ∑ v, c v * (F p.2 (e v) - F p.1 (e v)) +
            ψ p.1 * ∑ v, c v * (F' p.2 (e v) - F' p.1 (e v)) := by
      rw [hpψ t ht hpt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_left κ κ')
      ht.le).trans (hp t ht hpt)) (sub_nonneg.2 (hψ p.1).2)
    have h4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_right κ κ')
      ht.le).trans (hp' t ht hpt)) (hψ p.1).1
    linarith

/-- A family with other numbers grows with these numbers. -/
theorem GrowsWithAt.extend (h : GrowsWithAt Φ e ε F x) {g : Fin N → Fin k} (hg : Injective g) :
    GrowsWithAt Φ (g ∘ e) ε (fun y => Function.extend g (F y) 0) x where
  norm_sub_lt := by
    have h1 := extend_sub g (F x) (FunOnFinite.linearMap ℝ ℝ e (Φ x)) (0 : Fin k → ℝ) 0
    rw [sub_zero, ← FunOnFinite.linearMap_eq_extend hg (FunOnFinite.linearMap ℝ ℝ e (Φ x)),
      ← LinearMap.comp_apply, ← FunOnFinite.linearMap_comp] at h1
    rw [← h1, hg.norm_extend_zero]
    exact h.norm_sub_lt
  exists_le_sum c hc h0 hl := by
    rw [FunOnFinite.linearMap_comp, LinearMap.comp_apply] at hc
    simpa only [comp_apply, hg.extend_apply] using
      h.exists_le_sum c (fun h => hc (by rw [h, map_zero])) h0 hl

/-- If the functions `Φ` come from functions above, as sums over equal numbers, then a family that
grows with `Φ` grows with these. -/
theorem GrowsWithAt.comp {P : Type*} [TopologicalSpace P] {Ψ : P → Fin k → ℝ} {q : Fin k → Fin n}
    {f : P → M} {z : P} (h : GrowsWithAt Φ e ε F (f z)) (hf : ContinuousAt f z)
    (hΨ : ∀ y, FunOnFinite.linearMap ℝ ℝ q (Ψ y) = Φ (f y)) (h0 : ∀ v, 0 ≤ Ψ z v) :
    GrowsWithAt Ψ (e ∘ q) ε (F ∘ f) z where
  norm_sub_lt := by
    rw [FunOnFinite.linearMap_comp, LinearMap.comp_apply, hΨ]
    exact h.norm_sub_lt
  exists_le_sum c hc hc0 hl := by
    rw [FunOnFinite.linearMap_comp, LinearMap.comp_apply] at hc
    obtain ⟨κ, hκ, h1⟩ := h.exists_le_sum _ hc
      (by simpa [hc0] using FunOnFinite.sum_linearMap_mul q c 1) fun w hw => by
        rw [FunOnFinite.linearMap_apply_apply] at hw
        obtain ⟨v, hv, hcv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
        rw [← hΨ, FunOnFinite.linearMap_apply_apply]
        exact (hl v hcv).trans (Finset.single_le_sum (fun v _ => h0 v) hv)
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [(hf.prodMap hf).eventually h1] with p hp t ht hpt
    exact (hp t ht (by simp only [Prod.map, ← hΨ, hpt, map_add, map_smul])).trans_eq
      (FunOnFinite.sum_linearMap_mul q c fun w => F (f p.2) (e w) - F (f p.1) (e w))

/-- A family with other numbers follows the given one with these numbers. -/
theorem FollowsAt.extend (h : FollowsAt I Φ e ε F x) {g : Fin N → Fin k} (hg : Injective g) :
    FollowsAt I Φ (g ∘ e) ε (fun y => Function.extend g (F y) 0) x where
  toGrowsWithAt := h.toGrowsWithAt.extend hg
  isLipschitzAt := by
    have h1 : LipschitzWith 1 fun z : Fin N → ℝ =>
        Function.extend g z (0 : Fin k → ℝ) := fun z w => by
      rw [ENNReal.coe_one, one_mul]
      refine edist_pi_le_iff.2 fun i => ?_
      by_cases hi : i ∈ range g
      · obtain ⟨v, rfl⟩ := hi
        simpa only [hg.extend_apply] using edist_le_pi_edist z w v
      · simp [extend_apply' _ _ _ hi]
    exact h1.isLipschitzAt_comp h.isLipschitzAt

/-- Only the functions with their numbers matter, if the numbers are different. -/
theorem FollowsAt.of_extend_eq {Φ' : M → Fin k → ℝ} {e' : Fin k → Fin N}
    (h : FollowsAt I Φ e ε F x) (hε : 0 < ε) (he : Injective e) (he' : Injective e')
    (hΦ : ∀ᶠ y in 𝓝 x, Function.extend e (Φ y) (0 : Fin N → ℝ) = Function.extend e' (Φ' y) 0) :
    FollowsAt I Φ' e' ε F x where
  isLipschitzAt := h.isLipschitzAt
  norm_sub_lt := by
    rw [FunOnFinite.linearMap_eq_extend he', ← hΦ.self_of_nhds,
      ← FunOnFinite.linearMap_eq_extend he]
    exact h.norm_sub_lt
  exists_le_sum c hc h0 hl := by
    set c' : Fin n → ℝ := fun v => Function.extend e' c 0 (e v)
    have hcc : Function.extend e c' (0 : Fin N → ℝ) = Function.extend e' c 0 := funext fun i => by
      by_cases hi : i ∈ range e
      · obtain ⟨v, rfl⟩ := hi
        exact he.extend_apply _ _ v
      · rw [extend_apply' _ _ _ hi]
        by_cases hi' : i ∈ range e'
        · obtain ⟨v, rfl⟩ := hi'
          rw [he'.extend_apply]
          by_contra h1
          have h2 := congrFun hΦ.self_of_nhds (e' v)
          rw [extend_apply' _ _ _ hi, he'.extend_apply] at h2
          exact absurd (hl v (Ne.symm h1)) (by rw [← h2]; exact hε.not_ge)
        · rw [extend_apply' _ _ _ hi']
    have hsum (g : Fin N → ℝ) : ∑ v, c' v * g (e v) = ∑ v, c v * g (e' v) := by
      rw [← FunOnFinite.sum_linearMap_mul e, ← FunOnFinite.sum_linearMap_mul e',
        FunOnFinite.linearMap_eq_extend he, FunOnFinite.linearMap_eq_extend he', hcc]
    obtain ⟨κ, hκ, h1⟩ := h.exists_le_sum c' (by
      rwa [FunOnFinite.linearMap_eq_extend he, hcc, ← FunOnFinite.linearMap_eq_extend he'])
      (by simpa [h0] using hsum 1) fun v hv => by
        have h2 := congrFun hΦ.self_of_nhds (e v)
        rw [he.extend_apply] at h2
        obtain ⟨w, hw⟩ : e v ∈ range e' := by_contra fun h => hv (extend_apply' _ _ _ h)
        rw [h2, ← hw, he'.extend_apply]
        exact hl w fun h => hv (by rw [← he'.extend_apply c 0 w, hw] at h; exact h)
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [h1, eventually_and_of_eventually hΦ] with p hp h2 t ht hpt
    rw [← hsum fun i => F p.2 i - F p.1 i]
    refine hp t ht (funext fun v => ?_)
    rw [Pi.add_apply, Pi.smul_apply, ← he.extend_apply (Φ p.2) 0, ← he.extend_apply (Φ p.1) 0, h2.1,
      h2.2, hpt]
    simp only [← FunOnFinite.linearMap_eq_extend he', c', map_add, map_smul, Pi.add_apply,
      Pi.smul_apply]

end Manifold

namespace TriangulationB

open Manifold (FollowsAt GrowsWithAt IsIndependentAt IsLipschitzAt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {T : TriangulationB M} {ε : ℝ} {x : M} {l : M → Fin T.numVertices → ℝ} {N : ℕ}
  {e : Fin T.numVertices → Fin N} {F : M → Fin N → ℝ}

/-- The coordinates of a `C¹` triangulation are Lipschitz. -/
theorem IsOfClass.isLipschitzAt_coordinates (hT : T.IsOfClass I 1) (hx : I.IsInteriorPoint x) :
    IsLipschitzAt I (coordinates T) x := by
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_coordinates_sub_le x
  exact Manifold.isLipschitzAt_of_eventually hx hC0 (by simpa only [dist_eq_norm] using hC)

/-- The sums of the coordinates over equal numbers follow the coordinates. -/
theorem IsOfClass.followsAt_coordinates (hT : T.IsOfClass I 1) (hε : 0 < ε)
    (hx : I.IsInteriorPoint x) : FollowsAt I (coordinates T) e ε
      (fun y => FunOnFinite.linearMap ℝ ℝ e (coordinates T y)) x :=
  Manifold.followsAt_linearMap (hT.isLipschitzAt_coordinates hx) (by rwa [sub_self, norm_zero])
    fun _ _ => .of_forall fun _ _ _ h => h

/-- Smoothed coordinates grow with the coordinates, also at boundary points. -/
theorem IsOfClass.growsWithAt_of_isSmoothedAt (hT : T.IsOfClass I 1) (hε : 0 < ε)
    (hl : ContMDiffAt I 𝓘(ℝ, Fin T.numVertices → ℝ) 1 l x) (h : T.IsSmoothedAt ε l x) :
    GrowsWithAt (coordinates T) id ε l x where
  norm_sub_lt := by simpa using h.norm_sub_lt
  exists_le_sum c hc h0 hlarge := by
    replace hc : c ≠ 0 := by simpa using hc
    have hcx (v) (hv : coordinates T x v = 0) : c v = 0 := by
      by_contra h
      exact absurd (hlarge v h) (by rw [hv]; exact hε.not_ge)
    obtain ⟨L, hL⟩ := hT.exists_forall_eventually_norm_sub_le hl
    obtain ⟨γ, hγ⟩ := exists_curve hcx h0
    have hpos := h.deriv_pos c hc h0 hlarge γ hγ
    rw [(hasDerivAt_sum_mul (hasDerivAt_of_forall_eventually hL hcx hγ)).deriv] at hpos
    set κ := ∑ v, c v * L c v
    have hη : 0 < κ / 2 / (T.numVertices * (‖c‖ * ‖c‖) + 1) := by positivity
    refine ⟨κ / 2, half_pos hpos, ?_⟩
    have hswap : Tendsto Prod.swap (𝓝 (x, x)) (𝓝 (x, x)) := continuous_swap.tendsto _
    filter_upwards [hswap.eventually (hL _ hη)] with p hp t ht hpt
    have h1 := hp fun v hv => by simp [hpt, hcx v hv]
    rw [Prod.fst_swap, Prod.snd_swap, hpt, add_sub_cancel_left, map_smul, norm_smul,
      Real.norm_of_nonneg ht.le] at h1
    have h2 := (abs_le.1 (abs_sum_mul_le c (l p.2 - l p.1 - t • L c))).1
    have h3 : ∑ v, c v * (l p.2 - l p.1 - t • L c) v = ∑ v, c v * (l p.2 v - l p.1 v) - t * κ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h4 : T.numVertices * (‖c‖ * ‖l p.2 - l p.1 - t • L c‖) ≤ κ / 2 * t := by
      calc T.numVertices * (‖c‖ * ‖l p.2 - l p.1 - t • L c‖)
          ≤ T.numVertices * (‖c‖ * (κ / 2 / (T.numVertices * (‖c‖ * ‖c‖) + 1) * (t * ‖c‖))) := by
            gcongr
        _ = κ / 2 * t * (T.numVertices * (‖c‖ * ‖c‖) / (T.numVertices * (‖c‖ * ‖c‖) + 1)) := by ring
        _ ≤ κ / 2 * t * 1 := by
            gcongr
            exact (div_le_one (by positivity)).2 (by linarith)
        _ = κ / 2 * t := mul_one _
    simp only [id_eq]
    linarith

/-- Smoothed coordinates follow the coordinates. -/
theorem IsOfClass.followsAt_of_isSmoothedAt (hT : T.IsOfClass I 1) (hε : 0 < ε)
    (hx : I.IsInteriorPoint x) (hl : ContMDiffAt I 𝓘(ℝ, Fin T.numVertices → ℝ) 1 l x)
    (h : T.IsSmoothedAt ε l x) : FollowsAt I (coordinates T) id ε l x where
  toGrowsWithAt := hT.growsWithAt_of_isSmoothedAt hε hl h
  isLipschitzAt := hl.isLipschitzAt hx

/-- When the coordinates of the points near an interior point `x` move with the velocity `c`, which
changes only coordinates that are positive at `x`, the points move in the chart, up to small errors,
with one velocity `u`. -/
theorem IsOfClass.exists_velocity (hT : T.IsOfClass I 1) (hx : I.IsInteriorPoint x)
    {c : Fin T.numVertices → ℝ} (h0 : ∑ v, c v = 0) (hc : ∀ v, coordinates T x v = 0 → c v = 0) :
    ∃ (u : E) (q : E × ℝ → M), Tendsto q (𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0) (𝓝 x) ∧
      (∀ᶠ p : E × ℝ in 𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0,
        coordinates T (q p) = coordinates T ((extChartAt I x).symm p.1) + p.2 • c) ∧
      ∀ η > 0, ∀ᶠ p : E × ℝ in 𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0,
        ‖extChartAt I x (q p) - (p.1 + p.2 • u)‖ ≤ η * p.2 := by
  obtain ⟨L, hL⟩ := hT.exists_forall_eventually_norm_sub_le (h := extChartAt I x)
    (contMDiffAt_extChartAt (n := 1))
  have hsymm : Tendsto (fun p : E × ℝ => (extChartAt I x).symm p.1)
      (𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0) (𝓝 x) := by
    simpa using Manifold.tendsto_symm_add_smul (I := I) x 0
  have hco : Tendsto (fun p : E × ℝ => coordinates T ((extChartAt I x).symm p.1) + p.2 • c)
      (𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0) (𝓝 (coordinates T x)) := by
    simpa using ((continuous_coordinates.tendsto x).comp hsymm).add
      ((tendsto_snd.mono_right nhdsWithin_le_nhds).smul_const c)
  have hnn (y : M) (v) : 0 ≤ coordinates T y v := by
    obtain ⟨s, -, hs⟩ := exists_coordinates_mem (T := T) y
    exact hs.1.1 v
  have hpos : ∀ᶠ p : E × ℝ in 𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0, ∀ v, c v ≠ 0 →
      0 < coordinates T ((extChartAt I x).symm p.1) v ∧
        0 < (coordinates T ((extChartAt I x).symm p.1) + p.2 • c) v := eventually_all.2 fun v => by
    by_cases hv : c v = 0
    · exact .of_forall fun _ h => absurd hv h
    · have h1 := (hnn x v).lt_of_ne' (mt (hc v) hv)
      filter_upwards [(((continuous_apply v).comp continuous_coordinates).tendsto x |>.comp
        hsymm).eventually_const_lt h1, (((continuous_apply v).tendsto _).comp
          hco).eventually_const_lt h1] with p hp hp' _ using ⟨hp, hp'⟩
  have hex : ∀ᶠ p : E × ℝ in 𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0, ∃ y,
      coordinates T y = coordinates T ((extChartAt I x).symm p.1) + p.2 • c := by
    filter_upwards [hpos] with p hp
    obtain ⟨s, hs, hy⟩ := exists_coordinates_mem (T := T) ((extChartAt I x).symm p.1)
    refine exists_coordinates_eq hs (add_mem_closedFace hy (fun v hv => ?_)
      (by simp [← Finset.mul_sum, h0]) fun v _ => ?_)
    · by_contra h
      exact (hp v fun h' => h (by simp [h'])).1.ne' (hy.2 v hv)
    · by_cases hv : c v = 0
      · simpa [hv] using hnn _ v
      · exact (hp v hv).2.le
  obtain ⟨q, hq⟩ := hex.choice
  have hqx : Tendsto q (𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0) (𝓝 x) := fun W hW => by
    obtain ⟨β, hβ, h⟩ := exists_forall_norm_coordinates_sub_lt (T := T) hW
    have h1 := (hco.sub_const (coordinates T x)).norm
    rw [sub_self, norm_zero] at h1
    have h2 : ∀ᶠ p in 𝓝 (extChartAt I x x) ×ˢ 𝓝[>] (0 : ℝ), q p ∈ W := by
      filter_upwards [hq, h1.eventually_lt_const hβ] with p hp hp'
      exact h _ (by rwa [hp])
    exact h2
  refine ⟨L c, q, hqx, hq, fun η hη => ?_⟩
  have htarget : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) := by
    have := extChartAt_target_mem_nhdsWithin (I := I) x
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)] at this
  filter_upwards [hq, (hqx.prodMk_nhds hsymm).eventually (hL (η / (‖c‖ + 1)) (by positivity)),
    tendsto_fst.eventually htarget, tendsto_snd.eventually self_mem_nhdsWithin]
    with p h1 h2 h3 (h4 : 0 < p.2)
  have h5 := h2 fun v hv => by simp [h1, hc v hv]
  rw [h1, add_sub_cancel_left, (extChartAt I x).right_inv h3, map_smul, norm_smul,
    Real.norm_of_nonneg h4.le] at h5
  rw [← sub_sub]
  calc _ ≤ η / (‖c‖ + 1) * (p.2 * ‖c‖) := h5
    _ = η * p.2 * (‖c‖ / (‖c‖ + 1)) := by ring
    _ ≤ η * p.2 * 1 := by
        gcongr
        exact (div_le_one (by positivity)).2 (by linarith)
    _ = η * p.2 := mul_one _

/-- **Independence.**  The largest functions of a Lipschitz family are independent if each of their
combinations grows when the coordinates move with a suitable velocity. -/
theorem IsOfClass.isIndependentAt_of_forall (hT : T.IsOfClass I 1) (hx : I.IsInteriorPoint x)
    (hF : IsLipschitzAt I F x) (h : ∀ c : Fin N → ℝ, c ≠ 0 → ∑ i, c i = 0 →
      (∀ i, c i ≠ 0 → ∀ j, F x j ≤ F x i) → ∃ c' : Fin T.numVertices → ℝ, ∑ v, c' v = 0 ∧
        (∀ v, coordinates T x v = 0 → c' v = 0) ∧ ∃ κ > (0 : ℝ), ∀ᶠ p : M × M in 𝓝 (x, x),
          ∀ t > (0 : ℝ), coordinates T p.2 = coordinates T p.1 + t • c' →
            κ * t ≤ ∑ i, c i * (F p.2 i - F p.1 i)) : IsIndependentAt I F x := fun c hc h0 hm => by
  obtain ⟨c', hc'0, hc', κ, hκ, h⟩ := h c hc h0 hm
  obtain ⟨u, q, hq, hqc, hqu⟩ := hT.exists_velocity hx hc'0 hc'
  obtain ⟨C, s, hs, hC⟩ := hF
  have hη : 0 < κ / 2 / (N * (‖c‖ * C) + 1) := by positivity
  have hsymm : Tendsto (fun p : E × ℝ => (extChartAt I x).symm p.1)
      (𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0) (𝓝 x) := by
    simpa using Manifold.tendsto_symm_add_smul (I := I) x 0
  refine ⟨u, κ / 2, half_pos hκ, ?_⟩
  filter_upwards [hqc, hqu _ hη, (hsymm.prodMk_nhds hq).eventually h,
    hq.eventually (extChartAt_source_mem_nhds (I := I) x),
    ((continuousAt_extChartAt (I := I) x).tendsto.comp hq).eventually_mem hs,
    (Manifold.tendsto_add_smul _ u).eventually_mem hs, tendsto_snd.eventually self_mem_nhdsWithin]
    with p h1 h2 h3 h4 h5 h6 (h7 : 0 < p.2)
  have h8 := h3 p.2 h7 h1
  have h9 := hC.dist_le_mul _ h6 _ h5
  simp only [comp_apply, (extChartAt I x).left_inv h4, dist_eq_norm] at h9
  rw [norm_sub_rev (p.1 + p.2 • u)] at h9
  have h10 := (abs_le.1 (abs_sum_mul_le c (F ((extChartAt I x).symm (p.1 + p.2 • u)) - F (q p)))).1
  have h11 : N * (‖c‖ * ‖F ((extChartAt I x).symm (p.1 + p.2 • u)) - F (q p)‖) ≤
      κ / 2 * p.2 := by
    calc _ ≤ N * (‖c‖ * (C * (κ / 2 / (N * (‖c‖ * C) + 1) * p.2))) := by
          gcongr
          exact h9.trans (by gcongr)
      _ = κ / 2 * p.2 * (N * (‖c‖ * C) / (N * (‖c‖ * C) + 1)) := by ring
      _ ≤ κ / 2 * p.2 * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 (by linarith)
      _ = κ / 2 * p.2 := mul_one _
  have h12 : ∑ i, c i * F ((extChartAt I x).symm (p.1 + p.2 • u)) i -
      ∑ i, c i * F ((extChartAt I x).symm p.1) i =
        ∑ i, c i * (F (q p) i - F ((extChartAt I x).symm p.1) i) +
          ∑ i, c i * (F ((extChartAt I x).symm (p.1 + p.2 • u)) - F (q p)) i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  linarith

omit [IsManifold I 1 M] in
/-- The largest functions of a family that follows the coordinates have the numbers of large
coordinates, if no more than two vertices have the same number. -/
theorem exists_le_coordinates_of_followsAt (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1)
    (he : ∀ i, (Finset.univ.filter fun v => e v = i).card ≤ 2)
    (hF : FollowsAt I (coordinates T) e ε F x) {i : Fin N} (hi : ∀ j, F x j ≤ F x i) :
    ∃ v, e v = i ∧ ε ≤ coordinates T x v := by
  have hε : 0 < ε := (norm_nonneg _).trans_lt hF.norm_sub_lt
  obtain ⟨w, hw⟩ := exists_le_coordinates hTε x
  have hd (i) : |F x i - FunOnFinite.linearMap ℝ ℝ e (coordinates T x) i| < ε :=
    (norm_le_pi_norm (F x - FunOnFinite.linearMap ℝ ℝ e (coordinates T x)) i).trans_lt
      hF.norm_sub_lt
  have h1 : coordinates T x w ≤ FunOnFinite.linearMap ℝ ℝ e (coordinates T x) (e w) := by
    rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.single_le_sum (f := coordinates T x) (fun v _ => coordinates_nonneg x v) (by simp)
  by_contra! h
  have h2 : FunOnFinite.linearMap ℝ ℝ e (coordinates T x) i ≤ 2 * ε := by
    rw [FunOnFinite.linearMap_apply_apply]
    refine (Finset.sum_le_card_nsmul _ _ ε fun v hv => (h v (by simpa using hv)).le).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he i) hε.le
  linarith [(abs_lt.1 (hd (e w))).1, (abs_lt.1 (hd i)).2, hi (e w)]

/-- The largest functions of a family that follows the coordinates are independent, if no more than
two vertices have the same number. -/
theorem IsOfClass.isIndependentAt (hT : T.IsOfClass I 1)
    (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1) (hx : I.IsInteriorPoint x)
    (he : ∀ i, (Finset.univ.filter fun v => e v = i).card ≤ 2)
    (hF : FollowsAt I (coordinates T) e ε F x) : IsIndependentAt I F x :=
  hT.isIndependentAt_of_forall hx hF.isLipschitzAt fun c hc h0 hm => by
    have hε : 0 < ε := (norm_nonneg _).trans_lt hF.norm_sub_lt
    have h1 (i) (hi : c i ≠ 0) := exists_le_coordinates_of_followsAt hTε he hF (hm i hi)
    have : Nonempty (Fin T.numVertices) := by
      obtain ⟨i, hi⟩ := ne_iff.1 hc
      exact ⟨(h1 i hi).choose⟩
    choose! r hr hrε using h1
    have hcr := FunOnFinite.linearMap_linearMap_of_forall hr
    have hc' (v) (hv : FunOnFinite.linearMap ℝ ℝ r c v ≠ 0) : ε ≤ coordinates T x v := by
      rw [FunOnFinite.linearMap_apply_apply] at hv
      obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
      rw [← (Finset.mem_filter.1 hi).2]
      exact hrε i hci
    have hsum : ∑ v, FunOnFinite.linearMap ℝ ℝ r c v = 0 := by
      simpa [h0] using FunOnFinite.sum_linearMap_mul r c 1
    obtain ⟨κ, hκ, h⟩ := hF.exists_le_sum _ (by rwa [hcr]) hsum hc'
    refine ⟨_, hsum, fun v hv => by_contra fun h => ?_, κ, hκ, h.mono fun p hp t ht hpt =>
      (hp t ht hpt).trans_eq ?_⟩
    · exact absurd (hc' v h) (by rw [hv]; exact hε.not_ge)
    · rw [← FunOnFinite.sum_linearMap_mul e _ fun i => F p.2 i - F p.1 i, hcr]

end TriangulationB
