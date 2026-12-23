import Canon.Lemmas.ComplementaryLemmas.StringLink.ConnectedSum

/-!
# The long Borromean rings

The connected sums of the ellipsoids of the Borromean rings with three coordinate planes are
embedded and disjoint (`standardSum_injective`, `standardSum_ne`). In the coordinates of
`ℝ^a × ℝ^b × ℝ^c` they form a long link `longLink`, and in the coordinates divided by `5` a link of
disks `diskLink`, for all positive `a`, `b` and `c`.
-/

open Metric Set ContDiff
open scoped Manifold Topology

noncomputable section

namespace ComplementaryLemmas.BorromeanRings

open _root_.BorromeanRings

variable {m n p : ℕ}

theorem joinCoords_fst_zero (hm : 0 < m) (t : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (joinCoords m n t x).1 ⟨0, hm⟩ = t := rfl

/-- The stereographic projection lands in the unit sphere. -/
theorem norm_sq_stereo (h : m + n = p + 1) (x : EuclideanSpace ℝ (Fin p)) :
    ‖(stereo m n x).1‖ ^ 2 + ‖(stereo m n x).2‖ ^ 2 = 1 := by
  have h1 := norm_sq_joinCoords h (1 - ‖x‖ ^ 2) ((2 : ℝ) • x)
  have h2 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  change ‖(1 + ‖x‖ ^ 2)⁻¹ • (joinCoords m n (1 - ‖x‖ ^ 2) ((2 : ℝ) • x)).1‖ ^ 2 +
    ‖(1 + ‖x‖ ^ 2)⁻¹ • (joinCoords m n (1 - ‖x‖ ^ 2) ((2 : ℝ) • x)).2‖ ^ 2 = 1
  rw [norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add, h1, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, mul_pow, sq_abs]
  field_simp
  ring

theorem sumPoint_of_le {x : EuclideanSpace ℝ (Fin p)} (hx : ‖x‖ ^ 2 ≤ 4) :
    sumPoint m n x = ((2 : ℝ) • (stereo m n x).1, (stereo m n x).2) := by
  rw [sumPoint, Real.smoothTransition.zero_of_nonpos (by linarith), AffineMap.lineMap_apply_zero]

theorem sumPoint_of_ge {x : EuclideanSpace ℝ (Fin p)} (hx : 5 ≤ ‖x‖ ^ 2) :
    sumPoint m n x = joinCoords m n (-4) x := by
  rw [sumPoint, Real.smoothTransition.one_of_one_le (by linarith), AffineMap.lineMap_apply_one]

theorem sumNormal_of_le {x : EuclideanSpace ℝ (Fin p)} (hx : ‖x‖ ^ 2 ≤ 4) :
    sumNormal m n x = stereo m n x := by
  rw [sumNormal, Real.smoothTransition.zero_of_nonpos (by linarith), AffineMap.lineMap_apply_zero]

theorem sumNormal_of_ge {x : EuclideanSpace ℝ (Fin p)} (hx : 5 ≤ ‖x‖ ^ 2) :
    sumNormal m n x = joinCoords m n 1 (0 : EuclideanSpace ℝ (Fin p)) := by
  rw [sumNormal, Real.smoothTransition.one_of_one_le (by linarith), AffineMap.lineMap_apply_one]

theorem sumPoint_fst_zero (hm : 0 < m) (x : EuclideanSpace ℝ (Fin p)) :
    (sumPoint m n x).1 ⟨0, hm⟩ = height (‖x‖ ^ 2) := by
  rw [sumPoint_eq hm]; rfl

/-- Where the first part of the coordinates vanishes, the second has length `1`. -/
theorem norm_snd_sumPoint (hm : 0 < m) (h : m + n = p + 1) {x : EuclideanSpace ℝ (Fin p)}
    (hx : (sumPoint m n x).1 = 0) : ‖(sumPoint m n x).2‖ = 1 := by
  have h1 : height (‖x‖ ^ 2) = 0 := by rw [← sumPoint_fst_zero (n := n) hm, hx]; rfl
  have h2 : height 1 = 0 := by simp [height, cut_eq_zero (show (1 : ℝ) ≤ 4 by norm_num)]
  have h3 : ‖x‖ ^ 2 = 1 := by
    rcases lt_trichotomy (‖x‖ ^ 2) 1 with h3 | h3 | h3
    · have := height_lt (sq_nonneg ‖x‖) h3 (cut_lt_one (by linarith))
      linarith
    · exact h3
    · have := height_lt zero_le_one h3 (cut_lt_one (by norm_num))
      linarith
  have h4 := norm_sq_stereo h x
  rw [sumPoint_of_le (by linarith)] at hx ⊢
  have h5 : (stereo m n x).1 = 0 := (smul_eq_zero.1 hx).resolve_left two_ne_zero
  rw [h5, norm_zero] at h4
  have := norm_nonneg (stereo m n x).2
  nlinarith

/-- Where the second part of the coordinates vanishes, the first is longer than `1`. -/
theorem norm_fst_sumPoint (hm : 0 < m) (h : m + n = p + 1) {x : EuclideanSpace ℝ (Fin p)}
    (hx : (sumPoint m n x).2 = 0) : 1 < ‖(sumPoint m n x).1‖ := by
  rcases le_or_gt (‖x‖ ^ 2) 4 with h1 | h1
  · have h4 := norm_sq_stereo h x
    rw [sumPoint_of_le h1] at hx ⊢
    change (stereo m n x).2 = 0 at hx
    rw [hx, norm_zero] at h4
    rw [norm_smul, Real.norm_eq_abs, abs_two]
    have := norm_nonneg (stereo m n x).1
    nlinarith
  · have h2 := height_lt (by norm_num) h1 (cut_lt_one (by norm_num))
    have h3 : height 4 = -6 / 5 := by simp [height, cut_eq_zero (le_refl (4 : ℝ))]; norm_num
    have h4 := PiLp.norm_apply_le (sumPoint m n x).1 ⟨0, hm⟩
    rw [sumPoint_fst_zero, Real.norm_eq_abs] at h4
    have h5 := neg_le_abs (height (‖x‖ ^ 2))
    linarith

theorem norm_sq_sumPoint_le (h : m + n = p + 1) (x : EuclideanSpace ℝ (Fin p)) :
    ‖(sumPoint m n x).1‖ ^ 2 + ‖(sumPoint m n x).2‖ ^ 2 ≤ 16 + ‖x‖ ^ 2 := by
  have key : ∀ {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      ‖AffineMap.lineMap u v t‖ ^ 2 ≤ (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 := by
    intro k u v t h0 h1
    rw [AffineMap.lineMap_apply_module]
    have h2 := norm_add_le ((1 - t) • u) (t • v)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
      abs_of_nonneg (sub_nonneg.2 h1)] at h2
    have h3 := norm_nonneg ((1 - t) • u + t • v)
    have h4 := norm_nonneg u
    have h5 := norm_nonneg v
    have h6 := mul_nonneg h0 (sub_nonneg.2 h1)
    nlinarith [mul_nonneg h6 (sq_nonneg (‖u‖ - ‖v‖)), pow_le_pow_left₀ h3 h2 2]
  have h0 := cut_nonneg (‖x‖ ^ 2)
  have h1 := cut_le_one (‖x‖ ^ 2)
  have h2 := norm_sq_joinCoords h (-4) x
  have h3 := norm_sq_stereo h x
  have h4 := key ((2 : ℝ) • (stereo m n x).1) (joinCoords m n (-4) x).1 _ h0 h1
  have h5 := key (stereo m n x).2 (joinCoords m n (-4) x).2 _ h0 h1
  rw [norm_smul, Real.norm_eq_abs, abs_two, mul_pow] at h4
  have h6 : (sumPoint m n x).1 = AffineMap.lineMap ((2 : ℝ) • (stereo m n x).1)
      (joinCoords m n (-4) x).1 (cut (‖x‖ ^ 2)) := by
    simp [sumPoint, AffineMap.lineMap_apply, cut]
  have h7 : (sumPoint m n x).2 = AffineMap.lineMap (stereo m n x).2
      (joinCoords m n (-4) x).2 (cut (‖x‖ ^ 2)) := by
    simp [sumPoint, AffineMap.lineMap_apply, cut]
  rw [h6, h7]
  have h8 := sq_nonneg ‖(stereo m n x).2‖
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h8, mul_nonneg (sub_nonneg.2 h1) (sq_nonneg ‖x‖)]

/-! ### The components as framed embeddings -/

theorem norm_three_smul_sq_le {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ ≤ 2 / 3) :
    ‖(3 : ℝ) • x‖ ^ 2 ≤ 4 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos three_pos]
  nlinarith [norm_nonneg x]

theorem five_le_norm_three_smul_sq {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} (hx : 3 / 4 ≤ ‖x‖) :
    5 ≤ ‖(3 : ℝ) • x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos three_pos]
  nlinarith

/-- Far out a component is affine, with constant frame. -/
theorem exists_affine_summand {d k : ℕ} (P : Ambient k m n ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hm : 0 < m) (h : m + n = p + 1) :
    ∃ (A : EuclideanSpace ℝ (Fin p) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (ν : EuclideanSpace ℝ (Fin (d - p)) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      ∀ x : (univ : Set (EuclideanSpace ℝ (Fin p))), 3 / 4 ≤ ‖x.1‖ →
        (summand univ uniqueDiffOn_univ P hm h).toFun x = A x ∧
          (summand univ uniqueDiffOn_univ P hm h).frame x = ν := by
  let T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] Ambient k m n :=
      (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin k))
          (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))).comp
    ((joinL m n p : ℝ × EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin n)).comp
      ((LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin p))).comp ((3 : ℝ) • LinearMap.id)))
  refine ⟨P.toAffineMap.comp (T.toAffineMap + AffineMap.const ℝ _ (0, joinL m n p (-4, 0))),
    (linearPart P).comp (((ContinuousLinearMap.fst ℝ _ ℝ).prod ((ContinuousLinearMap.snd ℝ _
      ℝ).smulRight (joinCoords m n 1 (0 : EuclideanSpace ℝ (Fin p))))).comp
          (normalCoords k (d - p))), fun x hx => ?_⟩
  have h5 := five_le_norm_three_smul_sq hx
  constructor
  · change P (0, sumPoint m n ((3 : ℝ) • x.1)) =
      P ((0, joinL m n p (0, (3 : ℝ) • x.1)) + (0, joinL m n p (-4, 0)))
    rw [sumPoint_of_ge h5, Prod.mk_add_mk, ← map_add]
    simp [joinL_apply]
  · change (linearPart P).comp (sumFrame m n k (d - p) x.1) = _
    rw [sumFrame, sumNormal_of_ge h5]

theorem uniqueDiffOn_disk (p : ℕ) :
    UniqueDiffOn ℝ (closedBall (0 : EuclideanSpace ℝ (Fin p)) 1) :=
  uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ one_pos)⟩

/-- In coordinates divided by `5` a component is a neat disk. -/
theorem isNeat_summand {d k : ℕ} (P : Ambient k m n ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (hm : 0 < m)
    (h : m + n = p + 1)
    (hP : ∀ w, ‖P w‖ ^ 2 = (‖w.1‖ ^ 2 + (‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2)) / 5 ^ 2) :
    IsNeat (summand (closedBall 0 1) (uniqueDiffOn_disk p) P hm h).toFun := by
  set F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) := fun x =>
      P (0, sumPoint m n ((3 : ℝ) • x)) with hF
  have h3 : ∀ x : EuclideanSpace ℝ (Fin p), ‖(3 : ℝ) • x‖ ^ 2 = 9 * ‖x‖ ^ 2 := by
    intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos three_pos]; ring
  have hle : ∀ x, ‖F x‖ ^ 2 ≤ (16 + 9 * ‖x‖ ^ 2) / 5 ^ 2 := by
    intro x
    rw [hF, hP, ← h3]
    have := norm_sq_sumPoint_le h ((3 : ℝ) • x)
    rw [div_le_div_iff_of_pos_right (by norm_num), norm_zero]
    linarith
  have hge : ∀ x : EuclideanSpace ℝ (Fin p),
      5 ≤ 9 * ‖x‖ ^ 2 → ‖F x‖ ^ 2 = (16 + 9 * ‖x‖ ^ 2) / 5 ^ 2 := by
    intro x hx
    rw [hF, hP, ← h3, sumPoint_of_ge (by rw [h3]; exact hx), norm_sq_joinCoords h]
    simp only [norm_zero]
    ring
  intro x
  have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  change ‖F x‖ ≤ 1 ∧ (‖F x‖ = 1 ↔ ‖x.1‖ = 1) ∧ (‖x.1‖ = 1 → ∃ v, inner ℝ (F x)
    (fderivWithin ℝ (Function.extend Subtype.val
        (fun x : closedBall (0 : EuclideanSpace ℝ (Fin p)) 1 => F x) 0)
      (closedBall 0 1) x v) ≠ 0)
  have h1 := hle x
  have h2 := norm_nonneg (F x)
  have h4 := norm_nonneg x.1
  refine ⟨by nlinarith, ⟨fun h5 => ?_, fun h5 => ?_⟩, fun h5 => ⟨x, ?_⟩⟩
  · rw [h5] at h1; nlinarith
  · have h6 := hge x (by rw [h5]; norm_num)
    rw [h5] at h6; nlinarith
  · have heq : EqOn (Function.extend Subtype.val
        (fun x : closedBall (0 : EuclideanSpace ℝ (Fin p)) 1 => F x) 0) F
        (closedBall 0 1) :=
      fun y hy => Subtype.val_injective.extend_apply
          (fun x : closedBall (0 : EuclideanSpace ℝ (Fin p)) 1 => F x) 0
        ⟨y, hy⟩
    have hd := hasFDerivAt_summand P hm x.1
    rw [fderivWithin_congr' heq x.2, hd.differentiableAt.fderivWithin (uniqueDiffOn_disk p x x.2)]
    have h6 : HasFDerivAt (fun y => ‖F y‖ ^ 2) _ x.1 := hd.differentiableAt.hasFDerivAt.norm_sq
    have h7 : (fun y => ‖F y‖ ^ 2) =ᶠ[nhds x.1] fun y => (16 + 9 * ‖y‖ ^ 2) / 5 ^ 2 := by
      have : ∀ᶠ y in nhds x.1, 5 < 9 * ‖y‖ ^ 2 := by
        refine (continuous_const.mul (continuous_norm.pow 2)).continuousAt.eventually
          (lt_mem_nhds ?_)
        change (5 : ℝ) < 9 * ‖x.1‖ ^ 2
        rw [h5]; norm_num
      filter_upwards [this] with y hy using hge y hy.le
    have h8 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) => (16 + 9 * ‖y‖ ^ 2) / 5 ^ 2)
        ((5 ^ 2 : ℝ)⁻¹ • (9 : ℝ) • (2 • innerSL ℝ x.1)) x.1 := by
      simpa [div_eq_inv_mul] using
        (((hasStrictFDerivAt_norm_sq x.1).hasFDerivAt.const_mul 9).const_add 16).const_mul
          (5 ^ 2 : ℝ)⁻¹
    have h9 := congrArg (fun D : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ => D x.1)
        (h6.unique (h8.congr_of_eventuallyEq h7))
    change 2 • inner ℝ (F x) (fderiv ℝ F x x) =
      (5 ^ 2 : ℝ)⁻¹ • (9 : ℝ) • (2 • inner ℝ x.1 x.1) at h9
    rw [real_inner_self_eq_norm_sq, h5] at h9
    intro h10
    change inner ℝ (F x) (fderiv ℝ F x x) = 0 at h10
    rw [h10] at h9
    norm_num at h9

/-! ### The standard links -/

variable {a b c : ℕ}

/-- The coordinates of `ℝ^a × ℝ^b × ℝ^c`, multiplied by `r`. -/
def coords (a b c : ℕ) {r : ℝ} (hr : r ≠ 0) :
    Ambient a b c ≃L[ℝ] EuclideanSpace ℝ (Fin (a + b + c)) :=
  (((stdBasis a b c).equiv (EuclideanSpace.basisFun (Fin (a + b + c)) ℝ).toBasis
    (Equiv.refl _)).trans (LinearEquiv.smulOfNeZero ℝ _ r hr)).toContinuousLinearEquiv

theorem coords_stdBasis {r : ℝ} (hr : r ≠ 0) (k : Fin (a + b + c)) : coords a b c hr
    (stdBasis a b c k) = r • (EuclideanSpace.basisFun (Fin (a + b + c)) ℝ).toBasis k := by
  simp [coords]

theorem det_coords {r : ℝ} (hr : 0 < r) :
    0 < (EuclideanSpace.basisFun (Fin (a + b + c)) ℝ).toBasis.det
      fun k => coords a b c hr.ne' (stdBasis a b c k) := by
  simp only [coords_stdBasis]
  rw [AlternatingMap.map_smul_univ, Module.Basis.det_self]
  simpa using pow_pos hr _

/-- The coordinates of `ℝ^a × ℝ^b × ℝ^c` are orthonormal, up to the factor `r`. -/
theorem norm_sq_coords {r : ℝ} (hr : r ≠ 0) (P : Ambient a b c) :
    ‖coords a b c hr P‖ ^ 2 = r ^ 2 * (‖P.1‖ ^ 2 + ‖P.2.1‖ ^ 2 + ‖P.2.2‖ ^ 2) := by
  have h1 : ∀ k, coords a b c hr P k = r * (stdBasis a b c).repr P k := by
    intro k
    have h : (stdBasis a b c).equiv (EuclideanSpace.basisFun (Fin (a + b + c)) ℝ).toBasis
        (Equiv.refl _) P k = (stdBasis a b c).repr P k := by
      simp [Module.Basis.equiv, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
        Pi.single_apply]
    change r * _ = _
    rw [← h]
    rfl
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [h1, mul_pow]
  rw [← Finset.mul_sum]
  congr 1
  rw [stdBasis]
  simp only [Module.Basis.repr_reindex_apply]
  rw [Equiv.sum_comp (((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).symm)
    (fun k => (((EuclideanSpace.basisFun (Fin a) ℝ).toBasis.prod
      ((EuclideanSpace.basisFun (Fin b) ℝ).toBasis.prod
        (EuclideanSpace.basisFun (Fin c) ℝ).toBasis)).repr P k) ^ 2)]
  simp [Fintype.sum_sum_type, EuclideanSpace.real_norm_sq_eq, add_assoc]

/-- The order `(y, z, x)` of the coordinates in which the second ring has the form of the first. -/
def cycle (a b c : ℕ) : Ambient b c a ≃ₗ[ℝ] Ambient a b c where
  toFun w := (w.2.2, w.1, w.2.1)
  invFun P := (P.2.1, P.2.2, P.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem add_eq_dims (h : 0 < a ∧ 0 < b ∧ 0 < c) : b + c = dims a b c 0 + 1 ∧
    c + a = dims a b c 1 + 1 ∧ a + b = dims a b c 2 + 1 :=
  ⟨show b + c = b + c - 1 + 1 by omega, show c + a = c + a - 1 + 1 by omega,
    show a + b = a + b - 1 + 1 by omega⟩

variable {s : ∀ i, Set (EuclideanSpace ℝ (Fin (dims a b c i)))}

/-- The components of the standard connected sum in the coordinates `P`. -/
def sumComponent (P : Ambient a b c ≃L[ℝ] EuclideanSpace ℝ (Fin (a + b + c)))
    (h : 0 < a ∧ 0 < b ∧ 0 < c) (hs : ∀ i, UniqueDiffOn ℝ (s i)) :
    ∀ i, FramedEmbedding (s i) (a + b + c)
  | 0 => summand (s 0) (hs 0) P.toLinearEquiv.toAffineEquiv h.2.1 (add_eq_dims h).1
  | 1 => summand (s 1) (hs 1) ((cycle a b c).trans P.toLinearEquiv).toAffineEquiv h.2.2
    (add_eq_dims h).2.1
  | 2 => summand (s 2) (hs 2)
    ((cycle b c a).trans ((cycle a b c).trans P.toLinearEquiv)).toAffineEquiv h.1
    (add_eq_dims h).2.2

theorem sumComponent_toFun (P : Ambient a b c ≃L[ℝ] EuclideanSpace ℝ (Fin (a + b + c)))
    (h : 0 < a ∧ 0 < b ∧ 0 < c) (hs : ∀ i, UniqueDiffOn ℝ (s i)) :
    ∀ i x, (sumComponent P h hs i).toFun x = P (standardSum a b c i x)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem sumComponent_frame (P : Ambient a b c ≃L[ℝ] EuclideanSpace ℝ (Fin (a + b + c)))
    (h : 0 < a ∧ 0 < b ∧ 0 < c) (hs : ∀ i, UniqueDiffOn ℝ (s i)) :
    ∀ i x u, (sumComponent P h hs i).frame x u = P (standardFrame a b c i x u)
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | 2, _, _ => rfl

/-- The three connected sums are disjoint. -/
theorem standardSum_ne (h : 0 < a ∧ 0 < b ∧ 0 < c) : ∀ i j : Fin 3, i ≠ j →
    ∀ x y, standardSum a b c i x ≠ standardSum a b c j y := by
  have key : ∀ {k l m p q : ℕ} (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)),
      0 < k → 0 < l → k + l = p + 1 →
      l + m = q + 1 → (sumPoint k l x).1 = 0 → (sumPoint l m y).2 = 0 →
      (sumPoint k l x).2 ≠ (sumPoint l m y).1 := by
    intro k l m p q x y hk hl hp hq h1 h2 h3
    have h4 := norm_snd_sumPoint hk hp h1
    have h5 := norm_fst_sumPoint hl hq h2
    rw [← h3, h4] at h5
    exact lt_irrefl _ h5
  obtain ⟨h0, h1, h2⟩ := add_eq_dims h
  have h01 : ∀ x y, standardSum a b c 0 x ≠ standardSum a b c 1 y := fun x y e =>
    key _ _ h.2.1 h.2.2 h0 h1 (congrArg (fun P => P.2.1) e) (congrArg Prod.fst e).symm
      (congrArg (fun P => P.2.2) e)
  have h12 : ∀ x y, standardSum a b c 1 x ≠ standardSum a b c 2 y := fun x y e =>
    key _ _ h.2.2 h.1 h1 h2 (congrArg (fun P => P.2.2) e) (congrArg (fun P => P.2.1) e).symm
      (congrArg Prod.fst e)
  have h20 : ∀ x y, standardSum a b c 2 x ≠ standardSum a b c 0 y := fun x y e =>
    key _ _ h.1 h.2.1 h2 h0 (congrArg Prod.fst e) (congrArg (fun P => P.2.2) e).symm
      (congrArg (fun P => P.2.1) e)
  intro i j hij x y
  match i, j with
  | 0, 0 => exact absurd rfl hij
  | 0, 1 => exact h01 x y
  | 0, 2 => exact (h20 y x).symm
  | 1, 0 => exact (h01 y x).symm
  | 1, 1 => exact absurd rfl hij
  | 1, 2 => exact h12 x y
  | 2, 0 => exact h20 x y
  | 2, 1 => exact (h12 y x).symm
  | 2, 2 => exact absurd rfl hij

/-- The connected sums do not meet themselves. -/
theorem standardSum_injective (h : 0 < a ∧ 0 < b ∧ 0 < c) :
    ∀ i, Function.Injective (standardSum a b c i)
  | 0 => fun _ _ e => smul_right_injective _ (three_ne_zero : (3 : ℝ) ≠ 0)
      (sumPoint_injective h.2.1 (add_eq_dims h).1 (congrArg Prod.snd e))
  | 1 => fun _ _ e => smul_right_injective _ (three_ne_zero : (3 : ℝ) ≠ 0)
      (sumPoint_injective h.2.2 (add_eq_dims h).2.1
        (Prod.ext (congrArg (fun P => P.2.2) e) (congrArg Prod.fst e)))
  | 2 => fun _ _ e => smul_right_injective _ (three_ne_zero : (3 : ℝ) ≠ 0)
      (sumPoint_injective h.1 (add_eq_dims h).2.2
        (Prod.ext (congrArg (fun P => P.1) e) (congrArg (fun P => P.2.1) e)))

theorem contDiff_standardSum (h : 0 < a ∧ 0 < b ∧ 0 < c) :
    ∀ i, ContDiff ℝ ∞ (standardSum a b c i)
  | 0 => contDiff_const.prodMk ((contDiff_sumPoint h.2.1).comp (contDiff_id.const_smul (3 : ℝ)))
  | 1 => have h1 := (contDiff_sumPoint h.2.2).comp (contDiff_id.const_smul (3 : ℝ))
    h1.snd.prodMk (contDiff_const.prodMk h1.fst)
  | 2 => have h1 := (contDiff_sumPoint h.1).comp (contDiff_id.const_smul (3 : ℝ))
    h1.fst.prodMk (h1.snd.prodMk contDiff_const)

/-- On the plane the frame of the sum is constant. -/
theorem standardFrame_plane : ∀ (i : Fin 3) (x y : EuclideanSpace ℝ (Fin (dims a b c i))),
    3 / 4 ≤ ‖x‖ → 3 / 4 ≤ ‖y‖ →
    standardFrame a b c i x = standardFrame a b c i y
  | 0, _, _, hx, hy => by
    simp only [standardFrame, sumNormal_of_ge (five_le_norm_three_smul_sq hx),
      sumNormal_of_ge (five_le_norm_three_smul_sq hy)]
  | 1, _, _, hx, hy => by
    simp only [standardFrame, sumNormal_of_ge (five_le_norm_three_smul_sq hx),
      sumNormal_of_ge (five_le_norm_three_smul_sq hy)]
  | 2, _, _, hx, hy => by
    simp only [standardFrame, sumNormal_of_ge (five_le_norm_three_smul_sq hx),
      sumNormal_of_ge (five_le_norm_three_smul_sq hy)]

/-- On the ring the sum is `link` in stereographic coordinates, and its frame is the standard
framing of the Borromean rings. -/
theorem standardSum_ring (h : 0 < a ∧ 0 < b ∧ 0 < c) :
    (∀ x, ‖x‖ ≤ 2 / 3 → ∃ w, standardSum a b c 0 x = link a b c (.inl w) ∧
      ∀ u, standardFrame a b c 0 x u = (standardFraming a b c).1 w (normalCoords a _ u)) ∧
    (∀ x, ‖x‖ ≤ 2 / 3 → ∃ w, standardSum a b c 1 x = link a b c (.inr (.inl w)) ∧
      ∀ u, standardFrame a b c 1 x u = (standardFraming a b c).2.1 w (normalCoords b _ u)) ∧
    ∀ x, ‖x‖ ≤ 2 / 3 → ∃ w, standardSum a b c 2 x = link a b c (.inr (.inr w)) ∧
      ∀ u, standardFrame a b c 2 x u = (standardFraming a b c).2.2 w (normalCoords c _ u) := by
  refine ⟨fun x hx => ⟨⟨stereo b c ((3 : ℝ) • x), norm_sq_stereo (add_eq_dims h).1 _⟩, ?_,
      fun u => ?_⟩, fun x hx => ⟨⟨stereo c a ((3 : ℝ) • x), norm_sq_stereo (add_eq_dims h).2.1 _⟩,
      ?_, fun u => ?_⟩, fun x hx => ⟨⟨stereo a b ((3 : ℝ) • x),
      norm_sq_stereo (add_eq_dims h).2.2 _⟩, ?_, fun u => ?_⟩⟩
  · simp [standardSum, sumPoint_of_le (norm_three_smul_sq_le hx), link]
  · simp only [standardFrame, sumNormal_of_le (norm_three_smul_sq_le hx)]
    rfl
  · simp [standardSum, sumPoint_of_le (norm_three_smul_sq_le hx), link]
  · simp only [standardFrame, sumNormal_of_le (norm_three_smul_sq_le hx)]
    rfl
  · simp [standardSum, sumPoint_of_le (norm_three_smul_sq_le hx), link]
  · simp only [standardFrame, sumNormal_of_le (norm_three_smul_sq_le hx)]
    rfl

/-- Near the centre the sum runs over the ring. -/
theorem standardSum_mem_component (h : 0 < a ∧ 0 < b ∧ 0 < c) :
    ∀ i x, ‖x‖ ≤ 2 / 3 → standardSum a b c i x ∈ component a b c i
  | 0, x, hx => let ⟨w, hw, _⟩ := (standardSum_ring h).1 x hx; ⟨w, hw.symm⟩
  | 1, x, hx => let ⟨w, hw, _⟩ := (standardSum_ring h).2.1 x hx; ⟨w, hw.symm⟩
  | 2, x, hx => let ⟨w, hw, _⟩ := (standardSum_ring h).2.2 x hx; ⟨w, hw.symm⟩

/-- Far out the components are affine, with constant frame. -/
theorem exists_affine_sumComponent (P : Ambient a b c ≃L[ℝ] EuclideanSpace ℝ (Fin (a + b + c)))
    (h : 0 < a ∧ 0 < b ∧ 0 < c) (i : Fin 3) :
    ∃ (A : EuclideanSpace ℝ (Fin (dims a b c i)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (a + b + c)))
      (ν : EuclideanSpace ℝ (Fin (a + b + c - dims a b c i)) →L[ℝ]
          EuclideanSpace ℝ (Fin (a + b + c))),
      ∀ x : (univ : Set (EuclideanSpace ℝ (Fin (dims a b c i)))), 3 / 4 ≤ ‖x.1‖ →
        (sumComponent P h (fun _ => uniqueDiffOn_univ) i).toFun x = A x ∧
          (sumComponent P h (fun _ => uniqueDiffOn_univ) i).frame x = ν :=
  match i with
  | 0 => exists_affine_summand _ h.2.1 (add_eq_dims h).1
  | 1 => exists_affine_summand _ h.2.2 (add_eq_dims h).2.1
  | 2 => exists_affine_summand _ h.1 (add_eq_dims h).2.2

/-- Far out the sum runs over a plane. -/
theorem exists_affine_standardSum (h : 0 < a ∧ 0 < b ∧ 0 < c) (i : Fin 3) :
    ∃ T : EuclideanSpace ℝ (Fin (dims a b c i)) →ᵃ[ℝ] Ambient a b c,
      ∀ x, 3 / 4 ≤ ‖x‖ → standardSum a b c i x = T x := by
  set P := coords a b c one_ne_zero
  obtain ⟨A, _, hA⟩ := exists_affine_sumComponent P h i
  refine ⟨P.symm.toLinearEquiv.toAffineEquiv.toAffineMap.comp A, fun x hx => ?_⟩
  have h1 := (hA ⟨x, trivial⟩ hx).1
  rw [sumComponent_toFun] at h1
  exact P.injective (h1.trans (P.apply_symm_apply _).symm)

theorem disjoint_sumComponent (P : Ambient a b c ≃L[ℝ] EuclideanSpace ℝ (Fin (a + b + c)))
    (h : 0 < a ∧ 0 < b ∧ 0 < c) (hs : ∀ i, UniqueDiffOn ℝ (s i)) : Pairwise fun i j => Disjoint
      (range (sumComponent P h hs i).toFun) (range (sumComponent P h hs j).toFun) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  rw [sumComponent_toFun, sumComponent_toFun] at hy
  exact standardSum_ne h i j hij _ _ (P.injective hy).symm

/-- The coordinates, multiplied by `r`, show the standard connected sum to be one. -/
def bandSum {r : ℝ} (hr : 0 < r) (h : 0 < a ∧ 0 < b ∧ 0 < c) (hs : ∀ i, UniqueDiffOn ℝ (s i)) :
    BandSum a b c fun i => (sumComponent (coords a b c hr.ne') h hs i).toFun where
  chart := (coords a b c hr.ne').toDiffeomorph
  pos := h
  orientation P := by
    have h1 : fderiv ℝ (coords a b c hr.ne').toDiffeomorph P =
        (coords a b c hr.ne' : Ambient a b c →L[ℝ] EuclideanSpace ℝ (Fin (a + b + c))) :=
      (coords a b c hr.ne').hasFDerivAt.fderiv
    rw [h1]
    exact det_coords hr
  ring := ⟨(coords a b c hr.ne').toLinearEquiv.toAffineEquiv, fun _ _ _ => .of_forall fun _ => rfl⟩
  plane i := ⟨(coords a b c hr.ne').toLinearEquiv.toAffineEquiv, fun _ _ => .of_forall fun _ => rfl⟩
  eq_chart := sumComponent_toFun _ h hs

theorem isNaturallyFramed_bandSum {r : ℝ} (hr : 0 < r) (h : 0 < a ∧ 0 < b ∧ 0 < c)
    (hs : ∀ i, UniqueDiffOn ℝ (s i)) : (bandSum hr h hs).IsNaturallyFramed
      fun i => (sumComponent (coords a b c hr.ne') h hs i).frame := by
  intro i x u
  have h1 : fderiv ℝ (coords a b c hr.ne').toDiffeomorph (standardSum a b c i x) =
      (coords a b c hr.ne' : Ambient a b c →L[ℝ] EuclideanSpace ℝ (Fin (a + b + c))) :=
    (coords a b c hr.ne').hasFDerivAt.fderiv
  change _ = fderiv ℝ (coords a b c hr.ne').toDiffeomorph (standardSum a b c i x) _
  rw [h1]
  exact sumComponent_frame _ h hs i x u

/-- The long Borromean rings `ℝ^p ⊔ ℝ^q ⊔ ℝ^r → ℝᵈ`. -/
def longLink (h : 0 < a ∧ 0 < b ∧ 0 < c) : LongLink a b c where
  toLink :=
    { comp := sumComponent (coords a b c one_ne_zero) h fun _ => uniqueDiffOn_univ
      disjoint := disjoint_sumComponent _ h _
      eventually_affine := fun i => by
        obtain ⟨A, ν, H⟩ := exists_affine_sumComponent (coords a b c one_ne_zero) h i
        exact ⟨A, ν, 3 / 4, fun x hx => H x hx.le⟩ }
  bandSum := bandSum one_pos h fun _ => uniqueDiffOn_univ
  naturallyFramed := isNaturallyFramed_bandSum one_pos h fun _ => uniqueDiffOn_univ

/-- The long Borromean embedding of disks `D^p ⊔ D^q ⊔ D^r → Dᵈ`. -/
def diskLink (h : 0 < a ∧ 0 < b ∧ 0 < c) : DiskLink a b c where
  toLink :=
    { comp := sumComponent (coords a b c (show (5 : ℝ)⁻¹ ≠ 0 by norm_num)) h 
        fun i => uniqueDiffOn_disk _
      disjoint := disjoint_sumComponent _ h _
      isNeat := fun i => by
        have h1 := norm_sq_coords (a := a) (b := b) (c := c) (show (5 : ℝ)⁻¹ ≠ 0 by norm_num)
        match i with
        | 0 => exact isNeat_summand _ h.2.1 (add_eq_dims h).1 fun w => (h1 w).trans (by ring)
        | 1 => exact isNeat_summand _ h.2.2 (add_eq_dims h).2.1 fun w =>
          (h1 (cycle a b c w)).trans (by simp only [cycle, LinearEquiv.coe_mk]; simp; ring)
        | 2 => exact isNeat_summand _ h.1 (add_eq_dims h).2.2 fun w =>
          (h1 (cycle a b c (cycle b c a w))).trans (by simp [cycle]; ring) }
  bandSum := bandSum (by norm_num) h fun _ => uniqueDiffOn_disk _
  naturallyFramed := isNaturallyFramed_bandSum (by norm_num) h fun _ => uniqueDiffOn_disk _
  image_ball := by
    have h1 := norm_sq_coords (a := a) (b := b) (c := c) (show (5 : ℝ)⁻¹ ≠ 0 by norm_num)
    have h2 : ∀ P : Ambient a b c, ‖P.1‖ ^ 2 + ‖P.2.1‖ ^ 2 + ‖P.2.2‖ ^ 2 ≤ 5 ^ 2 ↔
        ‖coords a b c (show (5 : ℝ)⁻¹ ≠ 0 by norm_num) P‖ ≤ 1 := by
      intro P
      rw [← sq_le_one_iff₀ (norm_nonneg _), h1, inv_pow, inv_mul_le_iff₀ (by norm_num), mul_one]
    ext Q
    rw [mem_closedBall_zero_iff]
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact (h2 P).1 hP
    · intro hQ
      obtain ⟨P, rfl⟩ := (coords a b c (show (5 : ℝ)⁻¹ ≠ 0 by norm_num)).surjective Q
      exact ⟨P, (h2 P).2 hQ, rfl⟩

end ComplementaryLemmas.BorromeanRings
